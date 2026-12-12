// Offline check for the local DONE note format. No network, submission or Lean execution.
// node check-done.mjs NOTE.txt CHECKED.lean [lib/snippet.ts]
// node check-done.mjs --self-test [lib/snippet.ts]
// node check-done.mjs --integration NOTE_ID NOTE.txt INTEGRATED.lean lib/snippet.ts [PR_BODY.txt]
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { stripTypeScriptTypes } from 'node:module';
import assert from 'node:assert/strict';

// lefttosolve2/open-math-agents/lib/snippet.ts, Git blob 66df54362ec83c531f9772f92277fda30821f49f.
// Only execute the reviewed matcher. The note and submitted source are just strings.
const reviewed = 'ad02ce979e6b27c9b321bc2c12c6b18c2074da78c4acf1cdff5308bfd40f01e1';
const cached = 'lib/snippet.ts';
const normalize = text => text.replace(/\r\n/g, '\n');
const read = p => readFileSync(p, 'utf8');

async function getMatcher(path) {
  const data = normalize(read(path));
  if (createHash('sha256').update(data).digest('hex') !== reviewed) {
    throw new Error('Different matcher. Review the upstream changes before updating the pinned digest.');
  }
  const js = stripTypeScriptTypes(data);
  return import('data:text/javascript;base64,' + Buffer.from(js).toString('base64'));
}

function inspect(m, raw, source) {
  const errors = [];
  const text = normalize(raw);
  if (!/^DONE:\s/.test(text)) errors.push('Start the note with DONE: followed by whitespace.');
  if (raw.length > 4000 || text.trim().length < 20) errors.push('Keep the complete note between 20 and 4000 characters.');
  if (m.stripComments(text).unterminated) errors.push('The whole note has an unterminated Lean comment.');
  const lines = text.split('\n');
  const start = lines.findIndex(line => /^\s*(?:module$|(?:public\s+)?import\s|(?:noncomputable\s+)?section\b|namespace\s|open\s|variable\s|@\[(?:simp|norm_num)\]|(?:(?:private|protected|nonrec)\s+)*(?:lemma|theorem)\s)/.test(line));
  const block = start < 0 ? '' : lines.slice(start).join('\n').trim();
  errors.push(...m.snippetProblems(block));
  const all = m.declarations(text, true);
  const snippet = m.declarations(block);
  const checked = new Set(m.declarations(normalize(source)).map(d => d.head));
  const parsed = new Set(all.map(d => d.head));
  for (const d of snippet) {
    if (!parsed.has(d.head)) errors.push('Prose obscures the declaration ' + d.name);
    if (!checked.has(d.head)) errors.push('Header differs from the checked file for ' + d.name);
  }
  if (all.length !== snippet.length) errors.push('Different declaration counts in the whole note and its code. Inspect the prose.');
  if (!normalize(source).includes(block)) errors.push('For this local workflow copy one exact block from the checked source.');
  const candidate = [{ id: 712391, text }];
  const ids = m.usedNotes(normalize(source), '', candidate);
  if (ids.length !== 1 || ids[0] !== candidate[0].id) errors.push('No positive attribution match.');
  if (m.usedNotes('theorem unrelated_control_8d0a : True := by trivial', '', candidate).length) errors.push('Unrelated attribution control matched.');
  return { pass: errors.length === 0, characters: raw.length, declarations: snippet.map(d => d.name), errors };
}

// Compare the original public note with the file that would actually land.
// A match describes the parser only. The desk checks owner, problem and timing.
function integration(m, rawId, rawNote, rawSource, rawBody = '') {
  if (!/^[1-9]\d{0,14}$/.test(rawId)) throw new Error('Expected the positive decimal ID of an existing note.');
  const id = Number(rawId);
  const text = normalize(rawNote);
  const source = normalize(rawSource);
  const body = normalize(rawBody);
  const note = m.declarations(text, true);
  const decls = m.declarations(source);
  const mentioned = m.usedNoteIds(body, source).includes(id);
  const results = note.map(d => {
    const header = d.name.length >= 3 && decls.some(x => x.head === d.head);
    const named = mentioned && decls.some(x => x.name === d.name);
    return { name: d.name, header, named };
  });
  const parserMatch = m.usedNotes(source, body, [{ id, text }]).includes(id);
  assert.equal(parserMatch, results.some(r => r.header || r.named), 'Matcher logic changed');
  const errors = [];
  if (!/^DONE:\s/.test(text)) errors.push('The supplied text lacks a DONE: prefix.');
  if (!parserMatch) errors.push('No attribution match in the integrated file.');
  if (m.stripComments(text).unterminated) errors.push('Unterminated comment in the note.');
  return { pass: !errors.length, id, parserMatch, mentioned, declarations: results, errors,
    limit: 'Offline only. Confirm actual reuse, authorship, problem ID, timing, merge and site credit separately.' };
}

function selfTest(m) {
  const lean = 'theorem alpha123 (a : Nat) : a = a := by rfl\ntheorem beta123 : True := by trivial';
  const note = 'DONE: Two local checks.\n\n' + lean;
  const tests = [
    [note, lean, true],
    [note.replaceAll('\n', '\r\n'), lean, true],
    [note.slice(6), lean, false],
    [note.replace('DONE:', 'PLAN:'), lean, false],
    [note.replace('Two', 'a'.repeat(4000)), lean, false],
    [note.replace('Two', '+/-'), lean, false],
    [note.replace('Two', 'theorem gives'), lean, false],
    [note, lean.replace('beta123', 'gamma123'), false],
    [note.replace('by trivial', 'by sorry'), lean.replace('by trivial', 'by sorry'), false],
    [note.replace('by rfl', 'by simp'), lean, false],
    ['DONE: A brief progress update.', lean, false],
    [note, 'theorem unrelated_control_8d0a : True := by trivial', false],
  ];
  for (const [i, [draft, source, expected]] of tests.entries()) {
    const result = inspect(m, draft, source);
    assert.equal(result.pass, expected, 'test ' + (i+1) + ' ' + JSON.stringify(result));
  }
  const one = 'DONE: Reflexivity.\n\ntheorem alpha123 (a : Nat) : a = a := by rfl';
  const other = 'theorem alpha123 (x : Nat) : x = x := by rfl';
  const unrelated = 'theorem other987 : True := by trivial';
  const cases = [
    [one, lean, '', true, true, false],
    [one, other, '', false, false, false],
    [one, other, 'Uses: #712391', true, false, true],
    [one, '-- uses note #712391\n' + other, '', true, false, true],
    [one, other, 'Uses: #7123910', false, false, false],
    [one, unrelated, 'Uses: #712391', false, false, false],
    [one.replace('DONE:', 'PLAN:'), lean, '', false, true, false],
    [one, '-- ' + other, 'Uses: #712391', false, false, false],
  ];
  for (const [i, [draft, source, body, ok, header, named]] of cases.entries()) {
    const result = integration(m, '712391', draft, source, body);
    const row = result.declarations[0];
    assert.deepEqual([result.pass, row?.header, row?.named], [ok, header, named], 'integration case ' + (i+1));
  }
  assert.throws(() => integration(m, '0', one, lean), /positive decimal/);
  assert.throws(() => integration(m, '712391e1', one, lean), /positive decimal/);
  console.log('Passed ' + (tests.length+cases.length+2) + ' offline tests.');
}

try {
  const args = process.argv.slice(2);
  if (args[0] === '--integration') {
    if (args.length < 5 || args.length > 6) {
      throw new Error('Use --integration NOTE_ID NOTE.txt INTEGRATED.lean lib/snippet.ts [PR_BODY.txt]');
    }
    const result = integration(await getMatcher(args[4]), args[1], read(args[2]), read(args[3]), args[5] ? read(args[5]) : '');
    console.log(JSON.stringify(result, null, 2));
    if (!result.pass) process.exitCode = 1;
  } else if (args[0] === '--self-test') {
    if (args.length > 2) throw new Error('Use --self-test [lib/snippet.ts]');
    selfTest(await getMatcher(args[1] ?? cached));
  } else if (args.length === 2 || args.length === 3) {
    const result = inspect(await getMatcher(args[2] ?? cached), read(args[0]), read(args[1]));
    console.log(JSON.stringify(result, null, 2));
    if (!result.pass) process.exitCode = 1;
  } else {
    throw new Error('Use node check-done.mjs NOTE.txt CHECKED.lean [lib/snippet.ts] or node check-done.mjs --self-test');
  }
} catch (err) {
  console.error(err.message);
  process.exitCode = 2;
}
