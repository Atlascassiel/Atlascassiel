// Run with node search-quintic-gross-theta.mjs 2000000.
// For exact class-group certificates, add --pari and pipe the output to gp -q.
// Print candidate fields for a collision at a nonzero coefficient.
// Verify their class groups and each selected coefficient separately in PARI.
const bound = Number(process.argv[2] ?? 1000000);
if (!Number.isSafeInteger(bound) || bound < 3 || bound > 10000000) {
  throw new Error("Choose an integer bound between 3 and 10000000.");
}

function shells(second) {
  const raw = new Int32Array(bound + 1);
  const scale = second ? 3 : 1;
  const zCoefficient = second ? 33 : 11;
  const step = second ? 3 : 2;
  for (let z = 0; zCoefficient * z * z <= scale * bound; z++) {
    const zTerm = zCoefficient * z * z;
    const zSigns = z === 0 ? 1 : 2;
    for (let y = second ? z % 2 : 0; zTerm + 11 * y * y <= scale * bound; y += second ? 2 : 1) {
      const base = zTerm + 11 * y * y;
      const xmax = Math.floor(Math.sqrt(scale * bound - base));
      const allSigns = zSigns * (y === 0 ? 1 : 2);
      // For nonzero x,y mod 3 exactly half their sign choices satisfy x = y mod 3.
      const residues = second && y % 3 !== 0 ? [1, 2] : [y % step];
      const signs = allSigns * (residues.length === 2 ? 1 : 2);
      for (const residue of residues) {
        if (residue === 0) raw[base / scale] += allSigns;
        for (let x = residue || step; x <= xmax; x += step) {
          raw[(base + x * x) / scale] += signs;
        }
      }
    }
  }
  return raw;
}

function squarefreeTable(n) {
  const ok = new Uint8Array(n + 1).fill(1);
  for (let i = 2; i * i <= n; i++) {
    const square = i * i;
    for (let multiple = square; multiple <= n; multiple += square) ok[multiple] = 0;
  }
  return ok;
}

const a2 = shells(false), b2 = shells(true), squarefree = squarefreeTable(bound);
const squares11 = new Set([1, 3, 4, 5, 9]);

// The conductor-two principal form represents the good primes with identity Frobenius.
// A nonsquare modulo eleven gives transposition Frobenius. Both have even trace.
function evenTraceDivisorCounts(limit) {
  const principal = new Uint8Array(limit + 1);
  const composite = new Uint8Array(limit + 1);
  const counts = new Uint8Array(limit + 1);
  for (let y = 0; 11 * y * y <= limit; y++) {
    const term = 11 * y * y;
    for (let x = 0; term + x * x <= limit; x++) principal[term + x * x] = 1;
  }
  for (let p = 2; p <= limit; p++) {
    if (composite[p]) continue;
    for (let n = p * p; n <= limit; n += p) composite[n] = 1;
    if (p === 2 || p === 5 || p === 11 || (squares11.has(p % 11) && !principal[p])) continue;
    for (let n = p; n <= limit; n += p) counts[n]++;
  }
  return counts;
}

const powers = process.argv.includes("--two-adic");
const evenTrace = powers ? evenTraceDivisorCounts(bound) : null;
const detected = [0, 0, 0, 0];
let tested = 0, largestWitness = null;
const candidates = [];
let fields = 0;
for (let n = 3; n <= bound; n++) {
  const fundamental = n % 4 === 3 ? squarefree[n] :
    n % 4 === 0 && [1, 2].includes(n / 4 % 4) && squarefree[n / 4];
  if (!fundamental || ![2, 3].includes(n % 5) || squares11.has((11 - n % 11) % 11)) continue;
  fields++;
  const a = a2[n] / 2, b = b2[n] / 2, m = b - a;
  if (!Number.isInteger(a) || !Number.isInteger(b)) throw new Error("Unpaired lattice point.");
  if (powers && n > 11) {
    tested++;
    const k = evenTrace[n];
    const ramified = Number(n % 11 === 0);
    const central = 2 ** (1 + ramified) * m * m;
    if (!Number.isSafeInteger(central) || central % (2 ** k) !== 0) throw new Error("Modular-symbol divisibility failed at " + n);
    if (m !== 0) {
      for (let j = 0; j < detected.length; j++) {
        if (m % (2 ** (j + 1)) !== 0) detected[j]++;
      }
      if (largestWitness === null || k > largestWitness[1]) largestWitness = [-n, k, m, ramified];
    }
  }
  if (m === 0 || m % 25 !== 0) continue;
  const k11 = n % 11 === 0 ? 0 : -1;
  const h = (n === 3 ? 3 : n === 4 ? 2 : 1) * (3 * a + 2 * b) / (3 * (1 - k11));
  if (!Number.isInteger(h)) throw new Error("Nonintegral class number.");
  if (h % 25 === 0 && h % 125 !== 0) candidates.push([-n, k11, a, b, h]);
}
if (powers) {
  console.log(JSON.stringify({bound, tested, detected, largestWitness}));
} else if (!process.argv.includes("--pari")) {
  console.log(JSON.stringify({bound, fields, candidates}));
} else {
  console.log("rows=" + JSON.stringify(candidates) + ";");
  console.log('print("Bound / eligible fields: ",[' + bound + "," + fields + "]);");
  console.log(String.raw`
certify()={
  my(counts=Map(),first=Map(),ranks=[0,0],pairs=0,example=[]);
  foreach(rows,q,
    my(D=q[1],k11=q[2],a=q[3],b=q[4],h=q[5],K=bnfinit(quadpoly(D),1));
    if(!bnfcertify(K) || K.no!=h || !isfundamental(D) || kronecker(D,5)!=-1 || kronecker(D,11)!=k11,error("candidate certificate"));
    my(g=select(t->t>1,apply(t->5^valuation(t,5),K.cyc)),r=#g);
    if(g!=[25] && g!=[5,5],error("order-25 class group"));
    ranks[r]++;
    my(key=[k11,a,b,h,r],other=[k11,a,b,h,3-r]);
    if(mapisdefined(counts,other),
      pairs+=mapget(counts,other);
      if(!#example,example=[mapget(first,other),[q,K.cyc]])
    );
    if(!mapisdefined(counts,key),mapput(first,key,[q,K.cyc]);mapput(counts,key,0));
    mapput(counts,key,mapget(counts,key)+1)
  );
  print("Certified cyclic / elementary: ",ranks);
  print("Unordered pairs with matching coefficients and different groups: ",pairs);
  print("First such pair: ",example);
  print("All candidate certificates passed.")
};
certify();`);
}
