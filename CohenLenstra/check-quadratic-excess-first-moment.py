"""Check the public sources in an empty build directory using the pinned Lean environment."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
STEM = "R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R1"
PARENTS = (
    ("OrderAndShape", STEM, "bdedc73f4c2e5c71e74cae6be627a7b4417f831d"),
    ("QuadraticExcessReduction", STEM + "_H1_R2", "221b6c3f5aa2eac4201b14fe4518b4e69d7b0396"),
)
THEOREMS = {
    "KroneckerArithmetic": (
        "odd_conductor", "four_conductor", "eight_conductor_one", "eight_conductor_three",
        "odd_reflect", "odd_double", "four_half_shift", "eight_half_shift",
    ),
    "HalfPeriodMoment": ("odd_half_moment", "even_half_moment"),
    "QuadraticExcessFirstMoment": (
        "conductor_cases", "registered_symbol_moment", "registered_h1", "registered_h1_iff_absolute",
    ),
    "ImaginaryQuadraticResidue": (
        "totally_complex", "signature", "unit_rank", "regulator_one", "residue",
        "lvalue_of_factorization", "factorization_of_counts", "lvalue_of_counts",
    ),
    "QuadraticIdealLattice": ("stable_iff", "ideal_iff"),
    "QuadraticIdealIndex": ("unique_representative", "reduce_to_rectangle", "quotient_card"),
    "QuadraticIdealNormalForm": ("exists_normal", "normal_unique", "normal_card"),
    "QuadraticIdealParameters": ("Parameters.card", "parameters_bijective", "ideal_count"),
    "QuadraticIntegralCoordinates": ("denominator_one", "trace_norm_integers", "coordinates"),
    "QuadraticIntegerBasis": (
        "basisMap_injective", "integral_iff_in_range", "integerMap_bijective",
        "field_ideal_count", "lvalue_of_root_counts",
    ),
    "QuadraticCongruenceRoots": (
        "value_mod_eq_zero", "value_dvd_remainder", "root_count_one", "root_count_coprime",
        "square_discriminant", "root_count_odd_prime",
    ),
    "QuadraticRootLifting": (
        "lift_digit_iff", "unique_lift_digit", "simple_root_count", "simple_of_discriminant",
        "root_count_unramified_power",
    ),
    "QuadraticPrimeRoots": (
        "generator_discriminant", "no_odd_prime_square", "odd_prime_symbol", "symbol_at_two", "field_roots_prime",
        "symbol_zero_iff", "unramified_sign", "field_roots_ramified", "field_roots_prime_power",
    ),
    "QuadraticIdealConvolution": (
        "finite_parameters", "parameters_convolution", "root_multiplicative", "square_multiplicative",
    ),
    "QuadraticPrimeIdeals": (
        "squarefree_index", "prime_recurrence", "parameters_prime_power", "field_ideals_prime_power",
    ),
    "QuadraticIdealDivisorSum": (
        "symbol_one", "symbol_mul", "symbol_pow", "parameters_divisor_sum",
        "field_ideals_divisor_sum", "lvalue_of_registered_character",
    ),
    "QuadraticRegisteredCharacter": (
        "jacobi_congr", "registered_periodic", "symbol_zero_of_not_coprime", "negative_value", "modulus_ne_zero",
        "character_nat", "character_nontrivial", "character_lvalue", "character_factorization",
    ),
    "QuadraticFieldDiscriminant": (
        "order_trace", "order_discriminant", "field_discriminant", "character_lvalue_discriminant",
    ),
    "QuadraticFieldUnits": ("unit_norm_one", "unit_coordinate_bounds", "field_torsion_order", "character_lvalue_explicit"),
    "QuadraticAnalyticFirstMoment": ("cancel_constants", "registered_h1_iff_finite_value"),
    "QuadraticCharacterParity": ("last_symbol", "character_odd", "character_quadratic", "character_self_inverse"),
    "QuadraticCharacterConductor": ("prime_conductor_witness", "character_primitive"),
    "QuadraticCharacterFourier": (
        "dft_odd_quadratic", "gauss_square", "gauss_norm",
        "registered_gauss_square", "registered_gauss_norm", "fourier_value_at_one",
    ),
    "QuadraticSineFirstMoment": (
        "gauss_mul_lvalue_sine", "weighted_sine", "registered_weighted_sum",
        "finite_value_of_sine", "registered_h1_of_sine",
    ),
    "FourierBoundaryTail": ("finite_tail", "series_tail", "boundary_estimate"),
    "ExponentialZetaBoundary": ("phase_norm", "phase_real_gap", "expZeta_one"),
    "QuadraticClassNumberIdentity": (
        "phase_reflect", "phase_argument", "sine_boundary", "finite_character_value",
        "registered_class_number_identity",
    ),
}

STEP = "CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R1.H1.R2.H1"
FOLLOWUP = {
    "QuadraticExcessFinitePrecision": (
        "divisor_average_exact", "corrected_average", "registered_divisor_average",
        "cumulative_error", "cumulative_error_bound",
    ),
    "SmallIdealClassEquality": (
        "fixed_denominator", "square_identity", "field_norm", "ideal_norm",
        "abs_discriminant_pos", "class_eq_iff", "class_eq_iff_three_rows",
        "primitive_representative", "covers_all_classes", "class_product_iff",
        "product_row_bound", "fourth_power_bound", "bounded_product_exists",
        "conjugate_class", "cube_eq_one_iff", "bounded_cube_eq_one_iff",
        "two_generator_power", "pow_eq_one_iff", "bounded_pow_eq_one_iff", "arithmetic_power_count_eq",
    ),
    "QuadraticPowerNormProfiles": (
        "integer_layers_iff_sylow", "integer_frequency_eq", "exact_conjecture_iff_integer_norm_laws",
    ),
    "ConditionalPowerCounts": (
        "pgroup_order_iff_one_layer", "exact_order_iff_one_layer", "integer_order_iff",
        "conditional_frequency_eq", "registered_shape_iff_conditional_integer_laws",
        "marginal_frequency_eq", "registered_order_iff_marginal_integer_laws",
    ),
    "SplitPowerCongruence": (
        "simple_root_iff_discriminant", "lift_conjugate_root", "power_fits_iff_one_congruence",
        "class_power_iff_lifted_norm", "discriminant_le_four_norm_power",
    ),
    "NormOrientationExamples": (
        "same_norm_different_fifth_powers", "same_norm_different_third_powers",
    ),
}


ODD_POWER = {
    "IdealPowerRigidity": ("nonzero_ideal_pow_injective", "square_of_principal_power"),
    "SmallPowerSeparation": ("scalar_of_small_norm", "normalized_scalar_witness", "normalized_pair_of_small_witness"),
    "QuadraticOddPowerBound": (
        "coordinate_norm", "scalar_generator", "square_class_of_small_power", "small_odd_power_is_principal",
        "primitive_principal_bound", "odd_power_discriminant_bound", "powers_separate_small_classes",
        "torsion_card_bound", "small_ideal_torsion_card_bound",
    ),
}


PRIME_CYCLICITY = {
    "PrimeCyclicityTest": ("cyclic_sylow_iff_witness", "generating_witness_iff",
                          "cyclic_sylow_iff_generating_witness"),
    "PrimeIdealCyclicity": ("prime_witness_of_ideal", "class_witness_iff_bounded_prime",
                           "cyclic_sylow_iff_bounded_prime"),
    "QuadraticSplitCyclicity": ("two_torsion_killed_by_test", "split_partner_of_nontrivial_square",
                               "cyclic_sylow_iff_split_prime", "either_prime_gives_same_test",
                               "discriminant_search_window"),
}



SPLIT_GENERATION = {
    "SmallIdealCyclicityLimit": ("normalized_pair_count_le_square", "small_ideal_success_forces_cube_bound",
                                "discriminant_bound_of_class_number_lower"),
    "OddTargetRestriction": ("undo_square", "restrictionEquiv", "restriction_surjective_iff",
                             "surjectionEquiv", "odd_surjection_count"),
    "SplitPrimeGeneration": (
        "mem_iff_partner_mem", "class_squares_of_bounded_prime_squares", "squares_mem_of_bounded_split_pairs",
        "mem_of_odd_power_eq_one", "oddPowerKernelEquiv", "quadratic_odd_torsion_count",
        "quadratic_odd_surjection_count",
    ),
}


def submission_source():
    parent = PARENTS[1][1]
    parts = [f"import OMAReductions.{parent}\nimport Mathlib\n",
             "/-! Syxtek (@Atlascassiel). A formal proof of Dirichlet's quadratic excess identity.\n"
             "Built on the Mathlib contributors' number-field and analytic libraries. -/\n"]
    for module in THEOREMS:
        source = (ROOT / (module + ".lean")).read_text(encoding="utf-8")
        body = re.sub(r"^import [^\n]+\n", "", source, flags=re.MULTILINE)
        # Lean treats only the first module docstring in the combined file as module documentation.
        parts.append(re.sub(r"^/-!(?=\s)", "/-", body, flags=re.MULTILINE).strip() + "\n")
    parts.append(f"theorem OMA.solution : OMA.{parent}.H1 :=\n"
                 "  CohenLenstraWork.QuadraticClassNumberIdentity.registered_class_number_identity\n")
    return "\n".join(parts)
NAMESPACES = {
    "QuadraticIdealIndex": "QuadraticIdealLattice",
    "QuadraticIdealNormalForm": "QuadraticIdealLattice",
    "QuadraticIdealParameters": "QuadraticIdealLattice",
    "QuadraticIntegerBasis": "QuadraticIntegralCoordinates",
    "QuadraticCongruenceRoots": "QuadraticCongruence",
    "QuadraticRootLifting": "QuadraticCongruence",
    "QuadraticPrimeRoots": "QuadraticCongruence",
    "QuadraticIdealConvolution": "QuadraticIdealCoefficients",
    "QuadraticPrimeIdeals": "QuadraticIdealCoefficients",
    "QuadraticIdealDivisorSum": "QuadraticIdealCoefficients",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    parser.add_argument("--write-submission", type=Path, metavar="FILE",
                        help="write the canonical single-file step proof and exit")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--odd-power-only", action="store_true",
                        help="check only the odd-power bounds, their axiom dependencies and their standalone note")
    group.add_argument("--prime-cyclicity-only", action="store_true",
                       help="check only the split-prime criterion, its axiom dependencies and its standalone note")
    group.add_argument("--split-generation-only", action="store_true",
                       help="check odd group shapes, surjections and the small-ideal cutoff")
    args = parser.parse_args()
    focused = args.odd_power_only or args.prime_cyclicity_only or args.split_generation_only
    if args.write_submission:
        args.write_submission.write_bytes(submission_source().encode("utf-8"))
        return
    if not focused and (ROOT / "proofs" / (STEP + ".lean")).read_bytes() != submission_source().encode("utf-8"):
        raise SystemExit("The submission file differs from its checked source modules.")
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error("Lean 4.33.1 must be installed.")
    lean = str(Path(lean).absolute())
    roots = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="cohen-lenstra-first-moment-") as scratch:
        build = Path(scratch)
        (build / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build), *roots]))

        def run(*arguments, registered_parent=False):
            result = subprocess.run(
                [lean, *arguments], cwd=build, env=env, text=True, encoding="utf-8",
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
            )
            if result.returncode or "declaration uses 'sorry'" in result.stdout:
                raise SystemExit(result.stdout)
            if "warning:" in result.stdout:
                if not registered_parent:
                    raise SystemExit(result.stdout)
                print(f"{arguments[-1]} produced {result.stdout.count('warning:')} parent warning(s).")
            return result.stdout

        def compile_source(source, target, registered_parent=False):
            relative = Path(target).with_suffix(".lean")
            (build / relative).write_text(source, encoding="utf-8")
            run("-o", str(relative.with_suffix(".olean")), str(relative), registered_parent=registered_parent)

        version = run("--version").strip()
        if not re.search(r"Lean \(version 4\.33\.1(?:,|\))", version):
            raise SystemExit("Expected Lean 4.33.1. Found " + version)
        (build / "OMAReductions").mkdir()
        for filename, registered_name, expected_blob in (() if focused else PARENTS):
            source = (ROOT / (filename + ".lean")).read_text(encoding="utf-8")
            data = source.encode("utf-8")
            blob = hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()
            if blob != expected_blob:
                raise SystemExit("Registered source differs from its Git blob: " + filename)
            compile_source(source, "OMAReductions/" + registered_name, registered_parent=True)
        profile_dependencies = (
            "HomImageCounts", "OrdinaryMoments", "HomFieldMoments", "CyclicQuotients",
            "MixedTorsionMoments", "TorsionCounts", "TorsionProfiles",
        )
        (build / "CohenLenstra").mkdir()
        for module in (() if focused else profile_dependencies):
            compile_source((ROOT / (module + ".lean")).read_text(encoding="utf-8"), "CohenLenstra/" + module)
        if args.odd_power_only:
            checked_modules = ODD_POWER
        elif args.prime_cyclicity_only:
            checked_modules = PRIME_CYCLICITY
        elif args.split_generation_only:
            checked_modules = {**PRIME_CYCLICITY, **SPLIT_GENERATION}
        else:
            checked_modules = {**THEOREMS, **FOLLOWUP, **ODD_POWER, **PRIME_CYCLICITY, **SPLIT_GENERATION}
        for module in checked_modules:
            compile_source((ROOT / (module + ".lean")).read_text(encoding="utf-8"), module)
        notes = ("QuadraticExcessFirstMomentActivity.txt", "QuadraticIdealDivisorSumActivity.txt",
                 "QuadraticAnalyticFirstMomentActivity.txt", "QuadraticCharacterFourierActivity.txt",
                 "SmallIdealClassActivity.txt", "IdealPowerActivity.txt", "ConditionalPowerActivity.txt",
                 "SplitPowerActivity.txt")
        if args.odd_power_only:
            notes = ("OddPowerRigidityActivity.txt",)
        elif args.prime_cyclicity_only:
            notes = ("PrimeCyclicityActivity.txt",)
        elif args.split_generation_only:
            notes = ("OddTargetRestrictionActivity.txt",)
        else:
            notes = (*notes, "OddPowerRigidityActivity.txt", "PrimeCyclicityActivity.txt",
                     "OddTargetRestrictionActivity.txt")
        for index, filename in enumerate(notes):
            note = (ROOT / filename).read_text(encoding="utf-8")
            start = note.index("\nmodule\n") + 1 if "\nmodule\n" in note else note.index("import Mathlib")
            compile_source(note[start:], f"StandaloneActivity{index}")
        names = [
            f"CohenLenstraWork.{NAMESPACES.get(module, module)}.{theorem}"
            for module, theorems in checked_modules.items() for theorem in theorems
        ]
        audit = ["module"] if focused else []
        audit.extend("import " + module for module in checked_modules)
        audit.extend(["", "/-! Axiom dependencies of the quadratic class-number lemmas. -/", ""])
        audit.extend("#print axioms " + name for name in names)
        (build / "Audit.lean").write_text("\n".join(audit) + "\n", encoding="utf-8")
        output = run("Audit.lean")
        records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
        axiom_free = re.findall(r"'([^']+)' does not depend on any axioms", output)
        if {name for name, _ in records} | set(axiom_free) != set(names):
            raise SystemExit("Incomplete Lean axiom audit.\n" + output)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for name, axioms in records:
            if {item.strip() for item in axioms.split(",")} - allowed:
                raise SystemExit("Unexpected axiom in " + name)
        print(version)
        if args.split_generation_only or not focused:
            print(f"{sum(map(len, SPLIT_GENERATION.values()))} declarations checked for odd group shapes, surjections and the small-ideal cutoff.")
        if args.split_generation_only:
            print("Eleven preceding declarations, the standalone odd-target Activity proof and all theorem axioms checked.")
            return
        if not args.odd_power_only:
            print(f"{sum(map(len, PRIME_CYCLICITY.values()))} theorems checked for cyclic Sylow groups and split primes.")
        if args.prime_cyclicity_only:
            print("Standalone prime cyclicity Activity proof and theorem axioms checked.")
            return
        print(f"{sum(map(len, ODD_POWER.values()))} theorems checked for odd torsion and its class-number bound.")
        if args.odd_power_only:
            print("Standalone odd-power Activity proof and theorem axioms checked.")
            return
        proof_count = sum(map(len, THEOREMS.values()))
        print(f"{proof_count} theorems checked, two exact parent blobs verified, {len(notes)} Activity snippets checked.")
        print(f"{len(FOLLOWUP['QuadraticExcessFinitePrecision'])} additional theorems checked for the open modular-average step.")
        print(f"{len(FOLLOWUP['SmallIdealClassEquality'])} theorems checked for ideal classes and power-map kernels.")
        print(f"{len(FOLLOWUP['QuadraticPowerNormProfiles'])} theorems checked for the exact conjecture and its integer frequencies.")
        print(f"{len(FOLLOWUP['ConditionalPowerCounts'])} theorems checked for the registered order and conditional shape steps.")
        print(f"{len(FOLLOWUP['NormOrientationExamples'])} field examples checked for the failure of the norm-only test.")
        print(f"{len(FOLLOWUP['SplitPowerCongruence'])} theorems checked for the single congruence at a simple root.")


if __name__ == "__main__":
    main()
