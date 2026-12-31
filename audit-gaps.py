from pathlib import Path
import re, sys

out = Path(sys.argv[1])
root = Path("Gaps")
files = sorted(root.glob("*.lean"))
modules = "Layers Exponents Modulus Bands GapMain Growth Values Counting Witnesses SunGaps Consequences GapAudit".split()
names = ["Ratio." + t for t in "Gap.split_terms Gap.finish Gap.Grid.select Gap.Scale.score Gap.product_bound Gap.budget Gap.grids Gap.main Gap.cat_le_fuss Gap.multi_growth Gap.index_bound Gap.mem_values Gap.cutoff Gap.count Gap.witness Gap.concrete mixed_grid fixed_grid sun_grid sun_uniform mixed_gaps fixed_gaps sun_gaps two_terms arbitrarily_long common_blocks near_linear many_blocks squares_parameter all_parameters_to_n".split()]
if {p.stem for p in files} != set(modules) or set(modules) != {p.stem for p in (out / "lib").glob("*.olean")}:
    raise SystemExit("Unexpected set of Lean sources or compiled modules")
for p in files:
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|proof_wanted|sorryAx)\b", p.read_text()):
        raise SystemExit(f"Review source before relying on {p}")
text = (out / "GapAudit.log").read_text()
for n in names:
    pat = re.escape("'" + n + "' depends on axioms:") + r"\s*\[([^\]]*)\]"
    match = re.search(pat, text)
    if not match:
        raise SystemExit(f"No complete axiom report for {n}")
    if not {x.strip() for x in match[1].split(",")} <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom for {n}")
print(f"PASS | scanned {len(files)} Lean source files | checked {len(names)} axiom reports")
print("PASS | no placeholders, native_decide or extra axioms detected")
types = text.split("'Ratio.Gap.split_terms'")[0]
for n in names:
    if not n.startswith("Ratio.Gap.") and n != "Ratio.near_linear" and n not in types:
        raise SystemExit("Missing final type for " + n)
for token in ["Ratio.Supply", "Ratio.Gap.Data", "CommonPrime.Bounds", "CommonPrime.Cancel", "sorryAx"]:
    if token in types:
        raise SystemExit("Unexpected token in public theorem statements: " + token)
print("PASS | public statements printed, no Supply or analytic input found")
print("Read the complete definitions and statements in GapAudit.log to check the mathematical scope.")
