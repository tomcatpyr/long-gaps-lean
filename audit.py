from pathlib import Path
import sys, re
source=Path("Src")
log=(Path(sys.argv[1])/"Audit.log").read_text()
names=["WienerIkeharaTheorem'", "vonMangoldt_cheby"] + ["CommonPrime."+n for n in "positive_kernel positive_point translated support choose_scale lower_power simultaneous flexible joint_dvd common_divisors pnt_ap lower_ap lower_four window_many consecutive exponential_divisor cancel_of_weighted vaughan split_twist cancel_of_bounds lemma_three sun_common sun_from_bounds".split()]
names += ["CommonPrime."+n for n in "Osc.regular_shift Osc.recip_formula Osc.regular_recip Osc.first_bound Osc.pad_corr Osc.gram_bound Osc.spaced Osc.parameters Osc.budget_le Osc.estimate Osc.recip_estimate Osc.portion_sum Osc.partial_sum Osc.divisor_constant Osc.rates Osc.twisted_mul Osc.typeIa_bound Osc.typeIb_bound Osc.near_card Osc.Context.far Osc.Context.row Osc.weighted_cs Osc.Context.bilinear Osc.long_expand Osc.typeII_bound Osc.all_bounds Osc.reciprocal_primes prime_reciprocal prime_reciprocal_real simultaneous_primes sun_unconditional mixed_unconditional three_indices".split()]
ok={"propext","Classical.choice","Quot.sound"}
files=list(source.rglob("*.lean"))
for p in files:
    code="\n".join(line for line in p.read_text().splitlines() if not line.lstrip().startswith("--"))
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|proof_wanted|sorryAx)\b",code):
        raise SystemExit(f"Review source before relying on this result: {p}")
for n in names:
    match=re.search(re.escape("'"+n+"' depends on axioms:")+r"\s*\[([^\]]*)\]",log)
    if match is None: raise SystemExit(f"Missing axiom report for {n}")
    ax={x.strip() for x in match.group(1).split(",")}
    if not ax<=ok: raise SystemExit(f"Unexpected axiom for {n}: {ax-ok}")
print(f"PASS | scanned {len(files)} Lean source files | checked {len(names)} axiom reports")
print("No placeholder proofs or extra axioms detected. See the displayed types for assumptions.")

if len(files)!=52 or len(names)!=58: raise SystemExit("Check the module and report counts")
if {f.relative_to("Src").with_suffix("").as_posix() for f in files} != {f.relative_to(Path(sys.argv[1])/"lib").with_suffix("").as_posix() for f in (Path(sys.argv[1])/"lib").rglob("*.olean")}: raise SystemExit("Wrong set of compiled modules")
for nm in ("prime_reciprocal_real", "simultaneous_primes", "sun_unconditional", "mixed_unconditional", "three_indices"):
    marker="CommonPrime."+nm
    begin=log.index(marker)
    statement=log[begin:log.index("\nCommonPrime.",begin+len(marker))]
    if any(word in statement for word in ["CommonPrime.Cancel","CommonPrime.Lower","CommonPrime.Bounds","Osc.Context","CommonPrime.Negligible"]):
        raise SystemExit("Unexpected analytic hypothesis in "+nm)
print("PASS | full statement review markers | no analytic inputs on the final five results")
