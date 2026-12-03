import Thesis

/-! Definition 1.1 · partial

Manuscript proof: 02_background.tex, lines 24–24

Fix the largest variable, bound the remaining strict sum by a power of the harmonic sum, and apply the logarithmic bound. The star-value argument and divergence in the last-index-one case remain outstanding.
-/

#check Thesis.MultipleZeta.truncRev_le_harmonic
#print axioms Thesis.MultipleZeta.truncRev_le_harmonic
#check Thesis.MultipleZeta.summable_admissible
#print axioms Thesis.MultipleZeta.summable_admissible
#check Thesis.MultipleZeta.tendsto_trunc_of_admissible
#print axioms Thesis.MultipleZeta.tendsto_trunc_of_admissible

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Definition 1.1 is partial. See docs/verification.md for the proved components."
