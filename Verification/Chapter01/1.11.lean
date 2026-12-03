import Thesis

/-! Proposition 1.11 · partial

Manuscript proof: 02_background.tex, lines 30–38, 02_background.tex, lines 159–159

The harmonic product holds for every pair of convergent indices and at every finite truncation. The integral-shuffle character is outstanding.
-/

#check Thesis.MultipleZeta.trunc_harmonic
#print axioms Thesis.MultipleZeta.trunc_harmonic
#check Thesis.MultipleZeta.mzv_harmonic
#print axioms Thesis.MultipleZeta.mzv_harmonic

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Proposition 1.11 is partial. See docs/verification.md for the proved components."
