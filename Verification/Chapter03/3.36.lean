import Thesis

/-! Proposition 3.36 · partial

Manuscript proof: 04_schur_eisenstein_macmahon.tex, lines 917–923

Conjugating the partial derivative in the first power sum with the transition gives the stated factorial formula for the lowering operator on every power sum.
-/

#check Thesis.Schur.Transition.lowering
#print axioms Thesis.Schur.Transition.lowering
#check Thesis.Schur.Transition.lowering_X
#print axioms Thesis.Schur.Transition.lowering_X
#check Thesis.Schur.Transition.firstKind_zero
#print axioms Thesis.Schur.Transition.firstKind_zero

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Proposition 3.36 is partial. See docs/verification.md for the proved components."
