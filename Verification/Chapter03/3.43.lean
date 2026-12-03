import Thesis

/-! Proposition 3.43 · partial

Manuscript proof: 04_schur_eisenstein_macmahon.tex, lines 1165–1169

Lean proves the saturation criterion for rationally spanning images of integral coefficient sequences in its representative formulation.
-/

#check Thesis.Schur.saturation_criterion
#print axioms Thesis.Schur.saturation_criterion
#check Thesis.Schur.inSaturation
#print axioms Thesis.Schur.inSaturation

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Proposition 3.43 is partial. See docs/verification.md for the proved components."
