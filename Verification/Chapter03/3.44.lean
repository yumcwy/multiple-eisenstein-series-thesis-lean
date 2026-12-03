import Thesis

/-! Proposition 3.44 · partial

Manuscript proof: 04_schur_eisenstein_macmahon.tex, lines 1185–1195

Unitriangular elimination proves the integral power-sum coordinates and directness for every subring of the rationals; explicit binomial recurrence replaces the manuscript’s Möbius-inversion step.
-/

#check Thesis.Schur.DepthOne.depth_one_eisenstein
#print axioms Thesis.Schur.DepthOne.depth_one_eisenstein
#check Thesis.Schur.DepthOne.depth_one_integral
#print axioms Thesis.Schur.DepthOne.depth_one_integral
#check Thesis.Schur.DepthOne.coordinates_zero
#print axioms Thesis.Schur.DepthOne.coordinates_zero
#check Thesis.Schur.DepthOne.coordinates_mem
#print axioms Thesis.Schur.DepthOne.coordinates_mem
#check Thesis.Schur.DepthOne.oddCoordinates_spec
#print axioms Thesis.Schur.DepthOne.oddCoordinates_spec
#check Thesis.Schur.DepthOne.evaluate_powerSum
#print axioms Thesis.Schur.DepthOne.evaluate_powerSum
#check Thesis.Schur.DepthOne.binomial_step
#print axioms Thesis.Schur.DepthOne.binomial_step

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Proposition 3.44 is partial. See docs/verification.md for the proved components."
