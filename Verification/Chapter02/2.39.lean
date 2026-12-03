import Thesis

/-! Proposition 2.39 · partial

Manuscript proof: 03_multiple_schur_series.tex, lines 620–622

The proof pairs fillings of two independent pieces, factors their cell weights, and obtains multiplication under the actual upper-right and lower-left placement.
-/

#check Thesis.Tableaux.Placement.fillingEquiv
#print axioms Thesis.Tableaux.Placement.fillingEquiv
#check Thesis.Tableaux.Placement.schur_product
#print axioms Thesis.Tableaux.Placement.schur_product
#check Thesis.Tableaux.geometricProduct
#print axioms Thesis.Tableaux.geometricProduct
#check Thesis.Tableaux.geometric_schur_product
#print axioms Thesis.Tableaux.geometric_schur_product

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Proposition 2.39 is partial. See docs/verification.md for the proved components."
