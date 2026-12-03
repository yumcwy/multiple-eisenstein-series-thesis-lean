import Thesis

/-! Proposition 1.21 · partial

Manuscript proof: 02_background.tex, lines 292–294

Lift through the surjective motivic word map. The numerical kernel hypothesis and the vanishing of the relation ideal on the motivic lift force the period map to be injective. Surjectivity and transport of the motivic basis follow. The concrete motivic word algebra and the comparison with the cited basis theorem remain to be instantiated.
-/

#check Thesis.MultipleZeta.period_bijective_of_eds
#print axioms Thesis.MultipleZeta.period_bijective_of_eds
#check Thesis.MultipleZeta.period_maps_basis
#print axioms Thesis.MultipleZeta.period_maps_basis

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Proposition 1.21 is partial. See docs/verification.md for the proved components."
