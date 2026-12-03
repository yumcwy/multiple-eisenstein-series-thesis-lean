import Thesis

/-! Proposition 1.20 · partial

Manuscript proof: 02_background.tex, lines 284–286

A weight projection preserves the span of homogeneous generators. Projecting a lifted numerical relation shows each summand vanishes. Homogeneity of the concrete shuffle regularization remains outstanding.
-/

#check Thesis.MultipleZeta.project_relation_span
#print axioms Thesis.MultipleZeta.project_relation_span
#check Thesis.MultipleZeta.homogeneous_numerical_relation
#print axioms Thesis.MultipleZeta.homogeneous_numerical_relation

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Proposition 1.20 is partial. See docs/verification.md for the proved components."
