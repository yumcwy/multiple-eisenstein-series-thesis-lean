import Thesis

/-! Theorem 1.18 · partial

Manuscript proof: 02_background.tex, lines 268–272

The calculation uses multiplicativity against an admissible word, the real linear comparison operator, and its injectivity to obtain both polynomial identities. The concrete regularized word maps and their evaluation at zero remain to be connected.
-/

#check Thesis.MultipleZeta.regularized_product_difference
#print axioms Thesis.MultipleZeta.regularized_product_difference

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 1.18 is partial. See docs/verification.md for the proved components."
