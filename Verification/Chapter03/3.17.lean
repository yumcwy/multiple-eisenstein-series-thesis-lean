import Thesis

/-! Lemma 3.17 · partial

Manuscript proof: 04_schur_eisenstein_macmahon.tex, lines 460–480

The complete homogeneous series prove tensor coassociativity, both counit laws and all of (ii), including reversed composition of formal diffeomorphisms, while the connected grading and Takeuchi antipode in (i) remain pending.
-/

#check Thesis.Schur.FaaDiBruno.coproduct
#print axioms Thesis.Schur.FaaDiBruno.coproduct
#check Thesis.Schur.FaaDiBruno.coproduct_coassoc
#print axioms Thesis.Schur.FaaDiBruno.coproduct_coassoc
#check Thesis.Schur.FaaDiBruno.coproduct_counital
#print axioms Thesis.Schur.FaaDiBruno.coproduct_counital
#check Thesis.Schur.FaaDiBruno.convolution_H
#print axioms Thesis.Schur.FaaDiBruno.convolution_H
#check Thesis.Schur.FaaDiBruno.convolution_U
#print axioms Thesis.Schur.FaaDiBruno.convolution_U
#check Thesis.Schur.FaaDiBruno.Parameter.U_linear_term
#print axioms Thesis.Schur.FaaDiBruno.Parameter.U_linear_term
#check Thesis.Schur.FaaDiBruno.Parameter.U_has_compositional_inverse
#print axioms Thesis.Schur.FaaDiBruno.Parameter.U_has_compositional_inverse

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Lemma 3.17 is partial. See docs/verification.md for the proved components."
