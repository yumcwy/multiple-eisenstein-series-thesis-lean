import Thesis

/-! Theorem 3.18 · partial

Manuscript proof: 04_schur_eisenstein_macmahon.tex, lines 496–498

Assuming the cited Bernoulli winding identity from 3.16 and the two antipode identities from 3.17(i), the written proof gives the Fourier convolution and identifies the inverse winding with winding by the character composed with the antipode.
-/

#check Thesis.Schur.FaaDiBruno.apply_winding
#print axioms Thesis.Schur.FaaDiBruno.apply_winding
#check Thesis.Schur.FaaDiBruno.eisenstein_convolution_of_winding
#print axioms Thesis.Schur.FaaDiBruno.eisenstein_convolution_of_winding
#check Thesis.Schur.FaaDiBruno.winding_comp
#print axioms Thesis.Schur.FaaDiBruno.winding_comp
#check Thesis.Schur.FaaDiBruno.winding_counit
#print axioms Thesis.Schur.FaaDiBruno.winding_counit
#check Thesis.Schur.FaaDiBruno.windingEquiv_inverse
#print axioms Thesis.Schur.FaaDiBruno.windingEquiv_inverse
#check Thesis.Schur.FaaDiBruno.antipode_character_inverse
#print axioms Thesis.Schur.FaaDiBruno.antipode_character_inverse
#check Thesis.Schur.FaaDiBruno.winding_antipode_inverse
#print axioms Thesis.Schur.FaaDiBruno.winding_antipode_inverse

run_cmd do
  unless (← IO.getEnv "THESIS_VERIFY_PARTS") == some "1" do
    throwError "Theorem 3.18 is partial. See docs/verification.md for the proved components."
