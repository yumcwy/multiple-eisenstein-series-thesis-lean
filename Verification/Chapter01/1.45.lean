import Thesis

/-! Proposition 1.45 · proved

Manuscript proof: 02_background.tex, lines 709–709

The weight-twelve cusp form built from E₄³−E₆² is a scalar multiple of the discriminant. Its first Fourier coefficient determines the scalar 1728. Multiplication by Δ identifies the shifted modular space with the cusp space, including weight twelve.
-/

#check CuspForm.exists_smul_discriminant_of_weight_eq_twelve
#print axioms CuspForm.exists_smul_discriminant_of_weight_eq_twelve
#check ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq
#print axioms ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq
#check ModularForm.discriminant_mul_discriminantEquiv_apply
#print axioms ModularForm.discriminant_mul_discriminantEquiv_apply
#check CuspForm.ofMulDiscriminant_apply
#print axioms CuspForm.ofMulDiscriminant_apply
#check CuspForm.discriminantEquiv
#print axioms CuspForm.discriminantEquiv
