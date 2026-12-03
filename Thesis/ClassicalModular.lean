import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! # The classical modular forms in Chapter 1 -/
open UpperHalfPlane hiding I
open Complex EisensteinSeries ModularForm
open scoped UpperHalfPlane MatrixGroups

namespace Thesis.ClassicalModular

/-- The correction term in Proposition 1.46 with the manuscript's normalization. -/
theorem E2_slash (γ : SL(2, ℤ)) (τ : ℍ) :
    (E2 ∣[(2 : ℤ)] γ) τ = E2 τ +
      6 / ((Real.pi : ℂ) * I) * (γ 1 0 / denom γ τ) := by
  rw [E2_slash_action, riemannZeta_two]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := denom_ne_zero γ τ
  field_simp [hp, hd, I_ne_zero]
  ring_nf
  simp [I_sq]

/-- Regroup the absolutely convergent Lambert series by the product of the
divisor and its multiplicity, as in Proposition 1.46. -/
theorem lambert_sigma (q : ℂ) (hq : ‖q‖ < 1) :
    ∑' n : ℕ+, (n : ℂ) * q ^ (n : ℕ) / (1 - q ^ (n : ℕ)) =
      ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) * q ^ (n : ℕ) := by
  simpa only [pow_one] using tsum_pow_div_one_sub_eq_tsum_sigma hq 1

end Thesis.ClassicalModular
