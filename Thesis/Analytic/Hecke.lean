import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.Analysis.Meromorphic.Complex

/-! # The level-one functional equation and special values -/

namespace Thesis.Analytic

open Complex Filter ModularForm ModularGroup UpperHalfPlane
open scoped Topology UpperHalfPlane MatrixGroups

noncomputable section

private theorem symmetric_pair (P : WeakFEPair ℂ) (hfg : P.g = P.f) (hc : P.g₀ = P.f₀)
    (he : P.ε⁻¹ = P.ε) : P.symm = P := by
  cases P
  simp_all [WeakFEPair.symm]

private theorem same_translate {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    ((ModularForm.translate f S) : ℍ → ℂ) = (f : ℍ → ℂ) := by
  rw [ModularForm.coe_translate]
  apply SlashInvariantFormClass.slash_action_eq
  exact ⟨S,rfl⟩

/-- The forward functional equation and the entire pole subtraction for
a level-one modular form of positive even weight. -/
theorem levelOne_lambda {k : ℤ} (hk : 0 < k) (he : Even k) (f : ModularForm 𝒮ℒ k) :
    (∀ s, ModularForm.Λ hk f s = Complex.I^k * ModularForm.Λ hk f ((k:ℂ)-s)) ∧
    Differentiable ℂ (fun s : ℂ => ModularForm.Λ hk f s + valueAtInfty f / s +
      Complex.I^k * valueAtInfty f / ((k:ℂ)-s)) := by
  let P := ModularForm.weakFEPair hk f
  have hgf : P.g = P.f := by
    funext t
    exact congrFun (same_translate f) _
  have hc : P.g₀ = P.f₀ := congrArg valueAtInfty (same_translate f)
  have heps : P.ε⁻¹ = P.ε := by
    change (Complex.I ^ k)⁻¹ = Complex.I ^ k
    obtain ⟨n,rfl⟩ := he
    rw [zpow_add₀ Complex.I_ne_zero, ← mul_zpow, Complex.I_mul_I, ← inv_zpow]
    simp
  have hS := symmetric_pair P hgf hc heps
  constructor
  · intro s
    have h := P.functional_equation ((k:ℂ)-s)
    rw [hS] at h
    simpa [P,ModularForm.Λ,smul_eq_mul] using h
  · convert P.differentiable_Λ₀ using 1
    funext s
    rw [P.Λ₀_eq, hc]
    change _ = ModularForm.Λ hk f s + (1/s) * valueAtInfty f +
      (Complex.I^k / (((k:ℝ):ℂ)-s)) * valueAtInfty f
    push_cast
    ring

/-- At level one the width at infinity is one, so the ordinary L-function
is literally the Dirichlet series of the Fourier coefficients. -/
theorem levelOne_L_eq_tsum {k : ℤ} (hk : 0 < k) (f : ModularForm 𝒮ℒ k) {s : ℂ}
    (hs : (k:ℝ)+1 < s.re) :
    ModularForm.L hk f s = ∑' n : ℕ, (qExpansion 1 (f : ℍ → ℂ)).coeff n / (n:ℂ)^s := by
  simpa using (ModularForm.hasSum_L hk f hs).tsum_eq.symm

/-- The completion exactly matches the thesis factor (2π)^(-s)Γ(s). -/
theorem levelOne_lambda_normalization {k : ℤ} (hk : 0 < k) (f : ModularForm 𝒮ℒ k) {s : ℂ}
    (hs : (k:ℝ)+1 < s.re) :
    ModularForm.Λ hk f s = (2*(Real.pi:ℂ))^(-s) * Gamma s *
      (∑' n : ℕ, (qExpansion 1 (f : ℍ → ℂ)).coeff n / (n:ℂ)^s) := by
  have hpos : 0 < s.re := by linarith [show 0 < (k:ℝ) by exact_mod_cast hk]
  have hp : (2*(Real.pi:ℂ))^(-s) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => (show (2*(Real.pi:ℂ)) ≠ 0 by exact_mod_cast (by positivity : (2*Real.pi:ℝ) ≠ 0)) h.1
  have hG := Gamma_ne_zero_of_re_pos hpos
  rw [← levelOne_L_eq_tsum hk f hs, ModularForm.L_apply_of_ne_zero hk f (ne_zero_of_re_pos hpos), Gammaℂ_def]
  field_simp

/-- The meromorphic continuation and special values of the ordinary L-function
at nonpositive integers for positive, even-weight level-one modular forms. -/
theorem levelOne_L_special {k : ℤ} (hk : 0 < k) (he : Even k) (f : ModularForm 𝒮ℒ k) :
    Meromorphic (ModularForm.L hk f) ∧ ModularForm.L hk f 0 = -valueAtInfty f ∧
    ∀ n : ℕ, 0 < n → ModularForm.L hk f (-n) = 0 := by
  refine ⟨?_,ModularForm.L_apply_zero hk f,?_⟩
  · intro x
    let H := fun s : ℂ => ModularForm.Λ hk f s + valueAtInfty f / s +
      Complex.I^k * valueAtInfty f / ((k:ℂ)-s)
    have hH : MeromorphicAt H x := ((levelOne_lambda hk he f).2.analyticAt x).meromorphicAt
    have hΛ : MeromorphicAt (ModularForm.Λ hk f) x := by
      have e : ModularForm.Λ hk f = fun s => H s -
        Complex.I^k * valueAtInfty f / ((k:ℂ)-s) - valueAtInfty f / s := by funext s; simp [H]
      rw [e]
      fun_prop
    have hΓ := (differentiable_Gammaℂ_inv.analyticAt x).meromorphicAt
    have hprod : MeromorphicAt (fun s => ModularForm.Λ hk f s * (2 * (Gammaℂ s)⁻¹)) x :=
      hΛ.mul ((MeromorphicAt.const (2:ℂ) x).mul hΓ)
    apply hprod.congr
    have hevent : ∀ᶠ s : ℂ in 𝓝[≠] x, s ≠ 0 := by
      by_cases hx : x=0
      · subst x
        exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (compl_singleton_mem_nhds hx)
    filter_upwards [hevent] with s hs
    rw [ModularForm.L_apply_of_ne_zero hk f hs, div_eq_mul_inv]
  · intro n hn
    have hn' : -(n:ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hn.ne')
    rw [ModularForm.L_apply_of_ne_zero hk f hn', Gammaℂ_def, Gamma_neg_nat_eq_zero]
    simp

end
end Thesis.Analytic
