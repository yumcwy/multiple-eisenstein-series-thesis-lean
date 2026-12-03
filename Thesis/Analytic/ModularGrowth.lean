import Thesis.Analytic.Hecke
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-! # Polynomial coefficient growth from the presentation of the level-one ring

The opening line of Corollary 1.58 obtains the Fourier coefficient bound from
the presentation by E₄ and E₆. The divisor formula treats the two generators,
and the Cauchy product preserves polynomial growth. -/

namespace Thesis.Analytic

open Complex Filter Finset ModularForm UpperHalfPlane Asymptotics
open scoped MatrixGroups

noncomputable section

private def PolyGrowth (f : PowerSeries ℂ) : Prop :=
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n, ‖f.coeff n‖ ≤ C*((n:ℝ)+1)^k

private lemma polyGrowth_const (z : ℂ) : PolyGrowth (PowerSeries.C z) := by
  refine ⟨0, ‖z‖,norm_nonneg _,fun n => ?_⟩
  by_cases h : n=0 <;> simp [PowerSeries.coeff_C,h]

private lemma polyGrowth_add {f g : PowerSeries ℂ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (f+g) := by
  obtain ⟨u,C,hC,hf⟩ := hf
  obtain ⟨v,D,hD,hg⟩ := hg
  refine ⟨max u v,C+D,by positivity,fun n => ?_⟩
  have hn : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ := pow_le_pow_right₀ hn (le_max_left u v)
  have h₂ := pow_le_pow_right₀ hn (le_max_right u v)
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hf n).trans (mul_le_mul_of_nonneg_left h₁ hC))
    ((hg n).trans (mul_le_mul_of_nonneg_left h₂ hD)))

private lemma polyGrowth_mul {f g : PowerSeries ℂ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (f*g) := by
  obtain ⟨u,C,hC,hf⟩ := hf
  obtain ⟨v,D,hD,hg⟩ := hg
  refine ⟨u+v+1,C*D,by positivity,fun n => ?_⟩
  rw [PowerSeries.coeff_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p ∈ antidiagonal n, (C*((n:ℝ)+1)^u)*(D*((n:ℝ)+1)^v) := by
      apply sum_le_sum
      intro p hp
      have h := mem_antidiagonal.mp hp
      have h₁ : (p.1:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast (show p.1+1 ≤ n+1 by omega)
      have h₂ : (p.2:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast (show p.2+1 ≤ n+1 by omega)
      rw [norm_mul]
      exact mul_le_mul ((hf _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) hC))
        ((hg _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) hD))
        (norm_nonneg _) (by positivity)
    _ = _ := by simp [Nat.card_antidiagonal, pow_add]; ring

private lemma polyGrowth_eisenstein {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    PolyGrowth (qExpansion 1 (ModularForm.E hk)) := by
  let z : ℂ := -(2*k / bernoulli k : ℂ)
  refine ⟨k,max 1 ‖z‖,le_trans zero_le_one (le_max_left ..),fun n => ?_⟩
  rw [EisensteinSeries.E_qExpansion_coeff hk he]
  by_cases hn : n=0
  · subst n; simp
  · simp only [hn, ite_false,norm_mul,Complex.norm_natCast]
    have h : ArithmeticFunction.sigma (k-1) n ≤ n^k := by
      simpa only [show k-1+1=k by omega] using ArithmeticFunction.sigma_le_pow_succ (k-1) n
    have h' : (ArithmeticFunction.sigma (k-1) n : ℝ) ≤ (n:ℝ)^k := by exact_mod_cast h
    exact mul_le_mul (le_max_right 1 ‖z‖) (h'.trans (pow_le_pow_left₀ (by positivity) (by linarith) _))
      (by positivity) (by positivity)

/-- Every level-one modular form has Fourier coefficients of polynomial growth,
obtained by writing it as a polynomial in the two normalized Eisenstein series. -/
theorem coefficientGrowth_of_levelOne_ring {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    ∃ c : ℕ, (fun n : ℕ => (qExpansion 1 (f : ℍ → ℂ)).coeff n) =O[atTop] fun n => (n:ℝ)^c := by
  let Q := ModularForm.qExpansionAlgHom 1 one_pos one_mem_strictPeriods_SL
  obtain ⟨p,hp⟩ := ModularForm.evalE₄E₆_surjective (DirectSum.of _ k f)
  have bound (q : MvPolynomial (Fin 2) ℂ) : PolyGrowth (Q (ModularForm.evalE₄E₆ q)) := by
    induction q using MvPolynomial.induction_on with
    | C z =>
      change PolyGrowth (Q (ModularForm.evalE₄E₆ (algebraMap ℂ _ z)))
      rw [AlgHom.commutes, AlgHom.commutes]
      exact polyGrowth_const z
    | add p q hp hq => simpa only [map_add] using polyGrowth_add hp hq
    | mul_X p i hp =>
      simp only [map_mul]
      apply polyGrowth_mul hp
      fin_cases i
      · simpa [Q] using polyGrowth_eisenstein (k := 4) (by decide) (by decide)
      · simpa [Q] using polyGrowth_eisenstein (k := 6) (by decide) (by decide)
  have hf := bound p
  rw [hp] at hf
  simp only [Q,ModularForm.qExpansionAlgHom_apply] at hf
  obtain ⟨c,C,hC,hf⟩ := hf
  refine ⟨c, isBigO_iff.mpr ⟨C*2^c, ?_⟩⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ C*((n:ℝ)+1)^c := hf _
    _ ≤ C*(2*(n:ℝ))^c := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply pow_le_pow_left₀ (by positivity)
      linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
    _ = _ := by rw [mul_pow]; ring

/-- Corollary 1.58 with the polynomial-growth argument and its ordinary L-function
in one statement. -/
theorem levelOne_L_special_with_growth {k : ℤ} (hk : 4 ≤ k) (he : Even k) (f : ModularForm 𝒮ℒ k) :
    (∃ c : ℕ, (fun n : ℕ => (qExpansion 1 (f : ℍ → ℂ)).coeff n) =O[atTop] fun n => (n:ℝ)^c) ∧
    Meromorphic (ModularForm.L (by omega : 0 < k) f) ∧
    ModularForm.L (by omega : 0 < k) f 0 = -valueAtInfty f ∧
    ∀ n : ℕ, 0 < n → ModularForm.L (by omega : 0 < k) f (-n) = 0 :=
  ⟨coefficientGrowth_of_levelOne_ring f, levelOne_L_special (by omega) he f⟩

end
end Thesis.Analytic
