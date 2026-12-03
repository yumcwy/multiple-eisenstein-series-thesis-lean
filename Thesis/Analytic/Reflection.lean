import Thesis.MultipleZeta
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-! # Reflection of Fourier expansions on the upper half-plane

The depth-one Fourier expression uses the raw normalization, with constant
term ζ(k) and multiplier (−2πi)^k/(k−1)!. -/

namespace Thesis.Analytic

open Complex UpperHalfPlane
open scoped UpperHalfPlane ComplexConjugate MatrixGroups

noncomputable section

/-- Reflection of the argument across the imaginary axis. -/
def reflectPoint (τ : ℍ) : ℍ := ⟨-conj (τ : ℂ), by simpa using τ.im_pos⟩

@[simp] theorem reflectPoint_twice (τ : ℍ) : reflectPoint (reflectPoint τ) = τ := by
  apply UpperHalfPlane.ext
  simp [reflectPoint]

/-- The thesis reflection for an integer weight. -/
def flat (k : ℤ) (F : ℍ → ℂ) (τ : ℍ) : ℂ := (-1 : ℂ)^k * conj (F (reflectPoint τ))

theorem flat_involutive (k : ℤ) (F : ℍ → ℂ) : flat k (flat k F) = F := by
  funext τ
  simp [flat, ← mul_assoc, ← mul_zpow]

/-- The Fourier series evaluated at q = exp(2πiτ). -/
def fourier (a : ℕ → ℂ) (τ : ℍ) : ℂ :=
  ∑' n, a n * Function.Periodic.qParam 1 τ ^ n

@[simp] theorem conj_q_reflect (τ : ℍ) :
    conj (Function.Periodic.qParam 1 (reflectPoint τ)) = Function.Periodic.qParam 1 τ := by
  simp [Function.Periodic.qParam, reflectPoint, ← Complex.exp_conj, map_ofNat]

theorem flat_fourier (k : ℤ) (a : ℕ → ℂ) :
    flat k (fourier a) = fourier (fun n => (-1 : ℂ)^k * conj (a n)) := by
  funext τ
  simp [flat, fourier, Complex.conj_tsum, ← tsum_mul_left, mul_assoc]

/-- Divisor-series part of the depth-one Fourier expansion. -/
def divisorFourier (k : ℕ) := fourier (fun n => (ArithmeticFunction.sigma (k-1) n : ℂ))

theorem summable_divisorFourier {k : ℕ} (hk : 1 ≤ k) (τ : ℍ) :
    Summable fun n : ℕ => (ArithmeticFunction.sigma (k-1) n : ℂ) *
      Function.Periodic.qParam 1 τ ^ n := by
  simpa [Function.Periodic.qParam] using EisensteinSeries.summable_sigma_mul_cexp_pow hk τ

@[simp] theorem conj_divisorFourier_reflect (k : ℕ) (τ : ℍ) :
    conj (divisorFourier k (reflectPoint τ)) = divisorFourier k τ := by
  simp [divisorFourier, fourier, Complex.conj_tsum]

/-- Raw depth-one Eisenstein series, given by its convergent Fourier expansion for k ≥ 2. -/
def depthOneFourier (k : ℕ) (τ : ℍ) : ℂ :=
  (Thesis.MultipleZeta.mzv [k] : ℂ) +
    (-2 * (Real.pi : ℂ) * Complex.I)^k / (k-1).factorial * divisorFourier k τ

/-- In odd weight the reflection defect is constant. -/
theorem depthOne_reflection_odd {k : ℕ} (hk : Odd k) (τ : ℍ) :
    depthOneFourier k τ - flat k (depthOneFourier k) τ = 2 * (Thesis.MultipleZeta.mzv [k] : ℂ) := by
  have h : (2 * (Real.pi : ℂ) * Complex.I)^k = -((-2 * (Real.pi : ℂ) * Complex.I)^k) := by
    convert hk.neg_pow (-2 * (Real.pi : ℂ) * Complex.I) using 2
    ring
  simp [flat, depthOneFourier, hk.neg_one_pow, map_ofNat, h]
  ring

/-- The increasing-order single-index sum agrees with the classical Riemann zeta value. -/
theorem mzv_single_eq_riemannZeta {k : ℕ} (hk : 1 < k) :
    (Thesis.MultipleZeta.mzv [k] : ℂ) = riemannZeta k := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := k) (by simpa using hk)]
  simp [Thesis.MultipleZeta.mzv, Thesis.MultipleZeta.mzvRev, Thesis.MultipleZeta.truncRev,
    Complex.ofReal_tsum, one_div, inv_pow]

/-- The Fourier expression in even weight agrees exactly with the normalized
level-one modular form multiplied by the thesis constant term. -/
theorem depthOne_eq_eisenstein {k : ℕ} (hk : 3 ≤ k) (he : Even k) (τ : ℍ) :
    depthOneFourier k τ = riemannZeta k * ModularForm.E hk τ := by
  have hk' : 1 < k := by omega
  have hz : riemannZeta k ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simpa using hk')
  let f := fun n : ℕ => (ArithmeticFunction.sigma (k-1) n : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * τ) ^ n
  have hs : Summable f := EisensteinSeries.summable_sigma_mul_cexp_pow (by omega) τ
  have hd : divisorFourier k τ = ∑' n : ℕ+, f n := by
    change (∑' n : ℕ, _ * Function.Periodic.qParam 1 τ ^ n) = _
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    change (∑' n, f n) = _
    rw [tsum_pnat_eq_tsum_succ (f := f), hs.tsum_eq_zero_add]
    simp [f]
  rw [depthOneFourier, mzv_single_eq_riemannZeta hk', hd,
    EisensteinSeries.q_expansion_riemannZeta hk he]
  simp only [zpow_natCast]
  change _ = riemannZeta k * (1 + _ * (∑' n : ℕ+, f n))
  field_simp

/-- Among admissible depth-one indices, the raw Fourier expression gives
a level-one modular form precisely in even weight. -/
theorem depthOne_modular_iff_even {k : ℕ} (hk : 3 ≤ k) :
    (∃ f : ModularForm 𝒮ℒ (k : ℤ), (f : ℍ → ℂ) = depthOneFourier k) ↔ Even k := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra he
    have ho := Nat.not_even_iff_odd.mp he
    have hzero : f = 0 := ModularForm.eq_zero_of_neg_one_mem
      (show -1 ∈ 𝒮ℒ from ⟨-1, by ext; simp⟩) ho.natCast f
    have hd := depthOne_reflection_odd ho UpperHalfPlane.I
    rw [← hf, hzero] at hd
    have hk' : 1 < k := by omega
    have hz : riemannZeta k ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simpa using hk')
    simp [flat, mzv_single_eq_riemannZeta hk', hz] at hd
  · intro he
    refine ⟨riemannZeta k • ModularForm.E hk, funext ?_⟩
    intro τ
    exact (depthOne_eq_eisenstein hk he τ).symm

end

end Thesis.Analytic
