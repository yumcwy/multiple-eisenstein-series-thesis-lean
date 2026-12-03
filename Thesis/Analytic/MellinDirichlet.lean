import Thesis.Analytic.Mellin
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Mellin subtraction for Fourier series of polynomial coefficient growth -/

namespace Thesis.Analytic

open Complex Set Filter Asymptotics MeasureTheory Finset
open scoped Topology

noncomputable section

/-- The Fourier series along the positive real q-axis, q = exp(-t), with zero constant term. -/
def expFourier (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, a n * (Real.exp (-(n:ℝ)*t) : ℝ)

/-- The Dirichlet series of these coefficients. -/
def fourierDirichlet (a : ℕ → ℂ) (s : ℂ) : ℂ := ∑' n : ℕ, a n / (n : ℂ)^s

private lemma fourierMajorant {a : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C*(n:ℝ)^k) {d : ℝ} (hd : 0 < d) :
    Summable (fun n : ℕ => C*((n:ℝ)^k * Real.exp (-d*n))) ∧
    ∀ (n : ℕ) (t : ℝ), d ≤ t →
      ‖a n * (Real.exp (-(n:ℝ)*t) : ℝ)‖ ≤ C*((n:ℝ)^k * Real.exp (-d*n)) := by
  refine ⟨(Real.summable_pow_mul_exp_neg_nat_mul k hd).mul_left C, ?_⟩
  intro n t ht
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [← mul_assoc]
  apply mul_le_mul (ha n) (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
    (Real.exp_pos _).le ((norm_nonneg _).trans (ha n))

private lemma expFourier_converges {a : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C*(n:ℝ)^k) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => a n * (Real.exp (-(n:ℝ)*t) : ℝ)) :=
  (fourierMajorant ha ht).1.of_norm_bounded fun n => (fourierMajorant ha ht).2 n t le_rfl

private lemma expFourier_continuous {a : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C*(n:ℝ)^k) : ContinuousOn (expFourier a) (Ioi 0) := by
  intro t ht
  have hd : 0 < t/2 := half_pos ht
  have hc : ContinuousOn (expFourier a) (Ici (t/2)) :=
    continuousOn_tsum (fun _ => by fun_prop) (fourierMajorant ha hd).1 (fourierMajorant ha hd).2
  exact (hc.continuousAt (Ici_mem_nhds (half_lt_self ht))).continuousWithinAt

private lemma expFourier_decay {a : ℕ → ℂ} (hzero : a 0 = 0) {C : ℝ} {k : ℕ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C*(n:ℝ)^k) : expFourier a =O[atTop] (fun t => Real.exp (-t)) := by
  let u := fun n : ℕ => C*((n:ℝ)^k * Real.exp (-(1:ℝ)*n))
  have hu : Summable u := (fourierMajorant ha zero_lt_one).1
  rw [isBigO_iff]
  refine ⟨(∑' n, u n)*Real.exp 1, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [mul_assoc]
  apply tsum_of_norm_bounded (hu.hasSum.mul_right (Real.exp 1 * Real.exp (-t)))
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha 1)
    simp [hzero, u]
    positivity
  · have he : Real.exp (-(n:ℝ)*t) ≤ Real.exp (-(1:ℝ)*n) * (Real.exp 1 * Real.exp (-t)) := by
      simp only [← Real.exp_add, Real.exp_le_exp]
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr ht)]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [u,mul_assoc] using mul_le_mul (ha n) he (Real.exp_pos _).le ((norm_nonneg _).trans (ha n))

private lemma dirichlet_norm_summable {a : ℕ → ℂ} (hzero : a 0 = 0) {C : ℝ} {k : ℕ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C*(n:ℝ)^k) {s : ℂ} (hs : (k:ℝ)+1 < s.re) :
    Summable fun n : ℕ => ‖a n‖ / (n:ℝ)^s.re := by
  have hu := (Real.summable_nat_rpow.mpr (by linarith : (k:ℝ)-s.re < -1)).mul_left C
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hu
  intro n
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hzero, Real.zero_rpow (by linarith : (k:ℝ)-s.re ≠ 0)]
  · rw [Real.rpow_sub (by exact_mod_cast hn), Real.rpow_natCast, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (ha n) (by positivity)

/-- On its initial half-plane the Mellin integral is Gamma times the Dirichlet series. -/
theorem mellin_expFourier {a : ℕ → ℂ} (hzero : a 0 = 0) {C : ℝ} {k : ℕ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C*(n:ℝ)^k) {s : ℂ} (hs : (k:ℝ)+1 < s.re) :
    mellin (expFourier a) s = Gamma s * fourierDirichlet a s := by
  have hp (n : ℕ) : a n=0 ∨ 0 < (n:ℝ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact Or.inl hzero
    · exact Or.inr (by exact_mod_cast hn)
  have h := hasSum_mellin (s := s) (F := expFourier a) (a := a) (p := fun n : ℕ => (n:ℝ)) hp
    (show 0<s.re by linarith [Nat.cast_nonneg (α := ℝ) k])
    (fun (t:ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) => (expFourier_converges ha ht).hasSum)
    (dirichlet_norm_summable hzero ha hs)
  simpa [fourierDirichlet, Complex.ofReal_natCast, mul_div_assoc, tsum_mul_left] using h.tsum_eq.symm

private theorem global_polynomial_bound {a : ℕ → ℂ} (hz : a 0 = 0) {c : ℝ}
    (h : a =O[atTop] fun n : ℕ => (n:ℝ)^c) :
    ∃ (k : ℕ) (C : ℝ), ∀ n : ℕ, ‖a n‖ ≤ C*(n:ℝ)^k := by
  obtain ⟨b,hb,hb'⟩ := h.exists_nonneg
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb'.bound
  obtain ⟨k,hk⟩ := exists_nat_ge c
  let v := ∑ i ∈ Finset.range N, ‖a i‖
  have hv : 0 ≤ v := Finset.sum_nonneg (by intros; positivity)
  refine ⟨k,b+v,fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [hz,norm_zero,Nat.cast_zero]
    positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hNn : N ≤ n
  · have h₁ := hN n hNn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h₁
    have h₂ := Real.rpow_le_rpow_of_exponent_le hn' hk
    rw [Real.rpow_natCast] at h₂
    exact h₁.trans (mul_le_mul (by linarith : b ≤ b+v) h₂ (by positivity) (by positivity))
  · have h₁ : ‖a n‖ ≤ v := Finset.single_le_sum (fun i _ => norm_nonneg (a i))
      (Finset.mem_range.mpr (by omega : n < N))
    have h₂ : 1 ≤ (n:ℝ)^k := one_le_pow₀ hn'
    nlinarith [mul_nonneg (by linarith : 0 ≤ b+v) (sub_nonneg.mpr h₂)]

/-- Mellin subtraction for an expansion starting at any integer exponent.
At a nonpositive integer, the value uses the coefficient of the displayed
Laurent polynomial, including zero for a missing power. -/
theorem fourier_mellin_subtraction_int {a : ℕ → ℂ} (hz : a 0 = 0) {c : ℝ}
    (hg : a =O[atTop] fun n : ℕ => (n:ℝ)^c) (K : ℤ) (N : ℕ) (A : ℤ → ℂ)
    (h₀ : (fun t : ℝ => expFourier a t -
      ∑ j ∈ Finset.Icc (-K) ((N:ℤ)-1), A j * (t:ℂ)^j) =O[𝓝[>] 0] fun t => t^N) :
    ∃ (H L : ℂ → ℂ) (B : ℝ),
      (∀ s : ℂ, -(N:ℝ) < s.re → DifferentiableAt ℂ H s) ∧
      (∀ s : ℂ, B < s.re → H s = Gamma s * fourierDirichlet a s -
        ∑ j ∈ Finset.Icc (-K) ((N:ℤ)-1), A j/(s+j)) ∧
      (∀ s : ℂ, B < s.re → L s = fourierDirichlet a s) ∧
      (∀ s : ℂ, -(N:ℝ) < s.re → (∀ j ∈ Finset.Icc (-K) (-1), s+(j:ℂ) ≠ 0) →
        DifferentiableAt ℂ L s) ∧
      (∀ n : ℕ, n < N → L (-n) = (-1:ℂ)^n * n.factorial * (if -K ≤ (n : ℤ) then A n else 0)) := by
  obtain ⟨k,C,ha⟩ := global_polynomial_bound hz hg
  let J := Finset.Icc (-K) ((N:ℤ)-1)
  let H := subtractedMellin (expFourier a) J A
  let L := normalizedMellin H J A
  let B : ℝ := max ((k:ℝ)+1) K
  obtain ⟨hH,hM⟩ := mellin_subtraction J A N
    ((expFourier_continuous ha).locallyIntegrableOn measurableSet_Ioi) (expFourier_decay hz ha) h₀
  have h₁ {s : ℂ} (hs : B < s.re) : (k:ℝ)+1 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have h₂ {s : ℂ} (hs : B < s.re) : 0 < s.re := lt_trans (by positivity) (h₁ hs)
  have h₃ {s : ℂ} (hs : B < s.re) (j : ℤ) (hj : j ∈ J) : 0 < s.re + (j:ℝ) := by
    have hp : (K:ℝ) < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have hj' : -K ≤ j := (Finset.mem_Icc.mp hj).1
    have hj'' : -(K:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj'
    linarith
  have hM' {s : ℂ} (hs : B < s.re) :
      H s + ∑ j ∈ J, A j /(s+j) = Gamma s * fourierDirichlet a s := by
    have hI := (hM s (by linarith [h₂ hs, Nat.cast_nonneg (α := ℝ) N]) (h₃ hs)).2
    exact hI.symm.trans (mellin_expFourier hz ha (h₁ hs))
  refine ⟨H,L,B,hH,?_,?_,?_,?_⟩
  · intro s hs
    exact eq_sub_of_add_eq (hM' hs)
  · intro s hs
    have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (h₂ hs)
    rw [show L s = _ from normalizedMellin_eq H A (s := s) (J := J) (fun j hj =>
      ne_of_apply_ne Complex.re (by simpa using (h₃ hs j hj).ne')), hM' hs]
    field_simp
  · intro s hs hp
    apply normalizedMellin_differentiableAt H A (hH s hs)
    intro j hj hj'
    exact hp j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩)
  · intro n hn
    have hn' : (n : ℤ) ≤ (N : ℤ) - 1 := by omega
    simpa [L, J, Finset.mem_Icc, hn'] using normalizedMellin_neg_nat J H A n

/-- When the expansion starts at a nonpositive exponent, every requested index occurs. -/
theorem fourier_mellin_subtraction {a : ℕ → ℂ} (hz : a 0 = 0) {c : ℝ}
    (hg : a =O[atTop] fun n : ℕ => (n:ℝ)^c) (K N : ℕ) (A : ℤ → ℂ)
    (h₀ : (fun t : ℝ => expFourier a t -
      ∑ j ∈ Finset.Icc (-(K:ℤ)) ((N:ℤ)-1), A j * (t:ℂ)^j) =O[𝓝[>] 0] fun t => t^N) :
    ∃ (H L : ℂ → ℂ) (B : ℝ),
      (∀ s : ℂ, -(N:ℝ) < s.re → DifferentiableAt ℂ H s) ∧
      (∀ s : ℂ, B < s.re → H s = Gamma s * fourierDirichlet a s -
        ∑ j ∈ Finset.Icc (-(K:ℤ)) ((N:ℤ)-1), A j/(s+j)) ∧
      (∀ s : ℂ, B < s.re → L s = fourierDirichlet a s) ∧
      (∀ s : ℂ, -(N:ℝ) < s.re → (∀ j ∈ Finset.Icc (-(K:ℤ)) (-1), s+(j:ℂ) ≠ 0) →
        DifferentiableAt ℂ L s) ∧
      (∀ n : ℕ, n < N → L (-n) = (-1:ℂ)^n * n.factorial * A n) := by
  obtain ⟨H, L, B, hH, hM, hL, hD, hV⟩ :=
    fourier_mellin_subtraction_int hz hg (K : ℤ) N A h₀
  refine ⟨H, L, B, hH, hM, hL, hD, fun n hn => ?_⟩
  simpa [show -(K : ℤ) ≤ (n : ℤ) by omega] using hV n hn

end
end Thesis.Analytic
