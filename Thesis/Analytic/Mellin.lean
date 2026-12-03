import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Tactic.Ring

/-! # Subtracting a finite Laurent expansion from a Mellin integral -/

namespace Thesis.Analytic

open Complex Set Filter Asymptotics MeasureTheory Finset
open scoped Topology

noncomputable section

/-- The part of the Laurent expansion supported on 0 < t ≤ 1. -/
def localModel (J : Finset ℤ) (A : ℤ → ℂ) : ℝ → ℂ :=
  ∑ j ∈ J, A j • (Ioc (0 : ℝ) 1).indicator (fun t => (t : ℂ) ^ j)

/-- The actual Mellin integral obtained by subtracting the local Laurent polynomial. -/
def subtractedMellin (F : ℝ → ℂ) (J : Finset ℤ) (A : ℤ → ℂ) :=
  mellin (F - localModel J A)

private theorem localModel_integrable (J : Finset ℤ) (A : ℤ → ℂ) :
    LocallyIntegrableOn (localModel J A) (Ioi 0) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [localModel, Finset.sum_empty]
    exact (continuousOn_const (c := (0 : ℂ)) (s := Ioi (0 : ℝ))).locallyIntegrableOn measurableSet_Ioi
  | @insert j J hj ih =>
    rw [localModel, Finset.sum_insert hj]
    apply LocallyIntegrableOn.add _ ih
    apply LocallyIntegrableOn.smul
    have hc : ContinuousOn (fun t : ℝ => (t : ℂ)^j) (Ioi 0) := by
      intro t ht
      simpa only [cpow_intCast] using (Complex.continuousAt_ofReal_cpow_const t (j : ℂ) (Or.inr (ne_of_gt ht))).continuousWithinAt
    intro t ht
    obtain ⟨U,hU,hint⟩ := hc.locallyIntegrableOn (μ := volume) measurableSet_Ioi t ht
    exact ⟨U,hU,hint.indicator measurableSet_Ioc⟩

private theorem localModel_hasMellin (J : Finset ℤ) (A : ℤ → ℂ) {s : ℂ}
    (hs : ∀ j ∈ J, 0 < s.re + j) :
    HasMellin (localModel J A) s (∑ j ∈ J, A j / (s+j)) := by
  induction J using Finset.induction_on with
  | empty => simp [HasMellin, localModel, MellinConvergent, mellin]
  | @insert j J hj ih =>
    have hj' := hasMellin_cpow_Ioc (j : ℂ) (by simpa using hs j (by simp))
    have h₁ := hasMellin_const_smul hj'.1 (A j)
    rw [hj'.2] at h₁
    simp only [cpow_intCast, smul_eq_mul, mul_one_div] at h₁
    have h₂ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    rw [localModel, Finset.sum_insert hj, Finset.sum_insert hj]
    convert hasMellin_add h₁.1 h₂.1 using 1
    · rfl
    · rw [h₁.2, h₂.2]

/-- After subtracting the powers indexed by J, the Mellin integral is holomorphic
on Re(s) > -N, and agrees with the original transform minus its explicit principal
part wherever all the subtracted power integrals converge. -/
theorem mellin_subtraction {F : ℝ → ℂ} (J : Finset ℤ) (A : ℤ → ℂ) (N : ℕ)
    (hF : LocallyIntegrableOn F (Ioi 0))
    (htop : F =O[atTop] fun t => Real.exp (-t))
    (h₀ : (fun t : ℝ => F t - ∑ j ∈ J, A j * (t : ℂ)^j) =O[𝓝[>] 0] fun t => t^N) :
    (∀ s : ℂ, -(N:ℝ) < s.re → DifferentiableAt ℂ (subtractedMellin F J A) s) ∧
    (∀ s : ℂ, -(N:ℝ) < s.re → (∀ j ∈ J, 0 < s.re + j) →
      HasMellin F s (subtractedMellin F J A s + ∑ j ∈ J, A j / (s+j))) := by
  let R := F - localModel J A
  have hR : LocallyIntegrableOn R (Ioi 0) := hF.sub (localModel_integrable J A)
  have hRtop : R =O[atTop] (fun t => Real.exp (-1 * t)) := by
    apply htop.congr' _ (by simp)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    simp [R, localModel, Finset.sum_apply, show ¬ t ≤ 1 by linarith]
  have hR₀ : R =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-(N:ℝ)))) := by
    apply h₀.congr' _ (by simp)
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)) :
      Set.Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ))] with t ht ht'
    have hm : t ∈ Ioc (0:ℝ) 1 := ⟨ht,le_of_lt ht'⟩
    simp [R, localModel, Finset.sum_apply, hm, smul_eq_mul]
  constructor
  · intro s hs
    exact mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one hR hRtop hR₀ hs
  · intro s hs hp
    have hr := mellinConvergent_of_isBigO_rpow_exp zero_lt_one hR hRtop hR₀ hs
    have hm := localModel_hasMellin J A hp
    convert hasMellin_add hr hm.1 using 1
    · funext t
      simp [R]
    · rw [hm.2]
      rfl

/-- Entire regularization of 1/((s+n)Γ(s)), valid at s = -n. -/
def gammaPoleQuotient : ℕ → ℂ → ℂ
  | 0, s => (Gamma (s+1))⁻¹
  | n+1, s => s * gammaPoleQuotient n (s+1)

theorem gammaPoleQuotient_differentiable (n : ℕ) : Differentiable ℂ (gammaPoleQuotient n) := by
  induction n with
  | zero => exact differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)
  | succ n ih => exact differentiable_id.mul (ih.comp (differentiable_id.add_const 1))

theorem gammaPoleQuotient_mul (n : ℕ) (s : ℂ) :
    (s+n) * gammaPoleQuotient n s = (Gamma s)⁻¹ := by
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s]
  induction n generalizing s with
  | zero => simp [gammaPoleQuotient]
  | succ n ih =>
    rw [Nat.cast_succ, gammaPoleQuotient, show s+((n:ℂ)+1)=s+1+n by ring]
    calc
      _ = s * ((s+1+n)*gammaPoleQuotient n (s+1)) := by ring
      _ = _ := by rw [ih, ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]

theorem gammaPoleQuotient_value (n : ℕ) :
    gammaPoleQuotient n (-n) = (-1 : ℂ)^n * n.factorial := by
  induction n with
  | zero => simp [gammaPoleQuotient]
  | succ n ih =>
    simp only [gammaPoleQuotient, Nat.cast_succ, neg_add_rev, neg_add_cancel_comm,
      Nat.factorial_succ, Nat.cast_mul, pow_succ]
    rw [ih]
    ring

/-- Gamma-normalized continuation, with the removable singularities at the
nonpositive integers filled by their holomorphic values. -/
def normalizedMellin (H : ℂ → ℂ) (J : Finset ℤ) (A : ℤ → ℂ) (s : ℂ) :=
  H s * (Gamma s)⁻¹ + ∑ j ∈ J, if 0 ≤ j then A j * gammaPoleQuotient j.toNat s
    else (A j / (s+j)) * (Gamma s)⁻¹

theorem normalizedMellin_eq {J : Finset ℤ} (H : ℂ → ℂ) (A : ℤ → ℂ) {s : ℂ}
    (hs : ∀ j ∈ J, s+(j:ℂ) ≠ 0) :
    normalizedMellin H J A s = (H s + ∑ j ∈ J, A j/(s+j)) / Gamma s := by
  rw [normalizedMellin, div_eq_mul_inv, add_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with h
  · have he : (j.toNat : ℂ) = j := by exact_mod_cast Int.toNat_of_nonneg h
    rw [← gammaPoleQuotient_mul j.toNat s, he]
    field_simp [hs j hj]
  · rfl

theorem normalizedMellin_differentiableAt {J : Finset ℤ} (H : ℂ → ℂ) (A : ℤ → ℂ) {s : ℂ}
    (hH : DifferentiableAt ℂ H s) (hs : ∀ j ∈ J, j < 0 → s+(j:ℂ) ≠ 0) :
    DifferentiableAt ℂ (normalizedMellin H J A) s := by
  apply DifferentiableAt.add (hH.mul (differentiable_one_div_Gamma s))
  apply DifferentiableAt.fun_sum
  intro j hj
  by_cases h : 0 ≤ j
  · simpa [h] using (gammaPoleQuotient_differentiable j.toNat s).const_mul (A j)
  · simp only [h]
    have hn : s + (j:ℂ) ≠ 0 := hs j hj (lt_of_not_ge h)
    have hnum : DifferentiableAt ℂ (fun _ : ℂ => A j) s := differentiableAt_const _
    have hden : DifferentiableAt ℂ (fun z : ℂ => z+(j:ℂ)) s := differentiableAt_id.add_const _
    exact (hnum.div hden hn).mul (differentiable_one_div_Gamma s)

/-- Evaluation at a nonpositive integer, using zero for an absent coefficient. -/
theorem normalizedMellin_neg_nat (J : Finset ℤ) (H : ℂ → ℂ) (A : ℤ → ℂ) (n : ℕ) :
    normalizedMellin H J A (-n) = (-1 : ℂ)^n * n.factorial * (if (n : ℤ) ∈ J then A n else 0) := by
  classical
  simp only [normalizedMellin, Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_add]
  have hterm (j : ℤ) (hne : j ≠ n) (hj : 0 ≤ j) : gammaPoleQuotient j.toNat (-n) = 0 := by
    have e := gammaPoleQuotient_mul j.toNat (-(n:ℂ))
    rw [Gamma_neg_nat_eq_zero, inv_zero] at e
    apply (mul_eq_zero.mp e).resolve_left
    have he : (j.toNat : ℂ) = j := by exact_mod_cast Int.toNat_of_nonneg hj
    rw [he, neg_add_eq_zero]
    intro h
    exact hne (by exact_mod_cast h.symm)
  trans ∑ j ∈ J, if j = (n:ℤ) then (-1:ℂ)^n*n.factorial*A n else 0
  · apply Finset.sum_congr rfl
    intro j hj
    by_cases e : j = n
    · subst j
      simp [gammaPoleQuotient_value, mul_comm]
    · by_cases h : 0 ≤ j <;> simp [h,e,hterm j e]
  · simp

end
end Thesis.Analytic
