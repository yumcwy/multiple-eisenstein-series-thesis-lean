import Thesis.MultipleZeta
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Absolute convergence for positive indices whose last entry is at least two. -/

open Filter
open scoped Topology
namespace Thesis.MultipleZeta

theorem harmonic_real (N : ℕ) :
    (harmonic N : ℝ) = ∑ j ∈ Finset.range N, ((j : ℝ) + 1)⁻¹ := by
  simp [harmonic]

theorem harmonic_mono {m n : ℕ} (h : m ≤ n) :
    (harmonic m : ℝ) ≤ (harmonic n : ℝ) := by
  simp only [harmonic_real]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros; positivity)

theorem harmonic_real_nonneg (N : ℕ) : (0 : ℝ) ≤ harmonic N := by
  rw [harmonic_real]
  positivity

/-- Bounding each inner ordered sum by the unrestricted harmonic sum. -/
theorem truncRev_le_harmonic (w : List ℕ) (hw : ∀ k ∈ w, 1 ≤ k) (N : ℕ) :
    truncRev N w ≤ (harmonic N : ℝ) ^ w.length := by
  induction w generalizing N with
  | nil => simp [truncRev]
  | cons k u ih =>
    obtain ⟨hk, hu⟩ := List.forall_mem_cons.mp hw
    simp only [truncRev, List.length_cons, pow_succ]
    rw [harmonic_real N] at ⊢
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · rw [← harmonic_real]
      exact (ih hu j).trans (pow_le_pow_left₀ (harmonic_real_nonneg _)
        (harmonic_mono (Finset.mem_range.mp hj).le) _)
    · simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ ((j : ℝ) + 1)⁻¹)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])) hk

/-- Common logarithmic comparison for the strict and the weak summation order. -/
theorem summable_harmonic_bound (k d : ℕ) (inner : ℕ → ℝ) (hk : 2 ≤ k)
    (hn : ∀ j, 0 ≤ inner j) (hb : ∀ j, inner j ≤ (harmonic (j+1) : ℝ)^d) :
    Summable fun j : ℕ => inner j * ((j : ℝ) + 1)⁻¹ ^ k := by
  have shift : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have logbound := ((isLittleO_log_rpow_rpow_atTop (d : ℝ)
    (by norm_num : (0 : ℝ) < 1/2)).comp_tendsto shift).bound (by norm_num : (0 : ℝ) < 1)
  have logs := (Real.tendsto_log_atTop.comp shift).eventually_ge_atTop 1
  have major := (Real.summable_one_div_nat_add_rpow 1 (3/2)).2 (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat (major.mul_left ((2 : ℝ) ^ d))
  filter_upwards [logbound, logs] with j hj hlog
  let x : ℝ := (j : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hx1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
  change 1 ≤ Real.log x at hlog
  change ‖Real.log x ^ (d : ℝ)‖ ≤ 1 * ‖x ^ (1/2 : ℝ)‖ at hj
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), one_mul] at hj
  have hH : (harmonic (j+1) : ℝ) ≤ 2 * Real.log x := by
    calc
      _ ≤ 1 + Real.log x := by simpa [x] using harmonic_le_one_add_log (j+1)
      _ ≤ _ := by linarith
  have ht : inner j ≤ 2 ^ d * x ^ (1/2 : ℝ) := by
    calc
      _ ≤ (harmonic (j+1) : ℝ) ^ d := hb j
      _ ≤ (2 * Real.log x) ^ d := pow_le_pow_left₀ (harmonic_real_nonneg _) hH _
      _ ≤ _ := by rw [mul_pow]; gcongr
  have hp : x⁻¹ ^ k ≤ x⁻¹ ^ 2 :=
    pow_le_pow_of_le_one (inv_nonneg.mpr hx.le) (inv_le_one_of_one_le₀ hx1) hk
  change ‖inner j * x⁻¹ ^ k‖ ≤ 2 ^ d * (1 / |x| ^ (3/2 : ℝ))
  rw [Real.norm_of_nonneg (mul_nonneg (hn j) (by positivity)), abs_of_pos hx]
  calc
    _ ≤ (2 ^ d * x ^ (1/2 : ℝ)) * x⁻¹ ^ 2 :=
      mul_le_mul ht hp (by positivity) (by positivity)
    _ = 2 ^ d * x ^ (-(3/2 : ℝ)) := by
      rw [mul_assoc, inv_pow, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
      norm_num
    _ = _ := by rw [Real.rpow_neg hx.le, one_div (x ^ (3/2 : ℝ))]

/-- All admissible multiple zeta values converge in the thesis convention.
Here `k` is the last index and `u` is the preceding index in reverse order. -/
theorem summable_admissible (k : ℕ) (u : List ℕ)
    (hk : 2 ≤ k) (hu : ∀ a ∈ u, 1 ≤ a) :
    Summable fun j : ℕ => truncRev j u * ((j : ℝ) + 1)⁻¹ ^ k := by
  apply summable_harmonic_bound k u.length _ hk (truncRev_nonneg u)
  intro j
  exact (truncRev_le_harmonic u hu j).trans
    (pow_le_pow_left₀ (harmonic_real_nonneg _) (harmonic_mono (Nat.le_succ j)) _)

/-- The limit of the inclusive truncations at every nonempty admissible index. -/
theorem tendsto_trunc (u : List ℕ) (k : ℕ) (hu : ∀ a ∈ u, 1 ≤ a) (hk : 2 ≤ k) :
    Tendsto (fun N => trunc N (u ++ [k])) atTop (𝓝 (mzv (u ++ [k]))) := by
  have h := summable_admissible k u.reverse hk (by simpa using hu)
  simpa [trunc, mzv, mzvRev, truncRev, List.reverse_append] using h.hasSum.tendsto_sum_nat

end Thesis.MultipleZeta

namespace Thesis.MultipleZeta

/-- Admissibility in the private, reversed order. -/
def admissibleRev : List ℕ → Prop
  | [] => True
  | k :: u => 2 ≤ k ∧ ∀ a ∈ u, 1 ≤ a

private theorem positive_quasi (u v : List ℕ) (hu : ∀ a ∈ u, 1 ≤ a)
    (hv : ∀ b ∈ v, 1 ≤ b) : ∀ w ∈ quasi u v, ∀ k ∈ w, 1 ≤ k := by
  fun_induction quasi u v with
  | case1 => simpa using hv
  | case2 => simpa using hu
  | case3 a u b v ih1 ih2 ih3 =>
    obtain ⟨ha, hu'⟩ := List.forall_mem_cons.mp hu
    obtain ⟨hb, hv'⟩ := List.forall_mem_cons.mp hv
    simp only [List.mem_append, List.mem_map]
    intro w hw
    rcases hw with ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
    · exact List.forall_mem_cons.mpr ⟨ha, ih1 hu' hv _ hz⟩
    · exact List.forall_mem_cons.mpr ⟨hb, ih2 hu hv' _ hz⟩
    · exact List.forall_mem_cons.mpr ⟨by omega, ih3 hu' hv' _ hz⟩

private theorem admissible_quasi (u v : List ℕ) (hu : admissibleRev u) (hv : admissibleRev v) :
    ∀ w ∈ quasi u v, admissibleRev w := by
  cases u with
  | nil => simpa [quasi] using hv
  | cons a u =>
    cases v with
    | nil => simpa using hu
    | cons b v =>
      obtain ⟨ha, hu'⟩ := hu
      obtain ⟨hb, hv'⟩ := hv
      rw [quasi]
      simp only [List.mem_map, List.mem_append]
      intro w hw
      rcases hw with ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
      · exact ⟨ha, positive_quasi _ _ hu' (List.forall_mem_cons.mpr ⟨by omega, hv'⟩) z hz⟩
      · exact ⟨hb, positive_quasi _ _ (List.forall_mem_cons.mpr ⟨by omega, hu'⟩) hv' z hz⟩
      · exact ⟨by omega, positive_quasi _ _ hu' hv' z hz⟩

/-- The empty index is included as the unit. -/
def Admissible (w : List ℕ) : Prop := admissibleRev w.reverse

theorem tendsto_trunc_of_admissible (w : List ℕ) (hw : Admissible w) :
    Tendsto (fun N => trunc N w) atTop (𝓝 (mzv w)) := by
  unfold trunc mzv
  unfold Admissible at hw
  cases h : w.reverse with
  | nil => simp [truncRev, mzvRev]
  | cons k u =>
    rw [h] at hw
    exact (summable_admissible k u hw.1 hw.2).hasSum.tendsto_sum_nat

theorem harmonic_admissible {u v : List ℕ} (hu : Admissible u) (hv : Admissible v)
    {w : List ℕ} (hw : w ∈ harmonicWords u v) : Admissible w := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  simpa [Admissible] using admissible_quasi _ _ hu hv x hx

/-- The harmonic product for the actual convergent multiple zeta values
of any two admissible indices. -/
theorem mzv_harmonic (u v : List ℕ) (hu : Admissible u) (hv : Admissible v) :
    ((harmonicWords u v).map mzv).sum = mzv u * mzv v := by
  have hsum (ws : List (List ℕ)) (hws : ∀ w ∈ ws, Admissible w) :
      Tendsto (fun N => (ws.map (trunc N)).sum) atTop (𝓝 ((ws.map mzv).sum)) := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      obtain ⟨hw, hws'⟩ := List.forall_mem_cons.mp hws
      exact (tendsto_trunc_of_admissible w hw).add (ih hws')
  have h := hsum (harmonicWords u v) (fun _ h => harmonic_admissible hu hv h)
  simp only [trunc_harmonic] at h
  exact tendsto_nhds_unique h ((tendsto_trunc_of_admissible u hu).mul
    (tendsto_trunc_of_admissible v hv))

end Thesis.MultipleZeta
