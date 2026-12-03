import Thesis.Weights

/-! The comparison of the strict and weak sums following Definition 1.1. -/
namespace Thesis.MultipleZeta
open Filter
open scoped Topology
noncomputable section

/-- Weak inequalities permit the next smaller index to equal the current one. -/
def starTrunc (N : ℕ) : List ℕ → ℝ
  | [] => 1
  | k :: u => ∑ j ∈ Finset.range N, starTrunc (j+1) u * ((j:ℝ)+1)⁻¹ ^ k

theorem trunc_mono (w : List ℕ) : Monotone (fun n => truncRev n w) := by
  cases w with
  | nil => intro a b h; simp [truncRev]
  | cons k u =>
    intro a b h
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun i _ _ => mul_nonneg (truncRev_nonneg u i) (by positivity))

theorem strict_le_star (w : List ℕ) (N : ℕ) : truncRev N w ≤ starTrunc N w := by
  induction w generalizing N with
  | nil => simp [truncRev, starTrunc]
  | cons k u ih =>
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right ((trunc_mono u (Nat.le_succ j)).trans (ih (j+1))) (by positivity)

theorem star_le_harmonic (w : List ℕ) (hw : ∀ k ∈ w, 1 ≤ k) (N : ℕ) :
    starTrunc N w ≤ (harmonic N : ℝ)^w.length := by
  induction w generalizing N with
  | nil => simp [starTrunc]
  | cons k u ih =>
    obtain ⟨hk, hu⟩ := List.forall_mem_cons.mp hw
    simp only [starTrunc, List.length_cons, pow_succ]
    rw [harmonic_real N, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · rw [← harmonic_real]
      exact (ih hu (j+1)).trans (pow_le_pow_left₀ (harmonic_real_nonneg _)
        (harmonic_mono (Finset.mem_range.mp hj)) _)
    · simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ ((j : ℝ) + 1)⁻¹)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])) hk

private theorem divergent_of_lower (u : List ℕ) (inner : ℕ → ℝ)
    (hlower : ∀ j, truncRev j u ≤ inner j) :
    ¬Summable (fun j : ℕ => inner j * ((j:ℝ)+1)⁻¹) := by
  intro h
  let c := truncRev u.length u
  have hc : 0 < c := trunc_positive_at_length u
  have hs : Summable (fun j : ℕ => ((j:ℝ)+1)⁻¹) := by
    apply Summable.of_norm_bounded_eventually_nat (h.mul_left c⁻¹)
    filter_upwards [eventually_ge_atTop u.length] with j hj
    have hij : c ≤ inner j := (trunc_mono u hj).trans (hlower j)
    have hjpos : 0 ≤ ((j:ℝ)+1)⁻¹ := by positivity
    rw [Real.norm_of_nonneg hjpos, ← mul_assoc]
    have hh : 1 ≤ c⁻¹ * inner j := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc, one_mul]
      exact hij
    simpa using mul_le_mul_of_nonneg_right hh hjpos
  have shifted := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)⁻¹) 1).mp
    (by simpa only [Nat.cast_add, Nat.cast_one] using hs)
  exact Real.not_summable_natCast_inv shifted

/-- The last positive exponent is at least two exactly when the strict and
weak sums converge, for arbitrary preceding positive exponents. -/
theorem convergence_iff_last {k : ℕ} (hk : 1 ≤ k) (u : List ℕ) (hu : ∀ a ∈ u, 1 ≤ a) :
    (Summable (fun j : ℕ => truncRev j u * ((j:ℝ)+1)⁻¹ ^ k) ↔ 2 ≤ k) ∧
    (Summable (fun j : ℕ => starTrunc (j+1) u * ((j:ℝ)+1)⁻¹ ^ k) ↔ 2 ≤ k) := by
  constructor
  · constructor
    · intro hs
      by_contra! hn
      have : k = 1 := by omega
      subst k
      exact divergent_of_lower u _ (fun _ => le_rfl) (by simpa using hs)
    · exact fun h => summable_admissible _ _ h hu
  · constructor
    · intro hs
      by_contra! hn
      have : k = 1 := by omega
      subst k
      apply divergent_of_lower u (fun j => starTrunc (j+1) u) _ (by simpa using hs)
      exact fun j => (trunc_mono u (Nat.le_succ j)).trans (strict_le_star u (j+1))
    · intro h
      exact summable_harmonic_bound k u.length _ h
        (fun j => (truncRev_nonneg u (j+1)).trans (strict_le_star u (j+1)))
        (fun j => star_le_harmonic u hu (j+1))

/-- Weakly increasing truncated sums, in the manuscript's index order. -/
def truncStar (N : ℕ) (w : List ℕ) : ℝ := starTrunc N w.reverse

def mzvStar (w : List ℕ) : ℝ :=
  match w.reverse with
  | [] => 1
  | k :: u => ∑' j : ℕ, starTrunc (j+1) u * ((j:ℝ)+1)⁻¹ ^ k

theorem empty_values : mzv [] = 1 ∧ mzvStar [] = 1 := by
  exact ⟨rfl, rfl⟩

/-- Hold the largest summation variable fixed in the three series of Definition 1.1. -/
theorem summable_last_iff (u : List ℕ) (hu : ∀ a ∈ u, 1 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    (Summable (fun j : ℕ => trunc j u * ((j:ℝ)+1)⁻¹ ^ k) ↔ 2 ≤ k) ∧
    (Summable (fun j : ℕ => truncStar (j+1) u * ((j:ℝ)+1)⁻¹ ^ k) ↔ 2 ≤ k) :=
  convergence_iff_last hk u.reverse (by simpa using hu)

end
end Thesis.MultipleZeta
