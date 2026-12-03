import Thesis.Convergence
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Algebraic.Defs

/-! # The weight spaces of actual multiple zeta values

The direct-sum property is a conjecture and appears as an explicit
hypothesis only in the transcendence theorems.
-/
namespace Thesis.MultipleZeta
noncomputable section

def weightSpace (k : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {x | ∃ w : List ℕ, Admissible w ∧ w.sum = k ∧ mzv w = x}

theorem mzv_mem_weight (w : List ℕ) (h : Admissible w) : mzv w ∈ weightSpace w.sum :=
  Submodule.subset_span ⟨w, h, rfl, rfl⟩

theorem quasi_weight (u v : List ℕ) : ∀ w ∈ quasi u v, w.sum = u.sum + v.sum := by
  fun_induction quasi u v with
  | case1 v => simp
  | case2 a u => simp
  | case3 a u b v ih1 ih2 ih3 =>
    simp only [List.mem_map, List.mem_append]
    intro w hw
    rcases hw with ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
    · simp [ih1 _ hz, Nat.add_assoc]
    · have h := ih2 _ hz
      simp only [List.sum_cons] at h ⊢
      omega
    · have h := ih3 _ hz
      simp only [List.sum_cons] at h ⊢
      omega

private theorem word_product_mem {u v : List ℕ} (hu : Admissible u) (hv : Admissible v) :
    mzv u * mzv v ∈ weightSpace (u.sum + v.sum) := by
  rw [← mzv_harmonic _ _ hu hv]
  apply list_sum_mem
  intro x hx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  have hw' := harmonic_admissible hu hv hw
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
  have hwgt : t.reverse.sum = u.sum + v.sum := by
    simpa using quasi_weight _ _ t ht
  rw [← hwgt]
  exact mzv_mem_weight _ hw'

theorem weight_mul {i j : ℕ} {x y : ℝ} (hx : x ∈ weightSpace i) (hy : y ∈ weightSpace j) :
    x*y ∈ weightSpace (i+j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl, rfl⟩ := hy
      exact word_product_mem hu hv
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem weight_pow {k : ℕ} {x : ℝ} (hx : x ∈ weightSpace k) (n : ℕ) :
    x^n ∈ weightSpace (n*k) := by
  induction n with
  | zero =>
    simpa [mzv, mzvRev] using (mzv_mem_weight [] (by trivial))
  | succ n ih => simpa [pow_succ, Nat.succ_mul] using weight_mul ih hx

/-- Thesis Proposition 1.5, for an arbitrary element of the actual rational span. -/
theorem transcendental_of_grading (hgrading : iSupIndep weightSpace) {k : ℕ} (hk : 0 < k)
    {x : ℝ} (hx : x ∈ weightSpace k) (hx0 : x ≠ 0) : Transcendental ℚ x := by
  have hi : Function.Injective (fun n : ℕ => n*k) := fun _ _ h => Nat.eq_of_mul_eq_mul_right hk h
  have hli : LinearIndependent ℚ (fun n : ℕ => x^n) :=
    iSupIndep.linearIndependent _ (hgrading.comp hi) (weight_pow hx) (fun _ => pow_ne_zero _ hx0)
  apply transcendental_iff.mpr
  intro p hp
  rw [Polynomial.aeval_eq_sum_range] at hp
  have hcoeff := linearIndependent_iff'.mp hli _ _ hp
  ext n
  simp only [Polynomial.coeff_zero]
  by_cases hn : n < p.natDegree + 1
  · exact hcoeff _ (Finset.mem_range.mpr hn)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem trunc_positive_at_length (w : List ℕ) :
    0 < truncRev w.length w := by
  induction w with
  | nil => simp [truncRev]
  | cons k u ih =>
    simp only [List.length_cons, truncRev_succ]
    exact add_pos_of_nonneg_of_pos (truncRev_nonneg _ _)
      (mul_pos ih (pow_pos (by positivity : 0 < ((u.length : ℝ) + 1)⁻¹) k))

theorem mzv_positive (w : List ℕ) (hw : Admissible w) : 0 < mzv w := by
  unfold mzv
  unfold Admissible at hw
  cases h : w.reverse with
  | nil => simp [mzvRev]
  | cons k u =>
    rw [h] at hw
    apply (summable_admissible k u hw.1 hw.2).tsum_pos
    · intro i
      exact mul_nonneg (truncRev_nonneg u i) (by positivity)
    · exact mul_pos (trunc_positive_at_length u)
        (pow_pos (by positivity : 0 < ((u.length : ℝ) + 1)⁻¹) k)

theorem mzv_transcendental_of_grading (hgrading : iSupIndep weightSpace)
    (w : List ℕ) (hw : Admissible w) (hk : 0 < w.sum) : Transcendental ℚ (mzv w) :=
  transcendental_of_grading hgrading hk (mzv_mem_weight w hw) (mzv_positive w hw).ne'

end
end Thesis.MultipleZeta
