import Thesis.Primes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.LiminfLimsup

/-! # Density of the integers in Sun's conjecture

The bounded search uses positive summands and counts integers rather than
representations. The unconditional asymptotic in Theorem 5.5 is a proof target.
-/
namespace Thesis.Sun
open Finset Filter

def represents (n k : ℕ) : Prop := 1 ≤ k ∧ k < n ∧ (2^k + (n-k)).Prime
instance (n k : ℕ) : Decidable (represents n k) := by unfold represents; infer_instance

def represented (n : ℕ) : Bool := (List.range n).any fun k => decide (represents n k)

/-- Equivalence to the author's original two-summand formulation. -/
theorem represented_iff (n : ℕ) : represented n = true ↔
    ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧ n = k + m ∧ (2^k + m).Prime := by
  simp only [represented, List.any_eq_true, List.mem_range, decide_eq_true_eq, represents]
  constructor
  · rintro ⟨k, hk, hk1, _, hp⟩
    exact ⟨k, n-k, hk1, by omega, by omega, hp⟩
  · rintro ⟨k,m,hk,hm,rfl,hp⟩
    exact ⟨k, by omega, hk, by omega, by simpa using hp⟩

def count (N : ℕ) : ℕ := ((Icc 1 N).filter fun n => represented n).card

noncomputable def lowerDensity : ℝ := liminf (fun N : ℕ => (count N : ℝ) / N) atTop

/-- First lower-density consequence of the unconditional theorem. -/
def UnconditionalDensityBound : Prop :=
  (6*Real.log 2-2)/(21*(Real.log 2)^2) ≤ lowerDensity

/-- The numerical inequality at the end of Theorem 5.5(i). -/
theorem unconditional_constant :
    (0.2139 : ℝ) < (6*Real.log 2-2)/(21*(Real.log 2)^2) := by
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  apply (lt_div_iff₀ (by positivity)).2
  nlinarith [sq_nonneg (Real.log 2 - 0.6931471803),
    mul_nonneg (show 0 ≤ 0.6931471808 - Real.log 2 by linarith)
      (show 0 ≤ 0.6931471808 + Real.log 2 by linarith)]

end Thesis.Sun
