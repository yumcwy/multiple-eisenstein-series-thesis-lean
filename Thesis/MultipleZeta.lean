import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Multiple zeta values

The public index is in increasing summation order. The auxiliary functions
read the largest summation variable first. The upper endpoint in `trunc` is
inclusive. Statements about the infinite sum require convergence.
-/

namespace Thesis.MultipleZeta

noncomputable section

/-- Contribution of the positive summation variable `j+1`. -/
def factor (j k : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹ ^ k

/-- Read an index from the largest summation variable down. -/
def truncRev (N : ℕ) : List ℕ → ℝ
  | [] => 1
  | k :: u => ∑ j ∈ Finset.range N, truncRev j u * ((j : ℝ) + 1)⁻¹ ^ k

/-- Finite multiple zeta value with last summation variable at most `N`. -/
def trunc (N : ℕ) (w : List ℕ) : ℝ := truncRev N w.reverse

def mzvRev : List ℕ → ℝ
  | [] => 1
  | k :: u => ∑' j : ℕ, truncRev j u * ((j : ℝ) + 1)⁻¹ ^ k

/-- Multiple zeta value for an admissible index in increasing order.
The underlying `tsum` is total in Lean. -/
def mzv (w : List ℕ) : ℝ := mzvRev w.reverse

theorem truncRev_succ (N k : ℕ) (u : List ℕ) :
    truncRev (N + 1) (k :: u) =
      truncRev N (k :: u) + truncRev N u * factor N k := by
  simp [truncRev, Finset.sum_range_succ, factor]

theorem truncRev_nonneg (w : List ℕ) (N : ℕ) : 0 ≤ truncRev N w := by
  induction w generalizing N with
  | nil => simp [truncRev]
  | cons k u ih =>
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (pow_nonneg (by positivity) _)

/-- Each summand of the harmonic product occurs with its multiplicity. -/
def quasi : List ℕ → List ℕ → List (List ℕ)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (quasi u (b :: v)).map (a :: ·) ++ (quasi (a :: u) v).map (b :: ·) ++
      (quasi u v).map ((a + b) :: ·)
termination_by u v => u.length + v.length

@[simp] theorem quasi_nil_right (u : List ℕ) : quasi u [] = [u] := by
  cases u <;> rw [quasi]

/-- Pair the largest summation variables first, then restore the public
increasing index order. -/
def harmonicWords (u v : List ℕ) : List (List ℕ) :=
  (quasi u.reverse v.reverse).map List.reverse

private def total (N : ℕ) (ws : List (List ℕ)) : ℝ :=
  (ws.map (truncRev N)).sum

private theorem total_append (N : ℕ) (xs ys : List (List ℕ)) :
    total N (xs ++ ys) = total N xs + total N ys := by
  simp [total]

private theorem total_prefix_succ (N k : ℕ) (ws : List (List ℕ)) :
    total (N+1) (ws.map (k :: ·)) =
      total N (ws.map (k :: ·)) + total N ws * factor N k := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    change truncRev (N+1) (k::w) + total (N+1) (ws.map (k :: ·)) = _
    rw [truncRev_succ, ih]
    change _ = (truncRev N (k::w) + total N (ws.map (k :: ·))) +
        (truncRev N w + total N ws) * factor N k
    ring

private theorem total_prefix_zero (k : ℕ) (ws : List (List ℕ)) :
    total 0 (ws.map (k :: ·)) = 0 := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    change truncRev 0 (k :: w) + total 0 (ws.map (k :: ·)) = 0
    simp [truncRev, ih]

private theorem total_quasi (N : ℕ) (u v : List ℕ) :
    total N (quasi u v) = truncRev N u * truncRev N v := by
  induction N generalizing u v with
  | zero =>
    cases u with
    | nil => simp [quasi, total, truncRev]
    | cons a u =>
      cases v with
      | nil => simp [total, truncRev]
      | cons b v => rw [quasi]; simp [total_append, total_prefix_zero, truncRev]
  | succ N ih =>
    cases u with
    | nil => simp [quasi, total, truncRev]
    | cons a u =>
      cases v with
      | nil => simp [total, truncRev]
      | cons b v =>
        have h := ih (a :: u) (b :: v)
        rw [quasi] at h ⊢
        simp only [total_append] at h ⊢
        simp only [total_prefix_succ, ih, truncRev_succ]
        have hmerge : factor N (a + b) = factor N a * factor N b := by
          simp [factor, pow_add]
        rw [hmerge]
        linear_combination h

/-- The harmonic product for every pair of finite multiple zeta values,
with arbitrary depth and inclusive endpoint. -/
theorem trunc_harmonic (N : ℕ) (u v : List ℕ) :
    ((harmonicWords u v).map (trunc N)).sum = trunc N u * trunc N v := by
  simpa [harmonicWords, trunc, total, List.map_map, Function.comp_def] using
    total_quasi N u.reverse v.reverse

end

end Thesis.MultipleZeta
