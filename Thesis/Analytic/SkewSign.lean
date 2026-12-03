import Thesis.Analytic
import Thesis.MultipleZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A strict sign for the skew tableau with labels 6, 3, 5

This is the exceptional weight-nine multiple-zeta coefficient in the proof
of Theorem 2.78. All series use the increasing index order of the thesis.
-/

namespace Thesis.Analytic

open Thesis.MultipleZeta Finset

private noncomputable def term (s j : ℕ) := ((j : ℝ) + 1)⁻¹ ^ s

private lemma term_nonneg (s j : ℕ) : 0 ≤ term s j := by
  unfold term
  positivity

private lemma term_summable {s : ℕ} (hs : 1 < s) : Summable (term s) := by
  have h := (Real.summable_one_div_nat_pow (p := s)).mpr hs
  change Summable (fun j : ℕ => ((j : ℝ)+1)⁻¹ ^ s)
  simpa [one_div, inv_pow] using (summable_nat_add_iff 1).2 h

private lemma single_mzv (s : ℕ) : mzv [s] = ∑' j, term s j := by
  simp [mzv, mzvRev, truncRev, term]

private noncomputable def doubleTerm (a b n : ℕ) :=
  (∑ j ∈ range n, term a j) * term b n

private lemma double_mzv (a b : ℕ) : mzv [a,b] = ∑' n, doubleTerm a b n := by
  simp [mzv, mzvRev, truncRev, doubleTerm, term]

private lemma doubleTerm_nonneg (a b n : ℕ) : 0 ≤ doubleTerm a b n :=
  mul_nonneg (sum_nonneg (fun _ _ => term_nonneg _ _)) (term_nonneg _ _)

private lemma finite_harmonic (s n : ℕ) :
    ∑ j ∈ range n, term s j = ((harmonic s n : Rat) : ℝ) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp [harmonic, term, one_div, inv_pow]

private lemma telescoping_bound (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g n) (step : ∀ n, f n ≤ g n - g (n+1)) :
    ∑' n, f n ≤ g 0 := by
  apply Real.tsum_le_of_sum_range_le hf
  intro n
  have h : ∑ j ∈ range n, f j ≤ g 0 - g n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; linarith [step n]
  linarith [hg n]

private lemma cubic_step (x : ℝ) (hx : 0 < x) :
    (x+1)⁻¹^3 ≤ 1 / (2*x^2) - 1 / (2*(x+1)^2) := by
  apply sub_nonneg.mp
  field_simp
  ring_nf
  positivity

private lemma zeta_three_upper : mzv [3] < 12021 / 10000 := by
  rw [single_mzv, ← (term_summable (s := 3) (by decide)).sum_add_tsum_nat_add 32,
      finite_harmonic]
  have tail := telescoping_bound (fun n => term 3 (n+32))
    (fun n => 1 / (2*((n : ℝ)+32)^2)) (fun _ => term_nonneg _ _) (fun _ => by positivity)
    (fun n => by
      simpa [term, Nat.cast_add, add_assoc, add_comm, add_left_comm] using
        cubic_step ((n : ℝ)+32) (by positivity))
  have cert : ((harmonic 3 32 : Rat) : ℝ) + 1 / (2 * (32 : ℝ)^2) < 12021 / 10000 := by
    have h := (Rat.cast_lt (K := ℝ)).2 skewShapeSignBounds.1
    push_cast at h
    exact h
  norm_num at tail
  linarith

private lemma partial_le_single {s : ℕ} (hs : 1 < s) (n : ℕ) :
    ∑ j ∈ range n, term s j ≤ mzv [s] := by
  rw [single_mzv]
  exact (term_summable hs).sum_le_tsum _ (fun _ _ => term_nonneg _ _)

private lemma doubleTerm_le {a : ℕ} (ha : 1 < a) (b n : ℕ) :
    doubleTerm a b n ≤ mzv [a] * term b n :=
  mul_le_mul_of_nonneg_right (partial_le_single ha n) (term_nonneg _ _)

private lemma doubleTerm_summable {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    Summable (doubleTerm a b) :=
  ((term_summable hb).mul_left (mzv [a])).of_nonneg_of_le
    (doubleTerm_nonneg a b) (doubleTerm_le ha b)

private lemma double_zeta_upper :
    mzv [6,3] ≤ 1/8 + mzv [6]*(mzv [3] - 1 - 1/8) := by
  let d := doubleTerm 6 3
  have h₃ := term_summable (s := 3) (by decide)
  have hb := doubleTerm_le (a := 6) (by decide) 3
  have hdSum : Summable d := doubleTerm_summable (by decide) (by decide)
  have htail := ((summable_nat_add_iff 2).2 hdSum).tsum_le_tsum
    (fun n => hb (n+2)) ((summable_nat_add_iff 2).2 (h₃.mul_left (mzv [6])))
  rw [tsum_mul_left] at htail
  have hfull := hdSum.sum_add_tsum_nat_add 2
  have hthree := h₃.sum_add_tsum_nat_add 2
  have hd₂ : ∑ n ∈ range 2, d n = 1/8 := by norm_num [d, doubleTerm, sum_range_succ, term]
  have h₃₂ : ∑ n ∈ range 2, term 3 n = 1 + 1/8 := by norm_num [sum_range_succ, term]
  rw [hd₂] at hfull
  rw [h₃₂, ← single_mzv] at hthree
  rw [double_mzv]
  change ∑' n, d n ≤ _
  rw [← hfull]
  have heq : (∑' n, term 3 (n+2)) = mzv [3] - 1 - 1/8 := by linarith
  rw [heq] at htail
  linarith

/-- The exceptional coefficient in the three-cell theorem is strictly positive. -/
theorem skewShapeZetaSign :
    1/1000 < mzv [3] * mzv [6] - 6 * mzv [6,3] := by
  have h₃ := zeta_three_upper
  have h₆low := partial_le_single (s := 6) (by decide) 2
  norm_num [sum_range_succ, term] at h₆low
  have hprod := mul_nonneg (show 0 ≤ mzv [6] by linarith)
      (show 0 ≤ 12021/10000 - mzv [3] by linarith)
  nlinarith [double_zeta_upper]

/-- The corrected sign of the complete weight-loss-five layer of the row
with entries 3, 4, 5. Its word coefficients are given by
`exceptionalRowCoefficients`. -/
theorem exceptionalRowZetaSign :
    5 * (mzv [3,4] - 2 * mzv [2,5] - mzv [7]) < 0 := by
  have h₃ := term_summable (s := 3) (by decide)
  have h₃pos : 0 ≤ mzv [3] := by rw [single_mzv]; exact tsum_nonneg (term_nonneg _)
  have h₄₃ (n : ℕ) : term 4 n ≤ term 3 n := by
    have hi : ((n : ℝ)+1)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simpa [term, pow_succ] using mul_le_mul_of_nonneg_left hi (term_nonneg 3 n)
  have hd n : doubleTerm 3 4 n ≤ mzv [3]*term 3 n :=
    (doubleTerm_le (by decide) 4 n).trans (mul_le_mul_of_nonneg_left (h₄₃ n) h₃pos)
  have ds := doubleTerm_summable (a := 3) (b := 4) (by decide) (by decide)
  have tail := ((summable_nat_add_iff 1).2 ds).tsum_le_tsum
    (fun n => hd (n+1)) ((summable_nat_add_iff 1).2 (h₃.mul_left (mzv [3])))
  rw [tsum_mul_left] at tail
  have hthree := h₃.sum_add_tsum_nat_add 1
  have hfull := ds.sum_add_tsum_nat_add 1
  have hone : ∑ n ∈ range 1, term 3 n = 1 := by norm_num [sum_range_succ, term]
  have hzero : ∑ n ∈ range 1, doubleTerm 3 4 n = 0 := by norm_num [sum_range_succ, doubleTerm, term]
  rw [hone, ← single_mzv] at hthree
  rw [hzero, zero_add, ← double_mzv] at hfull
  have h₃up := zeta_three_upper
  have h₇ := partial_le_single (s := 7) (by decide) 1
  norm_num [sum_range_succ, term] at h₇
  have h₂₅ : 0 ≤ mzv [2,5] := by rw [double_mzv]; exact tsum_nonneg (doubleTerm_nonneg _ _)
  have htail : (∑' n, term 3 (n+1)) ≤ 1/4 := by linarith
  have h := (mul_le_mul_of_nonneg_left htail h₃pos)
  change (∑' n, doubleTerm 3 4 (n+1)) ≤ _ at tail
  rw [hfull] at tail
  linarith

private lemma zeta_two_upper : mzv [2] ≤ 2 := by
  have hs := (term_summable (s := 2) (by decide)).sum_add_tsum_nat_add 1
  have hone : ∑ n ∈ range 1, term 2 n = 1 := by norm_num [sum_range_succ, term]
  rw [hone, ← single_mzv] at hs
  have step (x : ℝ) (hx : 0 < x) : (x+1)⁻¹^2 ≤ 1/x - 1/(x+1) := by
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity
  have tail := telescoping_bound (fun n => term 2 (n+1))
    (fun n => 1 / ((n : ℝ)+1)) (fun _ => term_nonneg _ _) (fun _ => by positivity)
    (fun n => by simpa [term] using step ((n : ℝ)+1) (by positivity))
  norm_num at tail
  linarith

/-- The chain contribution in the row (3,4,5) has the opposite sign
from the complete row. Five terms suffice after bounding the omitted tail. -/
theorem exceptionalChainZetaSign : 0 < mzv [3,4] - 2 * mzv [2,5] := by
  have step (x : ℝ) (hx : 0 < x) :
      2*(x+1)⁻¹^5 ≤ 1/(2*x^4) - 1/(2*(x+1)^4) := by
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity
  have tail := telescoping_bound (fun n => doubleTerm 2 5 (n+5))
    (fun n => 1/(2*((n : ℝ)+5)^4)) (fun _ => doubleTerm_nonneg _ _ _)
    (fun _ => by positivity) (fun n => by
      apply (doubleTerm_le (a := 2) (by decide) 5 (n+5)).trans
      apply (mul_le_mul_of_nonneg_right zeta_two_upper (term_nonneg _ _)).trans
      simpa [term, add_assoc, add_comm, add_left_comm] using step ((n : ℝ)+5) (by positivity))
  norm_num at tail
  have lower := (doubleTerm_summable (a := 3) (b := 4) (by decide) (by decide)).sum_le_tsum
    (range 5) (fun _ _ => doubleTerm_nonneg _ _ _)
  rw [← double_mzv] at lower
  have eq := (doubleTerm_summable (a := 2) (b := 5) (by decide) (by decide)).sum_add_tsum_nat_add 5
  rw [← double_mzv] at eq
  have finite : 1/625 < (∑ n ∈ range 5, doubleTerm 3 4 n) -
                              2*(∑ n ∈ range 5, doubleTerm 2 5 n) := by
    norm_num [sum_range_succ, doubleTerm, term]
  linarith

end Thesis.Analytic
