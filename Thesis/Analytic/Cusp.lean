import Thesis.Convergence
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The positive Fourier kernels and the dominated-convergence argument of Lemma 4.24. -/

open Filter Finset
open scoped Topology
open Thesis.MultipleZeta

namespace Thesis.Analytic.Cusp

noncomputable section

/-- The Fourier kernel at indices at least two. Its zero-frequency term vanishes. -/
def phi (k : ℕ) (x : ℝ) : ℝ :=
  ((k-1).factorial : ℝ)⁻¹ * ∑' n : ℕ, (n : ℝ)^(k-1) * Real.exp (-x)^n

/-- The bounded factor in the numerator of each normalized summand. -/
def theta (k : ℕ) (x : ℝ) : ℝ := x ^ k * phi k x

private theorem qnorm {x : ℝ} (hx : 0 < x) : ‖Real.exp (-x)‖ < 1 := by
  simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)

theorem phi_nonneg (k : ℕ) (x : ℝ) : 0 ≤ phi k x := by
  unfold phi
  positivity

private theorem ratio_limit : Tendsto (fun x : ℝ => x / (1 - Real.exp (-x))) (𝓝[>] 0) (𝓝 1) := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp)
  have h' := h.tendsto_slope_zero_right.neg
  have h'' : Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
    convert h' using 1
    · ext x
      simp [div_eq_mul_inv, mul_sub, sub_mul, smul_eq_mul]
      ring
    · norm_num
  simpa using h''.inv₀ one_ne_zero

private theorem finite_kernel {x : ℝ} (hx : 0 < x) (m : ℕ) :
    theta (m+1) x = ∑ j ∈ range (m+1), ((m.factorial : ℝ)⁻¹ *
      (Nat.stirlingSecond m j) * j.factorial) * x^(m-j) *
      Real.exp (-x)^j * (x / (1 - Real.exp (-x)))^(j+1) := by
  simp only [theta, phi, Nat.add_sub_cancel, tsum_pow_mul_geometric_of_norm_lt_one m (qnorm hx)]
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have e : m+1 = (m-j)+(j+1) := by have := mem_range.mp hj; omega
  rw [e, pow_add, div_pow]
  ring

theorem theta_limit_succ (m : ℕ) :
    Tendsto (theta (m+1)) (𝓝[>] 0) (𝓝 1) := by
  have hidr : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hidr.neg
  have term (j : ℕ) := (((tendsto_const_nhds (x := (m.factorial : ℝ)⁻¹ *
    (Nat.stirlingSecond m j) * j.factorial)).mul (hidr.pow (m-j))).mul (he.pow j)).mul
      (ratio_limit.pow (j+1))
  have hs := tendsto_finsetSum (range (m+1)) fun j _ => term j
  have hzero : ∑ j ∈ range (m+1), (m.factorial : ℝ)⁻¹ * ↑(Nat.stirlingSecond m j) *
      ↑j.factorial * (0:ℝ)^(m-j) * 1^j * 1^(j+1) = 1 := by
    rw [Finset.sum_eq_single m]
    · simp [Nat.stirlingSecond_self, Nat.factorial_ne_zero]
    · intro j hj hne
      have hj' : m - j ≠ 0 := by have := mem_range.mp hj; omega
      simp [hj']
    · simp
  rw [← hzero]
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (finite_kernel hx m).symm

theorem theta_limit (k : ℕ) (hk : 2 ≤ k) : Tendsto (theta k) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact theta_limit_succ m

/-- The positive-frequency Fourier series used in the proofs of Proposition 4.22 and Lemma 4.24. -/
theorem phi_positive_series (k : ℕ) (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) :
    phi k x = ((k-1).factorial : ℝ)⁻¹ * ∑' n : ℕ,
      ((n:ℝ)+1)^(k-1) * Real.exp (-(((n:ℝ)+1)*x)) := by
  have hs := (hasSum_pow_mul_geometric_of_norm_lt_one (k-1) (qnorm hx)).summable
  unfold phi
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow (show k-1 ≠ 0 by omega), zero_mul, zero_add]
  congr 1
  apply tsum_congr
  intro j
  simp only [← Real.exp_nat_mul, Nat.cast_add_one, mul_neg]

/-- Pulling one exponential out of every positive frequency gives the tail estimate. -/
theorem phi_decay (k : ℕ) (hk : 2 ≤ k) {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) :
    phi k x ≤ Real.exp (d-x) * phi k d := by
  have sd := (hasSum_pow_mul_geometric_of_norm_lt_one (k-1) (qnorm hd)).summable
  have sx := (hasSum_pow_mul_geometric_of_norm_lt_one (k-1) (qnorm (hd.trans_le hx))).summable
  unfold phi
  rw [mul_left_comm (Real.exp (d-x))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← tsum_mul_left]
  apply sx.tsum_le_tsum _ (sd.mul_left _)
  intro n
  cases n with
  | zero => simp [show k-1 ≠ 0 by omega]
  | succ n =>
    rw [mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hx)]

/-- A single constant controls all positive arguments of each normalized kernel. -/
theorem theta_bounded (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x > 0, |theta k x| ≤ C := by
  obtain ⟨d, hd, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((theta_limit k hk).eventually_lt_const (by norm_num : (1:ℝ) < 2))
  let B : ℝ := k.factorial * Real.exp d * phi k d
  refine ⟨max 2 B, (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left ..), ?_⟩
  intro x hx
  rw [abs_of_nonneg (show 0 ≤ theta k x from mul_nonneg (pow_nonneg hx.le _) (phi_nonneg k x))]
  by_cases hxd : x < d
  · exact (show theta k x < 2 from hsmall ⟨hx,hxd⟩).le.trans (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    have hfac : 0 < (k.factorial : ℝ) := by positivity
    have hpow := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp x hx.le k)
    calc
      theta k x ≤ (Real.exp x * k.factorial) * (Real.exp (d-x) * phi k d) :=
        mul_le_mul hpow (phi_decay k hk hd (le_of_not_gt hxd)) (phi_nonneg k x) (by positivity)
      _ = B := by
        dsimp [B]
        rw [show Real.exp x * k.factorial * (Real.exp (d-x) * phi k d) =
          k.factorial * (Real.exp x * Real.exp (d-x)) * phi k d by ring, ← Real.exp_add]
        ring_nf

/-- Finite ordered sums in the Fourier expansion, taking the largest variable first. -/
def kernelTrunc (f : ℕ → ℝ → ℝ) (t : ℝ) (N : ℕ) : List ℕ → ℝ
  | [] => 1
  | k :: u => ∑ j ∈ range N, kernelTrunc f t j u * f k (((j:ℝ)+1)*t)

/-- The full ordered sum whose innermost frequencies are encoded by the kernel. -/
def kernelSum (f : ℕ → ℝ → ℝ) (t : ℝ) : List ℕ → ℝ
  | [] => 1
  | k :: u => ∑' j : ℕ, kernelTrunc f t j u * f k (((j:ℝ)+1)*t)

/-- The multiple divisor series evaluated at the imaginary argument i t / (2π). -/
def g (w : List ℕ) (t : ℝ) : ℝ := kernelSum phi t w.reverse

/-- A bound for the absolute value of the normalized kernel at every positive argument. -/
def kernelBound (k : ℕ) : ℝ := if h : 2 ≤ k then (theta_bounded k h).choose else 1

private theorem C_nonneg (k : ℕ) : 0 ≤ kernelBound k := by
  by_cases h : 2 ≤ k
  · simpa [kernelBound, h] using (theta_bounded k h).choose_spec.1
  · simp [kernelBound, h]

private theorem letter (k j : ℕ) (t : ℝ) :
    t^k * phi k (((j:ℝ)+1)*t) =
      theta k (((j:ℝ)+1)*t) * ((j:ℝ)+1)⁻¹^k := by
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  simp only [theta, mul_pow, inv_pow]
  field_simp

private theorem letter_bound (k j : ℕ) (hk : 2 ≤ k) {t : ℝ} (ht : 0 < t) :
    t^k * phi k (((j:ℝ)+1)*t) ≤ kernelBound k * ((j:ℝ)+1)⁻¹^k := by
  rw [letter]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (le_abs_self _).trans
  simpa [kernelBound, hk] using (theta_bounded k hk).choose_spec.2 (((j:ℝ)+1)*t) (by positivity)

private theorem dilate {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hidr : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hidr.const_mul c
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos hc ht

private theorem letter_limit (k j : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun t : ℝ => t^k * phi k (((j:ℝ)+1)*t)) (𝓝[>] 0) (𝓝 (((j:ℝ)+1)⁻¹^k)) := by
  simp_rw [letter]
  simpa [Function.comp_def] using ((theta_limit k hk).comp (dilate (by positivity : 0 < (j:ℝ)+1))).mul_const
    (((j:ℝ)+1)⁻¹^k)

private theorem kernelTrunc_nonneg (w : List ℕ) (t : ℝ) (N : ℕ) : 0 ≤ kernelTrunc phi t N w := by
  induction w generalizing N with
  | nil => simp [kernelTrunc]
  | cons k u ih => exact Finset.sum_nonneg fun j _ => mul_nonneg (ih j) (phi_nonneg ..)

private theorem normalized_trunc (w : List ℕ) (N : ℕ) (t : ℝ) (k : ℕ) :
    t^(k::w).sum * kernelTrunc phi t N (k::w) =
      ∑ j ∈ range N, (t^w.sum * kernelTrunc phi t j w) * (t^k * phi k (((j:ℝ)+1)*t)) := by
  simp only [List.sum_cons, pow_add, kernelTrunc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

private theorem trunc_bound (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) {t : ℝ} (ht : 0 < t)
    (N : ℕ) : t^w.sum * kernelTrunc phi t N w ≤ (w.map kernelBound).prod * truncRev N w := by
  induction w generalizing N with
  | nil => simp [kernelTrunc, truncRev]
  | cons k u ih =>
    obtain ⟨hk, hu⟩ := List.forall_mem_cons.mp hw
    rw [normalized_trunc]
    simp only [List.map_cons, List.prod_cons, truncRev, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hm := mul_le_mul (ih hu j) (letter_bound k j hk ht)
      (mul_nonneg (pow_nonneg ht.le _) (phi_nonneg ..))
      (mul_nonneg (List.prod_nonneg fun a ha => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact C_nonneg i) (truncRev_nonneg u j))
    exact hm.trans_eq (by ring)

private theorem trunc_limit (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) (N : ℕ) :
    Tendsto (fun t : ℝ => t^w.sum * kernelTrunc phi t N w) (𝓝[>] 0) (𝓝 (truncRev N w)) := by
  induction w generalizing N with
  | nil => simp [truncRev, kernelTrunc]
  | cons k u ih =>
    obtain ⟨hk, hu⟩ := List.forall_mem_cons.mp hw
    simp_rw [normalized_trunc]
    exact tendsto_finsetSum _ fun j _ => (ih hu j).mul (letter_limit k j hk)

private theorem summable_kernel (k : ℕ) (u : List ℕ) (hk : 2 ≤ k) (hu : ∀ i ∈ u, 2 ≤ i)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ => kernelTrunc phi t j u * phi k (((j:ℝ)+1)*t)) := by
  let B : ℝ := kernelBound k * (u.map kernelBound).prod
  have hmajor := (summable_admissible k u hk (fun i hi => by have := hu i hi; omega)).mul_left B
  have hscaled : Summable (fun j : ℕ =>
      (t^u.sum * kernelTrunc phi t j u) * (t^k * phi k (((j:ℝ)+1)*t))) := by
    apply Summable.of_nonneg_of_le (fun j => mul_nonneg
      (mul_nonneg (pow_nonneg ht.le _) (kernelTrunc_nonneg ..))
      (mul_nonneg (pow_nonneg ht.le _) (phi_nonneg ..))) _ hmajor
    intro j
    have hm := mul_le_mul (trunc_bound u hu ht j) (letter_bound k j hk ht)
      (mul_nonneg (pow_nonneg ht.le _) (phi_nonneg ..))
      (mul_nonneg (List.prod_nonneg fun a ha => by
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact C_nonneg i) (truncRev_nonneg ..))
    exact hm.trans_eq (by dsimp [B]; ring)
  apply (hscaled.mul_left ((t^u.sum*t^k)⁻¹)).congr
  intro j
  field_simp [ht.ne']

private theorem phi_dilate_decay (k j : ℕ) (hk : 2 ≤ k) {d t : ℝ} (hd : 0 < d) (hdt : d ≤ t) :
    phi k (((j:ℝ)+1)*t) ≤ Real.exp (d-t) * phi k (((j:ℝ)+1)*d) := by
  apply (phi_decay k hk (show 0 < ((j:ℝ)+1)*d by positivity)
    (mul_le_mul_of_nonneg_left hdt (by positivity))).trans
  apply mul_le_mul_of_nonneg_right _ (phi_nonneg ..)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hdt)]

private theorem kernelTrunc_antitone (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) (N : ℕ)
    {d t : ℝ} (hd : 0 < d) (hdt : d ≤ t) : kernelTrunc phi t N w ≤ kernelTrunc phi d N w := by
  induction w generalizing N with
  | nil => rfl
  | cons k u ih =>
    obtain ⟨hk,hu⟩ := List.forall_mem_cons.mp hw
    apply Finset.sum_le_sum
    intro j hj
    have he := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hdt)
    have hp := (phi_dilate_decay k j hk hd hdt).trans
      (mul_le_of_le_one_left (phi_nonneg ..) he)
    exact mul_le_mul (ih hu j) hp (phi_nonneg ..) (kernelTrunc_nonneg ..)

/-- Exponential decay of the entire nonempty multiple divisor series. -/
theorem g_decay (w : List ℕ) (hne : w ≠ []) (hw : ∀ k ∈ w, 2 ≤ k) {d t : ℝ}
    (hd : 0 < d) (hdt : d ≤ t) : g w t ≤ Real.exp (d-t) * g w d := by
  have hall : ∀ k ∈ w.reverse, 2 ≤ k := by simpa using hw
  unfold g
  cases eq : w.reverse with
  | nil => simp_all
  | cons k u =>
    rw [eq] at hall
    obtain ⟨hk,hu⟩ := List.forall_mem_cons.mp hall
    simp only [kernelSum, ← tsum_mul_left]
    apply (summable_kernel k u hk hu (hd.trans_le hdt)).tsum_le_tsum _
      ((summable_kernel k u hk hu hd).mul_left _)
    intro j
    have hm := mul_le_mul (kernelTrunc_antitone u hu j hd hdt) (phi_dilate_decay k j hk hd hdt)
      (phi_nonneg ..) (kernelTrunc_nonneg ..)
    exact hm.trans_eq (by ring)

/-- Dominated convergence in the strict ordered sum, with the corresponding convergent
multiple zeta value furnishing the summable majorant at every depth. -/
theorem g_cusp_limit (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) :
    Tendsto (fun t : ℝ => t^w.sum * g w t) (𝓝[>] 0) (𝓝 (mzv w)) := by
  unfold g mzv
  rw [← List.sum_reverse w]
  have hall : ∀ k ∈ w.reverse, 2 ≤ k := by simpa using hw
  cases eq : w.reverse with
  | nil => simp [kernelSum, mzvRev]
  | cons k u =>
    rw [eq] at hall
    obtain ⟨hk,hu⟩ := List.forall_mem_cons.mp hall
    have hs := (summable_admissible k u hk (fun i hi => by have := hu i hi; omega)).mul_left
      (kernelBound k * (u.map kernelBound).prod)
    have hlim := tendsto_tsum_of_dominated_convergence hs
      (fun j : ℕ => (trunc_limit u hu j).mul (letter_limit k j hk)) (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        intro j
        have ht' : 0 < t := ht
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ht'.le _) (kernelTrunc_nonneg ..))
          (mul_nonneg (pow_nonneg ht'.le _) (phi_nonneg ..)))]
        have hm := mul_le_mul (trunc_bound u hu ht' j) (letter_bound k j hk ht')
          (mul_nonneg (pow_nonneg ht'.le _) (phi_nonneg ..))
          (mul_nonneg (List.prod_nonneg fun a ha => by
            obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact C_nonneg i) (truncRev_nonneg ..))
        exact hm.trans_eq (by ring))
    apply hlim.congr'
    filter_upwards with t
    simp only [List.sum_cons, kernelSum, ← tsum_mul_left, pow_add]
    apply tsum_congr
    intro j
    ring

/-- The real Fourier series is nonnegative on the positive axis. -/
theorem g_nonneg (w : List ℕ) (t : ℝ) : 0 ≤ g w t := by
  unfold g
  cases w.reverse with
  | nil => simp [kernelSum]
  | cons k u => exact tsum_nonneg fun j => mul_nonneg (kernelTrunc_nonneg ..) (phi_nonneg ..)

/-- The estimate (4.17), uniform on the full positive axis, with the MZV itself
as majorant after multiplication by the index-dependent product of kernel bounds. -/
theorem g_bound (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) {t : ℝ} (ht : 0 < t) :
    t^w.sum * g w t ≤ (w.reverse.map kernelBound).prod * mzv w := by
  unfold g mzv
  rw [← List.sum_reverse w]
  have hall : ∀ k ∈ w.reverse, 2 ≤ k := by simpa using hw
  cases eq : w.reverse with
  | nil => simp [kernelSum, mzvRev]
  | cons k u =>
    rw [eq] at hall
    obtain ⟨hk,hu⟩ := List.forall_mem_cons.mp hall
    simp only [kernelSum, mzvRev, List.sum_cons, List.map_cons, List.prod_cons, ← tsum_mul_left]
    apply ((summable_kernel k u hk hu ht).mul_left _).tsum_le_tsum _
      ((summable_admissible k u hk (fun i hi => by have := hu i hi; omega)).mul_left _)
    intro j
    have hm := mul_le_mul (trunc_bound u hu ht j) (letter_bound k j hk ht)
      (mul_nonneg (pow_nonneg ht.le _) (phi_nonneg ..))
      (mul_nonneg (List.prod_nonneg fun a ha => by
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact C_nonneg i) (truncRev_nonneg ..))
    rw [pow_add]
    linarith only [show (t^k*t^u.sum)*(kernelTrunc phi t j u * phi k (((j:ℝ)+1)*t)) =
      t^u.sum * kernelTrunc phi t j u * (t^k * phi k (((j:ℝ)+1)*t)) by ring,
      show (kernelBound k*(u.map kernelBound).prod)*(truncRev j u*((j:ℝ)+1)⁻¹^k) =
      ((u.map kernelBound).prod * truncRev j u) * (kernelBound k * ((j:ℝ)+1)⁻¹^k) by ring, hm]

/-- The Fourier bound makes every strictly lower-weight term disappear at the cusp. -/
theorem g_lower_weight (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) {K : ℕ} (hK : w.sum < K) :
    Tendsto (fun t : ℝ => t^K * g w t) (𝓝[>] 0) (𝓝 0) := by
  have hidr : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (hidr.pow (K-w.sum)).mul_const ((w.reverse.map kernelBound).prod * mzv w)
  rw [zero_pow (show K-w.sum ≠ 0 by omega), zero_mul] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (g_nonneg w t)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have e : (K-w.sum)+w.sum = K := by omega
    conv_lhs => rw [← e, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (g_bound w hw ht) (pow_nonneg (le_of_lt ht) _)

/-- The complex normalization of the top-weight term at τ = iy. -/
theorem leading_fourier_limit (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) :
    Tendsto (fun y : ℝ => (y:ℂ)^w.sum *
      ((-(2 * Real.pi : ℝ) * Complex.I)^w.sum * (g w (2*Real.pi*y) : ℂ)))
      (𝓝[>] 0) (𝓝 ((-Complex.I)^w.sum * (mzv w : ℂ))) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((g_cusp_limit w hw).comp (dilate Real.two_pi_pos))
  apply (h.const_mul ((-Complex.I)^w.sum)).congr
  intro y
  simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
  ring

private theorem lower_fourier_limit (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k) {K : ℕ}
    (hK : w.sum < K) (c : ℂ) :
    Tendsto (fun y : ℝ => (y:ℂ)^K * (c * (g w (2*Real.pi*y) : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  let b : ℝ := 2 * Real.pi
  have hb : (b:ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp ((g_lower_weight w hw hK).comp
    (dilate Real.two_pi_pos))
  have hm := h.const_mul (c/(b:ℂ)^K)
  simp only [Complex.ofReal_zero, mul_zero] at hm
  apply hm.congr
  intro y
  change c/(b:ℂ)^K * (((b*y)^K * g w (b*y) : ℝ) : ℂ) =
    (y:ℂ)^K * (c * (g w (b*y) : ℂ))
  push_cast
  rw [mul_pow]
  field_simp

/-- Lemma 4.24 for a generator after inserting the triangular Fourier expansion (1.33).
The arbitrary coefficients absorb the lower-weight terms' constant normalizations. -/
theorem triangular_cusp_limit (F : ℝ → ℂ) (w : List ℕ) (hw : ∀ k ∈ w, 2 ≤ k)
    (hpos : 0 < w.sum) (lower : Finset (List ℕ)) (c : List ℕ → ℂ)
    (indices : ∀ v ∈ lower, (∀ k ∈ v, 2 ≤ k) ∧ v.sum < w.sum)
    (expansion : ∀ y > 0, F y = (mzv w : ℂ) +
      (-(2 * Real.pi : ℝ) * Complex.I)^w.sum * (g w (2*Real.pi*y) : ℂ) +
      ∑ v ∈ lower, c v * (g v (2*Real.pi*y) : ℂ)) :
    Tendsto (fun y : ℝ => (y:ℂ)^w.sum * F y) (𝓝[>] 0) (𝓝 ((-Complex.I)^w.sum * (mzv w : ℂ))) := by
  have hidr : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc := ((Complex.continuous_ofReal.continuousAt.tendsto.comp hidr).pow w.sum).mul_const (mzv w : ℂ)
  have hl := tendsto_finsetSum lower fun v hv =>
    lower_fourier_limit v (indices v hv).1 (indices v hv).2 (c v)
  have ht := (hc.add (leading_fourier_limit w hw)).add hl
  simp only [Complex.ofReal_zero, zero_pow hpos.ne', zero_mul, zero_add, Finset.sum_const_zero,
    add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [expansion y hy, mul_add, mul_add, Finset.mul_sum]
  rfl

/-- The linearity step in Lemma 4.24 for a fixed weight. -/
theorem cusp_limit_linear {ι : Type*} (S : Finset ι) (K : ℕ) (F : ι → ℝ → ℂ)
    (c a₀ : ι → ℂ) (h : ∀ i ∈ S,
      Tendsto (fun y : ℝ => (y:ℂ)^K * F i y) (𝓝[>] 0) (𝓝 ((-Complex.I)^K * a₀ i))) :
    Tendsto (fun y : ℝ => (y:ℂ)^K * ∑ i ∈ S, c i * F i y) (𝓝[>] 0)
      (𝓝 ((-Complex.I)^K * ∑ i ∈ S, c i * a₀ i)) := by
  have hs := tendsto_finsetSum S fun i hi => (h i hi).const_mul (c i)
  simpa only [Finset.mul_sum, mul_left_comm (c _)] using hs

end
end Thesis.Analytic.Cusp
