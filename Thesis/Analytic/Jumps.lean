import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Rational jump functions and the indicators of the moving positive lattice cones -/

namespace Thesis.Analytic

open Filter Set
open scoped Topology

noncomputable section

/-- A rational jump function with its actual limit at infinity and jump sizes. -/
structure HasJumps (h : ℚ → ℂ) (b : ℂ) (d : ℚ → ℂ) : Prop where
  atInfinity : Tendsto h atTop (𝓝 b)
  rightLimit (x : ℚ) : Tendsto h (𝓝[>] x) (𝓝 (h x - d x))
  summable : Summable (fun u => ‖d u‖)
  expansion (x : ℚ) : h x = b + ∑' u : ℚ, if x ≤ u then d u else 0

def jumpNorm (b : ℂ) (d : ℚ → ℂ) : ℝ := ‖b‖ + ∑' u, ‖d u‖

/-- The class of rational functions represented by their absolutely summable jumps. -/
def IsJumpFunction (h : ℚ → ℂ) : Prop := ∃ b d, HasJumps h b d

/-- The norm of a rational jump function, using the actual one-sided limits. -/
def jumpFunctionNorm (h : ℚ → ℂ) : ℝ :=
  jumpNorm (limUnder atTop h) (fun x => h x - limUnder (𝓝[>] x) h)

theorem HasJumps.norm_eq {h : ℚ → ℂ} {b : ℂ} {d : ℚ → ℂ} (hh : HasJumps h b d) :
    jumpFunctionNorm h = jumpNorm b d := by
  have he (x : ℚ) : h x - limUnder (𝓝[>] x) h = d x := by
    rw [(hh.rightLimit x).limUnder_eq]
    abel
  rw [jumpFunctionNorm,hh.atInfinity.limUnder_eq,funext he]

def jumpTail (b : ℂ) (d : ℚ → ℂ) (x : ℚ) : ℂ :=
  b + ∑' u : ℚ, if x ≤ u then d u else 0

private theorem indicator_tendsto_right (x u : ℚ) (z : ℂ) :
    Tendsto (fun y : ℚ => if y ≤ u then z else 0) (𝓝[>] x) (𝓝 (if x < u then z else 0)) := by
  by_cases h : x < u
  · simp only [h,ite_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with y hy
    simp [show y ≤ u from le_of_lt hy]
  · simp only [h,ite_false]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [show ¬ y ≤ u from not_le_of_gt ((le_of_not_gt h).trans_lt hy)]

/-- Absolute summability alone produces the prescribed actual jumps and constant at infinity. -/
theorem jumpTail_hasJumps {d : ℚ → ℂ} (b : ℂ) (hd : Summable (fun u => ‖d u‖)) :
    HasJumps (jumpTail b d) b d := by
  have hb : ∀ (x u : ℚ), ‖if x ≤ u then d u else 0‖ ≤ ‖d u‖ := by
    intro x u; split_ifs <;> simp
  constructor
  · have h0 : Tendsto (fun y : ℚ => ∑' u : ℚ, if y ≤ u then d u else 0) atTop (𝓝 (∑' _ : ℚ, (0 : ℂ))) := by
      apply tendsto_tsum_of_dominated_convergence hd _ (Eventually.of_forall hb)
      intro u
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop u] with y hy
      simp [not_le_of_gt hy]
    change Tendsto (fun y : ℚ => b + ∑' u : ℚ, if y ≤ u then d u else 0) atTop (𝓝 b)
    simpa using h0.const_add b
  · intro x
    have h0 : Tendsto (fun y : ℚ => ∑' u : ℚ, if y ≤ u then d u else 0) (𝓝[>] x)
        (𝓝 (∑' u : ℚ, if x < u then d u else 0)) :=
      tendsto_tsum_of_dominated_convergence hd (fun u => indicator_tendsto_right x u (d u))
        (Eventually.of_forall hb)
    have hs : Summable (fun u : ℚ => if x ≤ u then d u else 0) := hd.of_norm_bounded (hb x)
    have ht := hs.tsum_eq_add_tsum_ite x
    have he : (fun u : ℚ => if u = x then 0 else if x ≤ u then d u else 0) =
        (fun u => if x < u then d u else 0) := by
      funext u
      rcases lt_trichotomy x u with h | rfl | h <;> simp [*,ne_of_gt,ne_of_lt,le_of_lt,not_lt_of_ge,not_le_of_gt]
    rw [he] at ht
    simp only [le_refl,ite_true] at ht
    have hval : jumpTail b d x - d x = b + ∑' u : ℚ, if x < u then d u else 0 := by
      rw [jumpTail,ht]
      abel
    rw [hval]
    exact h0.const_add b
  · exact hd
  · intro x; rfl

theorem HasJumps.pointwise_bound {h : ℚ → ℂ} {b : ℂ} {d : ℚ → ℂ} (hh : HasJumps h b d)
    (x : ℚ) : ‖h x‖ ≤ jumpNorm b d := by
  rw [hh.expansion, jumpNorm]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply tsum_of_norm_bounded hh.summable.hasSum
  intro u; split_ifs <;> simp

set_option maxHeartbeats 800000 in
/-- An absolutely norm-summable family of jump functions sums uniformly. Its
limit and jumps are the sums of the original constants and jumps. -/
theorem hasJumps_tsum {ι : Type*} {h : ι → ℚ → ℂ} {b : ι → ℂ} {d : ι → ℚ → ℂ}
    (hh : ∀ i, HasJumps (h i) (b i) (d i)) (hs : Summable fun i => jumpNorm (b i) (d i)) :
    HasJumps (fun x => ∑' i, h i x) (∑' i, b i) (fun x => ∑' i, d i x) ∧
    jumpNorm (∑' i, b i) (fun x => ∑' i, d i x) ≤ ∑' i, jumpNorm (b i) (d i) ∧
    TendstoUniformlyOn (fun (t : Finset ι) x => ∑ i ∈ t, h i x) (fun x => ∑' i, h i x) atTop univ ∧
    ∀ x : ℚ, Tendsto (fun y => ∑' i, h i y) (𝓝[>] x) (𝓝 (∑' i, (h i x - d i x))) := by
  have hD (i : ι) := (hh i).summable
  have hB : Summable (fun i => ‖b i‖) := Summable.of_nonneg_of_le (fun i => norm_nonneg (b i))
    (fun i => le_add_of_nonneg_right (tsum_nonneg (fun u => norm_nonneg (d i u)))) hs
  have hDS : Summable (fun i => ∑' u, ‖d i u‖) := Summable.of_nonneg_of_le
    (fun i => tsum_nonneg fun u => norm_nonneg (d i u))
    (fun i => le_add_of_nonneg_left (norm_nonneg (b i))) hs
  have hP : Summable (fun p : ι × ℚ => ‖d p.1 p.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨hD,hDS⟩
  have hQ : Summable (fun p : ℚ × ι => ‖d p.2 p.1‖) := hP.comp_injective (Equiv.prodComm ℚ ι).injective
  have hdBound (x : ℚ) : ‖∑' i, d i x‖ ≤ ∑' i, ‖d i x‖ :=
    norm_tsum_le_tsum_norm (hQ.prod_factor x)
  have hsumD : Summable (fun x => ‖∑' i,d i x‖) := Summable.of_nonneg_of_le (fun x => norm_nonneg (∑' i,d i x)) hdBound hQ.prod
  have he : (fun x => ∑' i, h i x) = jumpTail (∑' i, b i) (fun x => ∑' i,d i x) := by
    funext x
    have hterm : Summable (fun p : ι × ℚ => if x ≤ p.2 then d p.1 p.2 else 0) := by
      apply hP.of_norm_bounded
      intro p; split_ifs <;> simp
    have hsum := hB.of_norm.tsum_add hterm.prod
    simp_rw [(hh _).expansion]
    rw [hsum]
    change _ = (∑' i,b i) + _
    congr 1
    calc
      _ = ∑' u : ℚ, ∑' i, if x ≤ u then d i u else 0 := (Summable.tsum_comm (f := fun i u => if x ≤ u then d i u else 0) hterm).symm
      _ = _ := by apply tsum_congr; intro u; split_ifs <;> simp [*]
  have hnew := jumpTail_hasJumps (∑' i,b i) hsumD
  rw [← he] at hnew
  refine ⟨hnew, ?_,tendstoUniformlyOn_tsum hs (fun i x _ => (hh i).pointwise_bound x),?_⟩
  · have hdle := hsumD.tsum_le_tsum hdBound hQ.prod
    have swap := Summable.tsum_comm (f := fun i u => ‖d i u‖) hP
    change _ ≤ ∑' i, (‖b i‖ + ∑' u, ‖d i u‖)
    rw [hB.tsum_add hDS]
    exact add_le_add (norm_tsum_le_tsum_norm hB) (hdle.trans_eq swap)
  · intro x
    have hx : Summable (fun i => h i x) := hs.of_norm_bounded (fun i => (hh i).pointwise_bound x)
    rw [hx.tsum_sub (hQ.prod_factor x).of_norm]
    exact hnew.rightLimit x

/-- Membership in the rotating rational cone, with the left-hand endpoint included for m>0. -/
def movingCone (x : ℚ) (m n : ℤ) : Prop :=
  n + x*m < 0 ∨ (n+x*m=0 ∧ 0<m)

/-- The cone obtained as the right-hand limit at x. -/
def movingConeRight (x : ℚ) (m n : ℤ) : Prop :=
  n + x*m < 0 ∨ (n+x*m=0 ∧ m<0)


instance (x : ℚ) (m n : ℤ) : Decidable (movingCone x m n) := inferInstanceAs (Decidable (_ ∨ _))
instance (x : ℚ) (m n : ℤ) : Decidable (movingConeRight x m n) := inferInstanceAs (Decidable (_ ∨ _))

def coneIndicator (x : ℚ) (m n : ℤ) : ℂ := if movingCone x m n then 1 else 0

def boundarySlope (m n : ℤ) : ℚ := -(n:ℚ)/(m:ℚ)

theorem movingCone_formula (x : ℚ) (m n : ℤ) :
    movingCone x m n ↔ (0<m ∧ x ≤ boundarySlope m n) ∨
      (m<0 ∧ boundarySlope m n < x) ∨ (m=0 ∧ n<0) := by
  rcases lt_trichotomy 0 m with h | h | h
  · have hp : 0 < (m:ℚ) := by exact_mod_cast h
    simp only [movingCone,boundarySlope,h,not_lt_of_ge h.le,h.ne',false_and,true_and,
      or_false,and_true,le_div_iff₀ hp]
    constructor
    · rintro (h' | h') <;> linarith
    · intro h'; rcases lt_or_eq_of_le h' with h' | h' <;> [left; right] <;> linarith
  · subst m; simp [movingCone]
  · have hp : (m:ℚ) < 0 := by exact_mod_cast h
    simp only [movingCone,boundarySlope,h,not_lt_of_ge h.le,h.ne,false_and,true_and,
      or_false,false_or,and_false,div_lt_iff_of_neg hp]
    constructor <;> intro h' <;> linarith

def coneBase (m n : ℤ) : ℂ := if m<0 ∨ (m=0 ∧ n<0) then 1 else 0

def coneJump (m n : ℤ) : ℚ → ℂ :=
  Pi.single (boundarySlope m n) (if 0<m then 1 else if m<0 then -1 else 0)

private lemma tail_single (r x : ℚ) (v : ℂ) :
    (∑' u : ℚ, if x ≤ u then Pi.single r v u else 0) = if x ≤ r then v else 0 := by
  rw [tsum_eq_single r]
  · simp
  · intro u hu
    simp [Pi.single_eq_of_ne hu]

theorem coneIndicator_tail (m n : ℤ) :
    (fun x => coneIndicator x m n) = jumpTail (coneBase m n) (coneJump m n) := by
  funext x
  rw [jumpTail,coneJump,tail_single,coneIndicator]
  simp_rw [movingCone_formula]
  rcases lt_trichotomy 0 m with h | h | h
  · simp [coneBase,h,h.ne',not_lt_of_ge h.le]
  · subst m; simp [coneBase]
  · by_cases hx : x ≤ boundarySlope m n
    · simp [coneBase,h,h.ne,not_lt_of_ge h.le,hx,not_lt_of_ge hx]
    · simp [coneBase,h,h.ne,not_lt_of_ge h.le,hx,lt_of_not_ge hx]

theorem coneIndicator_hasJumps (m n : ℤ) :
    HasJumps (fun x => coneIndicator x m n) (coneBase m n) (coneJump m n) := by
  rw [coneIndicator_tail]
  apply jumpTail_hasJumps
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset (Set.finite_singleton (boundarySlope m n))
  intro u hu
  by_contra h
  exact hu (by simp [coneJump,Pi.single_eq_of_ne (show u ≠ boundarySlope m n from h)])

theorem coneIndicator_norm (m n : ℤ) : jumpNorm (coneBase m n) (coneJump m n) ≤ 2 := by
  rw [jumpNorm,tsum_eq_single (boundarySlope m n)]
  · rcases lt_trichotomy 0 m with h | h | h
    · simp [coneBase,coneJump,h,h.ne',not_lt_of_ge h.le]
    · subst m; by_cases hn : n<0 <;> simp [coneBase,coneJump,hn]
    · norm_num [coneBase,coneJump,h,h.ne,not_lt_of_ge h.le]
  · intro u hu; simp [coneJump,Pi.single_eq_of_ne hu]

theorem coneIndicator_right (x : ℚ) (m n : ℤ) :
    Tendsto (fun y => coneIndicator y m n) (𝓝[>] x) (𝓝 (if movingConeRight x m n then (1:ℂ) else 0)) := by
  have h := (coneIndicator_hasJumps m n).rightLimit x
  convert h using 2
  unfold movingConeRight coneIndicator coneJump
  by_cases hz : (n:ℚ) + x*m = 0
  · rcases eq_or_ne m 0 with rfl | hm
    · simp_all [movingCone]
    · have hr : x = boundarySlope m n := (eq_div_iff (by exact_mod_cast hm)).mpr (by linarith)
      rw [hr,Pi.single_eq_same]
      rw [← hr]
      rcases lt_or_gt_of_ne hm with h | h <;> simp [movingCone,hz,h,not_lt_of_ge h.le]
  · have hbase : ¬ 0 < m ∧ ¬ m < 0 ∨ x ≠ boundarySlope m n := by
      by_cases hm : m=0
      · simp [hm]
      · right
        intro e
        have := (eq_div_iff (by exact_mod_cast hm)).mp e
        exact hz (by linarith)
    rcases hbase with hh | hh
    · simp [movingCone,hz,hh.1,hh.2]
    · simp [movingCone,hz,Pi.single_eq_of_ne hh]

/-- The indicator is in the rational jump algebra, has norm at most two,
and has the two one-sided limits stated in the moving-cone lemma. -/
theorem movingCone_indicators (m n : ℤ) :
    IsJumpFunction (fun x => coneIndicator x m n) ∧
    jumpFunctionNorm (fun x => coneIndicator x m n) ≤ 2 ∧
    (∀ x : ℚ, Tendsto (fun y => coneIndicator y m n) (𝓝[>] x)
      (𝓝 (if movingConeRight x m n then (1:ℂ) else 0))) ∧
    Tendsto (fun y => coneIndicator y m n) atTop (𝓝 (if m<0 ∨ (m=0 ∧ n<0) then (1:ℂ) else 0)) := by
  have h := coneIndicator_hasJumps m n
  exact ⟨⟨_,_,h⟩,h.norm_eq ▸ coneIndicator_norm m n,fun x => coneIndicator_right x m n,h.atInfinity⟩

private abbrev JumpIndex := Unit ⊕ ℚ
private def coefficient (b : ℂ) (d : ℚ → ℂ) : JumpIndex → ℂ := Sum.elim (fun _ => b) d
private def atom (i : JumpIndex) (z : ℂ) (x : ℚ) : ℂ :=
  i.elim (fun _ => z) (fun r => if x ≤ r then z else 0)
private def atomBase (i : JumpIndex) (z : ℂ) : ℂ := i.elim (fun _ => z) (fun _ => 0)
private def atomJump (i : JumpIndex) (z : ℂ) : ℚ → ℂ :=
  i.elim (fun _ => 0) (fun r => Pi.single r z)

private theorem atom_hasJumps (i : JumpIndex) (z : ℂ) :
    HasJumps (atom i z) (atomBase i z) (atomJump i z) := by
  cases i with
  | inl u =>
    have eq : jumpTail z 0 = atom (.inl u) z := by funext x; simp [atom,jumpTail]
    exact eq ▸ jumpTail_hasJumps (d := (0 : ℚ → ℂ)) z (by simp)
  | inr r =>
    have hs : Summable (fun u => ‖(Pi.single r z : ℚ → ℂ) u‖) := by
      apply summable_of_hasFiniteSupport
      apply (Set.finite_singleton r).subset
      intro x hx
      by_contra h
      exact hx (by simp [Pi.single_eq_of_ne (show x ≠ r from h)])
    have he : jumpTail 0 (Pi.single r z) = atom (.inr r) z := by
      funext x; rw [jumpTail,tail_single]; simp [atom]
    simpa [he,atomBase,atomJump] using jumpTail_hasJumps 0 hs

private theorem atom_norm (i : JumpIndex) (z : ℂ) : jumpNorm (atomBase i z) (atomJump i z) = ‖z‖ := by
  cases i with
  | inl _ => simp [jumpNorm,atomBase,atomJump]
  | inr r =>
    simp only [jumpNorm,atomBase,atomJump,Sum.elim_inr,norm_zero,zero_add]
    rw [tsum_eq_single r]
    · simp
    · intro u hu; simp [Pi.single_eq_of_ne hu]

private theorem coefficient_sum {b : ℂ} {d : ℚ → ℂ} (hd : Summable fun u => ‖d u‖) :
    HasSum (fun i => ‖coefficient b d i‖) (jumpNorm b d) := by
  apply HasSum.sum
  · change HasSum (fun _ : Unit => ‖b‖) ‖b‖
    simp
  · exact hd.hasSum

private theorem atom_sum {h : ℚ → ℂ} {b : ℂ} {d : ℚ → ℂ} (hh : HasJumps h b d) (x : ℚ) :
    HasSum (fun i => atom i (coefficient b d i) x) (h x) := by
  rw [hh.expansion]
  apply HasSum.sum
  · change HasSum (fun _ : Unit => b) b
    simp
  · exact (hh.summable.of_norm_bounded (fun u => by split_ifs <;> simp) :
      Summable (fun u => if x ≤ u then d u else 0)).hasSum

private def minIndex : JumpIndex → JumpIndex → JumpIndex
  | .inl _, j => j
  | i, .inl _ => i
  | .inr u, .inr v => .inr (min u v)

private theorem atom_mul (i j : JumpIndex) (z w : ℂ) (x : ℚ) :
    atom i z x * atom j w x = atom (minIndex i j) (z*w) x := by
  cases i <;> cases j <;> simp [atom,minIndex,le_min_iff]
  split_ifs <;> simp_all

private theorem atom_norm_le (i : JumpIndex) (z : ℂ) (x : ℚ) : ‖atom i z x‖ ≤ ‖z‖ := by
  simpa [atom_norm] using (atom_hasJumps i z).pointwise_bound x

set_option maxHeartbeats 800000 in
/-- Multiplication groups each ordered pair of jumps by its smaller cut. -/
theorem jumpFunctions_mul {f g : ℚ → ℂ} (hf : IsJumpFunction f) (hg : IsJumpFunction g) :
    IsJumpFunction (f*g) ∧ jumpFunctionNorm (f*g) ≤ jumpFunctionNorm f * jumpFunctionNorm g := by
  obtain ⟨b,d,hd⟩ := hf
  obtain ⟨c,e,he⟩ := hg
  let v := coefficient b d
  let w := coefficient c e
  let a := fun p : JumpIndex × JumpIndex => v p.1 * w p.2
  let u := fun p : JumpIndex × JumpIndex => minIndex p.1 p.2
  have hv := coefficient_sum (b := b) hd.summable
  have hw := coefficient_sum (b := c) he.summable
  have hp : Summable (fun p : JumpIndex × JumpIndex => ‖v p.1‖ * ‖w p.2‖) :=
    hv.summable.mul_of_nonneg hw.summable (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hnorm (p : JumpIndex × JumpIndex) : jumpNorm (atomBase (u p) (a p)) (atomJump (u p) (a p)) =
      ‖v p.1‖ * ‖w p.2‖ := by rw [atom_norm,norm_mul]
  obtain ⟨h,hn,_,_⟩ := hasJumps_tsum (fun p => atom_hasJumps (u p) (a p))
    (hp.congr (fun p => (hnorm p).symm))
  have hfg : (fun x => ∑' p, atom (u p) (a p) x) = f*g := by
    funext x
    show _ = f x * g x
    rw [← (atom_sum hd x).tsum_eq, ← (atom_sum he x).tsum_eq]
    have h₁ : Summable (fun i => ‖atom i (v i) x‖) := Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun i => atom_norm_le i (v i) x) hv.summable
    have h₂ : Summable (fun i => ‖atom i (w i) x‖) := Summable.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun i => atom_norm_le i (w i) x) hw.summable
    rw [tsum_mul_tsum_of_summable_norm h₁ h₂]
    exact tsum_congr (fun p => (atom_mul p.1 p.2 (v p.1) (w p.2) x).symm)
  rw [hfg] at h
  refine ⟨⟨_,_,h⟩,?_⟩
  rw [h.norm_eq,hd.norm_eq,he.norm_eq]
  apply hn.trans_eq
  simp_rw [hnorm]
  rw [← hv.summable.tsum_mul_tsum hw.summable hp,hv.tsum_eq,hw.tsum_eq]

/-- Addition adds the two constant terms and the jumps at every rational cut. -/
theorem jumpFunctions_add {f g : ℚ → ℂ} (hf : IsJumpFunction f) (hg : IsJumpFunction g) :
    IsJumpFunction (f+g) ∧ jumpFunctionNorm (f+g) ≤ jumpFunctionNorm f + jumpFunctionNorm g := by
  obtain ⟨b,d,hd⟩ := hf
  obtain ⟨c,e,he⟩ := hg
  have hs : Summable (fun u => ‖d u + e u‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun u => norm_add_le _ _) (hd.summable.add he.summable)
  have eq : f+g = jumpTail (b+c) (d+e) := by
    funext x
    change f x + g x = _
    rw [hd.expansion,he.expansion,jumpTail]
    have hds : Summable (fun u => if x≤u then d u else 0) := hd.summable.of_norm_bounded (by intro u; split_ifs <;> simp)
    have hes : Summable (fun u => if x≤u then e u else 0) := he.summable.of_norm_bounded (by intro u; split_ifs <;> simp)
    have hterm (u : ℚ) : (if x≤u then (d+e) u else 0) = (if x≤u then d u else 0) + (if x≤u then e u else 0) := by
      split_ifs <;> simp
    simp_rw [hterm]
    rw [hds.tsum_add hes]
    abel
  have h := jumpTail_hasJumps (b+c) hs
  change HasJumps (jumpTail (b+c) (d+e)) (b+c) (d+e) at h
  rw [← eq] at h
  refine ⟨⟨_,_,h⟩,?_⟩
  rw [h.norm_eq,hd.norm_eq,he.norm_eq]
  have hnorm := hs.tsum_le_tsum (fun u => norm_add_le (d u) (e u)) (hd.summable.add he.summable)
  rw [hd.summable.tsum_add he.summable] at hnorm
  simp only [jumpNorm,Pi.add_apply]
  linarith [norm_add_le b c]

/-- Closure and uniform convergence phrased only in terms of the given functions,
with the two limits on the right expressed as actual limits of the summands. -/
theorem jumpFunctions_tsum {ι : Type*} (h : ι → ℚ → ℂ) (hm : ∀ i, IsJumpFunction (h i))
    (hs : Summable (fun i => jumpFunctionNorm (h i))) :
    IsJumpFunction (fun x => ∑' i, h i x) ∧
    jumpFunctionNorm (fun x => ∑' i, h i x) ≤ ∑' i, jumpFunctionNorm (h i) ∧
    TendstoUniformlyOn (fun (t : Finset ι) x => ∑ i ∈ t, h i x) (fun x => ∑' i, h i x) atTop univ ∧
    Tendsto (fun x => ∑' i, h i x) atTop (𝓝 (∑' i, limUnder atTop (h i))) ∧
    ∀ x : ℚ, Tendsto (fun y => ∑' i, h i y) (𝓝[>] x) (𝓝 (∑' i, limUnder (𝓝[>] x) (h i))) := by
  choose b d hd using hm
  have hn (i : ι) := (hd i).norm_eq
  simp_rw [hn] at hs ⊢
  obtain ⟨hnew,hle,hu,hr⟩ := hasJumps_tsum hd hs
  refine ⟨⟨_,_,hnew⟩,hnew.norm_eq ▸ hle,hu,?_,?_⟩
  · simpa only [(hd _).atInfinity.limUnder_eq] using hnew.atInfinity
  · intro x
    simpa only [((hd _).rightLimit x).limUnder_eq] using hr x

end
end Thesis.Analytic
