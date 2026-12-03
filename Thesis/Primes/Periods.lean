module

public import Thesis.Primes.Congruences
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Count
public import Mathlib.Tactic.Ring

/-! Full-period counts for the exponential congruence in Chapter 5. -/
public section
namespace Thesis.Primes.Periods

/-- The order of 4 modulo an odd `n`, including order one at modulus one. -/
noncomputable def ordFour (n : ℕ) : ℕ := orderOf (4 : ZMod n)

noncomputable def period (n : ℕ) : ℕ := n.lcm (ordFour n)

def rhs (c j : ℕ) := c * (4^j-1)

abbrev solution (n c j : ℕ) : Prop := j ≡ rhs c j [MOD n]

instance (n c : ℕ) : DecidablePred (solution n c) := fun j => by unfold solution; infer_instance

private theorem count_congr (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ k, p k ↔ q k) (n : ℕ) : Nat.count p n = Nat.count q n := by
  simp only [Nat.count_eq_card_filter_range]; congr 1
  apply Finset.filter_congr; intro k _; exact h k

private theorem translated_period (p : ℕ → Prop) [DecidablePred p] (P a : ℕ)
    (hp : ∀ k, p (k+P) ↔ p k) : Nat.count (fun k => p (a+k)) P = Nat.count p P := by
  have h₁ := Nat.count_add p a P
  have h₂ := Nat.count_add' p a P
  have h₃ := count_congr (fun k => p (k+P)) p hp a
  omega

private theorem count_blocks (p : ℕ → Prop) [DecidablePred p] (P blocks : ℕ)
    (hp : ∀ k, p (k+P) ↔ p k) : Nat.count p (P*blocks) = Nat.count p P*blocks := by
  induction blocks with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, Nat.count_add, translated_period p P _ hp, ih, Nat.mul_succ]

private theorem odd_pos {n : ℕ} (hn : Odd n) : 0 < n := by obtain ⟨u,hu⟩ := hn; omega

private theorem four_coprime {n : ℕ} (hn : Odd n) : Nat.Coprime 4 n := by
  exact hn.coprime_two_left.mul_left hn.coprime_two_left

private theorem four_finite {n : ℕ} (hn : Odd n) : IsOfFinOrder (4 : ZMod n) := by
  let : NeZero n := ⟨(odd_pos hn).ne'⟩
  exact ((ZMod.isUnit_iff_coprime 4 n).mpr (four_coprime hn)).isOfFinOrder

private theorem powers_mod {n i j : ℕ} (hn : Odd n) :
    4^i ≡ 4^j [MOD n] ↔ i ≡ j [MOD ordFour n] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa [ordFour] using (four_finite hn).pow_eq_pow_iff_modEq (n := i) (m := j)

private theorem rhs_mod {n i j : ℕ} (hn : Odd n) (c : ℕ) (h : i ≡ j [MOD ordFour n]) :
    rhs c i ≡ rhs c j [MOD n] := by
  have hi : 0 < (4:ℕ)^i := by positivity
  have hj : 0 < (4:ℕ)^j := by positivity
  exact ((powers_mod hn).mpr h).sub_right (by omega) (by omega) |>.mul_left c

private theorem periodic_solution {n : ℕ} (hn : Odd n) (c k : ℕ) :
    solution n c (k + period n) ↔ solution n c k := by
  have h : k+period n ≡ k [MOD period n] := by simp [Nat.ModEq]
  have hx := h.of_dvd (Nat.dvd_lcm_left n (ordFour n))
  have hy := rhs_mod hn c (h.of_dvd (Nat.dvd_lcm_right n (ordFour n)))
  exact ⟨fun hv => hx.symm.trans (hv.trans hy), fun hv => hx.trans (hv.trans hy.symm)⟩

/-- The compatible residue of `j` in one joint period, for fixed `j mod t = r`. -/
private theorem fiber_one_period {n : ℕ} (hn : Odd n) (c r : ℕ) (hr : r < ordFour n) :
    Nat.count (fun j => solution n c j ∧ j % ordFour n = r) (period n) =
      if solution (n.gcd (ordFour n)) c r then 1 else 0 := by
  let t := ordFour n
  let u := n.gcd t
  have hu₁ : u ∣ n := Nat.gcd_dvd_left _ _
  have hu₂ : u ∣ t := Nat.gcd_dvd_right _ _
  have compatible (j : ℕ) (hj : solution n c j) (hrj : j % t = r) : solution u c r := by
    have hm : j ≡ r [MOD t] := hrj.trans (Nat.mod_eq_of_lt hr).symm
    exact (hm.of_dvd hu₂).symm.trans ((hj.of_dvd hu₁).trans ((rhs_mod hn c hm).of_dvd hu₁))
  rw [Nat.count_eq_card_filter_range]
  split_ifs with h
  · let a := Nat.chineseRemainder' h.symm
    have ha := Nat.chineseRemainder'_lt_lcm h.symm (odd_pos hn).ne' (four_finite hn).orderOf_pos.ne'
    apply Finset.card_eq_one.mpr
    refine ⟨a,Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    constructor
    · rintro ⟨hj,hsol,hmod⟩
      have hm : j ≡ r [MOD t] := hmod.trans (Nat.mod_eq_of_lt hr).symm
      exact (Nat.mod_lcm ((hsol.trans (rhs_mod hn c hm)).trans a.prop.1.symm)
        (hm.trans a.prop.2.symm)).eq_of_lt_of_lt hj ha
    · rintro rfl
      exact ⟨ha,a.prop.1.trans (rhs_mod hn c a.prop.2).symm,Eq.trans a.prop.2 (Nat.mod_eq_of_lt hr)⟩
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨_,hsol,hmod⟩ := Finset.mem_filter.mp hj
    exact h (compatible j hsol hmod)

/-- The fiber in the interval of length `nt` consists of `u = gcd(n,t)` lifts
for each compatible residue and is empty for each incompatible residue. -/
theorem interval_fiber {n : ℕ} (hn : Odd n) (c r : ℕ) (hr : r < ordFour n) :
    Nat.count (fun j => solution n c j ∧ j % ordFour n = r) (n * ordFour n) =
      if solution (n.gcd (ordFour n)) c r then n.gcd (ordFour n) else 0 := by
  let t := ordFour n
  let u := n.gcd t
  have ht : t ∣ period n := Nat.dvd_lcm_right _ _
  have hp : ∀ j, (solution n c (j+period n) ∧ (j+period n)%t=r) ↔
      (solution n c j ∧ j%t=r) := by
    intro j
    rw [periodic_solution hn c]
    have hm : j+period n ≡ j [MOD t] := (show j+period n ≡ j [MOD period n] by simp [Nat.ModEq]).of_dvd ht
    rw [show (j+period n)%t = j%t from hm]
  rw [←show period n*u = n*t from Nat.lcm_mul_gcd n t,count_blocks _ _ _ hp,fiber_one_period hn c r hr]
  split_ifs <;> simp [u,t]

private theorem linear_fiber_bijection {n : ℕ} (hn : Odd n) (c r : ℕ) (hr : r < ordFour n) :
    Nat.count (fun s => r + ordFour n * s ≡ rhs c r [MOD n]) n =
      Nat.count (fun j => solution n c j ∧ j % ordFour n = r) (n * ordFour n) := by
  let t := ordFour n
  have ht : 0 < t := (four_finite hn).orderOf_pos
  simp only [Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun s _ => r+t*s)
  · intro s hs
    obtain ⟨hs,linear⟩ := Finset.mem_filter.mp hs
    have hsn := Finset.mem_range.mp hs
    have hrt : r+t*s ≡ r [MOD t] := by simp [Nat.ModEq]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,linear.trans (rhs_mod hn c hrt).symm,?_⟩
    · calc
        r+t*s < t*(s+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
        _ ≤ n*t := by rw [Nat.mul_comm n t]; exact Nat.mul_le_mul_left _ hsn
    · simp [Nat.mod_eq_of_lt hr,t]
  · intro s _ s' _ h
    exact Nat.eq_of_mul_eq_mul_left ht (Nat.add_left_cancel h)
  · intro j hj
    obtain ⟨hj,hsol,hmod⟩ := Finset.mem_filter.mp hj
    have hmod' : j ≡ r [MOD t] := hmod.trans (Nat.mod_eq_of_lt hr).symm
    have hrepr : r+t*(j/t)=j := by rw [←hmod]; exact Nat.mod_add_div _ _
    refine ⟨j/t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul ht).mpr (Finset.mem_range.mp hj)),?_⟩,hrepr⟩
    change r+t*(j/t) ≡ rhs c r [MOD n]
    rw [hrepr]; exact hsol.trans (rhs_mod hn c hmod')

/-- With `j = r + ts`, the original congruence becomes linear in `s`.
There are exactly `u` such `s < n` if and only if `r` solves the reduced congruence. -/
theorem linear_lifts {n : ℕ} (hn : Odd n) (c r : ℕ) (hr : r < ordFour n) :
    Nat.count (fun s => r + ordFour n * s ≡ rhs c r [MOD n]) n =
      if solution (n.gcd (ordFour n)) c r then n.gcd (ordFour n) else 0 :=
  (linear_fiber_bijection hn c r hr).trans (interval_fiber hn c r hr)

/-- Partition `[0,nt)` by `r = j mod t` and sum the `u` lifts over the
solutions `r < t` of the reduced congruence. -/
theorem interval_count_by_lifting {n : ℕ} (hn : Odd n) (c : ℕ) :
    Nat.count (solution n c) (n * ordFour n) =
      Nat.count (solution (n.gcd (ordFour n)) c) (ordFour n) * n.gcd (ordFour n) := by
  let t := ordFour n
  let u := n.gcd t
  have ht := (four_finite hn).orderOf_pos
  let J := (Finset.range (n*t)).filter (solution n c)
  rw [Nat.count_eq_card_filter_range]
  change J.card = _
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.range t) (f := fun j => j%t)
    (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j ht))]
  calc
    _ = ∑ r ∈ Finset.range t, if solution u c r then u else 0 := by
      apply Finset.sum_congr rfl; intro r hr
      have hr' := Finset.mem_range.mp hr
      calc
        _ = Nat.count (fun s => r+t*s ≡ rhs c r [MOD n]) n := by
          simpa [J,Finset.filter_filter,Nat.count_eq_card_filter_range] using (linear_fiber_bijection hn c r hr').symm
        _ = _ := linear_lifts hn c r hr'
    _ = _ := by rw [←Finset.sum_filter]; simp [Nat.count_eq_card_filter_range,t,u]

/-- The number of solutions is exactly `L / n` whenever `L` is a multiple of
the joint period. Multiplying by `n` records exact divisibility as well. -/
theorem count_full_periods (n c L : ℕ) (hn : Odd n) (hL : period n ∣ L) :
    Nat.count (solution n c) L * n = L := by
  induction n using Nat.strongRecOn generalizing L with
  | ind n ih =>
    by_cases h1 : n=1
    · subst n; simp [Nat.count_eq_card_filter_range,solution,Nat.ModEq,Nat.mod_one]
    have hpos := odd_pos hn
    let t := ordFour n
    let u := n.gcd t
    have ht : 0 < t := (four_finite hn).orderOf_pos
    have hφ : t ∣ n.totient := by
      have e : 4^n.totient ≡ 4^0 [MOD n] := by simpa using Nat.ModEq.pow_totient (four_coprime hn)
      exact Nat.modEq_zero_iff_dvd.mp ((powers_mod hn).mp e)
    have hul : u < n := (Nat.gcd_le_right n ht).trans_lt <|
      (Nat.le_of_dvd (Nat.totient_pos.mpr hpos) hφ).trans_lt (Nat.totient_lt n (by omega))
    have hu_dvd : u ∣ n := Nat.gcd_dvd_left _ _
    have hu : Odd u := (hn.coprime_two_left.of_dvd_right hu_dvd).odd_of_left
    have htu : ordFour u ∣ t := by
      have e : 4^t ≡ 4^0 [MOD n] := (powers_mod hn).mpr (by simp [Nat.ModEq,t])
      exact Nat.modEq_zero_iff_dvd.mp ((powers_mod hu).mp (e.of_dvd hu_dvd))
    have hsm := ih u hul t hu (Nat.lcm_dvd (Nat.gcd_dvd_right _ _) htu)
    have hnt : Nat.count (solution n c) (n*t) = t := (interval_count_by_lifting hn c).trans hsm
    have hblocks : Nat.count (solution n c) (period n) * u = t := by
      rw [←count_blocks _ _ _ (periodic_solution hn c),show period n*u = n*t from Nat.lcm_mul_gcd n t]
      exact hnt
    have hmin : Nat.count (solution n c) (period n) * n = period n := by
      apply Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left t hpos)
      calc
        Nat.count (solution n c) (period n) * n * u = n * (Nat.count (solution n c) (period n) * u) := by ring
        _ = n*t := by rw [hblocks]
        _ = period n*u := (Nat.lcm_mul_gcd n t).symm
    obtain ⟨b,rfl⟩ := hL
    rw [count_blocks _ _ _ (periodic_solution hn c)]
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using congrArg (fun x : ℕ => x*b) hmin

/-- Every full period starting at a nonnegative offset has exactly `P_n/n`
solutions. This is `prime-hy-lem:periodic` for nonnegative `c`, the case used
when `c=2^(k₂-1)`. -/
theorem periodic_count (n c start : ℕ) (hn : Odd n) :
    Nat.count (fun k => solution n c (start+k)) (period n) = period n / n := by
  rw [translated_period _ _ _ (periodic_solution hn c)]
  have h := congrArg (fun m : ℕ => m/n) (count_full_periods n c (period n) hn (dvd_refl _))
  simpa [Nat.mul_div_cancel _ (odd_pos hn)] using h

/-- Four as a unit, to interpret the exponent at negative integers. -/
def fourUnit (n : ℕ) (hn : Odd n) : (ZMod n)ˣ := ZMod.unitOfCoprime 4 (four_coprime hn)

def signedSolution (n : ℕ) (hn : Odd n) (c j : ℤ) : Prop :=
  (j : ZMod n) = (c : ZMod n) * (↑(fourUnit n hn ^ j) - 1)

noncomputable instance (n : ℕ) (hn : Odd n) (c : ℤ) : DecidablePred (signedSolution n hn c) :=
  Classical.decPred _

private theorem signed_nat (n c j : ℕ) (hn : Odd n) :
    signedSolution n hn c j ↔ solution n c j := by
  unfold solution
  rw [← ZMod.natCast_eq_natCast_iff]
  have hpos : 1 ≤ (4:ℕ)^j := Nat.one_le_pow j 4 (by decide)
  simp [signedSolution, fourUnit, rhs, Nat.cast_sub hpos]

private theorem signed_congr {n : ℕ} (hn : Odd n) {c d i j : ℤ}
    (hc : (c : ZMod n) = (d : ZMod n)) (hj : i ≡ j [ZMOD period n]) :
    signedSolution n hn c i ↔ signedSolution n hn d j := by
  have hij := (ZMod.intCast_eq_intCast_iff i j n).mpr
    (hj.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left n (ordFour n))))
  have H : orderOf (fourUnit n hn) = ordFour n := by rw [← orderOf_units]; simp [fourUnit,ordFour]
  have he : fourUnit n hn ^ i = fourUnit n hn ^ j := (zpow_eq_zpow_iff_modEq).mpr (by
    rw [H]; exact hj.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right n (ordFour n))))
  simp only [signedSolution,hij,he,hc]

/-- `prime-hy-lem:periodic`, with arbitrary signed coefficient and arbitrary
signed left endpoint. Negative powers are taken in the unit group modulo `n`. -/
theorem periodic_count_int (n : ℕ) (c start : ℤ) (hn : Odd n) :
    Nat.count (fun k : ℕ => signedSolution n hn c (start+k)) (period n) = period n / n := by
  let : NeZero n := ⟨(odd_pos hn).ne'⟩
  let : NeZero (period n) := ⟨(Nat.lcm_pos (odd_pos hn) (four_finite hn).orderOf_pos).ne'⟩
  let b : ℕ := (start : ZMod (period n)).val
  let d : ℕ := (c : ZMod n).val
  have hc : (c : ZMod n) = ((d:ℤ):ZMod n) := by simp [d]
  have hb : start ≡ (b:ℤ) [ZMOD period n] := (ZMod.intCast_eq_intCast_iff ..).mp (by simp [b])
  refine (count_congr _ (fun k => solution n d (b+k)) (fun k => ?_) _).trans (periodic_count n d b hn)
  exact (signed_congr hn hc (hb.add_right k)).trans (by simpa using signed_nat n d (b+k) hn)

/-- An arbitrary prefix contains its expected number, after scaling by `n`,
up to the contribution of one incomplete period. -/
theorem prefix_error (n c start J : ℕ) (hn : Odd n) :
    |(n : ℤ) * (Nat.count (fun k => solution n c (start+k)) J : ℤ) - J| ≤ n * (period n : ℤ) := by
  let P := period n
  let p : ℕ → Prop := fun k => solution n c (start+k)
  let q := J/P
  let r := J%P
  let T := Nat.count (fun k => p (P*q+k)) r
  have hperiod : ∀ k, p (k+P) ↔ p k := fun k => by
    simpa [p,P,Nat.add_assoc] using periodic_solution hn c (start+k)
  have hr : r ≤ P := (Nat.mod_lt _ (Nat.lcm_pos (odd_pos hn) (four_finite hn).orderOf_pos)).le
  have hT : T ≤ P := (Nat.count_le _).trans hr
  have hJ : P*q+r=J := Nat.div_add_mod J P
  have hblocks : Nat.count p P * n = P := by
    rw [translated_period _ _ _ (periodic_solution hn c)]
    exact count_full_periods n c P hn (dvd_refl _)
  have hsplit : Nat.count p J = Nat.count p P * q + T := by
    calc
      Nat.count p J = Nat.count p (P*q+r) := congrArg (Nat.count p) hJ.symm
      _ = _ := by rw [Nat.count_add, count_blocks p P q hperiod]
  have hdelta : n * Nat.count p J = P*q + n*T := by
    rw [hsplit,Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm n (Nat.count p P),hblocks]
  have hp : P ≤ n*P := Nat.le_mul_of_pos_left _ (odd_pos hn)
  have hT' : n*T ≤ n*P := Nat.mul_le_mul_left _ hT
  have hdelta' : (n:ℤ) * Nat.count p J = (P:ℤ)*q + (n:ℤ)*T := by exact_mod_cast hdelta
  have hJ' : (P:ℤ)*q+r=J := by exact_mod_cast hJ
  have hr' : (r:ℤ) ≤ (n:ℤ)*P := by exact_mod_cast hr.trans hp
  have hT'' : (n:ℤ)*T ≤ (n:ℤ)*P := by exact_mod_cast hT'
  change |(n:ℤ) * Nat.count p J - J| ≤ n * (P:ℤ)
  exact abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℤ) (n*T)], by nlinarith⟩

/-- There are `rowLength K i` positive even shifts for the index `k₂ = i+1`. -/
def rowLength (K i : ℕ) := (K-(i+1))/2

/-- The number of admissible pairs `(k₂,h)` with positive even `h` and `k₂+h ≤ K`. -/
def pairCard (K : ℕ) := ∑ i ∈ Finset.range K, rowLength K i

private theorem pairCard_succ (K : ℕ) : pairCard (K+1) = pairCard K + K/2 := by
  unfold pairCard
  rw [Finset.sum_range_succ']
  simp [rowLength]

private theorem pairCard_succ_odd (m : ℕ) : pairCard (2*m+1) = m^2 := by
  induction m with
  | zero => simp [pairCard,rowLength]
  | succ m ih =>
    rw [Nat.mul_succ, show 2*m+2+1 = 2*m+1+1+1 by omega, pairCard_succ, pairCard_succ,ih]
    rw [show (2*m+1)/2=m by omega, show (2*m+1+1)/2=m+1 by omega]; ring

/-- The exact size formula for `𝓘_K`, equation `eq:prime-IK-size`. -/
theorem pairCard_eq (K : ℕ) : pairCard K = (K-1)^2/4 := by
  rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m,rfl⟩
  · cases m with
    | zero => simp [pairCard]
    | succ m =>
      rw [show m.succ+m.succ = 2*m+1+1 by omega, pairCard_succ, pairCard_succ_odd]
      rw [show (2*m+1)/2=m by omega, show 2*m+1+1-1=2*m+1 by omega,
        show (2*m+1)^2=4*(m^2+m)+1 by ring]; omega
  · rw [pairCard_succ_odd,show 2*m+1-1=2*m by omega,show (2*m)^2 = 4*m^2 by ring]; omega

/-- `N_l(K)`, enumerated in rows `k₂ = i+1`, `h = 2(j+1)`. -/
def pairCount (K l : ℕ) := ∑ i ∈ Finset.range K,
  Nat.count (fun j => l ∣ Congruences.gap (i+1) (2*(j+1))) (rowLength K i)

private theorem even_gap {n : ℕ} (hn : Odd n) (i j : ℕ) :
    n ∣ Congruences.gap (i+1) (2*j) ↔ solution n (2^i) j := by
  have hj : j ≤ 4^j-1 := by
    have h₁ := Nat.lt_two_pow_self (n := j)
    have h₂ : 2^j ≤ 4^j := Nat.pow_le_pow_left (by decide) j
    omega
  have hprod : j ≤ rhs (2^i) j := hj.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hpow : (2:ℕ)^(2*j) = 4^j := by rw [pow_mul]; rfl
  have hg : Congruences.gap (i+1) (2*j) = 2*rhs (2^i) j-2*j := by
    rw [Congruences.gap_eq,hpow,pow_succ]; unfold rhs; congr 1; ring
  rw [hg,← Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 hprod)]
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hn.coprime_two_right h, fun h => h.mul_left 2⟩

/-- `prime-hy-lem:equidist` with an explicit error valid for every cutoff. -/
theorem equidistribution_scaled (K l : ℕ) (hl : Odd l) :
    |(l : ℤ)*pairCount K l - pairCard K| ≤ K*((l:ℤ)*period l) := by
  unfold pairCount pairCard
  push_cast
  rw [Finset.mul_sum, ←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range K, (l:ℤ)*period l := by
      apply Finset.sum_le_sum; intro i _
      have h := count_congr _ (fun j => solution l (2^i) (1+j)) (fun j => by
        simpa [Nat.add_comm] using even_gap hl i (j+1)) (rowLength K i)
      rw [h]; exact prefix_error l (2^i) 1 (rowLength K i) hl
    _ = _ := by simp

/-- In the normalization of the thesis, the implied constant can be taken to be
`period l`, independently of the cutoff `K`. -/
theorem equidistribution (K l : ℕ) (hl : Odd l) :
    |(pairCount K l : ℚ) - (pairCard K : ℚ)/l| ≤ (K : ℚ)*period l := by
  have hpos : (0:ℚ) < l := by exact_mod_cast odd_pos hl
  have hs : |(l : ℚ)*pairCount K l - pairCard K| ≤ (K:ℚ)*(l*period l) := by
    exact_mod_cast equidistribution_scaled K l hl
  have hid : (pairCount K l : ℚ) - (pairCard K : ℚ)/l =
      ((l:ℚ)*pairCount K l - pairCard K)/l := by field_simp
  rw [hid, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  linarith only [hs, mul_comm (l:ℚ) (period l), mul_assoc (K:ℚ) (period l) l]

end Thesis.Primes.Periods
