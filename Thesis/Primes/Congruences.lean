module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.Positivity

/-! Congruence counts for the differences in the proof of the mean singular series. -/
public section
namespace Thesis.Primes.Congruences

/-- The positive-prime-pair gap `c_(k+h) - c_k` in Chapter 5. -/
@[expose] def gap (k h : ℕ) : ℕ := 2^k * (2^h-1) - h

theorem gap_eq (k h : ℕ) : gap k h = 2^k * (2^h-1) - h := rfl

/-- The indices counted by the thesis's `ν_l(h)` with cutoff `K`. -/
def indices (K h l : ℕ) : Finset ℕ := (Finset.Ioc 0 (K-h)).filter (fun k => l ∣ gap k h)

private theorem gap_nontruncated (k h : ℕ) : h ≤ 2^k*(2^h-1) := by
  have h₁ := Nat.lt_two_pow_self (n := h)
  have h₂ : 0 < (2:ℕ)^k := by positivity
  exact le_trans (show h ≤ 2^h-1 by omega) (Nat.le_mul_of_pos_left _ h₂)

private theorem gap_mod {k h l : ℕ} (hd : l ∣ gap k h) :
    h ≡ 2^k*(2^h-1) [MOD l] := (Nat.modEq_iff_dvd' (gap_nontruncated k h)).mpr hd

/-- Every solution satisfies `gcd(l,2^h-1) ∣ h`. -/
theorem gcd_dvd_shift {k h l : ℕ} (hd : l ∣ gap k h) : l.gcd (2^h-1) ∣ h := by
  have hm := (gap_mod hd).of_dvd (Nat.gcd_dvd_left l (2^h-1))
  have hp : l.gcd (2^h-1) ∣ 2^k*(2^h-1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  exact Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hp))

/-- All solutions for a fixed `h,l` lie in one residue class modulo the order of
`2 mod (l / gcd(l,2^h-1))`. Modulus one has order one in mathlib. -/
theorem solutions_same_class {k j h l : ℕ} (hl : Odd l) (hs : Squarefree l)
    (hk : l ∣ gap k h) (hj : l ∣ gap j h) :
    k ≡ j [MOD orderOf (2 : ZMod (l / l.gcd (2^h-1)))] := by
  let b := l / l.gcd (2^h-1)
  have hb : b ∣ l := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hodd : Nat.Coprime 2 b := hl.coprime_two_left.of_dvd_right hb
  have hpos : 0 < b := Nat.pos_of_dvd_of_pos hb (by obtain ⟨u,hu⟩ := hl; omega)
  let : NeZero b := ⟨hpos.ne'⟩
  have hfin : IsOfFinOrder (2 : ZMod b) := by
    exact ((ZMod.isUnit_iff_coprime 2 b).mpr hodd).isOfFinOrder
  apply hfin.pow_eq_pow_iff_modEq.mp
  have hc : 2^k ≡ 2^j [MOD b] := Nat.ModEq.cancel_right_of_coprime
    (Nat.coprime_div_gcd_of_squarefree hs) (((gap_mod hk).symm.trans (gap_mod hj)).of_dvd hb)
  simpa using (ZMod.natCast_eq_natCast_iff _ _ b).mpr hc

private theorem count_one_class {s : Finset ℕ} {N r : ℕ} (hmax : ∀ k ∈ s, k ≤ N)
    (hc : ∀ k ∈ s, ∀ j ∈ s, k ≡ j [MOD r]) : s.card ≤ N / r + 1 := by
  have bound : s.card ≤ (Finset.range (N/r+1)).card := by
    apply Finset.card_le_card_of_injOn (fun k => k/r)
    · intro k hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hmax k hk)))
    · intro k hk j hj he
      have hm : k%r=j%r := hc k hk j hj
      have hkd := Nat.div_add_mod k r
      change k/r=j/r at he
      rw [he,hm,Nat.div_add_mod] at hkd
      exact hkd.symm
  simpa using bound

/-- Integer refinement of `prime-hy-lem:Ml`. It applies for all natural shifts
and cutoffs, including the case of an empty interval. -/
theorem count_bound_nat (K h l : ℕ) (hl : Odd l) (hs : Squarefree l) :
    (indices K h l).card ≤
      (if l.gcd (2^h-1) ∣ h then (K-h) / orderOf (2 : ZMod (l / l.gcd (2^h-1))) else 0) +
      (if (indices K h l).Nonempty then 1 else 0) := by
  by_cases hn : (indices K h l).Nonempty
  · obtain ⟨i,hi⟩ := hn
    have hd := gcd_dvd_shift (Finset.mem_filter.mp hi).2
    rw [ite_eq_left hd,ite_eq_left ⟨i,hi⟩]
    apply count_one_class
    · intro k hk; exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2
    · intro k hk j hj
      exact solutions_same_class hl hs (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hj).2
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hz]

/-- The uniform rational bound for `ν_l(h)` as stated in `prime-hy-lem:Ml`. -/
theorem count_bound (K h l : ℕ) (hl : Odd l) (hs : Squarefree l) :
    ((indices K h l).card : ℚ) ≤
      (if l.gcd (2^h-1) ∣ h then ((K-h : ℕ) : ℚ) / (orderOf (2 : ZMod (l / l.gcd (2^h-1))) : ℚ) else 0) +
      (if (indices K h l).Nonempty then 1 else 0) := by
  have hb := count_bound_nat K h l hl hs
  split <;> rename_i hd <;> split <;> rename_i hn <;> simp [hd,hn] at hb ⊢
  · exact (Nat.cast_le.mpr hb).trans (by push_cast; exact add_le_add_left (Nat.cast_div_le (α := ℚ)) 1)
  · exact (Nat.cast_le.mpr hb).trans Nat.cast_div_le
  · exact_mod_cast hb
  · exact_mod_cast hb

end Thesis.Primes.Congruences
