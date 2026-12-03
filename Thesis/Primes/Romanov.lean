module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.FieldTheory.Finite.Basic

/-! The Euler product and Romanov comparison in Lemma 5.13. -/
public section
noncomputable section
namespace Thesis.Primes.Romanov

abbrev OddPrime := {p : ℕ // p.Prime ∧ 2 < p}
abbrev Factors := Finset OddPrime

/-- The odd square-free integer represented by a set of distinct odd primes. -/
def number (s : Factors) : ℕ := ∏ p ∈ s, p.val

private theorem primeFactors_number (s : Factors) :
    (number s).primeFactors = s.image Subtype.val := by
  have h : number s = ∏ p ∈ s.image Subtype.val, p := by
    rw [Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]; rfl
  rw [h,Nat.primeFactors_prod]
  intro p hp
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
  exact q.prop.1

private theorem number_injective : Function.Injective number := by
  intro s t h
  have he := congrArg Nat.primeFactors h
  simp only [primeFactors_number] at he
  exact Finset.image_injective Subtype.val_injective he

private theorem squarefree_number (s : Factors) : Squarefree (number s) := by
  convert Nat.squarefree_prod_primeFactors (number s) using 1
  rw [primeFactors_number,Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
  rfl

private theorem odd_number (s : Factors) : Odd (number s) := by
  induction s using Finset.induction_on with
  | empty => simp [number]
  | insert p s hp ih =>
    rw [number,Finset.prod_insert hp]
    exact (p.prop.1.odd_of_ne_two (by have h := p.prop.2; omega)).mul ih

private theorem number_pos (s : Factors) : 0 < number s := (squarefree_number s).ne_zero.bot_lt

def order (n : ℕ) : ℕ := orderOf (2 : ZMod n)

private theorem order_pos {n : ℕ} (h : Odd n) : 0 < order n := by
  let : NeZero n := ⟨fun e => by simp [e] at h⟩
  exact ((ZMod.isUnit_iff_coprime 2 n).mpr h.coprime_two_left).isOfFinOrder.orderOf_pos

/-- Restriction from modulus `mn` to modulus `n` divides the order. -/
theorem order_dvd {n k : ℕ} (h : n ∣ k) : order n ∣ order k := by
  let f := ZMod.castHom h (ZMod n)
  have e : (2 : ZMod n) = f (2 : ZMod k) := (map_ofNat f 2).symm
  unfold order
  rw [e]
  exact orderOf_map_dvd _ _

def localB (p : OddPrime) : ℝ := 2 / ((p.val:ℝ) - 2)
def localWeight (p : OddPrime) : ℝ := 2 / ((p.val:ℝ) * ((p.val:ℝ) - 2))
def b (s : Factors) : ℝ := ∏ p ∈ s, localB p
def alpha (s : Factors) : ℝ := ∏ p ∈ s, 1 / ((p.val:ℝ) - 2)
def weight (s : Factors) : ℝ := ∏ p ∈ s, localWeight p

private theorem prime_gt (p : OddPrime) : (2:ℝ) < p.val := by exact_mod_cast p.prop.2
private theorem local_nonneg (p : OddPrime) : 0 ≤ localWeight p := by have h := prime_gt p; unfold localWeight; positivity

theorem weight_eq (s : Factors) : weight s = b s / number s := by
  rw [weight,b,number,Nat.cast_prod,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl; intro p _
  unfold localWeight localB
  rw [div_div, mul_comm]

/-- The prime corrections are summable by comparison with six times the inverse square series. -/
theorem local_summable : Summable localWeight := by
  have h := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 6).comp_injective
    (show Function.Injective (Subtype.val : OddPrime → ℕ) from Subtype.val_injective)
  apply Summable.of_nonneg_of_le local_nonneg _ h
  intro p
  have h₃ : (3:ℝ) ≤ p.val := by exact_mod_cast p.prop.2
  change 2 / ((p.val:ℝ) * ((p.val:ℝ)-2)) ≤ 6 * (1 / (p.val:ℝ)^2)
  rw [mul_one_div,div_le_div_iff₀ (mul_pos (by positivity) (by linarith)) (by positivity)]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ p.val by positivity) (sub_nonneg.mpr h₃)]

theorem weight_summable : Summable weight := summable_finsetProd_of_summable_nonneg local_nonneg local_summable

/-- The Euler product for the first factor in the comparison, with convergence in `HasProd`. -/
theorem euler_product : HasProd (fun p : OddPrime => 1+localWeight p) (∑' s : Factors, b s / number s) := by
  simp_rw [←weight_eq]
  exact hasProd_one_add_of_hasSum_prod weight_summable.hasSum

/-- Divisors of a square-free integer correspond to subsets of its prime factors. -/
theorem alpha_divisor_sum (s : Factors) : alpha s = (∑ m ∈ s.powerset, b m) / number s := by
  rw [show (∑ m ∈ s.powerset, b m) = ∏ p ∈ s, (1 + localB p) from (Finset.prod_one_add s).symm]
  rw [alpha,number,Nat.cast_prod,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl; intro p _
  have h := prime_gt p
  unfold localB
  field_simp
  ring

/-- The arithmetic term in the cited classical Romanov lemma, extended
by zero at even integers. -/
def classicalTerm (n : ℕ) : ℝ :=
  if Odd n then (ArithmeticFunction.moebius n : ℝ)^2 / ((n:ℝ)*order n) else 0

private def classicalFactors (s : Factors) : ℝ := 1 / ((number s:ℝ)*order (number s))

private theorem classicalFactors_eq (s : Factors) : classicalTerm (number s) = classicalFactors s := by
  rw [classicalTerm,ite_eq_left (odd_number _),←Int.cast_pow,ArithmeticFunction.moebius_sq_eq_one_of_squarefree (squarefree_number s)]
  simp [classicalFactors]

private def pairTerm (q : Factors × Factors) := weight q.1 * classicalFactors q.2

private theorem weight_nonneg (s : Factors) : 0 ≤ weight s := Finset.prod_nonneg fun p _ => local_nonneg p
private theorem pair_nonneg (q : Factors × Factors) : 0 ≤ pairTerm q :=
  mul_nonneg (weight_nonneg _) (by unfold classicalFactors; positivity)

private theorem order_comparison (s m : Factors) (hm : m ⊆ s) :
    b m / number s / order (number s) ≤ pairTerm (m,s \ m) := by
  have hmn : number (s \ m) * number m = number s := Finset.prod_sdiff hm
  have hd : number (s \ m) ∣ number s := ⟨_,hmn.symm⟩
  have horder : order (number (s \ m)) ≤ order (number s) :=
    Nat.le_of_dvd (order_pos (odd_number _)) (order_dvd hd)
  have hpos : (0:ℝ) < order (number (s \ m)) := by exact_mod_cast order_pos (odd_number (s \ m))
  have hnum : (0:ℝ) < number (s \ m) := by exact_mod_cast number_pos (s \ m)
  calc
    _ = weight m * (1 / ((number (s \ m):ℝ) * order (number s))) := by
      rw [weight_eq,←hmn,Nat.cast_mul]
      simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
      apply one_div_le_one_div_of_le (mul_pos hnum hpos)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast horder) hnum.le

private theorem row_bound (s : Factors) :
    alpha s / order (number s) ≤ ∑ m ∈ s.powerset, pairTerm (m,s \ m) := by
  rw [alpha_divisor_sum,Finset.sum_div,Finset.sum_div]
  exact Finset.sum_le_sum fun m hm => order_comparison s m (Finset.mem_powerset.mp hm)

private abbrev Split := (s : Factors) × {m // m ∈ s.powerset}
private def splitPair (x : Split) : Factors × Factors := (x.2.val,x.1 \ x.2.val)

private theorem splitPair_injective : Function.Injective splitPair := by
  rintro ⟨s,⟨m,hm⟩⟩ ⟨s',⟨m',hm'⟩⟩ h
  have he : m=m' := congrArg Prod.fst h
  subst m'
  have hd : s \ m = s' \ m := congrArg Prod.snd h
  have hs : s=s' := by
    calc
      s = m ∪ (s \ m) := (Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hm)).symm
      _ = m ∪ (s' \ m) := by rw [hd]
      _ = s' := Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hm')
  subst s'; rfl

/-- Romanov's classical lemma is the sole convergence input. The original
reindexing by coprime square-free factors is the injective map
`(s,m) ↦ (m,s ∖ m)`, and omitting disjointness bounds its sum by the product. -/
theorem summable_factors (hRomanov : Summable classicalTerm) :
    Summable (fun s : Factors => alpha s / order (number s)) := by
  have hclass : Summable classicalFactors := (hRomanov.comp_injective number_injective).congr classicalFactors_eq
  have hp : Summable pairTerm := summable_mul_of_summable_norm weight_summable.norm hclass.norm
  have hs : Summable (fun x : Split => pairTerm (splitPair x)) := hp.comp_injective splitPair_injective
  have hrows := ((summable_sigma_of_nonneg (fun x : Split => pair_nonneg (splitPair x))).mp hs).2
  refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) hrows
  · apply div_nonneg _ (by positivity)
    exact Finset.prod_nonneg fun p _ => by have h := prime_gt p; positivity
  · rw [tsum_fintype]
    change _ ≤ ∑ m ∈ s.powerset.attach, pairTerm (m.val,s \ m.val)
    rw [Finset.sum_attach _ (fun m => pairTerm (m,s \ m))]
    exact row_bound s

private abbrev OddSquarefree := {n : ℕ // Odd n ∧ Squarefree n}

private def factors (n : OddSquarefree) : Factors :=
  n.val.primeFactors.subtype (fun p => p.Prime ∧ 2 < p)

private theorem primeFactors_odd {n : ℕ} (hn : Odd n) {p : ℕ} (hp : p ∈ n.primeFactors) :
    p.Prime ∧ 2 < p := by
  obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨hpp,lt_of_le_of_ne hpp.two_le ?_⟩
  rintro rfl
  exact hn.not_two_dvd_nat hd

private theorem number_factors (n : OddSquarefree) : number (factors n) = n.val := by
  unfold number factors
  rw [Finset.prod_subtype_of_mem (fun p : ℕ => p) (fun _ hp => primeFactors_odd n.prop.1 hp)]
  exact Nat.prod_primeFactors_of_squarefree n.prop.2

/-- The thesis's multiplicative weight, restricted to its support. -/
def alphaNat (n : ℕ) : ℝ :=
  if Odd n ∧ Squarefree n then ∏ p ∈ n.primeFactors, 1 / ((p:ℝ)-2) else 0

private theorem alphaNat_factors (n : OddSquarefree) : alpha (factors n) = alphaNat n.val := by
  rw [alphaNat,ite_eq_left n.prop,alpha,factors]
  exact Finset.prod_subtype_of_mem (fun p : ℕ => 1 / ((p:ℝ)-2)) (fun _ hp => primeFactors_odd n.prop.1 hp)

/-- The weight `b` on natural numbers, zero away from the odd square-free integers. -/
def bNat (n : ℕ) : ℝ :=
  if Odd n ∧ Squarefree n then ∏ p ∈ n.primeFactors, 2 / ((p:ℝ)-2) else 0

private theorem bNat_number (s : Factors) : bNat (number s) = b s := by
  rw [bNat,ite_eq_left ⟨odd_number s,squarefree_number s⟩,primeFactors_number,Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
  rfl

/-- The first factor of the paper's comparison in its natural-number indexing. -/
theorem euler_product_nat :
    HasProd (fun p : OddPrime => 1 + 2 / ((p.val:ℝ)*((p.val:ℝ)-2)))
      (∑' n : ℕ, bNat n / n) := by
  have hw := (number_injective.hasSum_iff (f := fun n => bNat n / n) (fun n hn => by
    have hs : ¬ (Odd n ∧ Squarefree n) := fun h => hn ⟨_,number_factors ⟨n,h⟩⟩
    simp [bNat,hs])).mp (weight_summable.hasSum.congr_fun (fun s => by
      simp only [Function.comp_apply,bNat_number,weight_eq]))
  rw [hw.tsum_eq]
  exact hasProd_one_add_of_hasSum_prod weight_summable.hasSum

/-- Lemma 5.13, with the numerical indexing and the classical Romanov lemma
stated as the cited input from the thesis. -/
theorem convergence (hRomanov : Summable classicalTerm) :
    Summable (fun n : ℕ => alphaNat n / order n) := by
  have hinj : Function.Injective factors := by
    intro n m h; exact Subtype.ext ((number_factors n).symm.trans ((congrArg number h).trans (number_factors m)))
  have h : Summable (fun n : OddSquarefree => alphaNat n.val / order n.val) :=
    ((summable_factors hRomanov).comp_injective hinj).congr <| fun n => by
      simp only [Function.comp_apply,alphaNat_factors,number_factors]
  have hi := (summable_subtype_iff_indicator (s := {n : ℕ | Odd n ∧ Squarefree n})
    (f := fun n => alphaNat n / order n)).mp h
  apply hi.congr
  intro n
  by_cases hn : Odd n ∧ Squarefree n <;> simp [Set.indicator,hn,alphaNat]

/-- The numerical upper bound displayed in the proof: after dropping coprimality,
the double series is bounded by the product of the two convergent series. -/
theorem comparison (hRomanov : Summable classicalTerm) :
    (∑' n : ℕ, alphaNat n / order n) ≤ (∑' m : ℕ, bNat m / m) * ∑' n : ℕ, classicalTerm n := by
  let q (s : Factors) := alpha s / order (number s)
  have hc : Summable classicalFactors := (hRomanov.comp_injective number_injective).congr classicalFactors_eq
  have hp : Summable pairTerm := summable_mul_of_summable_norm weight_summable.norm hc.norm
  have hs : Summable (fun x : Split => pairTerm (splitPair x)) := hp.comp_injective splitPair_injective
  have hrows := ((summable_sigma_of_nonneg (fun x : Split => pair_nonneg (splitPair x))).mp hs).2
  have hab : (∑' s, q s) ≤ ∑' x : Split, pairTerm (splitPair x) := by
    rw [hs.tsum_sigma]
    apply (summable_factors hRomanov).tsum_le_tsum _ hrows
    intro s
    rw [tsum_fintype]
    change _ ≤ ∑ m ∈ s.powerset.attach, pairTerm (m.val,s \ m.val)
    rw [Finset.sum_attach _ (fun m => pairTerm (m,s \ m))]
    exact row_bound s
  have hdrop := Summable.tsum_le_tsum_of_inj splitPair splitPair_injective
    (fun z _ => pair_nonneg z) (fun x : Split => (le_refl (pairTerm (splitPair x)))) hs hp
  have hB : (∑' s, weight s) = ∑' m : ℕ, bNat m / m :=
    (hasProd_one_add_of_hasSum_prod weight_summable.hasSum).unique euler_product_nat
  have hR : (∑' s, classicalFactors s) ≤ ∑' n, classicalTerm n := by
    apply Summable.tsum_le_tsum_of_inj number number_injective _ _ hc hRomanov
    · intro n _; unfold classicalTerm; split_ifs <;> positivity
    · intro s; rw [classicalFactors_eq]
  have hq : (∑' s, q s) = ∑' n : ℕ, alphaNat n / order n := by
    have hsum := number_injective.tsum_eq (f := fun n => alphaNat n / order n) (by
      intro n hn
      by_contra hnr
      have h := fun h : Odd n ∧ Squarefree n => hnr ⟨_,number_factors ⟨n,h⟩⟩
      exact hn (by change alphaNat n / (order n : ℝ) = 0; rw [alphaNat,ite_eq_right h,zero_div]))
    rw [←hsum]; apply tsum_congr; intro s
    have h := alphaNat_factors ⟨number s,odd_number s,squarefree_number s⟩
    have he : factors ⟨number s,odd_number s,squarefree_number s⟩ = s :=
      number_injective (number_factors _)
    simpa [q,he] using congrArg (fun z : ℝ => z / order (number s)) h
  rw [←hq,←hB]
  calc
    _ ≤ ∑' z, pairTerm z := hab.trans hdrop
    _ = (∑' s, weight s) * ∑' s, classicalFactors s := (weight_summable.tsum_mul_tsum hc hp).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (tsum_nonneg weight_nonneg)

end Thesis.Primes.Romanov
