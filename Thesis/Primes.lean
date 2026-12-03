module

public import Thesis.Primes.Periods
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Intervals

/-! Integer divisor sums for the prime detectors, and the second-moment bound. -/
public section

namespace Thesis.Primes

/-- The sum over `1 ≤ i ≤ k`. -/
def intervalSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => intervalSum k f + f (k + 1)

private theorem sumAdd (k : Nat) (f g : Nat → Int) :
    intervalSum k (fun i => f i + g i) = intervalSum k f + intervalSum k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [intervalSum, ih]; omega

private theorem sumScale (k : Nat) (a : Int) (f : Nat → Int) :
    intervalSum k (fun i => a * f i) = a * intervalSum k f := by
  induction k with
  | zero => simp [intervalSum]
  | succ k ih => simp only [intervalSum, ih, Int.mul_add]

private theorem sumZero (k : Nat) : intervalSum k (fun _ => 0) = 0 := by
  induction k <;> simp [intervalSum, *]

private theorem sumCongr {k : Nat} {f g : Nat → Int}
    (h : ∀ i, 0 < i → i ≤ k → f i = g i) : intervalSum k f = intervalSum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [intervalSum]
    rw [ih (fun i hi hk => h i hi (by omega)), h (k+1) (by omega) (by omega)]

private theorem sumNonneg {k : Nat} {f : Nat → Int}
    (h : ∀ i, 0 < i → i ≤ k → 0 ≤ f i) : 0 ≤ intervalSum k f := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    exact Int.add_nonneg (ih (fun i hi hk => h i hi (by omega))) (h (k+1) (by omega) (by omega))

private theorem termLeSum {k i : Nat} {f : Nat → Int} (hi : 0 < i) (hik : i ≤ k)
    (h : ∀ j, 0 < j → j ≤ k → 0 ≤ f j) : f i ≤ intervalSum k f := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h' := sumNonneg (k := k) (f := f) (fun j hj hk => h j hj (by omega))
    have hlast := h (k+1) (by omega) (by omega)
    simp only [intervalSum]
    by_cases he : i = k + 1
    · subst i; omega
    · have hh := ih (by omega) (fun j hj hk => h j hj (by omega)); omega

private theorem sumSwap (k l : Nat) (f : Nat → Nat → Int) :
    intervalSum k (fun a => intervalSum l (f a)) =
    intervalSum l (fun b => intervalSum k (fun a => f a b)) := by
  induction k with
  | zero => simp [intervalSum, sumZero]
  | succ k ih => simp only [intervalSum, sumAdd, ih]

/-- Sum over the ordered positive factorizations `n = a * b`. Each divisor `a`
occurs exactly once, paired with `n / a`, for positive `n`. -/
def factorSum (n : Nat) (f : Nat → Nat → Int) : Int :=
  intervalSum n fun a => intervalSum n fun b => if a * b = n then f a b else 0

private theorem factorCongr {n : Nat} {f g : Nat → Nat → Int}
    (h : ∀ a b, 0 < a → 0 < b → a * b = n → f a b = g a b) :
    factorSum n f = factorSum n g := by
  apply sumCongr; intro a ha _; apply sumCongr; intro b hb _
  split <;> simp_all

private theorem factorSwap (n : Nat) (f : Nat → Nat → Int) :
    factorSum n f = factorSum n (fun a b => f b a) := by
  unfold factorSum
  rw [sumSwap]
  apply sumCongr; intro a _ _; apply sumCongr; intro b _ _
  rw [Nat.mul_comm b a]

private theorem factorAdd (n : Nat) (f g : Nat → Nat → Int) :
    factorSum n (fun a b => f a b + g a b) = factorSum n f + factorSum n g := by
  unfold factorSum
  have h (a b : Nat) : (if a * b = n then f a b + g a b else 0) =
    (if a * b = n then f a b else 0) + (if a * b = n then g a b else 0) := by
    by_cases h : a * b = n <;> simp [h]
  simp only [h, sumAdd]

private theorem factorScale (n : Nat) (c : Int) (f : Nat → Nat → Int) :
    factorSum n (fun a b => c * f a b) = c * factorSum n f := by
  unfold factorSum
  have h (a b : Nat) : (if a * b = n then c * f a b else 0) =
    c * (if a * b = n then f a b else 0) := by
    by_cases h : a * b = n <;> simp [h]
  simp only [h, sumScale]

private theorem factorZero (n : Nat) : factorSum n (fun _ _ => 0) = 0 := by
  simp [factorSum, sumZero]

private theorem factorNonneg {n : Nat} {f : Nat → Nat → Int}
    (h : ∀ a b, 0 < a → 0 < b → 0 ≤ f a b) : 0 ≤ factorSum n f := by
  apply sumNonneg; intro a ha _; apply sumNonneg; intro b hb _
  split <;> simp_all

private theorem termLeFactorSum {n a b : Nat} {f : Nat → Nat → Int}
    (ha : 0 < a) (hb : 0 < b) (hab : a*b = n)
    (h : ∀ i j, 0 < i → 0 < j → 0 ≤ f i j) : f a b ≤ factorSum n f := by
  have han : a ≤ n := hab ▸ Nat.le_mul_of_pos_right a hb
  have hbn : b ≤ n := hab ▸ Nat.le_mul_of_pos_left b ha
  let w (i j : Nat) := if i*j=n then f i j else 0
  have hw (i j : Nat) (hi : 0 < i) (hj : 0 < j) : 0 ≤ w i j := by
    dsimp [w]; split <;> simp_all
  have h1 := termLeSum (f := w a) hb hbn (fun j hj _ => hw a j ha hj)
  have h2 := termLeSum (f := fun i => intervalSum n (w i)) ha han
    (fun i hi _ => sumNonneg (fun j hj _ => hw i j hi hj))
  simpa [w, hab, factorSum] using Int.le_trans h1 h2

/-- A positive integer with a factorization into two integers greater than one. -/
def Composite (n : Nat) : Prop := ∃ a b, 1 < a ∧ 1 < b ∧ a*b = n

/-- The divisor sum σ_j(n) obtained by summing over positive factorizations. -/
def sigma (j n : Nat) : Int := factorSum n (fun a _ => (a : Int)^j)

/-- The first detector in the divisor formula after `bg:thm:CvIO`. -/
def first (n : Nat) : Int := ((n : Int)^2-n+1) * sigma 1 n - sigma 3 n

/-- Two thirds of the second detector in the same formula. -/
def secondScaled (n : Nat) : Int := ((n : Int)^2+1)*sigma 3 n - (n : Int)^2*sigma 1 n - sigma 5 n

/-- Nonnegative symmetric weight for an ordered divisor pair. -/
def firstWeight (d e : Nat) : Int := ((d : Int)+(e : Int))*((d : Int)^2-1)*((e : Int)^2-1)
/-- Weight of a term in the scaled second detector. -/
def secondWeight (d e : Nat) : Int := (d : Int)^3*((d : Int)^2-1)*((e : Int)^2-1)

/-- Pair a divisor `d` with its complementary divisor `e`. -/
theorem first_factors (n : Nat) : 2 * first n = factorSum n firstWeight := by
  let g (d : Nat) (_ : Nat) : Int := ((n : Int)^2-n+1)*(d : Int)^1 + (-1)*(d : Int)^3
  have hg : factorSum n g = first n := by
    dsimp [g,first,sigma]; rw [factorAdd, factorScale, factorScale]; omega
  have swap := factorSwap n g
  rw [← hg]; calc
    2 * factorSum n g = factorSum n g + factorSum n (fun a b => g b a) := by omega
    _ = factorSum n (fun a b => g a b + g b a) := (factorAdd _ _ _).symm
    _ = factorSum n firstWeight := by
      apply factorCongr; intro a b _ _ h; subst n
      simp [g,firstWeight]; grind

/-- Each divisor term of the scaled second detector factors separately. -/
theorem second_factors (n : Nat) : secondScaled n = factorSum n secondWeight := by
  let g (d : Nat) (_ : Nat) : Int := (((n : Int)^2+1)*(d : Int)^3 + (-(n : Int)^2)*(d : Int)^1) + (-1)*(d : Int)^5
  have hg : factorSum n g = secondScaled n := by
    dsimp [g,secondScaled,sigma]; rw [factorAdd,factorAdd,factorScale,factorScale,factorScale]; grind
  rw [← hg]; apply factorCongr; intro a b _ _ h; subst n
  simp [g,secondWeight]; grind

private theorem weightedDetection {n : Nat} {f : Nat → Nat → Int}
    (nonneg : ∀ a b, 0 < a → 0 < b → 0 ≤ f a b)
    (positive : ∀ a b, 1 < a → 1 < b → 0 < f a b)
    (unit : ∀ a b, a=1 ∨ b=1 → f a b=0) :
    0 ≤ factorSum n f ∧ (0 < factorSum n f ↔ Composite n) ∧
        (factorSum n f = 0 ↔ ¬ Composite n) := by
  have hn := factorNonneg (n := n) nonneg
  have hz (h : ¬Composite n) : factorSum n f = 0 := by
    rw [← factorZero n]; apply factorCongr; intro a b ha hb hprod
    apply unit; by_cases h1 : a=1
    · exact Or.inl h1
    · right; by_cases h2 : b=1
      · exact h2
      · exact False.elim (h ⟨a,b,by omega,by omega,hprod⟩)
  have hp (h : Composite n) : 0 < factorSum n f := by
    obtain ⟨a,b,ha,hb,hab⟩ := h
    exact Int.lt_of_lt_of_le (positive a b ha hb) (termLeFactorSum (by omega) (by omega) hab nonneg)
  by_cases h : Composite n
  · have hpos := hp h; simp [h]; omega
  · simp [h, hz h]

private theorem sqPredPos {n : Nat} (h : 1 < n) : 0 < (n : Int)^2-1 := by
  have h' : 0 < ((n : Int)-1)*((n : Int)+1) := Int.mul_pos (by omega) (by omega)
  grind only

private theorem sqPredNonneg {n : Nat} (h : 0 < n) : 0 ≤ (n : Int)^2-1 := by
  by_cases h1 : n=1
  · simp [h1]
  · have h' := sqPredPos (n := n) (by omega); omega

theorem first_detects_composites (n : Nat) :
    0 ≤ first n ∧ (0 < first n ↔ Composite n) ∧ (first n = 0 ↔ ¬Composite n) := by
  have h := weightedDetection (n := n) (f := firstWeight)
    (by intro a b ha hb; exact Int.mul_nonneg (Int.mul_nonneg (by omega) (sqPredNonneg ha)) (sqPredNonneg hb))
    (by intro a b ha hb; exact Int.mul_pos (Int.mul_pos (by omega) (sqPredPos ha)) (sqPredPos hb))
    (by intro a b h; cases h <;> simp_all [firstWeight])
  rw [← first_factors] at h
  obtain ⟨hn,hp,hz⟩ := h
  by_cases hc : Composite n
  · have := hp.mpr hc; simp [hc]; omega
  · have := hz.mpr hc; simp [hc]; omega

theorem second_detects_composites (n : Nat) :
    0 ≤ secondScaled n ∧ (0 < secondScaled n ↔ Composite n) ∧
      (secondScaled n = 0 ↔ ¬Composite n) := by
  rw [second_factors]
  exact weightedDetection (n := n) (f := secondWeight)
    (by intro a b ha hb; exact Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (by omega)) (sqPredNonneg ha)) (sqPredNonneg hb))
    (by intro a b ha hb; exact Int.mul_pos (Int.mul_pos (Int.pow_pos (by omega)) (sqPredPos ha)) (sqPredPos hb))
    (by intro a b h; cases h <;> simp_all [secondWeight])

/-- The pointwise second-moment inequality used in `eq:prime-moment-ineq`,
with the positive denominator cleared. -/
theorem moment_pointwise (r t : Nat) :
    (2*(t : Int)+1)*r - (r : Int)^2 ≤ if r=0 then 0 else (t : Int)*(t+1) := by
  by_cases hr : r=0
  · simp [hr]
  · simp [hr]
    by_cases h : r ≤ t
    · have h₀ : 0 ≤ (t : Int)-r := by omega
      have h₁ : 0 ≤ (t : Int)+1-r := by omega
      have := Int.mul_nonneg h₀ h₁
      grind
    · have h₀ : 0 ≤ (r : Int)-t := by omega
      have h₁ : 0 ≤ (r : Int)-t-1 := by omega
      have := Int.mul_nonneg h₀ h₁
      grind

private theorem sumMono {k : Nat} {f g : Nat → Int}
    (h : ∀ j, 0 < j → j ≤ k → f j ≤ g j) : intervalSum k f ≤ intervalSum k g := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    exact Int.add_le_add (ih (fun j hj hk => h j hj (by omega))) (h (k+1) (by omega) (by omega))

/-- The finite second-moment inequality of `eq:prime-moment-ineq`, for any
list of multiplicities indexed by `1 ≤ j ≤ k`. -/
theorem moment_bound (r : Nat → Nat) (k t : Nat) :
    (2*(t : Int)+1) * intervalSum k (fun j => (r j : Int)) -
    intervalSum k (fun j => (r j : Int)^2) ≤
    (t : Int)*(t+1) * intervalSum k (fun j => if r j=0 then 0 else 1) := by
  have h := sumMono (k := k) (f := fun j => (2*(t : Int)+1)*r j + (-1)*(r j : Int)^2)
    (g := fun j => (t : Int)*(t+1)*(if r j=0 then 0 else 1)) (by
      intro j _ _
      have hp := moment_pointwise (r j) t
      split <;> simp_all)
  rw [sumAdd,sumScale,sumScale,sumScale] at h
  omega

private theorem intervalSum_eq_Ioc (k : Nat) (f : Nat → Int) :
    intervalSum k f = ∑ j ∈ Finset.Ioc 0 k, f j := by
  induction k with
  | zero => simp [intervalSum]
  | succ k ih => rw [intervalSum, Finset.sum_Ioc_succ_top (Nat.zero_le k), ih]

/-- Identify the finite factorization sum with mathlib's divisor antidiagonal. -/
theorem factorSum_eq_antidiagonal {n : Nat} (hn : n ≠ 0) (f : Nat → Nat → Int) :
    factorSum n f = ∑ v ∈ n.divisorsAntidiagonal, f v.1 v.2 := by
  rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn (Nat.le_refl _), Finset.sum_filter,
    Finset.sum_product]
  simp only [factorSum, intervalSum_eq_Ioc]

/-- Agreement with the classical divisor sum, using mathlib's `Nat.divisors`. -/
theorem sigma_eq_divisors (j n : Nat) : sigma j n = ∑ a ∈ n.divisors, (a : Int)^j := by
  by_cases hn : n = 0
  · simp [hn, sigma, factorSum, intervalSum]
  · rw [sigma, factorSum_eq_antidiagonal hn]
    exact Nat.sum_divisorsAntidiagonal (fun a _ => (a : Int)^j)

private theorem prime_iff_not_composite {n : Nat} (hn : 2 ≤ n) : n.Prime ↔ ¬Composite n := by
  rw [Nat.prime_iff_not_exists_mul_eq]; simp only [hn, true_and]
  apply not_congr
  constructor
  · rintro ⟨a,b,ha,hb,hab⟩
    have a_pos : a ≠ 0 := by rintro rfl; simp_all
    have b_pos : b ≠ 0 := by rintro rfl; simp_all
    have a_ne : a ≠ 1 := by rintro rfl; simp_all
    have b_ne : b ≠ 1 := by rintro rfl; simp_all
    exact ⟨a,b,by omega,by omega,hab⟩
  · rintro ⟨a,b,ha,hb,rfl⟩
    have ha' : a*2 ≤ a*b := Nat.mul_le_mul_left a (by omega)
    have hb' : b*2 ≤ a*b := Nat.mul_comm b a ▸ Nat.mul_le_mul_left b (by omega)
    exact ⟨a,b,by omega,by omega,rfl⟩

/-- The zero criterion in the divisor-sum form of `bg:thm:CvIO`, including the
normalizing factor `2/3` in the definition of the second detector. -/
theorem detects_primes {n : Nat} (hn : 2 ≤ n) :
    (first n = 0 ↔ n.Prime) ∧ (secondScaled n = 0 ↔ n.Prime) := by
  rw [prime_iff_not_composite hn]
  exact ⟨(first_detects_composites n).2.2, (second_detects_composites n).2.2⟩

section SchurIdentities

variable {R : Type*} [CommRing R]

/-- The three Andrews–Rose polynomials for `D A₁`, `D A₂`, `D A₃`. -/
def da₁ (a b : R) := 3*a^2 + a - 10*b
def da₂ (a b c : R) := 3*a*b + 3*b - 21*c
def da₃ (a c d : R) := 3*a*c + 6*c - 36*d

/-- Differentiate the preceding polynomials by the Leibniz rule. -/
def dda₁ (a b c : R) := (6*a+1)*da₁ a b - 10*da₂ a b c
def dda₂ (a b c d : R) := 3*(b*da₁ a b+a*da₂ a b c) + 3*da₂ a b c - 21*da₃ a c d
def ddda₁ (a b c d : R) := 6*(da₁ a b)^2 + (6*a+1)*dda₁ a b c - 10*dda₂ a b c d

/-- The Jacobi–Trudi polynomial for each noncolumn shape of size at most four
used in the two detector expansions. -/
def s₃ (a b c : R) := a^3-2*a*b+c
def s₂₁ (a b c : R) := a*b-c
def s₄ (a b c d : R) := a^4-3*a^2*b+b^2+2*a*c-d
def s₃₁ (a b c d : R) := a^2*b-b^2-a*c+d
def s₂₂ (a b c : R) := b^2-a*c
def s₂₁₁ (a c d : R) := a*c-d

/-- The elementary-coordinate relation `p2:eq:kerphi-A`. -/
def relation (a b c d : R) : R :=
  3*a^4-12*a^2*b+a^3-30*b^2-9*a*b+84*a*c-84*d+21*c-b

/-- Exact polynomial equality in the proof of `eq:prime-F1`. -/
theorem first_schur_polynomial (a b c : R) :
    dda₁ a b c - 3*da₁ a b + 2*a - 8*b =
    -18*b + 18*s₃ a b c - 54*s₂₁ a b c + 138*c := by
  simp only [da₁,da₂,dda₁,s₃,s₂₁]; grind

/-- Exact polynomial discrepancy in `eq:prime-F2`. The relation vanishes on
actual MacMahon series by `p2:eq:kerphi-A`. -/
theorem second_schur_polynomial (a b c d : R) :
    3*ddda₁ a b c d - 13*dda₁ a b c + 18*da₁ a b - 8*a +
    12*dda₂ a b c d - 120*da₂ a b c + 212*b - 960*c =
    216*s₄ a b c d - 1296*s₃₁ a b c d + 3528*s₂₂ a b c - 108*s₂₁ a b c +
    288*s₂₁₁ a c d + 864*c - 4248*d + 90*relation a b c d := by
  simp only [ddda₁,dda₁,dda₂,da₁,da₂,da₃,s₄,s₃₁,s₂₂,s₂₁,s₂₁₁,relation]; grind

end SchurIdentities

end Thesis.Primes
