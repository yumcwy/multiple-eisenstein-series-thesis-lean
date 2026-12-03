import Std

/-! # Integer coefficients of the Fourier expansion

The functions below use increasing index order. The tests on a word identify
its coefficient in a finite linear combination of words. No convergence
statement about the associated Eisenstein series is required here.
-/

namespace Thesis.Analytic

/-- Pascal's recurrence with zero coefficients outside the triangle. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_above {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h₁ : n < k := by omega
      have h₂ : n < k + 1 := by omega
      simp [binom, ih h₁, ih h₂]

theorem binom_diagonal (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom, ih, binom_above (Nat.lt_succ_self n)]

def epsilon (u x : Nat) : Int :=
  (if x % 2 = 0 then 1 else -1) * (binom (u - 1) (x - 1) : Int)

/-- The coefficient C^p_{a,b} in the depth-two Fourier expansion.
The parity of p+b agrees with that of the integer p-b, including b>p. -/
def doubleCoefficient (p a b : Nat) : Int :=
  (if a = p then 1 else 0) + epsilon p a +
  (if (p + b) % 2 = 0 then 1 else -1) * (binom (p - 1) (b - 1) : Int)

/-- The odd rows in the depth-two criterion, in the order of the double
indices in the weight-eight example. The depth-one column is identically zero. -/
theorem weightEightRows :
    ([2, 3, 4, 5, 6].map (fun a => doubleCoefficient 3 a (8-a))) =
      [2, 0, 0, 1, -2] ∧
    ([2, 3, 4, 5, 6].map (fun a => doubleCoefficient 5 a (8-a))) =
      [4, -5, 0, 6, -4] := by decide

/-- The even rows for 5 G₂,₆ − 8 G₃,₅ − 10 G₅,₃. -/
theorem weightEightEvenRows :
    ([2, 4, 6].map fun p =>
      5 * doubleCoefficient p 2 6 - 8 * doubleCoefficient p 3 5 -
        10 * doubleCoefficient p 5 3) = [10, 69, 300] := by decide

/-- The integer kernel of the three rows in the weight-eight example.
The depth-one and diagonal columns are free. The primitive remaining
column vector has coordinates (5,-8,-10) at indices (2,6),(3,5),(5,3). -/
theorem weightEightIntegerKernel (c₂ c₃ c₅ c₆ : Int) :
    (c₆ = 0 ∧ 2*c₂ + c₅ - 2*c₆ = 0 ∧ 4*c₂ - 5*c₃ + 6*c₅ - 4*c₆ = 0) ↔
    (c₆ = 0 ∧ ∃ t : Int, c₂ = 5*t ∧ c₃ = -8*t ∧ c₅ = -10*t) := by
  constructor
  · rintro ⟨h₆, h₃, h₅⟩
    exact ⟨h₆, -3*c₂-2*c₃, by omega, by omega, by omega⟩
  · rintro ⟨h₆, t, h₂, h₃, h₅⟩
    exact ⟨h₆, by omega, by omega⟩

/-- For odd u the two binomial terms have opposite signs on a diagonal
double index. This identity holds in every weight. -/
theorem doubleCoefficient_diagonal {u : Nat} (hu : u % 2 = 1) (a : Nat) :
    doubleCoefficient u a a = (if a = u then 1 else 0) := by
  by_cases ha : a % 2 = 0
  · have he : (u + a) % 2 = 1 := by omega
    simp [doubleCoefficient, epsilon, ha, he]; omega
  · have he : (u + a) % 2 = 0 := by omega
    simp [doubleCoefficient, epsilon, ha, he]; omega

theorem binom_pos {k n : Nat} (h : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    have h₀ : k = 0 := by omega
    subst k
    decide
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k =>
      have h' := ih (k := k) (by omega)
      simp only [binom]
      omega

theorem binom_interior {k n : Nat} (hk : 0 < k) (hn : k < n) : 2 ≤ binom n k := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k =>
      have h₁ := binom_pos (k := k) (n := n) (by omega)
      have h₂ := binom_pos (k := k+1) (n := n) (by omega)
      simp only [binom]; omega

/-- The arithmetic classification used in the depth-two modularity proof.
For an admissible single index of even weight, all odd rows vanish exactly
on the even diagonal. The analytic modularity criterion is a further theorem. -/
theorem singleIndexOddRows (a b : Nat) (ha : 2 ≤ a) (hb : 3 ≤ b)
    (hw : (a + b) % 2 = 0) :
    (∀ p : Nat, 3 ≤ p → p ≤ a + b - 3 → p % 2 = 1 → doubleCoefficient p a b = 0) ↔
    a = b ∧ a % 2 = 0 := by
  constructor
  · intro rows
    by_cases even : a % 2 = 0
    · by_cases same : a = b
      · exact ⟨same, even⟩
      · exfalso
        by_cases lt : a < b
        · have h := rows (a+1) (by omega) (by omega) (by omega)
          have ht : a < b-1 := by omega
          have hp := binom_pos (n := a) (k := a-1) (by omega)
          simp [doubleCoefficient, epsilon, even, binom_above ht] at h
          omega
        · have h := rows (b+1) (by omega) (by omega) (by omega)
          have ht : b < a-1 := by omega
          have hn : a ≠ b+1 := by omega
          have hsign : (b+1+b) % 2 = 1 := by omega
          have hp := binom_pos (n := b) (k := b-1) (by omega)
          simp [doubleCoefficient, epsilon, hn, hsign, binom_above ht] at h
          omega
    · exfalso
      have odd : a % 2 = 1 := by omega
      by_cases lt : a < b
      · have h := rows (a+2) (by omega) (by omega) (by omega)
        have hn : a ≠ a+2 := by omega
        have hs : (a+2+b) % 2 = 0 := by omega
        have hp := binom_interior (n := a+1) (k := a-1) (by omega) (by omega)
        by_cases next : b = a+2
        · subst b
          simp [doubleCoefficient, epsilon, odd, hs, binom_diagonal] at h
          omega
        · have ht : a+1 < b-1 := by omega
          simp [doubleCoefficient, epsilon, odd, hs, binom_above ht] at h
          omega
      · have h := rows b hb (by omega) (by omega)
        have hs : (b+b) % 2 = 0 := by omega
        by_cases same : a = b
        · subst b
          rw [doubleCoefficient_diagonal odd] at h
          simp at h
        · have ht : b-1 < a-1 := by omega
          simp [doubleCoefficient, epsilon, same, hs, binom_diagonal, binom_above ht] at h
  · rintro ⟨hs, even⟩ p _ _ odd
    subst b
    have h : a ≠ p := by omega
    simp [doubleCoefficient_diagonal odd, h]

/-- Contribution of adjacent pairs to the layer of weight loss u. -/
def pairLayer (u a : Nat) : List Nat → (List Nat → Int) → Int
  | [], _ => 0
  | b :: bs, f =>
    (epsilon u a - epsilon u b) * f ((a + b - u) :: bs) +
      pairLayer u b bs (fun w => f (a :: w))

/-- Equation ac-layer evaluated against an arbitrary function on words. -/
def layer (u a : Nat) (xs : List Nat) (f : List Nat → Int) : Int :=
  (if a = u then f xs else 0) + pairLayer u a xs f

/-- The chain layer and the full row layer for the labels 3, 4, 5.
The latter includes the three coarsenings allowed by weak row inequalities. -/
theorem exceptionalRowCoefficients (f : List Nat → Int) :
    layer 5 3 [4,5] f = 5*f [3,4] - 10*f [2,5] ∧
    layer 5 3 [4,5] f + layer 5 7 [5] f + layer 5 3 [9] f + layer 5 12 [] f =
      5*f [3,4] - 10*f [2,5] - 5*f [7] := by
  simp [layer, pairLayer, epsilon, binom]
  omega

/-- Delete the last entry when it equals m and evaluate the remaining word. -/
def lastCut (m a : Nat) : List Nat → (List Nat → Int) → Int
  | [], f => if a = m then f [] else 0
  | b :: bs, f => lastCut m b bs (fun w => f (a :: w))

theorem epsilon_at_odd_min {m x : Nat} (hm : m % 2 = 1) (hx : m ≤ x) :
    epsilon m x = (if x = m then -1 else 0) := by
  by_cases he : x = m
  · subst x
    simp [epsilon, hm, binom_diagonal]
  · have ht : m - 1 < x - 1 := by omega
    simp [epsilon, he, binom_above ht]

/-- Word identity in the proof of the Schur leading-layer lemma (part ii).
It holds at arbitrary depth and for every coefficient test f. -/
theorem odd_min_layer (m a : Nat) (xs : List Nat) (f : List Nat → Int)
    (hm : m % 2 = 1) (ha : m ≤ a) (hxs : ∀ x ∈ xs, m ≤ x) :
    layer m a xs f = lastCut m a xs f := by
  induction xs generalizing a f with
  | nil => simp [layer, pairLayer, lastCut]
  | cons b bs ih =>
    have hb : m ≤ b := hxs b (by simp)
    have hbs : ∀ x ∈ bs, m ≤ x := fun x hx => hxs x (by simp [hx])
    simp only [lastCut]
    rw [← ih b (fun w => f (a :: w)) hb hbs]
    simp only [layer, pairLayer, epsilon_at_odd_min hm ha, epsilon_at_odd_min hm hb]
    by_cases ha' : a = m <;> by_cases hb' : b = m
    · subst a; subst b; simp
    · subst a
      have h : m + b - m = b := by omega
      simp [hb', h]; omega
    · subst b
      simp [ha']
    · simp [ha', hb']

/-- A finite certificate used in bounding ζ(3) and ζ(6) by integral tails. -/
def harmonic (s : Nat) : Nat → Rat
  | 0 => 0
  | n+1 => harmonic s n + 1 / ((n+1 : Nat) : Rat)^s

set_option maxRecDepth 65536 in
theorem skewShapeSignBounds :
    harmonic 3 32 + 1 / (2 * (32 : Rat)^2) < 12021 / 10000 ∧
    harmonic 6 3 + 1 / (5 * (3 : Rat)^5) < 51 / 50 ∧
    (3 : Rat) / 256 - (51 / 50) * (5 * (12021 / 10000) - 6) > 1 / 1000 := by
  decide +kernel

/-- All three coefficients in the introductory (3,3) example. -/
theorem coefficients_three_three :
    [2,3,4].map (fun p => doubleCoefficient p 3 3) = [0,1,-6] := by decide

/-- The odd row in weight six. -/
theorem weightSixOddRow :
    [2,3,4].map (fun a => doubleCoefficient 3 a (6-a)) = [2,1,-2] := by decide

/-- The displayed weight-twelve combination vanishes on every required odd row. -/
theorem weightTwelveOddRows :
    [3,5,7,9].map (fun p => 28*doubleCoefficient p 3 9 + 150*doubleCoefficient p 5 7 +
      168*doubleCoefficient p 7 5) = [0,0,0,0] := by decide

end Thesis.Analytic
