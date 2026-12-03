module

public import Thesis.Schur.Columns
public import Thesis.Schur.FaaDiBruno
public import Thesis.Schur.Support

/-! The even central factorial basis for the Schur transition in Chapter 3. -/
public section

namespace Thesis.Schur

/-- Add `a` to the constant coefficient of a finite coefficient sequence. -/
private def addConst (a : Int) : List Int → List Int
  | [] => [a]
  | b :: bs => (a+b) :: bs

/-- Evaluate the Newton expansion with nodes `k², (k+1)², …` at `y`.
At `k=0` its degree-`m` basis polynomial is ∏_{i<m}(y-i²). -/
def evalCentral (y : Int) (k : Nat) : List Int → Int
  | [] => 0
  | a :: as => a + (y - (k : Int)^2) * evalCentral y (k+1) as

/-- Ordinary monomial coefficients, in increasing degree. -/
def evalPower (y : Int) : List Int → Int
  | [] => 0
  | a :: as => a + y * evalPower y as

private theorem evalCentral_addConst (y a : Int) (k : Nat) (cs : List Int) :
    evalCentral y k (addConst a cs) = a + evalCentral y k cs := by
  cases cs <;> simp [evalCentral, addConst, Int.add_assoc]

private theorem evalPower_addConst (y a : Int) (cs : List Int) :
    evalPower y (addConst a cs) = a + evalPower y cs := by
  cases cs <;> simp [evalPower, addConst, Int.add_assoc]

/-- Coefficients of `y f(y)` in the central factorial basis, starting at node `k²`. -/
private def mulCentral (k : Nat) : List Int → List Int
  | [] => []
  | a :: as => (k : Int)^2*a :: addConst a (mulCentral (k+1) as)

private theorem eval_mulCentral (y : Int) (k : Nat) (as : List Int) :
    evalCentral y k (mulCentral k as) = y * evalCentral y k as := by
  induction as generalizing k with
  | nil => simp [mulCentral, evalCentral]
  | cons a as ih =>
    simp only [mulCentral, evalCentral, evalCentral_addConst, ih]
    grind

/-- Row `m` of the even central factorial numbers of the second kind,
including the column of degree zero. -/
def secondRow : Nat → List Int
  | 0 => [1]
  | m+1 => mulCentral 0 (secondRow m)

/-- The expansion `y^m = Σ_j T(2m,2j) ∏_{i<j}(y-i²)`
in `p2:eq:centralfactorial`. -/
theorem secondRow_expansion (y : Int) (m : Nat) :
    evalCentral y 0 (secondRow m) = y^m := by
  induction m with
  | zero => simp [secondRow, evalCentral]
  | succ m ih => rw [secondRow, eval_mulCentral, ih, Int.pow_succ, Int.mul_comm]

/-- Coefficients of `(y-c) f(y)` in ordinary powers of `y`. -/
private def mulLinear (c : Int) : List Int → List Int
  | [] => []
  | a :: as => -c*a :: addConst a (mulLinear c as)

private theorem eval_mulLinear (y c : Int) (as : List Int) :
    evalPower y (mulLinear c as) = (y-c)*evalPower y as := by
  induction as with
  | nil => simp [mulLinear, evalPower]
  | cons a as ih => simp only [mulLinear,evalPower,evalPower_addConst,ih]; grind

/-- Row `m` of the even central factorial numbers of the first kind. -/
def firstRow : Nat → List Int
  | 0 => [1]
  | m+1 => mulLinear ((m : Int)^2) (firstRow m)

/-- The even central factorial polynomial in the variable `y=x²`. -/
def central : Int → Nat → Int
  | _, 0 => 1
  | y, m+1 => (y-(m : Int)^2) * central y m

/-- The first-kind expansion of the product defining `x^[2m]`. -/
theorem firstRow_expansion (y : Int) (m : Nat) : evalPower y (firstRow m) = central y m := by
  induction m with
  | zero => simp [firstRow, central, evalPower]
  | succ m ih => rw [firstRow, eval_mulLinear, ih, central]

/-- The support vanishing at the interpolation nodes used by the central difference proof. -/
theorem central_vanishes (j m : Nat) (h : j < m) : central ((j : Int)^2) m = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h' : j=m
    · subst j; simp [central]
    · rw [central, ih (by omega), Int.mul_zero]

theorem secondRow_four : secondRow 4 = [0,1,21,14,1] := by decide
theorem firstRow_three : firstRow 3 = [0,4,-5,1] := by decide

/-- Coefficientwise natural scaling of an integral formal series. -/
def scaleCoeffs (m : Nat) (f : Nat → Int) : Nat → Int := fun j => m * f j

private theorem scale_one (f : Nat → Int) : scaleCoeffs 1 f = f := by
  funext j; simp [scaleCoeffs]

private theorem scale_mul (a b : Nat) (f : Nat → Int) :
    scaleCoeffs (a*b) f = scaleCoeffs a (scaleCoeffs b f) := by
  funext j; simp [scaleCoeffs, Int.mul_assoc]

/-- A positive integer greater than one with no nontrivial positive factorization. -/
def isPrime (p : Nat) : Prop := 1 < p ∧ ¬ ∃ a b : Nat, 1 < a ∧ 1 < b ∧ a*b = p

/-- Integral coefficient sequences whose positive multiple occurs in the image.
For an additive image this is the intersection of its rational span with integral series. -/
def inSaturation {A : Type} (φ : A → Nat → Int) (f : Nat → Int) : Prop :=
  ∃ m : Nat, 0 < m ∧ ∃ u, φ u = scaleCoeffs m f

/-- Unconditional saturation criterion underlying `p2:prop:integralcriterion`.
The last condition is the representative formulation of reduction modulo `p`
used in lines 1153–1166. For the thesis, the image is the integral Schur span. -/
theorem saturation_criterion {A : Type} (φ : A → Nat → Int) :
    let equality := ∀ f, inSaturation φ f → ∃ u, φ u = f
    let primeSaturated := ∀ p, isPrime p → ∀ f, inSaturation φ f →
      (∃ u, φ u = scaleCoeffs p f) → ∃ v, φ v = f
    let lifts := ∀ p, isPrime p → ∀ u f, φ u = scaleCoeffs p f →
      ∃ v, φ u = scaleCoeffs p (φ v)
    (equality ↔ primeSaturated) ∧ (primeSaturated ↔ lifts) := by
  dsimp only
  constructor
  · constructor
    · intro h _ _ f hf _; exact h f hf
    · intro h f hf
      obtain ⟨m, hm, hu⟩ := hf
      induction m using Nat.strongRecOn generalizing f with
      | ind m ih =>
        by_cases hone : m = 1
        · simpa [hone, scale_one] using hu
        by_cases hc : ∃ a b : Nat, 1 < a ∧ 1 < b ∧ a*b=m
        · obtain ⟨a,b,ha,hb,rfl⟩ := hc
          have hba : b*2 ≤ b*a := Nat.mul_le_mul_left b (by omega)
          have hab : a*2 ≤ a*b := Nat.mul_le_mul_left a (by omega)
          rw [Nat.mul_comm b a] at hba
          have ha' : a < a*b := by omega
          have hb' : b < a*b := by omega
          rw [scale_mul] at hu
          have hv := ih a ha' (scaleCoeffs b f) (by omega) hu
          exact ih b hb' f (by omega) hv
        · exact h m ⟨by omega,hc⟩ f ⟨m,hm,hu⟩ hu
  · constructor
    · intro h p hp u f huf
      obtain ⟨v,hv⟩ := h p hp f ⟨p,by have := hp.1; omega,u,huf⟩ ⟨u,huf⟩
      exact ⟨v, by rw [hv]; exact huf⟩
    · intro h p hp f _ ⟨u,hu⟩
      obtain ⟨v,hv⟩ := h p hp u f hu
      refine ⟨v,?_⟩; funext j
      rw [hu] at hv
      have he := congrFun hv j
      dsimp [scaleCoeffs] at he
      have hp' : (p : Int) ≠ 0 := by have := hp.1; omega
      exact (Int.eq_of_mul_eq_mul_left hp' he).symm

end Thesis.Schur
