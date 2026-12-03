module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Fourier-coefficient form of the depth-one integral spanning theorem. -/
public section

namespace Thesis.Schur.DepthOne

/-- `binomial r d` is the coefficient polynomial `C_{r+1}(d)` of the thesis. -/
@[expose] def binomial (r d : ℕ) : ℕ := (d+r).choose (2*r+1)

/-- The coefficient of `q^n` in the specialized power sum `P_{r+1}`. -/
@[expose] def powerSumCoeff (r n : ℕ) : ℕ := ∑ d ∈ n.divisors, binomial r d

/-- The odd polynomial `a₀d + a₁d³ + ...`, in Horner form. -/
def oddValue : List ℚ → ℕ → ℚ
  | [], _ => 0
  | a :: as, d => a*d + (d : ℚ)^2*oddValue as d

/-- A finite linear combination of a family beginning with its `k`-th member. -/
def evaluate (v : ℕ → ℕ → ℕ) (k : ℕ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | a :: as, n => a * v k n + evaluate v (k+1) as n

private def addHead (a : ℚ) : List ℚ → List ℚ
  | [] => [a]
  | c :: cs => (a+c) :: cs

private theorem eval_addHead (v : ℕ → ℕ → ℕ) (k n : ℕ) (a : ℚ) (cs : List ℚ) :
    evaluate v k (addHead a cs) n = a * v k n + evaluate v k cs n := by
  cases cs <;> simp [addHead,evaluate]; ring

private theorem binomial_vanish {r d : ℕ} (h : d ≤ r) : binomial r d = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

private theorem binomial_diagonal (r : ℕ) : binomial r (r+1) = 1 := by
  unfold binomial; rw [show r+1+r = 2*r+1 by omega, Nat.choose_self]

/-- Multiplication by `d²` is bidiagonal in the integer-valued odd-polynomial basis. -/
theorem binomial_step (r d : ℕ) :
    (d : ℚ)^2 * binomial r d = ((r : ℚ)+1)^2 * binomial r d +
    (2*(r : ℚ)+2)*(2*r+3)*binomial (r+1) d := by
  by_cases h : d ≤ r
  · simp [binomial_vanish h, binomial_vanish (show d ≤ r+1 by omega)]
  have h₁ := Nat.add_one_mul_choose_eq (d+r) (2*r+1)
  have h₂ := Nat.choose_succ_right_eq (d+r+1) (2*r+2)
  have hsub : (2*r+2) ≤ d+r+1 := by omega
  have e₁ : ((d : ℚ)+r+1)*binomial r d = ((d+r+1).choose (2*r+2) : ℚ)*(2*r+2) := by
    exact_mod_cast h₁
  have e₂ : (binomial (r+1) d : ℚ)*(2*r+3) = ((d+r+1).choose (2*r+2) : ℚ)*((d : ℚ)-r-1) := by
    have e : (((d+r+1).choose ((2*r+2)+1) : ℕ) : ℚ) * ((2*(r : ℚ)+2)+1) =
        ((d+r+1).choose (2*r+2) : ℚ) * ((d+r+1-(2*r+2) : ℕ) : ℚ) := by exact_mod_cast h₂
    rw [Nat.cast_sub hsub] at e
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at e
    have hidx : binomial (r+1) d = (d+r+1).choose ((2*r+2)+1) := by
      unfold binomial; congr 1
    rw [hidx]; linear_combination e
  linear_combination ((d : ℚ)-r-1)*e₁ - (2*(r : ℚ)+2)*e₂

private def timesSquare (k : ℕ) : List ℚ → List ℚ
  | [] => []
  | a :: as => (((k : ℚ)+1)^2*a) :: addHead ((2*(k : ℚ)+2)*(2*k+3)*a) (timesSquare (k+1) as)

private theorem eval_timesSquare (k d : ℕ) (cs : List ℚ) :
    evaluate binomial k (timesSquare k cs) d = (d : ℚ)^2*evaluate binomial k cs d := by
  induction cs generalizing k with
  | nil => simp [timesSquare,evaluate]
  | cons a as ih =>
    simp only [timesSquare,evaluate,eval_addHead,ih]
    linear_combination -a*binomial_step k d

/-- Convert an odd polynomial from powers to the binomial basis `C₁,C₂,…`. -/
def oddCoordinates : List ℚ → List ℚ
  | [] => []
  | a :: as => addHead a (timesSquare 0 (oddCoordinates as))

theorem oddCoordinates_spec (cs : List ℚ) (d : ℕ) :
    evaluate binomial 0 (oddCoordinates cs) d = oddValue cs d := by
  induction cs with
  | nil => rfl
  | cons a as ih => simp [oddCoordinates,eval_addHead,eval_timesSquare,ih,binomial,oddValue]

private theorem coeff_vanish {r n : ℕ} (h : n ≤ r) : powerSumCoeff r n = 0 := by
  apply Finset.sum_eq_zero; intro d hd
  exact binomial_vanish ((Nat.divisor_le hd).trans h)

private theorem coeff_diagonal (r : ℕ) : powerSumCoeff r (r+1) = 1 := by
  unfold powerSumCoeff
  rw [Finset.sum_eq_single (r+1), binomial_diagonal]
  · intro d hd hne
    have := Nat.divisor_le hd
    exact binomial_vanish (by omega)
  · simp

private theorem eval_vanish {k n : ℕ} (cs : List ℚ) (h : n ≤ k) :
    evaluate powerSumCoeff k cs n = 0 := by
  induction cs generalizing k with
  | nil => rfl
  | cons a as ih => simp [evaluate, coeff_vanish h, ih (show n ≤ k+1 by omega)]

/-- Expanding the divisors of `n` commutes with any finite rational combination. -/
theorem evaluate_powerSum (k n : ℕ) (cs : List ℚ) :
    evaluate powerSumCoeff k cs n = ∑ d ∈ n.divisors, evaluate binomial k cs d := by
  induction cs generalizing k with
  | nil => simp [evaluate]
  | cons a as ih => simp [evaluate,powerSumCoeff,ih,Finset.sum_add_distrib,Finset.mul_sum]

/-- The triangular leading coefficients determine the coefficient ring of all coordinates. -/
theorem coordinates_mem (S : Subring ℚ) (cs : List ℚ) (k : ℕ)
    (h : ∀ n, evaluate powerSumCoeff k cs n ∈ S) : ∀ a ∈ cs, a ∈ S := by
  induction cs generalizing k with
  | nil => simp
  | cons a as ih =>
    have ha := h (k+1)
    simp only [evaluate, coeff_diagonal, Nat.cast_one, mul_one,
      eval_vanish as (Nat.le_refl (k+1)), add_zero] at ha
    have htail (n : ℕ) : evaluate powerSumCoeff (k+1) as n ∈ S := by
      have hm := S.mul_mem ha (natCast_mem S (powerSumCoeff k n))
      simpa [evaluate] using S.sub_mem (h n) hm
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih (k+1) htail b hb

/-- Coefficient form of `p2:prop:depthoneintegral`. A finite rational
combination of odd divisor sums with coefficients in a subring `S` of ℚ is
an `S`-linear combination of the specialized power sums `P₁,P₂,…`.
The constant Fourier coefficient can be chosen independently in `S`.
Taking `S` to be the integers or their localization gives the two assertions. -/
theorem depth_one_integral (S : Subring ℚ) (cs : List ℚ)
    (h : ∀ n : ℕ, (∑ d ∈ n.divisors, oddValue cs d) ∈ S) :
    ∃ bs : List ℚ, (∀ b ∈ bs, b ∈ S) ∧
      ∀ n : ℕ, (∑ d ∈ n.divisors, oddValue cs d) = evaluate powerSumCoeff 0 bs n := by
  have he (n : ℕ) : evaluate powerSumCoeff 0 (oddCoordinates cs) n =
      ∑ d ∈ n.divisors, oddValue cs d := by simp [evaluate_powerSum,oddCoordinates_spec]
  exact ⟨oddCoordinates cs,coordinates_mem S _ 0 (fun n => (he n).symm ▸ h n),fun n => (he n).symm⟩

/-- Linear independence of the positive-degree power sums over ℚ. The theorem
allows coefficients padded by zeros at the end of the list. -/
theorem coordinates_zero (k : ℕ) (cs : List ℚ)
    (h : ∀ n, evaluate powerSumCoeff k cs n = 0) : ∀ a ∈ cs, a = 0 := by
  induction cs generalizing k with
  | nil => simp
  | cons a as ih =>
    have ha := h (k+1)
    simp only [evaluate, coeff_diagonal, Nat.cast_one, mul_one,
      eval_vanish as (Nat.le_refl (k+1)), add_zero] at ha
    have ht (n : ℕ) : evaluate powerSumCoeff (k+1) as n = 0 := by simpa [evaluate,ha] using h n
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih _ ht _ hb

noncomputable section

/-- Fourier multiplier `-4j/B_{2j}` for the normalized Eisenstein series,
where `j = r+1` so that the first member is `E₂`. -/
def eisensteinScale (r : ℕ) : ℚ := -4*((r : ℚ)+1) / bernoulli (2*(r+1))

/-- Fourier coefficients of `E_{2r+2}` in the normalization of the thesis. -/
def eisensteinCoeff (r n : ℕ) : ℚ :=
  if n=0 then 1 else eisensteinScale r * ∑ d ∈ n.divisors, (d : ℚ)^(2*r+1)

private def linearEisenstein (k : ℕ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | a :: as, n => a*eisensteinCoeff k n + linearEisenstein (k+1) as n

private def weighted (k : ℕ) : List ℚ → List ℚ
  | [] => []
  | a :: as => (a*eisensteinScale k) :: weighted (k+1) as

private theorem linearEisenstein_pos (k n : ℕ) (hn : n ≠ 0) (cs : List ℚ) :
    linearEisenstein k cs n = ∑ d ∈ n.divisors, (d : ℚ)^(2*k)*oddValue (weighted k cs) d := by
  induction cs generalizing k with
  | nil => simp [linearEisenstein,weighted,oddValue]
  | cons a as ih =>
    simp only [linearEisenstein,weighted,oddValue,eisensteinCoeff,ite_eq_right hn,ih,
      ← mul_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _
    rw [show 2*(k+1)=2*k+2 by omega, pow_add, pow_succ]; ring

/-- An arbitrary rational linear combination of `1,E₂,E₄,…`, expressed by its
Fourier coefficients. Entries inside `cs` can vanish, allowing any finite selection. -/
def mixedCoeffs (a : ℚ) (cs : List ℚ) (n : ℕ) : ℚ :=
  (if n=0 then a else 0) + linearEisenstein 0 cs n

/-- `p2:prop:depthoneintegral` for the actual Fourier coefficients of the
normalized Eisenstein series. In particular the theorem applies to the embedded
integers and to every prime localization inside ℚ. -/
theorem depth_one_eisenstein (S : Subring ℚ) (a : ℚ) (cs : List ℚ)
    (h : ∀ n, mixedCoeffs a cs n ∈ S) :
    ∃ c ∈ S, ∃ bs : List ℚ, (∀ b ∈ bs, b ∈ S) ∧
      ∀ n, mixedCoeffs a cs n = (if n=0 then c else 0) + evaluate powerSumCoeff 0 bs n := by
  have he (n : ℕ) (hn : n ≠ 0) : mixedCoeffs a cs n = ∑ d ∈ n.divisors, oddValue (weighted 0 cs) d := by
    simp [mixedCoeffs,hn,linearEisenstein_pos 0 n hn]
  have hs (n : ℕ) : (∑ d ∈ n.divisors, oddValue (weighted 0 cs) d) ∈ S := by
    by_cases hn : n=0
    · simp [hn]
    · exact he n hn ▸ h n
  obtain ⟨bs,hbs,hh⟩ := depth_one_integral S _ hs
  refine ⟨mixedCoeffs a cs 0,h 0,bs,hbs,?_⟩; intro n
  by_cases hn : n=0
  · simp [hn,eval_vanish bs (Nat.le_refl 0)]
  · simp [hn,he n hn,hh n]

end
end Thesis.Schur.DepthOne
