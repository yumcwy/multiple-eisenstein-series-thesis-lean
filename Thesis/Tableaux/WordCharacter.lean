import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Tactic.Ring

/-! # Finite ordered evaluations and general quasi-shuffles

A merge of two basis letters may be an arbitrary finite linear combination.
We keep every weighted contribution in the recursion and sum the coefficients
on evaluation. The single-site character is proved from the word-length cases of Lemma 2.40 in `SingleSite`.
-/

namespace Thesis.Tableaux.Words
noncomputable section
open Classical

variable {A : Type*} {K : Type*} [CommSemiring K] {S : Type*} [CommSemiring S] [Algebra K S]

abbrev Terms (K A : Type*) := List (K × List A)

def prepend (c : K) (a : A) (P : Terms K A) : Terms K A :=
  P.map (fun t => (c*t.1, a::t.2))

def merged (v : List (K × A)) (P : Terms K A) : Terms K A :=
  v.flatMap (fun e => prepend e.1 e.2 P)

def expansion (d : A →₀ K) : List (K × A) :=
  d.support.toList.map fun i => (d i, i)

/-- Quasi-shuffle recursion for arbitrary structure constants. The argument
d specifies every K-bilinear operation on the free K-module of letters. -/
def quasiShuffle (d : A → A → (A →₀ K)) : List A → List A → Terms K A
  | [], v => [(1,v)]
  | a::u, [] => [(1,a::u)]
  | a::u, b::v =>
    prepend 1 a (quasiShuffle d u (b::v)) ++ prepend 1 b (quasiShuffle d (a::u) v) ++
      merged (expansion (d a b)) (quasiShuffle d u v)
termination_by u v => u.length + v.length

/-- Strictly increasing word sum: the first factor is unused, or is used for
the first letter of the word. -/
def wordValue : List (A → S) → List A → S
  | [], [] => 1
  | [], _::_ => 0
  | _::_, [] => 1
  | f::fs, a::u => wordValue fs (a::u) + f a * wordValue fs u

@[simp] theorem wordValue_nil (fs : List (A → S)) : wordValue fs [] = 1 := by
  cases fs <;> rfl

def evaluate (fs : List (A → S)) (P : Terms K A) : S :=
  (P.map (fun t => algebraMap K S t.1 * wordValue fs t.2)).sum

/-! Passing from lists of contributions to finite word polynomials combines
equal words over K. Both the evaluation and the two input slots of the
quasi-shuffle are linear maps. -/

abbrev WordPolynomial (K A : Type*) [Zero K] := List A →₀ K

def collect : Terms K A → WordPolynomial K A
  | [] => 0
  | t::ts => Finsupp.single t.2 t.1 + collect ts

def evaluation (fs : List (A → S)) : WordPolynomial K A →ₗ[K] S :=
  Finsupp.linearCombination K (wordValue fs)

theorem evaluation_collect (fs : List (A → S)) (P : Terms K A) :
    evaluation fs (collect P) = evaluate fs P := by
  induction P with
  | nil => simp [collect,evaluate]
  | cons t ts ih =>
    rw [collect,map_add,ih]
    simp [evaluation,evaluate,Algebra.smul_def]

/-- The bilinear quasi-shuffle on finitely supported word polynomials. -/
def product (d : A → A → (A →₀ K)) :
    WordPolynomial K A →ₗ[K] WordPolynomial K A →ₗ[K] WordPolynomial K A :=
  Finsupp.linearCombination K fun u =>
    Finsupp.linearCombination K fun v => collect (quasiShuffle d u v)

/-- For a one-element ordered set, the evaluation is the single-letter
character rho of Lemma `p1:lem:rho-f-character`. -/
theorem singleton_rho (f : A → S) (a : A) (v : List A) :
    wordValue [f] (a::v) = if v = [] then f a else 0 := by
  cases v <;> simp [wordValue]

end
end Thesis.Tableaux.Words
