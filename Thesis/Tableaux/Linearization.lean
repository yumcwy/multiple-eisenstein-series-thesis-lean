import Thesis.Tableaux.Deconcatenation
import Thesis.Tableaux.SingleSite
import Mathlib.Algebra.Algebra.Unitization

/-! # Linearization with an arbitrary bilinear product on letters

The finite module of words carries the recursively defined quasi-shuffle
of `Thesis.Tableaux.Words`. Each semistandard decomposition contributes its
tensor word of block products, expanded multilinearly in the given basis.
-/
namespace Thesis.Tableaux
namespace Words

noncomputable section
open Classical
open scoped BigOperators

variable {K A : Type*} [CommRing K]
variable {S : Type*} [CommRing S] [Algebra K S]

def consLetter (a : A) : WordPolynomial K A →ₗ[K] WordPolynomial K A :=
  Finsupp.lmapDomain K K (List.cons a)

def consVector (x : A →₀ K) (P : WordPolynomial K A) : WordPolynomial K A :=
  Finsupp.linearCombination K (fun a => consLetter a P) x

/-- The multilinear expansion of an ordered word of vectors in the basis of letters. -/
def tensorWord : List (A →₀ K) → WordPolynomial K A
  | [] => Finsupp.single [] 1
  | x::xs => consVector x (tensorWord xs)

private theorem evaluation_consLetter (f : A → S) (fs : List (A → S)) (a : A) (P : WordPolynomial K A) :
    evaluation (f::fs) (consLetter a P) =
    evaluation fs (consLetter a P) + f a * evaluation fs P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv,mul_add]; ring
  | single v k =>
    simp [consLetter,evaluation,Finsupp.lmapDomain_apply,wordValue,Algebra.smul_def]
    ring

private theorem evaluation_consLetter_nil (a : A) (P : WordPolynomial K A) :
    evaluation ([] : List (A → S)) (consLetter a P) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single v k => simp [consLetter,evaluation,Finsupp.lmapDomain_apply,wordValue]

theorem evaluation_consVector (f : A → S) (fs : List (A → S)) (x : A →₀ K) (P : WordPolynomial K A) :
    evaluation (f::fs) (consVector x P) = evaluation fs (consVector x P) +
      Finsupp.linearCombination K f x * evaluation fs P := by
  induction x using Finsupp.induction_linear with
  | zero => simp [consVector]
  | add x y hx hy =>
    simp only [consVector,map_add] at hx hy ⊢
    rw [hx,hy]
    ring
  | single a k =>
    simp only [consVector,Finsupp.linearCombination_single,map_smul,evaluation_consLetter]
    simp [Algebra.smul_def]
    ring

private theorem evaluation_consVector_nil (x : A →₀ K) (P : WordPolynomial K A) :
    evaluation ([] : List (A → S)) (consVector x P) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp [consVector]
  | add u v hu hv => simp only [consVector,map_add] at hu hv ⊢; rw [hu,hv,add_zero]
  | single a k => simp [consVector,evaluation_consLetter_nil]

theorem evaluation_tensorWord (fs : List (A → S)) (v : List (A →₀ K)) :
    evaluation fs (tensorWord v) = wordValue (fs.map (fun f => Finsupp.linearCombination K f)) v := by
  induction fs generalizing v with
  | nil =>
    cases v with
    | nil => simp [evaluation,tensorWord,wordValue]
    | cons x xs => exact evaluation_consVector_nil _ _
  | cons f fs ih =>
    cases v with
    | nil => simp [evaluation,tensorWord]
    | cons x xs =>
      rw [tensorWord,evaluation_consVector, ← tensorWord,ih,ih]
      rfl

end
end Words

noncomputable section
open Classical
open scoped BigOperators
attribute [local instance 1] Fintype.ofFinite
universe u
variable {K A B : Type u} [CommRing K] [NonUnitalCommRing B] [Module K B]
variable [IsScalarTower K B B] [SMulCommClass K B B]
variable {s : SkewShape} {n : Nat}

instance (s : SkewShape) (n : Nat) : Finite (Packed s n) := by
  unfold Packed
  infer_instance

/-- A packed filling has at most one rank for each cell. -/
theorem packed_bound (f : Packed s n) : n ≤ Fintype.card (Cell s) := by
  simpa using Fintype.card_le_of_surjective f.val f.property.2

/-- Block products are taken in the unitization. Every rank in a packed
filling is occupied, so each such product lies in the original algebra. -/
def blockWord (b : Module.Basis A K B) (lab : Cell s → B) (f : Packed s n) : List (A →₀ K) :=
  List.ofFn (fun i : Fin n =>
    b.repr (∏ x : {x : Cell s // f.val x = i}, (lab x.val : Unitization K B)).snd)

/-- The thesis map on one labelled skew tableau. The rank bound is intrinsic
to its shape, and repeated words are combined in the free K-module. -/
def linearization (b : Module.Basis A K B) (lab : Cell s → B) : Words.WordPolynomial K A :=
  ∑ r : Fin (Fintype.card (Cell s)+1), ∑ f : Packed s r.val,
    Words.tensorWord (blockWord b lab f)

theorem evaluation_linearization {S : Type*} [CommRing S] [Algebra K S]
    (fs : List (A → S)) (b : Module.Basis A K B) (lab : Cell s → B) :
    Words.evaluation fs (linearization b lab) =
    ∑ r : Fin (Fintype.card (Cell s)+1), ∑ f : Packed s r.val,
      Words.wordValue (fs.map (fun g => Finsupp.linearCombination K g)) (blockWord b lab f) := by
  simp [linearization, Words.evaluation_tensorWord]

end
end Thesis.Tableaux
