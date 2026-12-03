import Thesis.Tableaux.WordCharacter
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Proof of Lemma 2.31 by word length and induction on the factors -/
namespace Thesis.Tableaux.Words
noncomputable section
open Classical
universe u v w
variable {K : Type u} {A : Type v} {B : Type w} [CommRing K] [NonUnitalCommRing B] [Module K B]
variable [IsScalarTower K B B] [SMulCommClass K B B]

/-- The structure constants in the given basis. -/
def structureConstants (b : Module.Basis A K B) (x y : A) : A →₀ K := b.repr (b x * b y)

/-- Projection onto the homogeneous word-length-one component, identified with the letter module. -/
def oneLetterPart (b : Module.Basis A K B) : WordPolynomial K A →ₗ[K] B :=
  Finsupp.linearCombination K (fun w : List A => match w with
    | [a] => b a
    | _ => 0)

/-- Iterated quasi-shuffle of the nonempty list of basis letters starting with a. -/
def letterProduct (b : Module.Basis A K B) (a : A) : List A → WordPolynomial K A
  | [] => Finsupp.single [a] 1
  | c::cs => product (structureConstants b) (Finsupp.single [a] 1) (letterProduct b c cs)

/-- Iterated product in the possibly nonunital algebra of letters. -/
def diamondProduct (b : Module.Basis A K B) (a : A) : List A → B
  | [] => b a
  | c::cs => b a * diamondProduct b c cs

/-- A quasi-shuffle never merges two letters of the same word. -/
theorem length_bound (d : A → A → (A →₀ K)) (u v : List A)
    (t : K × List A) (ht : t ∈ quasiShuffle d u v) :
    u.length ≤ t.2.length ∧ v.length ≤ t.2.length := by
  cases u with
  | nil =>
    simp [quasiShuffle] at ht
    subst t
    simp
  | cons a u =>
    cases v with
    | nil =>
      simp [quasiShuffle] at ht
      subst t
      simp
    | cons b v =>
      rw [quasiShuffle] at ht
      simp only [List.mem_append,prepend,List.mem_map,merged,List.mem_flatMap] at ht
      rcases ht with ((⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)|⟨z,_,q,hq,rfl⟩)
      · have h := length_bound d u (b::v) q hq
        simp only [List.length_cons] at *
        omega
      · have h := length_bound d (a::u) v q hq
        simp only [List.length_cons] at *
        omega
      · have h := length_bound d u v q hq
        simp only [List.length_cons] at *
        omega
termination_by u.length+v.length

omit [IsScalarTower K B B] [SMulCommClass K B B] in
private theorem projection_collect (b : Module.Basis A K B) (p : Terms K A) :
    oneLetterPart b (collect p) =
    (p.map fun t => t.1 • (match t.2 with | [a] => b a | _ => 0)).sum := by
  induction p with
  | nil => simp [collect]
  | cons t p ih => simp [collect,ih,oneLetterPart] at *

omit [IsScalarTower K B B] [SMulCommClass K B B] in
private theorem no_short_terms (b : Module.Basis A K B) (p : Terms K A)
    (h : ∀ t ∈ p, 2 ≤ t.2.length) : oneLetterPart b (collect p) = 0 := by
  rw [projection_collect]
  induction p with
  | nil => rfl
  | cons t p ih =>
    have ht := h t (by simp)
    have hp := ih (fun u hu => h u (by simp [hu]))
    rcases t with ⟨k,w⟩
    cases w with
    | nil => simp at ht
    | cons c cs => cases cs <;> simp_all

omit [IsScalarTower K B B] [SMulCommClass K B B] in
private theorem one_by_one (b : Module.Basis A K B) (a c : A) :
    oneLetterPart b (collect (quasiShuffle (structureConstants b) [a] [c])) = b a * b c := by
  rw [projection_collect]
  simp [quasiShuffle,prepend,merged,expansion,List.map_flatMap,List.flatMap_map,
    structureConstants]
  rw [← List.map_eq_flatMap, Finset.sum_map_toList]
  exact b.linearCombination_repr _

/-- Adding one factor can contribute to length one only through an existing
word of length zero or one. -/
private theorem projection_product (b : Module.Basis A K B) (a : A) (P : WordPolynomial K A) :
    oneLetterPart b (product (structureConstants b) (Finsupp.single [a] 1) P) =
      P [] • b a + b a * oneLetterPart b P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy,add_smul,mul_add]; exact add_add_add_comm ..
  | single w k =>
    simp only [product,Finsupp.linearCombination_single,one_smul,map_smul]
    cases w with
    | nil => simp [quasiShuffle,collect,oneLetterPart]
    | cons c cs =>
      cases cs with
      | nil => rw [one_by_one]; simp [oneLetterPart,mul_smul_comm]
      | cons e es =>
        have hn := no_short_terms b (quasiShuffle (structureConstants b) [a] (c::e::es))
          (fun t ht => by have h := (length_bound _ _ _ t ht).2; simp only [List.length_cons] at h; omega)
        rw [hn]
        simp [oneLetterPart]

private theorem empty_collect (p : Terms K A) (h : ∀ t ∈ p, t.2 ≠ []) :
    (collect p) [] = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have ht := h t (by simp)
    have hp := ih (fun u hu => h u (by simp [hu]))
    simp [collect,ht,hp]

omit [IsScalarTower K B B] [SMulCommClass K B B] in
private theorem no_empty_product (b : Module.Basis A K B) (a : A) (P : WordPolynomial K A) :
    (product (structureConstants b) (Finsupp.single [a] 1) P) [] = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single w k =>
    simp only [product,Finsupp.linearCombination_single,one_smul,Finsupp.smul_apply]
    rw [empty_collect]
    · simp
    · intro t ht he
      have h := (length_bound _ _ _ t ht).1
      simp [he] at h

omit [IsScalarTower K B B] [SMulCommClass K B B] in
private theorem nonempty_letterProduct (b : Module.Basis A K B) (a : A) (as : List A) :
    (letterProduct b a as) [] = 0 := by
  cases as with
  | nil => simp [letterProduct]
  | cons c cs => exact no_empty_product b a _

/-- Induction on the number of factors gives the fully merged letter. -/
theorem full_merge (b : Module.Basis A K B) (a : A) (as : List A) :
    oneLetterPart b (letterProduct b a as) = diamondProduct b a as := by
  induction as generalizing a with
  | nil => simp [oneLetterPart,letterProduct,diamondProduct]
  | cons c cs ih => rw [letterProduct,projection_product,nonempty_letterProduct,zero_smul,
      zero_add,ih,diamondProduct]

end
end Thesis.Tableaux.Words
