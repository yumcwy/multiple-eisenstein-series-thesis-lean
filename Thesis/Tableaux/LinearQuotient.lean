import Thesis.Tableaux.Column
import Thesis.Tableaux.Linearization
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The linearized space of labelled skew diagrams

A column is a section on basis words even for an arbitrary bilinear letter
product. Consequently the space of formal linear combinations of labelled
skew diagrams modulo the actual kernel of linearization is linearly
isomorphic to the full word module. Multiplication on the tableau quotient
requires the additional compatibility with independent unions.
-/

namespace Thesis.Tableaux
noncomputable section
open Classical
attribute [local instance 1] Fintype.ofFinite

universe u
variable {K A B : Type u} [CommRing K] [NonUnitalCommRing B] [Module K B]
variable [IsScalarTower K B B] [SMulCommClass K B B]

private def packedRowNumbers (n : Nat) : Packed (column n) n :=
  ⟨(rowNumber n).val,(rowNumber n).property, fun i => ⟨columnCell n i, rfl⟩⟩

private instance (n : Nat) : Unique (Packed (column n) n) where
  default := packedRowNumbers n
  uniq f := by
    apply Subtype.ext
    funext x
    let g : Filling (column n) n := ⟨f.val,f.property.1⟩
    have h := (strict_column g).apply_eq (x := (columnCell n).symm x)
    simpa [packedRowNumbers,rowNumber,g] using h

private def singletonFiber {n : Nat} (i : Fin n) :
    {x : Cell (column n) // (packedRowNumbers n).val x = i} :=
  ⟨columnCell n i,rfl⟩

private instance {n : Nat} (i : Fin n) :
    Subsingleton {x : Cell (column n) // (packedRowNumbers n).val x = i} where
  allEq x y := Subtype.ext ((columnCell n).symm.injective (x.property.trans y.property.symm))

private theorem blockWord_column {n : Nat} (b : Module.Basis A K B) (a : Fin n → A) :
    blockWord b (fun x => b (a ((columnCell n).symm x))) (packedRowNumbers n) =
      (List.ofFn a).map (fun z => Finsupp.single z (1 : K)) := by
  unfold blockWord
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  rw [Fintype.prod_subsingleton _ (singletonFiber i)]
  simp [singletonFiber]

theorem Words.tensorWord_basis (v : List A) :
    Words.tensorWord (v.map fun a => Finsupp.single a (1 : K)) = Finsupp.single v 1 := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    simp [Words.tensorWord,Words.consVector,Words.consLetter,ih,Finsupp.lmapDomain_apply]

theorem linearization_column {n : Nat} (b : Module.Basis A K B) (a : Fin n → A) :
    linearization b (fun x => b (a ((columnCell n).symm x))) =
      Finsupp.single (List.ofFn a) (1 : K) := by
  have hn : n = Fintype.card (Cell (column n)) := by
    simpa using Fintype.card_congr (columnCell n)
  let j : Fin (Fintype.card (Cell (column n))+1) := ⟨n,by omega⟩
  unfold linearization
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single (packedRowNumbers n)]
    · rw [blockWord_column,Words.tensorWord_basis]
    · intro f _ hne
      exact False.elim (hne (Subsingleton.elim _ _))
    · intro h
      exact False.elim (h (@Finset.mem_univ (Packed (column n) n) (Fintype.ofFinite _) _))
  · intro k _ hkj
    apply Finset.sum_eq_zero
    intro f _
    have hk := column_alphabet_size ⟨f.val,f.property.1⟩ f.property.2
    exact False.elim (hkj (Fin.ext hk.symm))
  · simp

structure Labelled (A : Type*) where
  shape : SkewShape
  label : Cell shape → A

def linearizationMap (b : Module.Basis A K B) :
    (Labelled A →₀ K) →ₗ[K] Words.WordPolynomial K A :=
  Finsupp.linearCombination K fun t => linearization b (fun x => b (t.label x))

theorem linearization_surjective (b : Module.Basis A K B) :
    Function.Surjective (linearizationMap b) := by
  intro V
  induction V using Finsupp.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add v w hv hw =>
    obtain ⟨x,hx⟩ := hv
    obtain ⟨y,hy⟩ := hw
    exact ⟨x+y,by rw [map_add,hx,hy]⟩
  | single v k =>
    let t : Labelled A := ⟨column v.length, fun x => v.get ((columnCell v.length).symm x)⟩
    refine ⟨Finsupp.single t k, ?_⟩
    simp only [linearizationMap,Finsupp.linearCombination_single,t]
    rw [linearization_column,List.ofFn_get]
    simp

/-- The kernel is that of the actual linearization map on labelled diagrams. -/
def linearizedWords (b : Module.Basis A K B) :
    ((Labelled A →₀ K) ⧸ LinearMap.ker (linearizationMap b)) ≃ₗ[K] Words.WordPolynomial K A :=
  (linearizationMap b).quotKerEquivOfSurjective (linearization_surjective b)

end
end Thesis.Tableaux
