import Thesis.Tableaux.Deconcatenation
import Mathlib.Order.Preorder.Finite

/-! # Linearization of a column

The column section in the proof of `p1:prop:L-alghom`, expressed on every
word coefficient. It also gives the column part of `p1:ex:linearization`.
-/

namespace Thesis.Tableaux
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance 1] Fintype.ofFinite

def column (n : Nat) : SkewShape where
  outer := {
    contains := fun x => x.1 < n ∧ x.2 = 0
    down := by
      intro x y h hy
      exact ⟨Nat.lt_of_le_of_lt h.1 hy.1, by have := h.2; have := hy.2; omega⟩
    bounded := ⟨n+1, fun x hx => ⟨by have := hx.1; omega, by have := hx.2; omega⟩⟩ }
  inner := {
    contains := fun _ => False
    down := fun _ h => h
    bounded := ⟨0, fun _ h => h.elim⟩ }
  included := fun h => h.elim

def columnCell (n : Nat) : Fin n ≃ Cell (column n) where
  toFun i := ⟨(i.val,0), ⟨i.isLt,rfl⟩, fun h => h⟩
  invFun x := ⟨x.val.1,x.property.1.1⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl x.property.1.2.symm)

variable {n r : Nat} {B : Type*} [CommMonoid B]

theorem strict_column (f : Filling (column n) r) :
    StrictMono (fun i => f.val (columnCell n i)) :=
  fun _ _ h => f.property.2 _ _ rfl h

theorem column_alphabet_size (f : Filling (column n) r) (h : ∀ i, ∃ x, f.val x = i) :
    n = r := by
  have surj : Function.Surjective (fun i => f.val (columnCell n i)) := by
    intro i
    obtain ⟨x,hx⟩ := h i
    exact ⟨(columnCell n).symm x, by simpa using hx⟩
  simpa using Fintype.card_congr
    (Equiv.ofBijective _ ⟨(strict_column f).injective, surj⟩)

def rowNumber (n : Nat) : Filling (column n) n :=
  ⟨(columnCell n).symm, ⟨fun _ _ hr _ => Nat.le_of_eq hr, fun _ _ _ hr => hr⟩⟩

private theorem column_unique (f : Filling (column n) n) : f = rowNumber n := by
  apply Subtype.ext
  funext x
  have h := (strict_column f).apply_eq (x := (columnCell n).symm x)
  simpa [rowNumber] using h

private instance : Unique (Filling (column n) n) where
  default := rowNumber n
  uniq := column_unique

private def cellAt (i : Fin n) : fiber (rowNumber n) i.val := ⟨columnCell n i,rfl⟩

private instance (i : Fin n) : Subsingleton (fiber (rowNumber n) i.val) where
  allEq x y := by
    apply Subtype.ext
    apply (columnCell n).symm.injective
    exact Fin.ext (x.property.trans y.property.symm)

private theorem rowNumber_spells (a b : Fin n → B) :
    spells (fun x => a ((columnCell n).symm x)) b (rowNumber n) ↔ a = b := by
  constructor
  · intro h
    funext i
    have hi := (h i).2
    rwa [Fintype.prod_subsingleton _ (cellAt i)] at hi
  · rintro rfl i
    refine ⟨⟨cellAt i⟩, ?_⟩
    rw [Fintype.prod_subsingleton _ (cellAt i)]
    rfl

/-- Every word of the same length has coefficient one exactly when it reads
the labels of the column from top to bottom. -/
theorem column_word (a b : Fin n → B) :
    wordCoefficient (fun x => a ((columnCell n).symm x)) b =
      if a = b then 1 else 0 := by
  unfold wordCoefficient
  rw [Fintype.sum_unique]
  change (if spells _ b (rowNumber n) then 1 else 0) = _
  rw [rowNumber_spells]
  by_cases he : a = b <;> simp [he]

/-- All words of a different length have coefficient zero. -/
theorem column_wrong_length (h : n ≠ r) (a : Fin n → B) (b : Fin r → B) :
    wordCoefficient (fun x => a ((columnCell n).symm x)) b = 0 := by
  unfold wordCoefficient
  apply Finset.sum_eq_zero
  intro f _
  have hn : ¬ spells (fun x => a ((columnCell n).symm x)) b f := by
    intro hs
    apply h (column_alphabet_size f ?_)
    intro i
    obtain ⟨x⟩ := (hs i).1
    exact ⟨x.val, Fin.ext x.property⟩
  simp [hn]

end
end Thesis.Tableaux
