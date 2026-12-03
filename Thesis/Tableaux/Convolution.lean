import Thesis.Tableaux
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Cutting the range of a finite multiple Schur series

The two-interval formula of Proposition `p1:prop.MSSconv` is proved for every
finite skew shape and every family of cell factors in a commutative semiring.
The offset lets the upper filling retain its position in the original alphabet.
-/

namespace Thesis.Tableaux

open scoped BigOperators

noncomputable section
open Classical

variable {s : SkewShape} {n p q : Nat}

instance finiteCells (s : SkewShape) : Finite (Cell s) := by
  obtain ⟨b, hb⟩ := s.outer.bounded
  let embed (x : Cell s) : Fin b × Fin b :=
    (⟨x.val.1, (hb _ x.property.1).1⟩, ⟨x.val.2, (hb _ x.property.1).2⟩)
  apply Finite.of_injective embed
  intro x y h
  exact Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) h)
    (congrArg (fun z => z.2.val) h))

/-- Every down-set of the skew diagram gives a cut between its inner and outer partitions. -/
abbrev Cut (s : SkewShape) :=
  {d : Cell s → Prop // ∀ {x y}, Northwest x.val y.val → d y → d x}

abbrev PartFilling {s : SkewShape} (d : Cell s → Prop) (n : Nat) :=
  {f : ∀ x, d x → Fin n //
    (∀ x y hx hy, x.val.1 = y.val.1 → x.val.2 ≤ y.val.2 → (f x hx).val ≤ (f y hy).val) ∧
    (∀ x y hx hy, x.val.2 = y.val.2 → x.val.1 < y.val.1 → (f x hx).val < (f y hy).val)}

abbrev Parts (s : SkewShape) (p q : Nat) :=
  (d : Cut s) × PartFilling d.val p × PartFilling (fun x => ¬ d.val x) q

def partsEquiv : CutFilling s p q ≃ Parts s p q where
  toFun c := ⟨⟨c.cut, c.ideal⟩, ⟨c.lower, c.lowerRow, c.lowerColumn⟩,
    ⟨c.upper, c.upperRow, c.upperColumn⟩⟩
  invFun u := ⟨u.1.val, u.1.property, u.2.1.val, u.2.2.val, u.2.1.property.1,
    u.2.1.property.2, u.2.2.property.1, u.2.2.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def splittingEquiv : Filling s (p+q) ≃ Parts s p q :=
  (Equiv.mk split glue glue_split split_glue).trans partsEquiv

attribute [local instance 1] Fintype.ofFinite

variable {R : Type*} [CommSemiring R]

/-- Product of the specified cell factors on either side of a cut. -/
def partTerm (w : Cell s → Nat → R) {d : Cell s → Prop}
    (a : Nat) (f : PartFilling d n) : R :=
  ∏ x : {x // d x}, w x.val (a + (f.val x.val x.property).val)

def term (w : Cell s → Nat → R) (f : Filling s n) : R :=
  ∏ x, w x (f.val x).val

/-- For one compatible pair of fillings, the product separates over its two sets of cells. -/
theorem term_glue (w : Cell s → Nat → R) (u : Parts s p q) :
    term w (splittingEquiv.symm u) = partTerm w 0 u.2.1 * partTerm w p u.2.2 := by
  let c := partsEquiv.symm u
  change (∏ x, w x (glueEntry c x).val) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype u.1.val]
  unfold partTerm
  congr 1
  · apply Finset.prod_congr (by ext; simp)
    intro x _
    have h := glue_lower c x.val x.property
    simpa [partTerm, c, partsEquiv] using congrArg (w x.val) h
  · apply Finset.prod_congr (by ext; simp)
    intro x _
    have h := glue_upper c x.val x.property
    simpa [partTerm, c, partsEquiv] using congrArg (w x.val) h

/-- The multiple Schur series of an alphabet of size p+q is the convolution
of the series of its first p and last q letters with respect to all diagram cuts. -/
theorem two_interval_convolution (w : Cell s → Nat → R) (p q : Nat) :
    (∑ f : Filling s (p+q), term w f) =
    ∑ d : Cut s, (∑ l : PartFilling d.val p, partTerm w 0 l) *
      ∑ h : PartFilling (fun x => ¬ d.val x) q, partTerm w p h := by
  rw [← (splittingEquiv (s := s) (p := p) (q := q)).symm.sum_comp (term w)]
  simp_rw [term_glue]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro d _
  change (∑ y : PartFilling d.val p × PartFilling (fun x => ¬ d.val x) q,
      partTerm w 0 y.1 * partTerm w p y.2) = _
  rw [Fintype.sum_mul_sum]
  convert! Fintype.sum_prod_type (fun y : PartFilling d.val p ×
      PartFilling (fun x => ¬ d.val x) q => partTerm w 0 y.1 * partTerm w p y.2) using 2
  ext
  simp

/-! ## Any finite list of consecutive intervals -/

def cutDiagram (d : Cut s) : Ferrers where
  contains x := s.inner.contains x ∨ ∃ y : Cell s, y.val = x ∧ d.val y
  down := by
    intro x y h hy
    rcases hy with hi | ⟨z, rfl, hz⟩
    · exact Or.inl (s.inner.down h hi)
    · by_cases hi : s.inner.contains x
      · exact Or.inl hi
      · let v : Cell s := ⟨x, s.outer.down h z.property.1, hi⟩
        exact Or.inr ⟨v,rfl,d.property h hz⟩
  bounded := by
    obtain ⟨n,hn⟩ := s.outer.bounded
    refine ⟨n, ?_⟩
    intro x hx
    rcases hx with hi | ⟨z,rfl,_⟩
    · exact hn _ (s.included hi)
    · exact hn _ z.property.1

theorem cutDiagram_mem (d : Cut s) (x : Cell s) :
    (cutDiagram d).contains x.val ↔ d.val x := by
  constructor
  · rintro (hi | ⟨y,hy,h⟩)
    · exact False.elim (x.property.2 hi)
    · exact Subtype.ext hy ▸ h
  · exact fun h => Or.inr ⟨x,rfl,h⟩

theorem cutDiagram_in_outer (d : Cut s) {x} (h : (cutDiagram d).contains x) :
    s.outer.contains x := by
  rcases h with hi | ⟨y,rfl,_⟩
  · exact s.included hi
  · exact y.property.1

def lowerShape (d : Cut s) : SkewShape :=
  ⟨cutDiagram d, s.inner, fun h => Or.inl h⟩

def upperShape (d : Cut s) : SkewShape :=
  ⟨s.outer, cutDiagram d, cutDiagram_in_outer d⟩

/-- Coordinate-preserving identification of a piece of the original diagram. -/
structure Piece (s : SkewShape) where
  shape : SkewShape
  region : Cell s → Prop
  cells : Cell shape ≃ {x // region x}
  coords : ∀ x, (cells x).val.val = x.val

def lowerPiece (d : Cut s) : Piece s where
  shape := lowerShape d
  region := d.val
  cells := {
    toFun := fun x =>
      let y : Cell s := ⟨x.val, cutDiagram_in_outer d x.property.1, x.property.2⟩
      ⟨y, (cutDiagram_mem d y).mp x.property.1⟩
    invFun := fun x => ⟨x.val.val,(cutDiagram_mem d x.val).mpr x.property,x.val.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  coords _ := rfl

def upperPiece (d : Cut s) : Piece s where
  shape := upperShape d
  region := fun x => ¬ d.val x
  cells := {
    toFun := fun x =>
      let y : Cell s := ⟨x.val, x.property.1, fun h => x.property.2 (Or.inl h)⟩
      ⟨y, fun h => x.property.2 ((cutDiagram_mem d y).mpr h)⟩
    invFun := fun x => ⟨x.val.val,x.val.property.1,
      fun h => x.property ((cutDiagram_mem d x.val).mp h)⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  coords _ := rfl

theorem Piece.symm_coords (a : Piece s) (x : {x // a.region x}) :
    (a.cells.symm x).val = x.val.val := by
  have h := (a.coords (a.cells.symm x)).symm
  simpa using h

def Piece.fillEquiv (a : Piece s) : Filling a.shape n ≃ PartFilling a.region n where
  toFun f := ⟨fun x hx => f.val (a.cells.symm ⟨x,hx⟩), by
    constructor
    · intro x y hx hy hr hc
      apply f.property.1 <;> simpa only [a.symm_coords] using ‹_›
    · intro x y hx hy hc hr
      apply f.property.2 <;> simpa only [a.symm_coords] using ‹_›⟩
  invFun f := ⟨fun x => f.val (a.cells x).val (a.cells x).property, by
    constructor
    · intro x y hr hc
      apply f.property.1 <;> simpa only [a.coords] using ‹_›
    · intro x y hc hr
      apply f.property.2 <;> simpa only [a.coords] using ‹_›⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg f.val (a.cells.symm_apply_apply x)
  right_inv f := by
    apply Subtype.ext
    funext x hx
    exact congrArg (fun z : {x // a.region x} => f.val z.val z.property) (a.cells.apply_symm_apply ⟨x,hx⟩)

def Piece.factors (a : Piece s) (w : Cell s → Nat → R) : Cell a.shape → Nat → R :=
  fun x => w (a.cells x).val

/-- Weighted sum on a skew diagram for the entries offset through offset+n−1. -/
def series (w : Cell s → Nat → R) (offset n : Nat) : R :=
  ∑ f : Filling s n, term (fun x j => w x (offset+j)) f

theorem Piece.partSum (a : Piece s) (w : Cell s → Nat → R) (offset n : Nat) :
    (∑ f : PartFilling a.region n, partTerm w offset f) =
      series (a.factors w) offset n := by
  rw [← (a.fillEquiv (n := n)).sum_comp (partTerm w offset)]
  unfold series
  apply Finset.sum_congr rfl
  intro f _
  unfold partTerm term
  rw [← a.cells.prod_comp]
  apply Finset.prod_congr rfl
  intro x _
  simp [Piece.factors, Piece.fillEquiv]

private theorem univ_irrel {α : Type*} (a b : Fintype α) :
    @Finset.univ α a = @Finset.univ α b :=
  congrArg (fun i => @Finset.univ α i) (Subsingleton.elim a b)

theorem series_cut (w : Cell s → Nat → R) (offset p q : Nat) :
    series w offset (p+q) =
    ∑ d : Cut s, series ((lowerPiece d).factors w) offset p *
      series ((upperPiece d).factors w) (offset+p) q := by
  conv_lhs => unfold series
  rw [two_interval_convolution]
  apply Finset.sum_congr rfl
  intro d _
  have shift (region : Cell s → Prop) (n a : Nat) :
      (∑ f : PartFilling region n, partTerm (fun x j => w x (offset+j)) a f) =
      ∑ f : PartFilling region n, partTerm w (offset+a) f := by
    apply Finset.sum_congr rfl
    intro f _
    simp only [partTerm, Nat.add_assoc]
  congr 1
  · rw [shift d.val p 0, Nat.add_zero]
    exact (lowerPiece d).partSum w offset p
  · calc
      _ = ∑ f : PartFilling (upperPiece d).region q, partTerm w (offset+p) f := by
        convert! shift (upperPiece d).region q p using 2
        apply univ_irrel
      _ = _ := (upperPiece d).partSum w (offset+p) q

/-- Ordered convolution evaluated on a tableau. Each choice of cut removes a
lower skew piece, and the next cut is taken inside the remaining upper piece. -/
def intervalConvolution {s : SkewShape} (w : Cell s → Nat → R)
    (offset : Nat) : List Nat → R
  | [] => series w offset 0
  | n :: ns => ∑ d : Cut s, series ((lowerPiece d).factors w) offset n *
      intervalConvolution ((upperPiece d).factors w) (offset+n) ns

/-- Proposition `p1:prop.MSSconv` on labelled tableaux for an arbitrary
number of consecutive intervals, including intervals of length zero. -/
theorem intervals_convolution (ns : List Nat) (w : Cell s → Nat → R) (offset : Nat) :
    series w offset ns.sum = intervalConvolution w offset ns := by
  induction ns generalizing s offset with
  | nil => rfl
  | cons n ns ih =>
    rw [List.sum_cons, series_cut, intervalConvolution]
    apply Finset.sum_congr rfl
    intro d _
    rw [ih]

end
end Thesis.Tableaux
