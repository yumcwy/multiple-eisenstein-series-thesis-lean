import Thesis.Tableaux.Product
import Thesis.Tableaux.IntervalAssociativity

/-! # A geometric realization of the tableau product -/
namespace Thesis.Tableaux
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance 1] Fintype.ofFinite

namespace Ferrers
/-- A square bound on a Ferrers diagram, used only to choose the translation. -/
def bound (d : Ferrers) : Nat := Classical.choose d.bounded
theorem lt_bound {d : Ferrers} {x : Position} (hx : d.contains x) :
    x.1 < d.bound ∧ x.2 < d.bound := Classical.choose_spec d.bounded x hx

/-- The upper right and lower left diagrams, including the common filled rectangle
needed to realize the construction as the difference of two Ferrers diagrams. -/
def juxtapose (d e : Ferrers) (h w : Nat) (he : ∀ x, e.contains x → x.2 < w) : Ferrers where
  contains := fun x => (x.1 < h ∧ (x.2 < w ∨ d.contains (x.1,x.2-w))) ∨
    (h ≤ x.1 ∧ e.contains (x.1-h,x.2))
  down := by
    rintro x y ⟨hr,hc⟩ (⟨hy,hyc|hyc⟩|⟨hy,hyd⟩)
    · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
    · exact Or.inl ⟨by omega,Or.inr (d.down (y := (y.1,y.2-w)) ⟨hr,Nat.sub_le_sub_right hc w⟩ hyc)⟩
    · by_cases hx : x.1 < h
      · have hw := he _ hyd
        exact Or.inl ⟨hx,Or.inl (by dsimp at hw; omega)⟩
      · exact Or.inr ⟨by omega,e.down (y := (y.1-h,y.2)) ⟨Nat.sub_le_sub_right hr h,hc⟩ hyd⟩
  bounded := by
    refine ⟨h+w+d.bound+e.bound, ?_⟩
    rintro x (⟨hx,hc|hc⟩|⟨hx,hc⟩)
    · omega
    · have hb := lt_bound hc
      dsimp at hb
      omega
    · have hb := lt_bound hc
      dsimp at hb
      omega
end Ferrers

def productShape (s t : SkewShape) : SkewShape where
  outer := s.outer.juxtapose t.outer s.outer.bound t.outer.bound (fun _ h => (Ferrers.lt_bound h).2)
  inner := s.inner.juxtapose t.inner s.outer.bound t.outer.bound (fun _ h => (Ferrers.lt_bound (t.included h)).2)
  included := by
    rintro _ (⟨hr,hc|hc⟩|⟨hr,hc⟩)
    · exact Or.inl ⟨hr,Or.inl hc⟩
    · exact Or.inl ⟨hr,Or.inr (s.included hc)⟩
    · exact Or.inr ⟨hr,t.included hc⟩

variable {s t : SkewShape}

private def topCell (s t : SkewShape) (x : Cell s) : Cell (productShape s t) :=
  ⟨(x.val.1,t.outer.bound+x.val.2), by
    have hr := (Ferrers.lt_bound x.property.1).1
    have hc : ¬t.outer.bound+x.val.2 < t.outer.bound := by omega
    have h : ¬s.outer.bound ≤ x.val.1 := by omega
    simpa [productShape,Ferrers.juxtapose,hr,hc,h] using x.property⟩

private def bottomCell (s t : SkewShape) (x : Cell t) : Cell (productShape s t) :=
  ⟨(s.outer.bound+x.val.1,x.val.2), by
    have h : ¬s.outer.bound+x.val.1 < s.outer.bound := by omega
    simpa [productShape,Ferrers.juxtapose,h] using x.property⟩

private def placeCell : Cell s ⊕ Cell t → Cell (productShape s t) := Sum.elim (topCell s t) (bottomCell s t)

private theorem place_bijective : Function.Bijective (@placeCell s t) := by
  constructor
  · rintro (x|x) (y|y) he
    all_goals
      have hr := congrArg (fun q : Cell (productShape s t) => q.val.1) he
      have hc := congrArg (fun q : Cell (productShape s t) => q.val.2) he
      simp [placeCell,topCell,bottomCell] at hr hc
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext hr hc))
    · have := (Ferrers.lt_bound x.property.1).1
      omega
    · have := (Ferrers.lt_bound y.property.1).1
      omega
    · exact congrArg Sum.inr (Subtype.ext (Prod.ext hr hc))
  · intro x
    obtain ⟨⟨i,j⟩,hx⟩ := x
    by_cases hi : i < s.outer.bound
    · have hni := Nat.not_le.mpr hi
      simp [productShape,Ferrers.juxtapose,hi,hni] at hx
      have hw : ¬j < t.outer.bound := Nat.not_lt.mpr hx.2.1
      simp [hw] at hx
      refine ⟨.inl ⟨(i,j-t.outer.bound),hx.1,hx.2.2⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      change t.outer.bound+(j-t.outer.bound) = j
      omega
    · have hai := Nat.le_of_not_gt hi
      simp [productShape,Ferrers.juxtapose,hi,hai] at hx
      refine ⟨.inr ⟨(i-s.outer.bound,j),hx⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
      change s.outer.bound+(i-s.outer.bound) = i
      omega

private def fromFactors (s t : SkewShape) : Cell s ⊕ Cell t ≃ Cell (productShape s t) :=
  Equiv.ofBijective placeCell place_bijective

/-- The canonical product realizes the prescribed placement of the first
tableau above and to the right of the second one. -/
def geometricProduct (s t : SkewShape) : Placement s t (productShape s t) where
  cell := (fromFactors s t).symm
  row := by
    intro x y
    obtain ⟨x,rfl⟩ := (fromFactors s t).surjective x
    obtain ⟨y,rfl⟩ := (fromFactors s t).surjective y
    simp only [Equiv.symm_apply_apply]
    cases x with
    | inl x =>
      cases y with
      | inl y => simp [fromFactors,placeCell,rowStep,componentRel,topCell]
      | inr y =>
        have h := (Ferrers.lt_bound x.property.1).1
        simp [fromFactors,placeCell,rowStep,componentRel,topCell,bottomCell]
        omega
    | inr x =>
      cases y with
      | inl y =>
        have h := (Ferrers.lt_bound y.property.1).1
        simp [fromFactors,placeCell,rowStep,componentRel,topCell,bottomCell]
        omega
      | inr y => simp [fromFactors,placeCell,rowStep,componentRel,bottomCell]
  col := by
    intro x y
    obtain ⟨x,rfl⟩ := (fromFactors s t).surjective x
    obtain ⟨y,rfl⟩ := (fromFactors s t).surjective y
    simp only [Equiv.symm_apply_apply]
    cases x with
    | inl x =>
      cases y with
      | inl y => simp [fromFactors,placeCell,columnStep,componentRel,topCell]
      | inr y =>
        have h := (Ferrers.lt_bound y.property.1).2
        simp [fromFactors,placeCell,columnStep,componentRel,topCell,bottomCell]
        omega
    | inr x =>
      cases y with
      | inl y =>
        have h := (Ferrers.lt_bound x.property.1).2
        simp [fromFactors,placeCell,columnStep,componentRel,topCell,bottomCell]
        omega
      | inr y => simp [fromFactors,placeCell,columnStep,componentRel,bottomCell]

/-- The finite Schur sums multiply under the concrete placement from Proposition 2.39. -/
theorem geometric_schur_product {S : Type*} [CommSemiring S] {n : Nat}
    (a : Cell s → Fin n → S) (b : Cell t → Fin n → S) :
    (∑ f : Filling (productShape s t) n, ∏ x : Cell (productShape s t),
       (geometricProduct s t).join a b x (f.val x)) =
    (∑ f : Filling s n, ∏ x : Cell s, a x (f.val x)) *
    (∑ f : Filling t n, ∏ x : Cell t, b x (f.val x)) :=
  (geometricProduct s t).schur_product a b

end
end Thesis.Tableaux
