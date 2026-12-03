import Thesis.Tableaux.TableauCharacter

/-! # Products of tableaux in disjoint rows and columns -/
namespace Thesis.Tableaux
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance 1] Fintype.ofFinite

/-- Rows and columns of separate factors carry no cross-inequalities. -/
def rowStep {s : SkewShape} (x y : Cell s) : Prop :=
  x.val.1 = y.val.1 ∧ x.val.2 ≤ y.val.2

def columnStep {s : SkewShape} (x y : Cell s) : Prop :=
  x.val.2 = y.val.2 ∧ x.val.1 < y.val.1

def componentRel {X Y : Type*} (p : X → X → Prop) (q : Y → Y → Prop) :
    X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl y => p x y
  | .inr x, .inr y => q x y
  | _, _ => False

/-- A realization of the product in a skew shape, witnessed solely by its cells
and the row/column comparisons between them. -/
structure Placement (s t v : SkewShape) where
  cell : Cell v ≃ Cell s ⊕ Cell t
  row : ∀ x y, rowStep x y ↔ componentRel rowStep rowStep (cell x) (cell y)
  col : ∀ x y, columnStep x y ↔ componentRel columnStep columnStep (cell x) (cell y)

variable {s t v : SkewShape} {n : Nat}

private theorem semistandard_iff {s : SkewShape} (f : Cell s → Fin n) :
    Semistandard f ↔
    (∀ x y, rowStep x y → f x ≤ f y) ∧ (∀ x y, columnStep x y → f x < f y) := by
  constructor <;> rintro ⟨a,b⟩
  · exact ⟨fun x y h => a x y h.1 h.2,fun x y h => b x y h.1 h.2⟩
  · exact ⟨fun x y hr hc => a x y ⟨hr,hc⟩,fun x y hc hr => b x y ⟨hc,hr⟩⟩

private theorem placement_law {X Y Z V : Type*} (e : Z ≃ X ⊕ Y)
    (a : X → X → Prop) (b : Y → Y → Prop) (c : Z → Z → Prop)
    (h : ∀ x y, c x y ↔ componentRel a b (e x) (e y))
    (f : Z → V) (R : V → V → Prop) :
    (∀ x y, c x y → R (f x) (f y)) ↔
    (∀ x y, a x y → R (f (e.symm (.inl x))) (f (e.symm (.inl y)))) ∧
    (∀ x y, b x y → R (f (e.symm (.inr x))) (f (e.symm (.inr y)))) := by
  constructor
  · intro hf
    exact ⟨fun x y hxy => hf _ _ ((h _ _).mpr (by simpa only [Equiv.apply_symm_apply,componentRel] using hxy)),
      fun x y hxy => hf _ _ ((h _ _).mpr (by simpa only [Equiv.apply_symm_apply,componentRel] using hxy))⟩
  · rintro ⟨ha,hb⟩ x y hxy
    have hc := (h _ _).mp hxy
    have hx := e.symm_apply_apply x
    have hy := e.symm_apply_apply y
    cases ex : e x <;> cases ey : e y <;> rw [ex,ey] at hc <;>
      rw [ex] at hx <;> rw [ey] at hy <;> rw [← hx, ← hy] <;> first | exact ha _ _ hc | exact hb _ _ hc | exact hc.elim

private theorem placement_ss (p : Placement s t v) (f : Cell v → Fin n) :
    Semistandard f ↔
    Semistandard (fun x => f (p.cell.symm (.inl x))) ∧
    Semistandard (fun x => f (p.cell.symm (.inr x))) := by
  simp only [semistandard_iff]
  rw [placement_law p.cell _ _ _ p.row f (· ≤ ·), placement_law p.cell _ _ _ p.col f (· < ·)]
  tauto

def Placement.fillingEquiv (p : Placement s t v) :
    Filling v n ≃ Filling s n × Filling t n where
  toFun f := (⟨_,((placement_ss p f.val).mp f.property).1⟩,⟨_,((placement_ss p f.val).mp f.property).2⟩)
  invFun z := ⟨fun x => Sum.elim z.1.val z.2.val (p.cell x), by
    apply (placement_ss p _).mpr
    simpa using And.intro z.1.property z.2.property⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change Sum.elim _ _ (p.cell x) = _
    cases e : p.cell x <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> rw [← e,p.cell.symm_apply_apply]
  right_inv z := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x <;> simp

def Placement.join (p : Placement s t v) {A : Type*} (a : Cell s → A) (b : Cell t → A) :
    Cell v → A := fun x => Sum.elim a b (p.cell x)

theorem Placement.schur_product (p : Placement s t v) {S : Type*} [CommSemiring S]
    (a : Cell s → Fin n → S) (b : Cell t → Fin n → S) :
    (∑ f : Filling v n, ∏ x : Cell v, p.join a b x (f.val x)) =
      (∑ f : Filling s n, ∏ x : Cell s, a x (f.val x)) *
      (∑ f : Filling t n, ∏ x : Cell t, b x (f.val x)) := by
  calc
    _ = ∑ f : Filling s n × Filling t n, ∏ x : Cell v, p.join a b x ((p.fillingEquiv.symm f).val x) := by
      exact (p.fillingEquiv.symm.sum_comp (fun f : Filling v n => ∏ x, p.join a b x (f.val x))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      let weight : Cell s ⊕ Cell t → S := Sum.elim (fun x => a x (f.val x)) (fun x => b x (g.val x))
      calc
        _ = ∏ x : Cell v, weight (p.cell x) := by
          apply Finset.prod_congr rfl
          intro x _
          change Sum.elim a b (p.cell x) (Sum.elim f.val g.val (p.cell x)) = weight (p.cell x)
          cases p.cell x <;> rfl
        _ = ∏ x, weight x := p.cell.prod_comp weight
        _ = _ := Fintype.prod_sum_type weight

end
end Thesis.Tableaux
