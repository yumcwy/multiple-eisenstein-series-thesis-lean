import Thesis.Tableaux.LinearQuotient
import Mathlib.Data.Finset.Sort

/-! # Standardization over an arbitrary finite alphabet

An arbitrary semistandard filling determines a packed filling and a strictly
increasing list of the distinct entries. The order embedding recording these
entries is needed when the labels of the filling have gaps.
-/

namespace Thesis.Tableaux
noncomputable section
open Classical
attribute [local instance 1] Fintype.ofFinite

variable {s : SkewShape} {n r : Nat}

abbrev Ranked (s : SkewShape) (n : Nat) :=
  (r : Fin (Fintype.card (Cell s)+1)) × Packed s r.val × (Fin r.val ↪o Fin n)

def expandRanks (h : Ranked s n) : Filling s n :=
  ⟨fun x => h.2.2 (h.2.1.val x), by
    constructor
    · intro x y hr hc
      exact h.2.2.monotone (h.2.1.property.1.1 x y hr hc)
    · intro x y hc hr
      exact h.2.2.strictMono (h.2.1.property.1.2 x y hc hr)⟩

def used (f : Filling s n) : Finset (Fin n) := Finset.univ.image f.val

private theorem used_expand (h : Ranked s n) :
    used (expandRanks h) = Finset.univ.image h.2.2 := by
  ext i
  simp only [used,expandRanks,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨h.2.1.val x,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨x,hx⟩ := h.2.1.property.2 j
    exact ⟨x,congrArg h.2.2 hx⟩

theorem rank_card (h : Ranked s n) : (used (expandRanks h)).card = h.1.val := by
  rw [used_expand,Finset.card_image_of_injective _ h.2.2.injective]
  simp

private theorem expandRanks_injective : Function.Injective (expandRanks (s := s) (n := n)) := by
  rintro ⟨i,f,e⟩ ⟨j,g,d⟩ h
  have hc := congrArg (fun h : Filling s n => (used h).card) h
  rw [rank_card,rank_card] at hc
  have hij : i = j := Fin.ext hc
  subst j
  have hu := congrArg used h
  rw [used_expand,used_expand] at hu
  have hd : e = d := OrderEmbedding.range_eq_iff.mp (by
    have hs : (Finset.univ.image e : Set (Fin n)) = (Finset.univ.image d : Set (Fin n)) :=
      congrArg (fun v : Finset (Fin n) => (v : Set (Fin n))) hu
    simpa using hs)
  subst d
  have hfg : f = g := by
    apply Subtype.ext
    funext x
    exact e.injective (congrArg (fun z : Filling s n => z.val x) h)
  subst g
  rfl

private theorem expandRanks_surjective : Function.Surjective (expandRanks (s := s) (n := n)) := by
  intro f
  let I := used f
  let E : Fin I.card ≃o I := I.orderIsoOfFin rfl
  have hx (x : Cell s) : f.val x ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  let value (x : Cell s) : Fin I.card := E.symm ⟨f.val x,hx x⟩
  have hv : Semistandard value := by
    constructor
    · intro x y hr hc
      apply E.symm.monotone
      exact f.property.1 x y hr hc
    · intro x y hc hr
      apply E.symm.strictMono
      exact f.property.2 x y hc hr
  have hits : ∀ i, ∃ x, value x = i := by
    intro i
    have hi := (E i).property
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp hi
    refine ⟨x, E.injective ?_⟩
    change E (E.symm _) = _
    rw [E.apply_symm_apply]
    exact Subtype.ext he
  let p : Packed s I.card := ⟨value,hv,hits⟩
  let r : Fin (Fintype.card (Cell s)+1) := ⟨I.card,by have := packed_bound p; omega⟩
  refine ⟨⟨r,p,E.toOrderEmbedding.trans (OrderEmbedding.subtype _)⟩, ?_⟩
  apply Subtype.ext
  funext x
  change (E (E.symm ⟨f.val x,hx x⟩)).val = _
  rw [E.apply_symm_apply]

def standardization : Ranked s n ≃ Filling s n :=
  Equiv.ofBijective expandRanks ⟨expandRanks_injective,expandRanks_surjective⟩

end
end Thesis.Tableaux
