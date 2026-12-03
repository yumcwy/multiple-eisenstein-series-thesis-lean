import Thesis.Tableaux.LinearQuotient
import Mathlib.Data.Finset.Sort

/-! # Standardization over a linearly ordered alphabet

Lemma 2.11 identifies the order pattern of a semistandard filling with its
chain of horizontal strips. The strictly increasing sequence of distinct
entries recovers the original value on each strip.
-/

namespace Thesis.Tableaux
noncomputable section
open Classical
attribute [local instance 1] Fintype.ofFinite

variable {s : SkewShape} {n : Nat} {X : Type*} [LinearOrder X]

/-- Semistandard fillings of a finite skew shape with entries in an ordered alphabet.
At `X = Fin n` this is definitionally the finite-alphabet type `Filling s n`. -/
abbrev FillingOver (s : SkewShape) (X : Type*) [LinearOrder X] :=
  {f : Cell s → X //
    (∀ x y, x.val.1 = y.val.1 → x.val.2 ≤ y.val.2 → f x ≤ f y) ∧
    (∀ x y, x.val.2 = y.val.2 → x.val.1 < y.val.1 → f x < f y)}

/-- Ranks together with the ordered sequence of the entries that occur. -/
abbrev RankedOver (s : SkewShape) (X : Type*) [LinearOrder X] :=
  (r : Fin (Fintype.card (Cell s)+1)) × Packed s r.val × (Fin r.val ↪o X)

def expandRanksOver (h : RankedOver s X) : FillingOver s X :=
  ⟨fun x => h.2.2 (h.2.1.val x), by
    constructor
    · intro x y hr hc
      exact h.2.2.monotone (h.2.1.property.1.1 x y hr hc)
    · intro x y hc hr
      exact h.2.2.strictMono (h.2.1.property.1.2 x y hc hr)⟩

def usedEntries (f : FillingOver s X) : Finset X := Finset.univ.image f.val

private theorem used_expand (h : RankedOver s X) :
    usedEntries (expandRanksOver h) = Finset.univ.image h.2.2 := by
  ext i
  simp only [usedEntries,expandRanksOver,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨h.2.1.val x,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨x,hx⟩ := h.2.1.property.2 j
    exact ⟨x,congrArg h.2.2 hx⟩

theorem rankCardOver (h : RankedOver s X) : (usedEntries (expandRanksOver h)).card = h.1.val := by
  rw [used_expand,Finset.card_image_of_injective _ h.2.2.injective]
  simp

private theorem expandRanksOver_injective : Function.Injective (expandRanksOver (s := s) (X := X)) := by
  rintro ⟨i,f,e⟩ ⟨j,g,d⟩ h
  have hc := congrArg (fun h : FillingOver s X => (usedEntries h).card) h
  rw [rankCardOver,rankCardOver] at hc
  have hij : i = j := Fin.ext hc
  subst j
  have hu := congrArg usedEntries h
  rw [used_expand,used_expand] at hu
  have hd : e = d := OrderEmbedding.range_eq_iff.mp (by
    have hs : (Finset.univ.image e : Set X) = (Finset.univ.image d : Set X) :=
      congrArg (fun v : Finset X => (v : Set X)) hu
    simpa using hs)
  subst d
  have hfg : f = g := by
    apply Subtype.ext
    funext x
    exact e.injective (congrArg (fun z : FillingOver s X => z.val x) h)
  subst g
  rfl

private theorem expandRanksOver_surjective : Function.Surjective (expandRanksOver (s := s) (X := X)) := by
  intro f
  let I := usedEntries f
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

def standardizationOver : RankedOver s X ≃ FillingOver s X :=
  Equiv.ofBijective expandRanksOver ⟨expandRanksOver_injective,expandRanksOver_surjective⟩

/-- A decomposition of the diagram and the ordered entries assigned to its strips. -/
abbrev DecompositionWithEntries (s : SkewShape) (X : Type*) [LinearOrder X] :=
  (r : Fin (Fintype.card (Cell s)+1)) × StripChain s r.val × (Fin r.val ↪o X)

/-- Each filling gives the horizontal strips of its equal entries, together
with these entries in strictly increasing order. -/
def fillingEquivDecomposition : FillingOver s X ≃ DecompositionWithEntries s X :=
  standardizationOver.symm.trans (Equiv.sigmaCongrRight fun r =>
    Equiv.prodCongr (⟨toChain, toPacked, toPacked_toChain, toChain_toPacked⟩ :
      Packed s r.val ≃ StripChain s r.val) (Equiv.refl _))

/-- On each cell, assigning its strip's recorded entry recovers the original value. -/
theorem fillingEquivDecomposition_entry (f : FillingOver s X) (x : Cell s) :
    let d := fillingEquivDecomposition f
    d.2.2 ((toPacked d.2.1).val x) = f.val x :=
  congrArg (fun t : FillingOver s X => t.val x) (fillingEquivDecomposition.symm_apply_apply f)

abbrev Ranked (s : SkewShape) (n : Nat) := RankedOver s (Fin n)

def expandRanks (h : Ranked s n) : Filling s n := expandRanksOver h

def used (f : Filling s n) : Finset (Fin n) := usedEntries f

theorem rank_card (h : Ranked s n) : (used (expandRanks h)).card = h.1.val :=
  rankCardOver h

def standardization : Ranked s n ≃ Filling s n := standardizationOver

end
end Thesis.Tableaux
