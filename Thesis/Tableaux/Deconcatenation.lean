import Thesis.Tableaux.Convolution

/-! # The cutting and deconcatenation coproducts

For each pair of target words, count semi-standard decompositions with the
prescribed sequence of products of their cell labels. The concatenated-word
coefficient on the full diagram is the sum over cuts of the products of the
two coefficients on its pieces. This is the coefficient form of Proposition
`p1:prop:L-Delta` for a commutative monoid of labels, before any multilinear
expansion of its elements as linear combinations of letters.
-/

namespace Thesis.Tableaux
noncomputable section
open Classical
open scoped BigOperators

attribute [local instance 1] Fintype.ofFinite

variable {s : SkewShape} {n p q : Nat} {B : Type*} [CommMonoid B]

/-- The occupied cells at a given rank. -/
abbrev fiber (f : Filling s n) (j : Nat) := {x : Cell s // (f.val x).val = j}

/-- A prescribed word requires all ranks to occur and records the diamond
product on every nonempty fiber. Unoccupied ranks contribute to no word. -/
def spells (w : Cell s → B) (word : Fin n → B) (f : Filling s n) : Prop :=
  ∀ i, Nonempty (fiber f i.val) ∧ (∏ x : fiber f i.val, w x.val) = word i

def wordCoefficient (w : Cell s → B) (word : Fin n → B) : Nat :=
  ∑ f : Filling s n, if spells w word f then 1 else 0

/-- Putting a fixed number of ranks into each interval is ordinary word concatenation. -/
def joinedWord (u : Fin p → B) (v : Fin q → B) (i : Fin (p+q)) : B :=
  if h : i.val < p then u ⟨i.val,h⟩ else v ⟨i.val-p, by have := i.isLt; omega⟩

private def restrictFilling (a : Piece s) (f : PartFilling a.region n) :
    Filling a.shape n := a.fillEquiv.symm f

private def leftFilling (u : Parts s p q) : Filling (lowerShape u.1) p :=
  restrictFilling (lowerPiece u.1) u.2.1

private def rightFilling (u : Parts s p q) : Filling (upperShape u.1) q :=
  restrictFilling (upperPiece u.1) u.2.2

private def wholeFilling (u : Parts s p q) : Filling s (p+q) := splittingEquiv.symm u

abbrev lowerCell (d : Cut s) (x : Cell (lowerShape d)) : Cell s :=
  ((lowerPiece d).cells x).val

abbrev upperCell (d : Cut s) (x : Cell (upperShape d)) : Cell s :=
  ((upperPiece d).cells x).val

private theorem left_entry (u : Parts s p q) (x : Cell (lowerShape u.1)) :
    ((wholeFilling u).val (lowerCell u.1 x)).val = ((leftFilling u).val x).val :=
  glue_lower (partsEquiv.symm u) _ ((lowerPiece u.1).cells x).property

private theorem right_entry (u : Parts s p q) (x : Cell (upperShape u.1)) :
    ((wholeFilling u).val (upperCell u.1 x)).val = p + ((rightFilling u).val x).val :=
  glue_upper (partsEquiv.symm u) _ ((upperPiece u.1).cells x).property

private theorem cut_iff (u : Parts s p q) (x : Cell s) :
    u.1.val x ↔ ((wholeFilling u).val x).val < p := by
  let c := partsEquiv.symm u
  change c.cut x ↔ (glueEntry c x).val < p
  by_cases h : c.cut x
  · rw [glue_lower c x h]
    exact ⟨fun _ => (c.lower x h).isLt, fun _ => h⟩
  · rw [glue_upper c x h]
    exact ⟨fun h' => False.elim (h h'), by omega⟩

private def lowerFiberEquiv (u : Parts s p q) (i : Fin p) :
    fiber (leftFilling u) i.val ≃ fiber (wholeFilling u) i.val where
  toFun x := ⟨lowerCell u.1 x.val, (left_entry u x.val).trans x.property⟩
  invFun x := by
    have hlt : ((wholeFilling u).val x.val).val < p := by rw [x.property]; exact i.isLt
    have hx := (cut_iff u x.val).mpr hlt
    let y := (lowerPiece u.1).cells.symm ⟨x.val,hx⟩
    have hy : lowerCell u.1 y = x.val := congrArg Subtype.val ((lowerPiece u.1).cells.apply_symm_apply _)
    refine ⟨y, ?_⟩
    rw [← left_entry u y, hy, x.property]
  left_inv _ := rfl
  right_inv _ := rfl

private def upperFiberEquiv (u : Parts s p q) (i : Fin q) :
    fiber (rightFilling u) i.val ≃ fiber (wholeFilling u) (p+i.val) where
  toFun x := ⟨upperCell u.1 x.val, by rw [right_entry, x.property]⟩
  invFun x := by
    have hx : ¬ u.1.val x.val := by
      intro h
      have hlt := (cut_iff u x.val).mp h
      have := x.property
      omega
    let y := (upperPiece u.1).cells.symm ⟨x.val,hx⟩
    have hy : upperCell u.1 y = x.val := congrArg Subtype.val ((upperPiece u.1).cells.apply_symm_apply _)
    refine ⟨y, ?_⟩
    have h := right_entry u y
    rw [hy,x.property] at h
    omega
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fiber_test {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (a : Y → B) (b : B) :
    (Nonempty Y ∧ (∏ y, a y) = b) ↔
    (Nonempty X ∧ (∏ x, a (e x)) = b) := by
  rw [e.prod_comp]
  exact and_congr e.nonempty_congr.symm Iff.rfl

private theorem spells_cut (w : Cell s → B) (a : Fin p → B) (b : Fin q → B)
    (u : Parts s p q) :
    spells w (joinedWord a b) (wholeFilling u) ↔
      spells (fun x => w (lowerCell u.1 x)) a (leftFilling u) ∧
      spells (fun x => w (upperCell u.1 x)) b (rightFilling u) := by
  let lo (i : Fin p) := fiber_test (lowerFiberEquiv u i) (fun x => w x.val) (a i)
  let hi (i : Fin q) := fiber_test (upperFiberEquiv u i) (fun x => w x.val) (b i)
  constructor
  · intro h
    constructor
    · intro i
      apply (lo i).mp
      have hv := h ⟨i.val, by have := i.isLt; omega⟩
      simpa [joinedWord, i.isLt] using hv
    · intro i
      apply (hi i).mp
      have hv := h ⟨p+i.val, by have := i.isLt; omega⟩
      have hnot : ¬ p+i.val < p := by omega
      simpa [joinedWord, hnot] using hv
  · rintro ⟨hl,hr⟩ i
    by_cases h : i.val < p
    · let j : Fin p := ⟨i.val,h⟩
      have hv := (lo j).mpr (hl j)
      simpa [joinedWord,h,j] using hv
    · let j : Fin q := ⟨i.val-p, by have := i.isLt; omega⟩
      have hj : p+j.val = i.val := by dsimp [j]; omega
      have hv := (hi j).mpr (hr j)
      rw [hj] at hv
      simpa [joinedWord,h,j] using hv

private theorem sum_split {X Y : Type*} [Fintype X] [Fintype Y] [Fintype (X × Y)]
    (P : X → Prop) (Q : Y → Prop) :
    (∑ xy : X × Y, if P xy.1 ∧ Q xy.2 then 1 else 0 : Nat) =
      (∑ x, if P x then 1 else 0 : Nat) * (∑ y, if Q y then 1 else 0 : Nat) := by
  rw [Fintype.sum_mul_sum]
  convert! Fintype.sum_prod_type (fun xy : X × Y =>
    (if P xy.1 then 1 else 0 : Nat) * (if Q xy.2 then 1 else 0 : Nat)) using 2
  all_goals first
    | rename_i xy _; by_cases hp : P xy.1 <;> by_cases hq : Q xy.2 <;> simp [hp,hq]
    | ext; simp

theorem linearization_deconcatenation (w : Cell s → B) (a : Fin p → B) (b : Fin q → B) :
    wordCoefficient w (joinedWord a b) =
      ∑ d : Cut s, wordCoefficient (fun x => w (lowerCell d x)) a *
        wordCoefficient (fun x => w (upperCell d x)) b := by
  unfold wordCoefficient
  rw [← (splittingEquiv (s := s) (p := p) (q := q)).symm.sum_comp]
  change (∑ u : Parts s p q, if spells w (joinedWord a b) (wholeFilling u) then 1 else 0) = _
  simp_rw [spells_cut]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro d _
  let left (l : PartFilling d.val p) := spells (fun x => w (lowerCell d x)) a (restrictFilling (lowerPiece d) l)
  let right (h : PartFilling (fun x => ¬ d.val x) q) := spells (fun x => w (upperCell d x)) b (restrictFilling (upperPiece d) h)
  change (∑ xy : PartFilling d.val p × PartFilling (fun x => ¬d.val x) q,
    if left xy.1 ∧ right xy.2 then 1 else 0) = _
  rw [sum_split left right]
  congr 1
  · exact (lowerPiece d).fillEquiv.symm.sum_comp (fun f : Filling (lowerShape d) p =>
      if spells (fun x => w (lowerCell d x)) a f then (1 : Nat) else 0)
  · apply Finset.sum_equiv (upperPiece d).fillEquiv.symm
    · intro x
      constructor
      · intro _
        exact Finset.mem_univ _
      · intro _
        exact @Finset.mem_univ (PartFilling (fun y => ¬d.val y) q) inferInstance x
    · intro x _
      rfl

end
end Thesis.Tableaux
