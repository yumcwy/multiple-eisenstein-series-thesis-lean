import Std

/-! # Semi-standard decompositions

Chapter 2, Lemma `p1:lem:SSD`. Number rows, columns and entries starting at
zero. The converse in the proof requires every entry in the prescribed
alphabet to occur. The constructions below give mutually inverse maps between
these packed fillings and strict chains whose successive differences are
horizontal strips. We also construct the intermediate Ferrers diagrams.
-/

namespace Thesis.Tableaux

abbrev Position := Nat × Nat

def Northwest (x y : Position) : Prop := x.1 ≤ y.1 ∧ x.2 ≤ y.2

structure Ferrers where
  contains : Position → Prop
  down : ∀ {x y}, Northwest x y → contains y → contains x
  bounded : ∃ n : Nat, ∀ x, contains x → x.1 < n ∧ x.2 < n

structure SkewShape where
  outer : Ferrers
  inner : Ferrers
  included : ∀ {x}, inner.contains x → outer.contains x

abbrev Cell (s : SkewShape) := {x : Position // s.outer.contains x ∧ ¬ s.inner.contains x}

variable {s : SkewShape} {r : Nat}

/-- Rows are weakly increasing and columns are strictly increasing. -/
def Semistandard (f : Cell s → Fin r) : Prop :=
  (∀ x y, x.val.1 = y.val.1 → x.val.2 ≤ y.val.2 → (f x).val ≤ (f y).val) ∧
  (∀ x y, x.val.2 = y.val.2 → x.val.1 < y.val.1 → (f x).val < (f y).val)

def Packed (s : SkewShape) (r : Nat) :=
  {f : Cell s → Fin r // Semistandard f ∧ ∀ k, ∃ x, f x = k}

theorem northwest_mono {f : Cell s → Fin r} (hf : Semistandard f)
    {x y : Cell s} (h : Northwest x.val y.val) : (f x).val ≤ (f y).val := by
  let z : Cell s :=
    ⟨(x.val.1, y.val.2), s.outer.down ⟨h.1, Nat.le_refl _⟩ y.property.1,
      fun hz => x.property.2 (s.inner.down (x := x.val) (y := (x.val.1,y.val.2)) ⟨Nat.le_refl _, h.2⟩ hz)⟩
  have hx : (f x).val ≤ (f z).val := hf.1 x z rfl h.2
  by_cases he : x.val.1 = y.val.1
  · have hz : z = y := Subtype.ext (Prod.ext he rfl)
    simpa [hz] using hx
  · exact Nat.le_trans hx (Nat.le_of_lt (hf.2 z y rfl (by
      change x.val.1 < y.val.1
      have := h.1
      omega)))

/-- At stage t, the first t strips have been added to the inner shape.
The stage is constant once it reaches the whole skew shape. -/
structure ChainLaws (s : SkewShape) (r : Nat) (p : Nat → Cell s → Prop) : Prop where
  first : ∀ x, ¬ p 0 x
  last : ∀ x, p r x
  mono : ∀ {i j x}, i ≤ j → p i x → p j x
  ideal : ∀ {t x y}, Northwest x.val y.val → p t y → p t x
  strict : ∀ k : Fin r, ∃ x, p (k.val + 1) x ∧ ¬ p k.val x
  strip : ∀ {t x y}, p (t+1) x → ¬ p t x → p (t+1) y → ¬ p t y →
    x.val.2 = y.val.2 → x = y

abbrev StripChain (s : SkewShape) (r : Nat) :=
  {p : Nat → Cell s → Prop // ChainLaws s r p}

/-- Restoring the inner cells gives an actual intermediate partition. -/
def intermediate (c : StripChain s r) (t : Nat) : Ferrers where
  contains x := s.inner.contains x ∨ ∃ y : Cell s, y.val = x ∧ c.val t y
  down := by
    intro x y h hmem
    rcases hmem with hi | ⟨cy, rfl, hcy⟩
    · exact Or.inl (s.inner.down h hi)
    · by_cases hi : s.inner.contains x
      · exact Or.inl hi
      · let cx : Cell s := ⟨x, s.outer.down h cy.property.1, hi⟩
        exact Or.inr ⟨cx, rfl, c.property.ideal h hcy⟩
  bounded := by
    obtain ⟨n, hn⟩ := s.outer.bounded
    refine ⟨n, ?_⟩
    intro x hx
    rcases hx with hi | ⟨cx, rfl, _⟩
    · exact hn x (s.included hi)
    · exact hn _ cx.property.1

theorem mem_intermediate (c : StripChain s r) (t : Nat) (x : Cell s) :
    (intermediate c t).contains x.val ↔ c.val t x := by
  constructor
  · rintro (hi | ⟨y, hy, hmem⟩)
    · exact False.elim (x.property.2 hi)
    · exact Subtype.ext hy ▸ hmem
  · exact fun hx => Or.inr ⟨x, rfl, hx⟩

def toChain (f : Packed s r) : StripChain s r :=
  ⟨fun t x => (f.val x).val < t, {
    first := fun _ => Nat.not_lt_zero _
    last := fun x => (f.val x).isLt
    mono := fun hij hi => Nat.lt_of_lt_of_le hi hij
    ideal := fun hxy hy => Nat.lt_of_le_of_lt (northwest_mono f.property.1 hxy) hy
    strict := by
      intro k
      obtain ⟨x, hx⟩ := f.property.2 k
      refine ⟨x, ?_⟩
      rw [hx]
      omega
    strip := by
      intro t x y hx hx' hy hy' hcol
      have he : (f.val x).val = (f.val y).val := by omega
      have hr : x.val.1 = y.val.1 := by
        by_cases hxy : x.val.1 < y.val.1
        · have := f.property.1.2 x y hcol hxy
          omega
        · by_cases hyx : y.val.1 < x.val.1
          · have := f.property.1.2 y x hcol.symm hyx
            omega
          · omega
      exact Subtype.ext (Prod.ext hr hcol)
  }⟩

private theorem first_change {p : Nat → Prop} (h0 : ¬ p 0) {n : Nat} (hn : p n) :
    ∃ k, k < n ∧ p (k+1) ∧ ¬ p k := by
  induction n with
  | zero => exact False.elim (h0 hn)
  | succ n ih =>
    by_cases h : p n
    · obtain ⟨k, hk, hstep⟩ := ih h
      exact ⟨k, by omega, hstep⟩
    · exact ⟨n, by omega, hn, h⟩

private theorem hasEntry (c : StripChain s r) (x : Cell s) :
    ∃ k : Fin r, c.val (k.val+1) x ∧ ¬ c.val k.val x := by
  obtain ⟨k, hk, hstep⟩ := first_change (p := fun n => c.val n x) (c.property.first x) (c.property.last x)
  exact ⟨⟨k, hk⟩, hstep⟩

noncomputable def entry (c : StripChain s r) (x : Cell s) : Fin r :=
  Classical.choose (hasEntry c x)

theorem entry_step (c : StripChain s r) (x : Cell s) :
    c.val ((entry c x).val+1) x ∧ ¬ c.val (entry c x).val x :=
  Classical.choose_spec (hasEntry c x)

theorem stage_iff (c : StripChain s r) (x : Cell s) (t : Nat) :
    c.val t x ↔ (entry c x).val < t := by
  obtain ⟨hu, hl⟩ := entry_step c x
  constructor
  · intro ht
    by_cases h : t ≤ (entry c x).val
    · exact False.elim (hl (c.property.mono h ht))
    · omega
  · intro h
    exact c.property.mono (by omega) hu

private theorem entry_mono (c : StripChain s r) {x y : Cell s}
    (h : Northwest x.val y.val) : (entry c x).val ≤ (entry c y).val := by
  have hmem := c.property.ideal h (entry_step c y).1
  have hx := (stage_iff c x _).mp hmem
  omega

noncomputable def toPacked (c : StripChain s r) : Packed s r :=
  ⟨entry c, ⟨⟨by
    intro x y hrow hcol
    exact entry_mono c ⟨Nat.le_of_eq hrow, hcol⟩, by
    intro x y hcol hrow
    have hm := entry_mono c (x := x) (y := y) ⟨Nat.le_of_lt hrow, Nat.le_of_eq hcol⟩
    by_cases he : (entry c x).val = (entry c y).val
    · have hx := entry_step c x
      rw [he] at hx
      have hy := entry_step c y
      have hxy := c.property.strip hx.1 hx.2 hy.1 hy.2 hcol
      have hr : x.val.1 = y.val.1 := congrArg (fun z : Cell s => z.val.1) hxy
      omega
    · omega⟩, by
    intro k
    obtain ⟨x, hi, hlo⟩ := c.property.strict k
    have h := (stage_iff c x _).mp hi
    have h' : ¬ (entry c x).val < k.val := fun hh => hlo ((stage_iff c x _).mpr hh)
    exact ⟨x, Fin.ext (by omega)⟩⟩⟩

theorem toChain_toPacked (c : StripChain s r) : toChain (toPacked c) = c := by
  apply Subtype.ext
  funext t x
  exact propext (stage_iff c x t).symm

theorem toPacked_toChain (f : Packed s r) : toPacked (toChain f) = f := by
  apply Subtype.ext
  funext x
  apply Fin.ext
  have h := entry_step (toChain f) x
  change (f.val x).val < (entry (toChain f) x).val + 1 ∧
      ¬ (f.val x).val < (entry (toChain f) x).val at h
  change (entry (toChain f) x).val = (f.val x).val
  omega

/-! ## Projection to a single letter

Lemma `p1:lem:full-merge`. A list of words records the summands with their
multiplicities before multilinear expansion. Take the alphabet below to be the
module of letters and the operation to be its bilinear diamond product.
Only the word of length one survives projection, so its coefficient is one.
-/

namespace QuasiShuffle

variable {α : Type} (diamond : α → α → α)

/-- The three branches for the quasi-shuffle of a word with one letter. -/
def insertLast (b : α) : List α → List (List α)
  | [] => [[b]]
  | a :: w => (b :: a :: w) :: ((insertLast b w).map (List.cons a) ++ [[diamond a b] ++ w])

def projectOne : List α → List α
  | [a] => [a]
  | _ => []

def letters (p : List (List α)) : List α := p.flatMap projectOne

private theorem nonempty_insert (b : α) (w : List α) (v : List α)
    (hv : v ∈ insertLast diamond b w) : v ≠ [] := by
  cases w with
  | nil =>
    simp [insertLast] at hv
    simp [hv]
  | cons a w =>
    simp [insertLast] at hv
    rcases hv with h | ⟨u, _, h⟩ | h <;> subst v <;> simp

private theorem append_letter_projects_zero (b a : α) (w : List α) :
    ((insertLast diamond b w).map (List.cons a)).flatMap projectOne = [] := by
  have aux : ∀ p : List (List α), (∀ v ∈ p, v ≠ []) →
      (p.map (List.cons a)).flatMap projectOne = [] := by
    intro p h
    induction p with
    | nil => rfl
    | cons v vs ih =>
      cases v with
      | nil => exact False.elim (h [] (by simp) rfl)
      | cons z zs =>
        have tail := ih (fun u hu => h u (by simp [hu]))
        simpa [List.map, List.flatMap, projectOne] using tail
  exact aux _ (nonempty_insert diamond b w)

theorem letters_insert_cons (b a : α) (w : List α) :
    letters (insertLast diamond b (a :: w)) =
      (projectOne (a :: w)).map (fun c => diamond c b) := by
  have hh := append_letter_projects_zero diamond b a w
  cases w <;> simp [letters, insertLast, List.flatMap_append, projectOne] at *

/-- Left-associated product of a nonempty sequence of individual letters. -/
def multiplyLetters (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: bs => (multiplyLetters a bs).flatMap (insertLast diamond b)

private theorem words_nonempty (a : α) (bs : List α) :
    ∀ v ∈ multiplyLetters diamond a bs, v ≠ [] := by
  induction bs with
  | nil =>
    intro v h
    simp [multiplyLetters] at h
    simp [h]
  | cons b bs _ =>
    intro v h
    obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp h
    exact nonempty_insert diamond b w v hw

private theorem letters_product (p : List (List α)) (b : α)
    (hp : ∀ w ∈ p, w ≠ []) :
    letters (p.flatMap (insertLast diamond b)) =
      (letters p).map (fun a => diamond a b) := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    have ht := ih (fun v hv => hp v (by simp [hv]))
    cases w with
    | nil => exact False.elim (hp [] (by simp) rfl)
    | cons a w =>
      have hw := letters_insert_cons diamond b a w
      have hboth : letters (insertLast diamond b (a :: w)) ++ letters (p.flatMap (insertLast diamond b)) =
          (projectOne (a :: w)).map (fun c => diamond c b) ++ (letters p).map (fun c => diamond c b) := by
        rw [hw, ht]
      simpa only [letters, List.flatMap_cons, List.flatMap_append, List.map_append]
        using hboth

/-- The tail is read from right to left, so the input word is a, then bs.reverse. -/
theorem full_merge (a : α) (bs : List α) :
    letters (multiplyLetters diamond a bs) = [bs.foldr (fun b c => diamond c b) a] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [multiplyLetters, letters_product diamond _ b (words_nonempty diamond a bs), ih]
    rfl

end QuasiShuffle

/-! ## Splitting a finite alphabet into consecutive intervals

The summand bijection of Proposition `p1:prop.MSSconv`, for arbitrary
finite interval lengths. A lower-interval filling uses an initial ideal of
the skew diagram. Both restricted fillings retain their original cells.
-/

abbrev Filling (s : SkewShape) (n : Nat) := {f : Cell s → Fin n // Semistandard f}

structure CutFilling (s : SkewShape) (p q : Nat) where
  cut : Cell s → Prop
  ideal : ∀ {x y}, Northwest x.val y.val → cut y → cut x
  lower : ∀ x, cut x → Fin p
  upper : ∀ x, ¬ cut x → Fin q
  lowerRow : ∀ x y hx hy, x.val.1 = y.val.1 → x.val.2 ≤ y.val.2 →
    (lower x hx).val ≤ (lower y hy).val
  lowerColumn : ∀ x y hx hy, x.val.2 = y.val.2 → x.val.1 < y.val.1 →
    (lower x hx).val < (lower y hy).val
  upperRow : ∀ x y hx hy, x.val.1 = y.val.1 → x.val.2 ≤ y.val.2 →
    (upper x hx).val ≤ (upper y hy).val
  upperColumn : ∀ x y hx hy, x.val.2 = y.val.2 → x.val.1 < y.val.1 →
    (upper x hx).val < (upper y hy).val

variable {p q : Nat}

def split (f : Filling s (p+q)) : CutFilling s p q where
  cut x := (f.val x).val < p
  ideal h hy := Nat.lt_of_le_of_lt (northwest_mono f.property h) hy
  lower x hx := ⟨(f.val x).val, hx⟩
  upper x _ := ⟨(f.val x).val-p, by have := (f.val x).isLt; omega⟩
  lowerRow x y _ _ := f.property.1 x y
  lowerColumn x y _ _ := f.property.2 x y
  upperRow x y _ _ hi hj := by
    have := f.property.1 x y hi hj
    dsimp
    omega
  upperColumn x y hx hy hi hj := by
    have := f.property.2 x y hi hj
    dsimp at hx hy ⊢
    omega

noncomputable def glueEntry (c : CutFilling s p q) (x : Cell s) : Fin (p+q) := by
  classical
  exact if hx : c.cut x then ⟨(c.lower x hx).val, by have := (c.lower x hx).isLt; omega⟩
    else ⟨p + (c.upper x hx).val, by have := (c.upper x hx).isLt; omega⟩

theorem glue_lower (c : CutFilling s p q) (x : Cell s) (hx : c.cut x) :
    (glueEntry c x).val = (c.lower x hx).val := by simp [glueEntry, hx]

theorem glue_upper (c : CutFilling s p q) (x : Cell s) (hx : ¬ c.cut x) :
    (glueEntry c x).val = p + (c.upper x hx).val := by simp [glueEntry, hx]

noncomputable def glue (c : CutFilling s p q) : Filling s (p+q) :=
  ⟨glueEntry c, ⟨by
    intro x y hi hj
    by_cases hy : c.cut y
    · have hx := c.ideal (x := x) ⟨Nat.le_of_eq hi, hj⟩ hy
      rw [glue_lower c x hx, glue_lower c y hy]
      exact c.lowerRow x y hx hy hi hj
    · rw [glue_upper c y hy]
      by_cases hx : c.cut x
      · rw [glue_lower c x hx]
        have := (c.lower x hx).isLt
        omega
      · rw [glue_upper c x hx]
        have := c.upperRow x y hx hy hi hj
        omega, by
    intro x y hj hi
    by_cases hy : c.cut y
    · have hx := c.ideal (x := x) ⟨Nat.le_of_lt hi, Nat.le_of_eq hj⟩ hy
      rw [glue_lower c x hx, glue_lower c y hy]
      exact c.lowerColumn x y hx hy hj hi
    · rw [glue_upper c y hy]
      by_cases hx : c.cut x
      · rw [glue_lower c x hx]
        have := (c.lower x hx).isLt
        omega
      · rw [glue_upper c x hx]
        have := c.upperColumn x y hx hy hj hi
        omega⟩⟩

theorem glue_split (f : Filling s (p+q)) : glue (split f) = f := by
  apply Subtype.ext
  funext x
  apply Fin.ext
  change (glueEntry (split f) x).val = _
  by_cases hx : (split f).cut x
  · rw [glue_lower _ _ hx]
    rfl
  · rw [glue_upper _ _ hx]
    change p+((f.val x).val-p) = _
    change ¬ (f.val x).val < p at hx
    omega

private theorem cut_ext (u v : CutFilling s p q)
    (h : ∀ x, u.cut x ↔ v.cut x)
    (hl : ∀ x hx hy, (u.lower x hx).val = (v.lower x hy).val)
    (hu : ∀ x hx hy, (u.upper x hx).val = (v.upper x hy).val) : u = v := by
  cases u with
  | mk a _ al au _ _ _ _ =>
    cases v with
    | mk b _ bl bu _ _ _ _ =>
      dsimp at h hl hu
      have hab : a = b := funext (fun x => propext (h x))
      subst b
      have hal : al = bl := funext (fun x => funext (fun hx => Fin.ext (hl x hx hx)))
      have hau : au = bu := funext (fun x => funext (fun hx => Fin.ext (hu x hx hx)))
      subst bl
      subst bu
      rfl

theorem split_glue (c : CutFilling s p q) : split (glue c) = c := by
  apply cut_ext
  · intro x
    change (glueEntry c x).val < p ↔ c.cut x
    by_cases hx : c.cut x
    · rw [glue_lower _ _ hx]
      exact ⟨fun _ => hx, fun _ => (c.lower x hx).isLt⟩
    · rw [glue_upper _ _ hx]
      constructor
      · intro h
        omega
      · exact fun h => False.elim (hx h)
  · intro x _ hx
    exact glue_lower _ _ hx
  · intro x _ hx
    change (glueEntry c x).val-p = _
    rw [glue_upper _ _ hx]
    omega

/-- The shape (1), used to test the range hypothesis in Lemma 2.11. -/
def oneBox : SkewShape where
  outer := {
    contains := fun x => x.1 = 0 ∧ x.2 = 0
    down := by
      intro x y h hy
      obtain ⟨hr,hc⟩ := h
      obtain ⟨hyr,hyc⟩ := hy
      exact ⟨by omega, by omega⟩
    bounded := ⟨1, fun _ h => ⟨by omega, by omega⟩⟩ }
  inner := {
    contains := fun _ => False
    down := fun _ h => h
    bounded := ⟨0, fun _ h => h.elim⟩ }
  included := fun h => h.elim

/-- In one-based notation the single box contains 2. It is semistandard,
but does not arise by numbering all strips consecutively from 1. -/
theorem oneBox_entry_two :
    ∃ f : Filling oneBox 2, (∀ x, (f.val x).val = 1) ∧
      ¬ ∃ c : StripChain oneBox 2, (toPacked c).val = f.val := by
  let f : Cell oneBox → Fin 2 := fun _ => ⟨1, by decide⟩
  have hs : Semistandard f := by
    constructor
    · intro _ _ _ _
      exact Nat.le_refl _
    · intro x y _ hxy
      have hx : x.val.1 = 0 := x.property.1.1
      have hy : y.val.1 = 0 := y.property.1.1
      omega
  refine ⟨⟨f, hs⟩, fun _ => rfl, ?_⟩
  rintro ⟨c, he⟩
  obtain ⟨x, hx⟩ := (toPacked c).property.2 (0 : Fin 2)
  rw [he] at hx
  have bad : 1 = 0 := congrArg Fin.val hx
  omega

end Thesis.Tableaux
