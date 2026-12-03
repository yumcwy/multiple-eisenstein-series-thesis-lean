import Thesis.Tableaux.DiagramProduct

/-! # The two attachments in Proposition 2.15

The top-right cell of the first factor and bottom-left cell of the second
are placed one lattice step apart. A horizontal attachment imposes a weak
inequality on their entries, and a vertical attachment a strict inequality
in the other direction. The same labelled cells are used in both placements.
-/
namespace Thesis.Tableaux.Attachments
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance 1] Fintype.ofFinite
variable {s t : SkewShape} {r : Nat}

structure TopRight (s : SkewShape) where
  cell : Cell s
  row : ∀ x : Cell s, cell.val.1 ≤ x.val.1
  col : ∀ x : Cell s, x.val.2 ≤ cell.val.2

structure BottomLeft (s : SkewShape) where
  cell : Cell s
  row : ∀ x : Cell s, x.val.1 ≤ cell.val.1
  col : ∀ x : Cell s, cell.val.2 ≤ x.val.2

def topRight (s : SkewShape) [Nonempty (Cell s)] : TopRight s := Classical.choice (by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ (fun x : Cell s => x.val.1) Finset.univ_nonempty
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ (fun x : Cell s => x.val.2) Finset.univ_nonempty
  have hxy := hx y (Finset.mem_univ _)
  have hyx := hy x (Finset.mem_univ _)
  let z : Cell s := ⟨(x.val.1,y.val.2),s.outer.down (y := y.val) ⟨hxy,le_rfl⟩ y.property.1,
    fun h => x.property.2 (s.inner.down (y := (x.val.1,y.val.2)) ⟨le_rfl,hyx⟩ h)⟩
  exact ⟨⟨z,fun v => hx v (Finset.mem_univ _),fun v => hy v (Finset.mem_univ _)⟩⟩)

def bottomLeft (s : SkewShape) [Nonempty (Cell s)] : BottomLeft s := Classical.choice (by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun x : Cell s => x.val.1) Finset.univ_nonempty
  obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ (fun x : Cell s => x.val.2) Finset.univ_nonempty
  have hxy := hx y (Finset.mem_univ _)
  have hyx := hy x (Finset.mem_univ _)
  let z : Cell s := ⟨(x.val.1,y.val.2),s.outer.down (y := x.val) ⟨le_rfl,hyx⟩ x.property.1,
    fun h => y.property.2 (s.inner.down (y := (x.val.1,y.val.2)) ⟨hxy,le_rfl⟩ h)⟩
  exact ⟨⟨z,fun v => hx v (Finset.mem_univ _),fun v => hy v (Finset.mem_univ _)⟩⟩)

inductive Side | horizontal | vertical deriving DecidableEq

def coordinate (c : TopRight s) (d : BottomLeft t) (side : Side) :
    Cell s ⊕ Cell t → Position
  | .inl x => (x.val.1+d.cell.val.1+(if side = .vertical then 1 else 0), x.val.2+d.cell.val.2)
  | .inr y => (y.val.1+c.cell.val.1, y.val.2+c.cell.val.2+(if side = .horizontal then 1 else 0))

def ordered {X : Type*} (p : X → Position) (f : X → Fin r) : Prop :=
  (∀ x y, (p x).1 = (p y).1 → (p x).2 ≤ (p y).2 → f x ≤ f y) ∧
  (∀ x y, (p x).2 = (p y).2 → (p x).1 < (p y).1 → f x < f y)

private theorem column_mono (f : Cell s → Fin r) (hf : Semistandard f)
    (x y : Cell s) (hc : x.val.2 = y.val.2) (hr : x.val.1 ≤ y.val.1) : f x ≤ f y := by
  rcases Nat.eq_or_lt_of_le hr with he|he
  · have : x=y := Subtype.ext (Prod.ext he hc)
    exact this ▸ le_rfl
  · exact (hf.2 x y hc he).le

def fits (side : Side) (i j : Fin r) : Prop :=
  match side with
  | .horizontal => i ≤ j
  | .vertical => j < i

private theorem separate (c : TopRight s) (d : BottomLeft t) (side : Side)
    (f : Cell s ⊕ Cell t → Fin r) :
    ordered (coordinate c d side) f ↔
    Semistandard (fun x => f (.inl x)) ∧ Semistandard (fun y => f (.inr y)) ∧
      fits side (f (.inl c.cell)) (f (.inr d.cell)) := by
  constructor
  · rintro ⟨row,col⟩
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · intro x y hr hc
      exact row (.inl x) (.inl y) (by simp [coordinate,hr]) (by simp [coordinate,hc])
    · intro x y hc hr
      exact col (.inl x) (.inl y) (by simp [coordinate,hc]) (by simp [coordinate,hr])
    · intro x y hr hc
      exact row (.inr x) (.inr y) (by simp [coordinate,hr]) (by simp [coordinate,hc])
    · intro x y hc hr
      exact col (.inr x) (.inr y) (by simp [coordinate,hc]) (by simp [coordinate,hr])
    · cases side with
      | horizontal =>
        exact row (.inl c.cell) (.inr d.cell) (by simp [coordinate,Nat.add_comm])
          (by simp [coordinate]; omega)
      | vertical =>
        exact col (.inr d.cell) (.inl c.cell) (by simp [coordinate,Nat.add_comm])
          (by simp [coordinate]; omega)
  · rintro ⟨ha,hb,hi⟩
    constructor
    · rintro (x|x) (y|y) hr hc
      · exact ha.1 x y (by simpa [coordinate] using hr) (by simpa [coordinate] using hc)
      · have hx := c.row x; have hy := d.row y; have cx := c.col x; have cy := d.col y
        cases side with
        | horizontal =>
          simp [coordinate] at hr hc
          exact le_trans (ha.1 x c.cell (by omega) cx) (le_trans hi (hb.1 d.cell y (by omega) cy))
        | vertical => simp [coordinate] at hr; omega
      · have hx := d.row x; have hy := c.row y; have cx := d.col x; have cy := c.col y
        cases side <;> simp [coordinate] at hr hc <;> omega
      · exact hb.1 x y (by simpa [coordinate] using hr) (by simpa [coordinate] using hc)
    · rintro (x|x) (y|y) hc hr
      · exact ha.2 x y (by simpa [coordinate] using hc) (by simpa [coordinate] using hr)
      · have hx := c.row x; have hy := d.row y
        cases side <;> simp [coordinate] at hc hr <;> omega
      · have cx := d.col x; have cy := c.col y; have hx := d.row x; have hy := c.row y
        cases side with
        | horizontal => simp [coordinate] at hc; omega
        | vertical =>
          simp [coordinate] at hc hr
          exact lt_of_le_of_lt (column_mono _ hb x d.cell (by omega) hx)
            (lt_of_lt_of_le hi (column_mono _ ha c.cell y (by omega) hy))
      · exact hb.2 x y (by simpa [coordinate] using hc) (by simpa [coordinate] using hr)

private theorem reindex {X Y : Type*} (e : X ≃ Y) (p : Y → Position) (f : X → Fin r) :
    ordered (p ∘ e) f ↔ ordered p (f ∘ e.symm) := by
  constructor
  · rintro ⟨hr,hc⟩
    exact ⟨fun x y h k => hr _ _ (by simpa using h) (by simpa using k),
      fun x y h k => hc _ _ (by simpa using h) (by simpa using k)⟩
  · rintro ⟨hr,hc⟩
    exact ⟨fun x y h k => by simpa using hr (e x) (e y) h k,
      fun x y h k => by simpa using hc (e x) (e y) h k⟩

private theorem disjoint_order (p : Placement s t (productShape s t))
    (f : Cell (productShape s t) → Fin r) :
    Semistandard f ↔
      Semistandard (fun x => f (p.cell.symm (.inl x))) ∧
      Semistandard (fun x => f (p.cell.symm (.inr x))) := by
  constructor
  · intro hf
    exact ⟨(p.fillingEquiv (⟨f,hf⟩ : Filling _ r)).1.property,
      (p.fillingEquiv (⟨f,hf⟩ : Filling _ r)).2.property⟩
  · rintro ⟨ha,hb⟩
    let u : Filling s r := ⟨_,ha⟩
    let v : Filling t r := ⟨_,hb⟩
    have he : (p.fillingEquiv.symm (u,v)).val = f := by
      funext x
      change Sum.elim _ _ (p.cell x) = _
      cases e : p.cell x <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
        change f (p.cell.symm _) = f x <;> rw [← e,p.cell.symm_apply_apply]
    exact he ▸ (p.fillingEquiv.symm (u,v)).property

universe u
variable {K A B : Type u} [CommRing K] [NonUnitalCommRing B] [Module K B]
variable [IsScalarTower K B B] [SMulCommClass K B B]

private def contribution {X : Type*} [Fintype X] (b : Module.Basis A K B)
    (lab : X → B) (f : X → Fin r) : Words.WordPolynomial K A :=
  Words.tensorWord (List.ofFn (fun i : Fin r => b.repr
    (∏ x : {x : X // f x=i}, (↑(lab x.val) : Unitization K B)).snd))

/-- Linearization of cells carrying their given lattice coordinates. The
summands are the original words of products of labels on the occupied ranks. -/
def atCoordinates {X : Type*} [Fintype X] (p : X → Position) (b : Module.Basis A K B) (lab : X → B) :
    Words.WordPolynomial K A :=
  ∑ n : Fin (Fintype.card X+1), ∑ f : X → Fin n.val,
    if ordered p f ∧ Function.Surjective f then contribution b lab f else 0

theorem at_own_coordinates (b : Module.Basis A K B) (lab : Cell s → B) :
    linearization b lab = atCoordinates (fun x : Cell s => x.val) b lab := by
  unfold linearization atCoordinates
  apply Finset.sum_congr rfl
  intro n _
  let ok (f : Cell s → Fin n.val) := Semistandard f ∧ Function.Surjective f
  let left (f : Packed s n.val) := contribution b lab f.val
  change (∑ f : Packed s n.val, left f) = _
  let z : Packed s n.val ≃ {f // ok f} := Equiv.refl _
  calc
    _ = ∑ f : {f // ok f}, contribution b lab f.val := z.sum_comp _
    _ = ∑ f : Cell s → Fin n.val, if ok f then contribution b lab f else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) (contribution b lab)).symm
    _ = _ := Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

/-- Explicit horizontal and vertical placements of all the cells of both factors. -/
def attachmentCoordinates (c : TopRight s) (d : BottomLeft t) (side : Side) :
    Cell (productShape s t) → Position := coordinate c d side ∘ (geometricProduct s t).cell

private theorem attachment_order (c : TopRight s) (d : BottomLeft t) (side : Side)
    (f : Cell (productShape s t) → Fin r) :
    ordered (attachmentCoordinates c d side) f ↔ Semistandard f ∧
      fits side (f ((geometricProduct s t).cell.symm (.inl c.cell)))
        (f ((geometricProduct s t).cell.symm (.inr d.cell))) := by
  rw [attachmentCoordinates,reindex,separate,disjoint_order (geometricProduct s t)]
  tauto

/-- The original proof of Proposition 2.15, in coordinates. The same blocks
of labels contribute to exactly one of the two attachments. -/
theorem split_attachments [Nonempty (Cell s)] [Nonempty (Cell t)]
    (b : Module.Basis A K B) (a : Cell s → B) (g : Cell t → B) :
    let lab := (geometricProduct s t).join a g
    linearization b lab =
      atCoordinates (attachmentCoordinates (topRight s) (bottomLeft t) .horizontal) b lab +
      atCoordinates (attachmentCoordinates (topRight s) (bottomLeft t) .vertical) b lab := by
  dsimp only
  rw [at_own_coordinates]
  unfold atCoordinates
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [attachment_order,attachment_order]
  change (if Semistandard f ∧ Function.Surjective f then _ else _) = _
  by_cases sem : Semistandard f <;> by_cases surj : Function.Surjective f <;>
    simp [sem,surj,fits]; split_ifs <;> simp_all; omega


private def convex {X : Type*} (p : X → Position) : Prop :=
  ∀ x y z, Northwest (p x) z → Northwest z (p y) → ∃ k, p k = z

private theorem translate_convex (s : SkewShape) (i j : Nat) :
    convex (fun x : Cell s => (x.val.1+i,x.val.2+j)) := by
  rintro x y ⟨u,v⟩ ⟨hu,hv⟩ ⟨hyu,hyv⟩
  dsimp at hu hv hyu hyv
  let p : Position := (u-i,v-j)
  have hx : Northwest x.val p := ⟨by dsimp [p]; omega,by dsimp [p]; omega⟩
  have hy : Northwest p y.val := ⟨by dsimp [p]; omega,by dsimp [p]; omega⟩
  let q : Cell s := ⟨p,s.outer.down hy y.property.1,fun h => x.property.2 (s.inner.down hx h)⟩
  refine ⟨q,Prod.ext ?_ ?_⟩ <;> dsimp [q,p] <;> omega

private theorem coordinates_injective (c : TopRight s) (d : BottomLeft t) (side : Side) :
    Function.Injective (coordinate c d side) := by
  rintro (x|x) (y|y) he
  all_goals
    have hr := congrArg Prod.fst he
    have hc := congrArg Prod.snd he
    simp only [coordinate] at hr hc
  · apply congrArg Sum.inl
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  · have hx := c.row x; have hy := d.row y; have hxc := c.col x; have hyc := d.col y
    cases side <;> simp at hr hc <;> omega
  · have hx := d.row x; have hy := c.row y; have hxc := d.col x; have hyc := c.col y
    cases side <;> simp at hr hc <;> omega
  · apply congrArg Sum.inr
    exact Subtype.ext (Prod.ext (by omega) (by omega))

private theorem coordinates_convex (c : TopRight s) (d : BottomLeft t) (side : Side) :
    convex (coordinate c d side) := by
  have left (x y : Cell s) (z : Position)
      (hl : Northwest (coordinate c d side (.inl x)) z)
      (hu : Northwest z (coordinate c d side (.inl y))) : ∃ k, coordinate c d side k=z := by
    obtain ⟨k,hk⟩ := translate_convex s (d.cell.val.1+(if side=.vertical then 1 else 0)) d.cell.val.2
      x y z (by simpa [coordinate,Nat.add_assoc] using hl) (by simpa [coordinate,Nat.add_assoc] using hu)
    exact ⟨.inl k,by simpa [coordinate,Nat.add_assoc] using hk⟩
  have right (x y : Cell t) (z : Position)
      (hl : Northwest (coordinate c d side (.inr x)) z)
      (hu : Northwest z (coordinate c d side (.inr y))) : ∃ k, coordinate c d side k=z := by
    obtain ⟨k,hk⟩ := translate_convex t c.cell.val.1 (c.cell.val.2+(if side=.horizontal then 1 else 0))
      x y z (by simpa [coordinate,Nat.add_assoc] using hl) (by simpa [coordinate,Nat.add_assoc] using hu)
    exact ⟨.inr k,by simpa [coordinate,Nat.add_assoc] using hk⟩
  rintro (x|x) (y|y) z hl hu
  · exact left _ _ _ hl hu
  · have hx := c.row x; have hy := d.row y
    rcases side with _|_
    · by_cases h : z.2 ≤ c.cell.val.2+d.cell.val.2
      · apply left x c.cell z hl
        simp [Northwest,coordinate] at hl hu ⊢
        omega
      · apply right d.cell y z _ hu
        simp [Northwest,coordinate] at hl hu ⊢
        omega
    · simp [Northwest,coordinate] at hl hu
      omega
  · have hx := d.col x; have hy := c.col y
    rcases side with _|_
    · simp [Northwest,coordinate] at hl hu
      omega
    · by_cases h : z.1 ≤ d.cell.val.1+c.cell.val.1
      · apply right x d.cell z hl
        simp [Northwest,coordinate] at hl hu ⊢
        omega
      · apply left c.cell y z _ hu
        simp [Northwest,coordinate] at hl hu ⊢
        omega
  · exact right _ _ _ hl hu

private def outerOf {X : Type*} [Fintype X] (p : X → Position) : Ferrers where
  contains z := ∃ x, Northwest z (p x)
  down := by
    rintro a b ha ⟨x,hx⟩
    exact ⟨x,ha.1.trans hx.1,ha.2.trans hx.2⟩
  bounded := by
    let N := Finset.univ.sup (fun x : X => max (p x).1 (p x).2)
    refine ⟨N+1,?_⟩
    rintro z ⟨x,hx⟩
    have h : max (p x).1 (p x).2 ≤ N := Finset.le_sup (f := fun y : X => max (p y).1 (p y).2) (Finset.mem_univ x)
    have hr := hx.1; have hc := hx.2
    omega

private def shapeOf {X : Type*} [Fintype X] (p : X → Position) : SkewShape where
  outer := outerOf p
  inner := {
    contains := fun z => (outerOf p).contains z ∧ ¬∃ x, Northwest (p x) z
    down := by
      rintro a b hab ⟨hb,hb'⟩
      exact ⟨(outerOf p).down hab hb, fun ⟨x,hx⟩ => hb' ⟨x,hx.1.trans hab.1,hx.2.trans hab.2⟩⟩
    bounded := by
      obtain ⟨n,hn⟩ := (outerOf p).bounded
      exact ⟨n,fun x hx => hn x hx.1⟩ }
  included := fun h => h.1

private def placedCell {X : Type*} [Fintype X] (p : X → Position) (x : X) : Cell (shapeOf p) :=
  ⟨p x, ⟨x,le_rfl,le_rfl⟩,fun h => h.2 ⟨x,le_rfl,le_rfl⟩⟩

private def placedEquiv {X : Type*} [Fintype X] (p : X → Position) (hp : Function.Injective p)
    (hc : convex p) : X ≃ Cell (shapeOf p) := Equiv.ofBijective (placedCell p) (by
  constructor
  · exact fun _ _ h => hp (congrArg Subtype.val h)
  · intro z
    obtain ⟨j,hj⟩ := z.property.1
    have h : ∃ x, Northwest (p x) z.val := by
      by_contra hn
      exact z.property.2 ⟨z.property.1,hn⟩
    obtain ⟨i,hi⟩ := h
    obtain ⟨k,hk⟩ := hc i j _ hi hj
    exact ⟨k,Subtype.ext hk⟩ )

/-- The actual skew Ferrers diagram obtained by horizontal or vertical attachment. -/
def attachedShape (c : TopRight s) (d : BottomLeft t) (side : Side) : SkewShape :=
  shapeOf (attachmentCoordinates c d side)

def attachmentCells (c : TopRight s) (d : BottomLeft t) (side : Side) :
    Cell (productShape s t) ≃ Cell (attachedShape c d side) :=
  placedEquiv _ ((coordinates_injective c d side).comp (geometricProduct s t).cell.injective) (by
    intro x y z hl hu
    obtain ⟨q,hq⟩ := coordinates_convex c d side _ _ z hl hu
    exact ⟨(geometricProduct s t).cell.symm q,by simpa [attachmentCoordinates] using hq⟩)


private theorem contribution_reindex {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (b : Module.Basis A K B) (lab : X → B) (f : X → Fin r) :
    contribution b lab f = contribution b (lab ∘ e.symm) (f ∘ e.symm) := by
  unfold contribution
  apply congrArg Words.tensorWord
  apply congrArg List.ofFn
  funext i
  apply congrArg b.repr
  apply congrArg (fun z : Unitization K B => z.snd)
  let g : {x : X // f x=i} ≃ {y : Y // (f ∘ e.symm) y=i} := {
    toFun := fun x => ⟨e x.val,by simpa using x.property⟩
    invFun := fun y => ⟨e.symm y.val,y.property⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply _) }
  rw [← g.prod_comp]
  apply Finset.prod_congr rfl
  intro x _
  simp [g]

private theorem at_reindex {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (p : Y → Position) (b : Module.Basis A K B) (lab : X → B) :
    atCoordinates (p ∘ e) b lab = atCoordinates p b (lab ∘ e.symm) := by
  let rank {Z : Type} [Fintype Z] (q : Z → Position) (weights : Z → B) (n : Nat) :=
    ∑ f : Z → Fin n, if ordered q f ∧ Function.Surjective f then contribution b weights f else 0
  change (∑ n : Fin (Fintype.card X+1), rank (p ∘ e) lab n.val) =
    ∑ n : Fin (Fintype.card Y+1), rank p (lab ∘ e.symm) n.val
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,Fintype.card_congr e]
  apply Finset.sum_congr rfl
  intro n _
  unfold rank
  let a := e.arrowCongr (Equiv.refl (Fin n))
  rw [← a.sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  change (if ordered (p ∘ e) f ∧ Function.Surjective f then _ else _) =
    if ordered p (f ∘ e.symm) ∧ Function.Surjective (f ∘ e.symm) then _ else _
  have hs : Function.Surjective f ↔ Function.Surjective (f ∘ e.symm) := by
    constructor
    · exact fun h => h.comp e.symm.surjective
    · intros h i
      obtain ⟨y,hy⟩ := h i
      exact ⟨e.symm y,hy⟩
  have ho := reindex e p f
  by_cases h : ordered (p ∘ e) f ∧ Function.Surjective f
  · have k := (and_congr ho hs).mp h
    simp only [ite_eq_left h,ite_eq_left k]
    exact contribution_reindex e b lab f
  · have k := mt (and_congr ho hs).mpr h
    simp only [ite_eq_right h,ite_eq_right k]

def attachedLabels (c : TopRight s) (d : BottomLeft t) (side : Side)
    (a : Cell s → B) (g : Cell t → B) : Cell (attachedShape c d side) → B :=
  ((geometricProduct s t).join a g) ∘ (attachmentCells c d side).symm

private theorem attached_value (c : TopRight s) (d : BottomLeft t) (side : Side)
    (b : Module.Basis A K B) (a : Cell s → B) (g : Cell t → B) :
    atCoordinates (attachmentCoordinates c d side) b ((geometricProduct s t).join a g) =
    linearization b (attachedLabels c d side a g) := by
  rw [at_own_coordinates]
  exact at_reindex (attachmentCells c d side) Subtype.val b _

/-- Proposition 2.15 for the two actual skew Ferrers diagrams, with the
full basis expansion of any commutative associative bilinear letter product. -/
theorem linearization_two_attachments [Nonempty (Cell s)] [Nonempty (Cell t)]
    (b : Module.Basis A K B) (a : Cell s → B) (g : Cell t → B) :
    linearization b ((geometricProduct s t).join a g) =
      linearization b (attachedLabels (topRight s) (bottomLeft t) .horizontal a g) +
      linearization b (attachedLabels (topRight s) (bottomLeft t) .vertical a g) := by
  rw [← attached_value,← attached_value]
  exact split_attachments b a g

end
end Thesis.Tableaux.Attachments
