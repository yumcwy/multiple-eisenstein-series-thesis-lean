import Thesis.MultipleZeta
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-! # Rectangular sums for multiple Eisenstein series

Height precedes the integer coordinate along a horizontal line. Both integer
endpoints of a rectangle are included. The limit in the horizontal coordinate
is taken before the limit in height, including when the last index is two.
-/

open Filter
open scoped Topology UpperHalfPlane

namespace Thesis.Eisenstein
noncomputable section

abbrev LatticePoint := ℤ × ℤ

def positive (p : LatticePoint) : Prop := 0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2)
instance (p : LatticePoint) : Decidable (positive p) := by unfold positive; infer_instance

/-- The coordinates from `-B` to `B`, in their natural order. -/
def interval (B : ℕ) : List ℤ := (List.range (2 * B + 1)).map (fun i => (i : ℤ) - B)

def rectangle (M N : ℕ) : List LatticePoint :=
  ((interval M).flatMap (fun m => (interval N).map (fun n => (m,n)))).filter positive

def latticeValue (τ : ℍ) (p : LatticePoint) : ℂ := (p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)

section Ordered
variable {α R : Type*} [CommSemiring R]

/-- Sum over increasing positions in an ordered finite list. -/
def orderedSum (f : α → R) : List α → List ℕ → R
  | _, [] => 1
  | [], _ :: _ => 0
  | p :: ps, k :: ks => orderedSum f ps (k :: ks) + f p ^ k * orderedSum f ps ks

private def total (f : α → R) (ps : List α) (words : List (List ℕ)) : R :=
  (words.map (orderedSum f ps)).sum

private theorem total_append (f : α → R) (ps : List α) (u v : List (List ℕ)) :
    total f ps (u ++ v) = total f ps u + total f ps v := by simp [total]

private theorem total_cons (f : α → R) (p : α) (ps : List α) (k : ℕ) (ws : List (List ℕ)) :
    total f (p :: ps) (ws.map (k :: ·)) =
      total f ps (ws.map (k :: ·)) + f p ^ k * total f ps ws := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    change orderedSum f (p::ps) (k::w) + total f (p::ps) (ws.map (k :: ·)) = _
    rw [orderedSum, ih]
    change _ = (orderedSum f ps (k::w) + total f ps (ws.map (k :: ·))) +
        f p ^ k * (orderedSum f ps w + total f ps ws)
    ring

private theorem total_nil_cons (f : α → R) (k : ℕ) (ws : List (List ℕ)) :
    total f [] (ws.map (k :: ·)) = 0 := by
  induction ws with
  | nil => simp [total]
  | cons w ws ih =>
    change orderedSum f [] (k :: w) + total f [] (ws.map (k :: ·)) = 0
    simp [orderedSum, ih]

/-- Finite harmonic product with the thesis's recursion on first letters. -/
theorem ordered_harmonic (f : α → R) (ps : List α) (u v : List ℕ) :
    (((MultipleZeta.quasi u v).map (orderedSum f ps)).sum) =
      orderedSum f ps u * orderedSum f ps v := by
  change total f ps _ = _
  induction ps generalizing u v with
  | nil =>
    cases u with
    | nil => simp [MultipleZeta.quasi, total, orderedSum]
    | cons a u =>
      cases v with
      | nil => simp [total, orderedSum]
      | cons b v => rw [MultipleZeta.quasi]; simp [total_append, total_nil_cons, orderedSum]
  | cons p ps ih =>
    cases u with
    | nil => simp [MultipleZeta.quasi, total, orderedSum]
    | cons a u =>
      cases v with
      | nil => simp [total, orderedSum]
      | cons b v =>
        have h := ih (a :: u) (b :: v)
        rw [MultipleZeta.quasi] at h ⊢
        simp only [total_append] at h ⊢
        simp only [total_cons, ih, pow_add, orderedSum]
        calc _ = (total f ps ((MultipleZeta.quasi u (b::v)).map (a::·)) +
                    total f ps ((MultipleZeta.quasi (a::u) v).map (b::·)) +
                    total f ps ((MultipleZeta.quasi u v).map ((a+b)::·))) +
                 (f p ^ a * orderedSum f ps u * orderedSum f ps (b::v) +
                  f p ^ b * orderedSum f ps (a::u) * orderedSum f ps v +
                  f p ^ a * f p ^ b * orderedSum f ps u * orderedSum f ps v) := by ring
             _ = _ := by rw [h]; ring
end Ordered

def cutoff (w : List ℕ) (τ : ℍ) (M N : ℕ) : ℂ :=
  orderedSum (fun p => (latticeValue τ p)⁻¹) (rectangle M N) w

theorem cutoff_harmonic (u v : List ℕ) (τ : ℍ) (M N : ℕ) :
    ((MultipleZeta.quasi u v).map (fun w => cutoff w τ M N)).sum =
      cutoff u τ M N * cutoff v τ M N := ordered_harmonic ..

/-- The iterated limit in the definition of the raw series, with no
convergence convention attached to a divergent expression. -/
def HasMES (w : List ℕ) (τ : ℍ) (z : ℂ) : Prop :=
  ∃ row : ℕ → ℂ, (∀ M, Tendsto (cutoff w τ M) atTop (𝓝 (row M))) ∧
    Tendsto row atTop (𝓝 z)

theorem hasMES_unique {w : List ℕ} {τ : ℍ} {z z' : ℂ}
    (hz : HasMES w τ z) (hz' : HasMES w τ z') : z = z' := by
  obtain ⟨r, hr, h⟩ := hz
  obtain ⟨s, hs, h'⟩ := hz'
  have hrs : r = s := funext fun M => tendsto_nhds_unique (hr M) (hs M)
  exact tendsto_nhds_unique (hrs ▸ h) h'

theorem hasMES_empty (τ : ℍ) : HasMES [] τ 1 := by
  refine ⟨fun _ => 1, ?_, tendsto_const_nhds⟩
  intro M
  have eq : cutoff [] τ M = fun _ => 1 := funext fun N => by simp [cutoff, orderedSum]
  rw [eq]
  exact tendsto_const_nhds

end
end Thesis.Eisenstein
