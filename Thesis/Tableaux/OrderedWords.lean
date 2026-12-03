import Thesis.Tableaux.Standardization
import Mathlib.Order.Fin.Basic

/-! # Strictly increasing index sums for ordered word evaluations -/
namespace Thesis.Tableaux.Words
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance 1] Fintype.ofFinite
variable {n r : Nat}

private def useZero (e : Fin r ↪o Fin n) : Fin (r+1) ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono (Fin.cases 0 (fun i => (e i).succ)) (by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ h).elim
      | succ j => exact Fin.succ_pos _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ h).elim
      | succ j => exact Fin.succ_lt_succ_iff.mpr (e.strictMono (Fin.succ_lt_succ_iff.mp h)))

private def skipZero (e : Fin (r+1) ↪o Fin n) : Fin (r+1) ↪o Fin (n+1) :=
  e.trans (Fin.succOrderEmb n)

private def stepEmbedding : (Fin (r+1) ↪o Fin n) ⊕ (Fin r ↪o Fin n) → (Fin (r+1) ↪o Fin (n+1)) :=
  Sum.elim skipZero useZero

private theorem step_bijective : Function.Bijective (@stepEmbedding n r) := by
  constructor
  · rintro (e|e) (d|d) h
    · apply congrArg Sum.inl
      apply DFunLike.ext
      intro j
      exact Fin.succ_inj.mp (congrArg (fun E : Fin (r+1) ↪o Fin (n+1) => E j) h)
    · exact (Fin.succ_ne_zero _ (congrArg (fun E : Fin (r+1) ↪o Fin (n+1) => E 0) h)).elim
    · exact (Fin.succ_ne_zero _ (congrArg (fun E : Fin (r+1) ↪o Fin (n+1) => E 0) h.symm)).elim
    · apply congrArg Sum.inr
      apply DFunLike.ext
      intro j
      exact Fin.succ_inj.mp (congrArg (fun E : Fin (r+1) ↪o Fin (n+1) => E j.succ) h)
  · intro e
    by_cases h : e 0 = 0
    · have hn (i : Fin r) : e i.succ ≠ 0 := ne_of_gt (h ▸ e.strictMono (Fin.succ_pos i))
      let d : Fin r ↪o Fin n := OrderEmbedding.ofStrictMono (fun i => (e i.succ).pred (hn i))
        (Fin.strictMono_pred_comp hn (e.strictMono.comp Fin.strictMono_succ))
      refine ⟨.inr d, ?_⟩
      apply DFunLike.ext
      intro i
      induction i using Fin.cases with
      | zero => exact h.symm
      | succ i => exact Fin.succ_pred _ (hn i)
    · have hn (i : Fin (r+1)) : e i ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr h) (e.monotone (Fin.zero_le _)))
      let d : Fin (r+1) ↪o Fin n := OrderEmbedding.ofStrictMono (fun i => (e i).pred (hn i))
        (Fin.strictMono_pred_comp hn e.strictMono)
      refine ⟨.inl d, ?_⟩
      apply DFunLike.ext
      intro i
      exact Fin.succ_pred _ (hn i)

private def indexStep : (Fin (r+1) ↪o Fin n) ⊕ (Fin r ↪o Fin n) ≃ (Fin (r+1) ↪o Fin (n+1)) :=
  Equiv.ofBijective stepEmbedding step_bijective

variable {A S : Type*} [CommRing S]

/-- The strictly increasing multiple sum on a finite linearly ordered index set. -/
def increasingSum (w : Fin r → A) (fs : Fin n → A → S) : S :=
  ∑ e : Fin r ↪o Fin n, ∏ i, fs (e i) (w i)

theorem increasingSum_step (w : Fin (r+1) → A) (fs : Fin (n+1) → A → S) :
    increasingSum w fs = increasingSum w (fun i => fs i.succ) +
    fs 0 (w 0) * increasingSum (fun i => w i.succ) (fun i => fs i.succ) := by
  unfold increasingSum
  rw [← (indexStep (n := n) (r := r)).sum_comp (fun e => ∏ i, fs (e i) (w i)), Fintype.sum_sum_type]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Fin.prod_univ_succ]
  rfl

private theorem unique_empty_embedding (e d : Fin 0 ↪o Fin n) : e=d :=
  DFunLike.ext _ _ (fun i => Fin.elim0 i)

theorem wordValue_increasingSum (fs : Fin n → A → S) (w : Fin r → A) :
    wordValue (List.ofFn fs) (List.ofFn w) = increasingSum w fs := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero =>
      let : Unique (Fin 0 ↪o Fin 0) := ⟨⟨OrderEmbedding.ofStrictMono id strictMono_id⟩,fun _ => unique_empty_embedding ..⟩
      simp [increasingSum]
    | succ r =>
      let : IsEmpty (Fin (r+1) ↪o Fin 0) := ⟨fun e => Fin.elim0 (e 0)⟩
      simp [increasingSum,List.ofFn_succ,wordValue]
  | succ n ih =>
    cases r with
    | zero =>
      let : Unique (Fin 0 ↪o Fin (n+1)) :=
        ⟨⟨OrderEmbedding.ofStrictMono Fin.elim0 (fun {i} => Fin.elim0 i)⟩,fun _ => unique_empty_embedding ..⟩
      simp [increasingSum]
    | succ r =>
      rw [increasingSum_step, List.ofFn_succ (f := fs),List.ofFn_succ (f := w),wordValue, ← List.ofFn_succ (f := w), ih, ih]

end
end Thesis.Tableaux.Words
