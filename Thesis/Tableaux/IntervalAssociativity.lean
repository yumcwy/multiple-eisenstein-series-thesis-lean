import Thesis.Tableaux.TableauCharacter
import Mathlib.Data.Matrix.Mul

/-! # Reassociating the cut convolution (Proposition 2.43)

The rows and columns are the intermediate Ferrers diagrams of a fixed skew
diagram. A matrix entry is a weighted tableau sum between those two boundaries.
Matrix multiplication sums over the intermediate cut. Regrouping into consecutive
blocks is therefore associativity of this very convolution.
-/
namespace Thesis.Tableaux.Intervals
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance 1] Fintype.ofFinite
variable {s : SkewShape}

def inside (a b : Ferrers) := ∀ x, a.contains x → b.contains x
theorem inside_trans {a b c : Ferrers} (h : inside a b) (g : inside b c) : inside a c :=
  fun x hx => g x (h x hx)

private theorem ferrers_ext {a b : Ferrers} (h : ∀ x, a.contains x ↔ b.contains x) : a=b := by
  cases a with
  | mk ac ad ab =>
    cases b with
    | mk bc bd bb =>
      have he : ac=bc := funext (fun x => propext (h x))
      subst bc
      rfl

abbrev Boundary (s : SkewShape) := {d : Ferrers // inside s.inner d ∧ inside d s.outer}

private def boundedCut (d : Boundary s) : Cut s :=
  ⟨fun x => d.val.contains x.val,fun h hx => d.val.down h hx⟩

private theorem restore {v : SkewShape} {d : Ferrers} (h : inside v.inner d) (k : inside d v.outer) :
    cutDiagram (boundedCut (s := v) ⟨d,h,k⟩) = d := by
  apply ferrers_ext
  intro x
  constructor
  · rintro (hx|⟨y,rfl,hy⟩)
    · exact h x hx
    · exact hy
  · intro hx
    by_cases hi : v.inner.contains x
    · exact Or.inl hi
    · exact Or.inr ⟨⟨x,k x hx,hi⟩,rfl,hx⟩

instance : Finite (Boundary s) := Finite.of_injective boundedCut (by
  intro i j hij
  apply Subtype.ext
  exact (restore i.property.1 i.property.2).symm.trans
    ((congrArg cutDiagram hij).trans (restore j.property.1 j.property.2)))

def interval (a b : Boundary s) (h : inside a.val b.val) : SkewShape :=
  ⟨b.val,a.val,fun {x} => h x⟩

abbrev Between (a b : Boundary s) := {c : Boundary s // inside a.val c.val ∧ inside c.val b.val}

def middle {a b : Boundary s} {h : inside a.val b.val} (d : Cut (interval a b h)) : Between a b :=
  ⟨⟨cutDiagram d,inside_trans a.property.1 (fun _ hx => Or.inl hx),
    inside_trans (fun _ hx => cutDiagram_in_outer d hx) b.property.2⟩,
   fun _ hx => Or.inl hx, fun _ hx => cutDiagram_in_outer d hx⟩

def cutsBetween (a b : Boundary s) (h : inside a.val b.val) : Cut (interval a b h) ≃ Between a b where
  toFun := middle
  invFun c := boundedCut (s := interval a b h) ⟨c.val.val,c.property⟩
  left_inv d := by apply Subtype.ext; funext x; exact propext (cutDiagram_mem d x)
  right_inv c := by apply Subtype.ext; apply Subtype.ext; exact restore c.property.1 c.property.2

variable {R : Type*} [CommSemiring R]

def schurMatrix (s : SkewShape) (w : Position → Nat → R) (o n : Nat) :
    Matrix (Boundary s) (Boundary s) R := fun a b =>
  if h : inside a.val b.val then series (s := interval a b h) (fun x => w x.val) o n else 0

private theorem product_off_interval (a b c : Boundary s) (h : ¬ inside a.val b.val)
    (w : Position → Nat → R) (o p q : Nat) :
    schurMatrix s w o p a c * schurMatrix s w (o+p) q c b = 0 := by
  by_cases hc : inside a.val c.val
  · have hd : ¬ inside c.val b.val := fun g => h (inside_trans hc g)
    simp [schurMatrix,hd]
  · simp [schurMatrix,hc]

/-- Multiplication of these matrices is precisely the cutting coproduct. -/
theorem matrix_cut (s : SkewShape) (w : Position → Nat → R) (o p q : Nat) :
    schurMatrix s w o (p+q) = schurMatrix s w o p * schurMatrix s w (o+p) q := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases h : inside a.val b.val
  · rw [show schurMatrix s w o (p+q) a b = series (s := interval a b h) (fun x => w x.val) o (p+q)
          by simp [schurMatrix,h], series_cut]
    let val (c : Boundary s) := schurMatrix s w o p a c * schurMatrix s w (o+p) q c b
    calc
      _ = ∑ d : Cut (interval a b h), val (middle d).val := by
        apply Finset.sum_congr rfl
        intro d _
        dsimp only [val]
        unfold schurMatrix
        rw [dite_eq_left (middle d).property.1,dite_eq_left (middle d).property.2]
        rfl
      _ = ∑ c : Between a b, val c.val := (cutsBetween a b h).sum_comp (fun c => val c.val)
      _ = ∑ c : Boundary s, val c := by
        let ok (c : Boundary s) := inside a.val c.val ∧ inside c.val b.val
        have hz : (∑ c : {c : Boundary s // ¬ ok c}, val c.val) = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          by_cases hh : inside a.val c.val.val
          · have hd : ¬ inside c.val.val b.val := fun g => c.property ⟨hh,g⟩
            simp [val,schurMatrix,hd]
          · simp [val,schurMatrix,hh]
        have H := Fintype.sum_subtype_add_sum_subtype ok val
        simpa only [hz,add_zero] using H
  · rw [show schurMatrix s w o (p+q) a b = 0 by simp [schurMatrix,h]]
    exact (Finset.sum_eq_zero fun c _ => product_off_interval a b c h w o p q).symm

/-- The empty alphabet gives the incidence identity, or equivalently the counit. -/
theorem matrix_empty (s : SkewShape) (w : Position → Nat → R) (o : Nat) :
    schurMatrix s w o 0 = 1 := by
  ext a b
  by_cases he : a=b
  · subst b
    have haa : inside a.val a.val := fun _ => id
    let : IsEmpty (Cell (interval a a haa)) := ⟨fun x => x.property.2 x.property.1⟩
    let : Unique (Filling (interval a a haa) 0) := {
      default := ⟨isEmptyElim,⟨fun x => isEmptyElim x,fun x => isEmptyElim x⟩⟩
      uniq f := Subtype.ext (funext (fun x => isEmptyElim x)) }
    simp [schurMatrix,haa,series,term]
  · rw [Matrix.one_apply_ne he]
    by_cases hab : inside a.val b.val
    · have hc : Nonempty (Cell (interval a b hab)) := by
        by_contra hn
        apply he
        apply Subtype.ext
        apply ferrers_ext
        intro x
        exact ⟨hab x,fun hx => by
          by_contra ha
          exact hn ⟨⟨x,hx,ha⟩⟩⟩
      let : IsEmpty (Filling (interval a b hab) 0) := ⟨fun f => Fin.elim0 (f.val hc.some)⟩
      simp [schurMatrix,hab,series]
    · simp [schurMatrix,hab]

/-- Single-entry characters, listed in their original order. -/
def sites (s : SkewShape) (w : Position → Nat → R) (o : Nat) :
    Nat → List (Matrix (Boundary s) (Boundary s) R)
  | 0 => []
  | n+1 => schurMatrix s w o 1 :: sites s w (o+1) n

/-- Equation (2.12) on every subinterval of Ferrers diagrams. -/
theorem single_site_expansion (s : SkewShape) (w : Position → Nat → R) (o n : Nat) :
    schurMatrix s w o n = (sites s w o n).prod := by
  induction n generalizing o with
  | zero => exact matrix_empty s w o
  | succ n ih =>
    rw [show n+1=1+n by omega,matrix_cut,ih (o+1)]
    simp [Nat.add_comm 1 n,sites]

private theorem sites_append (s : SkewShape) (w : Position → Nat → R) (o p q : Nat) :
    sites s w o p ++ sites s w (o+p) q = sites s w o (p+q) := by
  induction p generalizing o with
  | zero => simp [sites]
  | succ p ih =>
    rw [show (p+1)+q=(p+q)+1 by omega]
    simp only [sites,List.cons_append,List.cons.injEq,true_and]
    simpa only [show o+(p+1)=(o+1)+p by omega] using ih (o+1)

/-- Consecutive parts, expanded into their single-entry characters. -/
def grouped (s : SkewShape) (w : Position → Nat → R) (o : Nat) :
    List Nat → List (List (Matrix (Boundary s) (Boundary s) R))
  | [] => []
  | n::ns => sites s w o n :: grouped s w (o+n) ns

/-- The Schur series of the consecutive parts. -/
def blockSeries (s : SkewShape) (w : Position → Nat → R) (o : Nat) :
    List Nat → List (Matrix (Boundary s) (Boundary s) R)
  | [] => []
  | n::ns => schurMatrix s w o n :: blockSeries s w (o+n) ns

private theorem sites_in_order (s : SkewShape) (w : Position → Nat → R) (o : Nat) (ns : List Nat) :
    (grouped s w o ns).flatten = sites s w o ns.sum := by
  induction ns generalizing o with
  | nil => rfl
  | cons n ns ih => simp [grouped,ih,sites_append]

private theorem group_expansions (s : SkewShape) (w : Position → Nat → R) (o : Nat) (ns : List Nat) :
    (grouped s w o ns).map List.prod = blockSeries s w o ns := by
  induction ns generalizing o with
  | nil => rfl
  | cons n ns ih => simp [grouped,blockSeries,ih,← single_site_expansion]

/-- Proposition 2.43. Expand every block into the same ordered sequence of
single-site characters and apply associativity of the cut convolution. -/
theorem consecutive_convolution (s : SkewShape) (w : Position → Nat → R) (o : Nat) (ns : List Nat) :
    schurMatrix s w o ns.sum = (blockSeries s w o ns).prod := by
  rw [single_site_expansion,← sites_in_order s w o ns,List.prod_flatten,group_expansions]

def lowerBoundary (s : SkewShape) : Boundary s :=
  ⟨s.inner,fun _ => id,fun _ h => s.included h⟩

def upperBoundary (s : SkewShape) : Boundary s :=
  ⟨s.outer,fun _ h => s.included h,fun _ => id⟩

/-- At the two original boundary diagrams this is the finite multiple Schur
series of the given skew tableau. Arbitrary weights may depend on each cell. -/
theorem consecutive_schur_series (s : SkewShape) (w : Position → Nat → R) (o : Nat) (ns : List Nat) :
    series (s := s) (fun x => w x.val) o ns.sum =
    ((blockSeries s w o ns).prod) (lowerBoundary s) (upperBoundary s) := by
  rw [← consecutive_convolution]
  have h : inside (lowerBoundary s).val (upperBoundary s).val := fun _ h => s.included h
  unfold schurMatrix
  rw [dite_eq_left h]
  rfl

universe u
variable {K A B : Type u} [CommRing K] [NonUnitalCommRing B] [Module K B]
variable [IsScalarTower K B B] [SMulCommClass K B B]
variable {S : Type*} [CommRing S] [Algebra K S]

private def gridWeights (b : Module.Basis A K B) (fs : Nat → B →ₙₐ[K] S) (t : Labelled A)
    (p : Position) (i : Nat) : S :=
  if h : t.shape.outer.contains p ∧ ¬t.shape.inner.contains p then fs i (b (t.label ⟨p,h⟩)) else 0

/-- Extend the product of the actual cut matrices from diagrams to their free module. -/
def cutFunctional (b : Module.Basis A K B) (fs : Nat → B →ₙₐ[K] S) (o : Nat) (ns : List Nat) :
    (Labelled A →₀ K) →ₗ[K] S := Finsupp.linearCombination K fun t =>
  ((blockSeries t.shape (gridWeights b fs t) o ns).prod) (lowerBoundary t.shape) (upperBoundary t.shape)

/-- On the quotient, the uncut finite Schur series is evaluated through the actual linearization. -/
def fullFunctional (b : Module.Basis A K B) (fs : Nat → B →ₙₐ[K] S) (o n : Nat) :
    ((Labelled A →₀ K) ⧸ LinearMap.ker (linearizationMap b)) →ₗ[K] S :=
  (Words.evaluation (List.ofFn fun j : Fin n => fun i => fs (o+j.val) (b i))).comp
    (linearizedWords b).toLinearMap

private theorem cut_factors (b : Module.Basis A K B) (fs : Nat → B →ₙₐ[K] S) (o : Nat) (ns : List Nat) :
    cutFunctional b fs o ns = (fullFunctional b fs o ns.sum).comp (LinearMap.ker (linearizationMap b)).mkQ := by
  apply Finsupp.lhom_ext
  intro t k
  simp only [cutFunctional,Finsupp.linearCombination_single]
  change _ = Words.evaluation _ ((linearizationMap b) (Finsupp.single t k))
  rw [linearizationMap,Finsupp.linearCombination_single,map_smul]
  apply congrArg (fun y : S => k • y)
  rw [← consecutive_schur_series]
  rw [schur_evaluation b (fun j : Fin ns.sum => fs (o+j.val))]
  unfold series term gridWeights
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.prod_congr rfl
  intro x _
  simp [x.property]

private theorem cut_vanishes (b : Module.Basis A K B) (fs : Nat → B →ₙₐ[K] S) (o : Nat) (ns : List Nat) :
    LinearMap.ker (linearizationMap b) ≤ LinearMap.ker (cutFunctional b fs o ns) := by
  intro z hz
  rw [cut_factors]
  change (fullFunctional b fs o ns.sum) ((LinearMap.ker (linearizationMap b)).mkQ z) = 0
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hz,map_zero]

/-- The block convolution on the actual linearization quotient. Its defining
linear map on representatives is the product of the block cut matrices. -/
def quotientConvolution (b : Module.Basis A K B) (fs : Nat → B →ₙₐ[K] S) (o : Nat) (ns : List Nat) :
    ((Labelled A →₀ K) ⧸ LinearMap.ker (linearizationMap b)) →ₗ[K] S :=
  (LinearMap.ker (linearizationMap b)).liftQ (cutFunctional b fs o ns) (cut_vanishes b fs o ns)

/-- The whole finite Schur character is the convolution of the consecutive
block series as functions on the actual kernel quotient. -/
theorem quotient_consecutive_convolution (b : Module.Basis A K B) (fs : Nat → B →ₙₐ[K] S)
    (o : Nat) (ns : List Nat) : fullFunctional b fs o ns.sum = quotientConvolution b fs o ns := by
  apply LinearMap.ext
  intro q
  obtain ⟨z,rfl⟩ := (LinearMap.ker (linearizationMap b)).mkQ_surjective q
  change _ = (LinearMap.ker (linearizationMap b)).liftQ _ _ (Submodule.Quotient.mk z)
  rw [Submodule.liftQ_apply, cut_factors]
  rfl

end
end Thesis.Tableaux.Intervals
