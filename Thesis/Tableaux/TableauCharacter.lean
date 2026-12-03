import Thesis.Tableaux.OrderedWords


/-! # Finite tableau evaluation of the actual linearization -/
namespace Thesis.Tableaux
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance 1] Fintype.ofFinite
universe u
variable {K A B : Type u} [CommRing K] [NonUnitalCommRing B] [Module K B]
variable [IsScalarTower K B B] [SMulCommClass K B B]
variable {S : Type*} [CommRing S] [Algebra K S]
variable {s : SkewShape} {n r : Nat}

private theorem evaluate_nonempty_product {I : Type*} [Fintype I] [Nonempty I]
    (g : B →ₙₐ[K] S) (v : I → B) :
    g (∏ i, (↑(v i) : Unitization K B)).snd = ∏ i, g (v i) := by
  let V : Unitization K B := ∏ i, ↑(v i)
  have hfst : V.fst = 0 := by
    change Unitization.fstHom K B (∏ i, _) = _
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (Classical.choice (inferInstance : Nonempty I))) rfl
  calc
    _ = g.toAlgHom V := by change g V.snd = algebraMap K S V.fst + g V.snd; rw [hfst,map_zero,zero_add]
    _ = _ := by simp [V,NonUnitalAlgHom.toAlgHom_apply]

omit [IsScalarTower K B B] [SMulCommClass K B B] in
private theorem combine_basis (b : Module.Basis A K B) (g : B →ₙₐ[K] S) (x : B) :
    Finsupp.linearCombination K (fun i => g (b i)) (b.repr x) = g x := by
  let L : B →ₗ[K] S := { toFun := g, map_add' := map_add g, map_smul' := map_smul g }
  change Finsupp.linearCombination K (fun i => L (b i)) _ = _
  have map_comb (z : A →₀ K) : Finsupp.linearCombination K (fun i => L (b i)) z = L (Finsupp.linearCombination K b z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single a k => simp
  rw [map_comb, b.linearCombination_repr]
  rfl

private theorem eval_packed (b : Module.Basis A K B) (fs : Fin n → B →ₙₐ[K] S)
    (lab : Cell s → B) (f : Packed s r) :
    Words.wordValue ((List.ofFn (fun j i => fs j (b i))).map (fun g => Finsupp.linearCombination K g))
      (blockWord b lab f) =
    ∑ e : Fin r ↪o Fin n, ∏ x : Cell s, fs (e (f.val x)) (lab x) := by
  rw [List.map_ofFn, blockWord, Words.wordValue_increasingSum]
  unfold Words.increasingSum
  apply Finset.sum_congr rfl
  intro e _
  change (∏ i : Fin r, Finsupp.linearCombination K _ (b.repr _)) = _
  calc
    _ = ∏ i : Fin r, ∏ x : {x : Cell s // f.val x = i}, fs (e (f.val x.val)) (lab x.val) := by
      apply Finset.prod_congr rfl
      intro i _
      obtain ⟨x,hx⟩ := f.property.2 i
      let : Nonempty {x : Cell s // f.val x = i} := ⟨⟨x,hx⟩⟩
      rw [combine_basis, evaluate_nonempty_product]
      apply Finset.prod_congr rfl
      intro y _
      rw [y.property]
    _ = _ := Fintype.prod_fiberwise f.val (fun x => fs (e (f.val x)) (lab x))

/-- Every family of multiplicative cell factors evaluates the actual word linearization
to the original weighted semistandard-tableau sum. -/
theorem schur_evaluation (b : Module.Basis A K B) (fs : Fin n → B →ₙₐ[K] S) (lab : Cell s → B) :
    Words.evaluation (List.ofFn (fun j i => fs j (b i))) (linearization b lab) =
    ∑ t : Filling s n, ∏ x : Cell s, fs (t.val x) (lab x) := by
  rw [evaluation_linearization]
  simp_rw [eval_packed]
  let weight (t : Ranked s n) := ∏ x : Cell s, fs (expandRanks t |>.val x) (lab x)
  calc
    _ = ∑ q : Ranked s n, weight q := by
      unfold Ranked
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro r _
      rw [Fintype.sum_prod_type]
      rfl
    _ = _ := standardization.sum_comp (fun t => ∏ x : Cell s, fs (t.val x) (lab x))

end
end Thesis.Tableaux
