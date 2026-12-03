import Thesis.Weights

/-! Homogeneous relations in the proof of Proposition 1.20. -/
namespace Thesis.MultipleZeta
open Submodule

/-- If each generator is homogeneous, a weight projection carries its relation span
into itself. The generators here may include products of relation generators
with homogeneous words, as in the thesis's description of the ideal as a span. -/
theorem project_relation_span {W : Type*} [AddCommGroup W] [Module ℚ W]
    (project : ℕ → W →ₗ[ℚ] W) (generators : Set W)
    (homogeneous : ∀ x ∈ generators, ∃ j : ℕ, ∀ k,
      project k x = if k = j then x else 0)
    (k : ℕ) {x : W} (hx : x ∈ span ℚ generators) : project k x ∈ span ℚ generators := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨j, hj⟩ := homogeneous x hx
    rw [hj k]
    split
    · exact subset_span hx
    · exact zero_mem _
  | zero => simp
  | add _ _ _ _ ha hb => simpa using (span ℚ generators).add_mem ha hb
  | smul c _ _ h => simpa using smul_mem (span ℚ generators) c h

/-- Lift a finite numerical relation to homogeneous words, project the lifted
relation to each weight and evaluate. Each numerical summand must vanish. -/
theorem homogeneous_numerical_relation {W : Type*} [AddCommGroup W] [Module ℚ W]
    (eval : W →ₗ[ℚ] ℝ) (project : ℕ → W →ₗ[ℚ] W) (generators : Set W)
    (homogeneous : ∀ x ∈ generators, ∃ j : ℕ, ∀ k,
      project k x = if k = j then x else 0)
    (eds : LinearMap.ker eval = span ℚ generators)
    (s : Finset ℕ) (u : ℕ → W)
    (weights : ∀ i ∈ s, ∀ k, project k (u i) = if k = i then u i else 0)
    (h : ∑ i ∈ s, eval (u i) = 0) : ∀ k ∈ s, eval (u k) = 0 := by
  have mem : ∑ i ∈ s, u i ∈ span ℚ generators := by
    rw [← eds, LinearMap.mem_ker, map_sum]
    exact h
  intro k hk
  have hk' := project_relation_span project generators homogeneous k mem
  rw [← eds, LinearMap.mem_ker, map_sum] at hk'
  have heq : ∑ i ∈ s, (project k) (u i) = u k := by
    calc
      _ = ∑ i ∈ s, (if k = i then u i else 0) := Finset.sum_congr rfl (fun i hi => weights i hi k)
      _ = u k := by simp [hk]
  rwa [heq] at hk'

end Thesis.MultipleZeta
