import Thesis.Weights
import Mathlib.LinearAlgebra.Basis.Basic

/-! The kernel comparison in the proof of Proposition 1.21. -/

namespace Thesis.MultipleZeta

/-- The factorization through the motivic period map makes its kernel zero:
lift an element to words, apply the numerical kernel hypothesis, then apply
the motivic vanishing of the relation ideal. -/
theorem period_bijective_of_eds
    {W M Z : Type*} [AddCommGroup W] [Module ℚ W] [AddCommGroup M] [Module ℚ M]
    [AddCommGroup Z] [Module ℚ Z]
    (numeric : W →ₗ[ℚ] Z) (motivic : W →ₗ[ℚ] M) (per : M →ₗ[ℚ] Z)
    (I : Submodule ℚ W)
    (factorization : per.comp motivic = numeric)
    (motivic_spans : Function.Surjective motivic)
    (numeric_spans : Function.Surjective numeric)
    (relations_vanish : I ≤ LinearMap.ker motivic)
    (eds : LinearMap.ker numeric = I) : Function.Bijective per := by
  have factor (w : W) : per (motivic w) = numeric w :=
    LinearMap.congr_fun factorization w
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨w, rfl⟩ := motivic_spans x
    have hw : w ∈ LinearMap.ker numeric := by
      rw [LinearMap.mem_ker, ← factor]
      exact hx
    rw [eds] at hw
    exact (LinearMap.mem_ker.mp (relations_vanish hw) : motivic w = 0)
  · intro z
    obtain ⟨w, hw⟩ := numeric_spans z
    exact ⟨motivic w, (factor w).trans hw⟩

/-- Under the period isomorphism the image of each motivic basis vector
is the corresponding numerical basis vector. -/
theorem period_maps_basis
    {ι M Z : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup Z] [Module ℚ Z]
    (per : M →ₗ[ℚ] Z) (hp : Function.Bijective per) (b : Module.Basis ι ℚ M) :
    ∃ c : Module.Basis ι ℚ Z, ∀ i, c i = per (b i) :=
  ⟨b.map (LinearEquiv.ofBijective per hp), fun _ => rfl⟩

end Thesis.MultipleZeta
