import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Rat

/-! Comparison of shuffle and harmonic regularizations in the proof of Theorem 1.18. -/
namespace Thesis.MultipleZeta
open Polynomial

theorem regularized_product_difference
    {W A : Type*} [AddCommGroup W]
    (shuffle stuffle : W → A → W) (z : A → ℝ)
    (S H : W →+ ℝ[X]) (ρ : ℝ[X] ≃ₗ[ℝ] ℝ[X])
    (compare : ∀ w, S w = ρ (H w))
    (sh : ∀ w u, S (shuffle w u) = z u • S w)
    (st : ∀ w u, H (stuffle w u) = z u • H w) (w : W) (u : A) :
    S (shuffle w u - stuffle w u) = 0 ∧ H (shuffle w u - stuffle w u) = 0 := by
  have hs : S (shuffle w u) = S (stuffle w u) := by
    rw [sh, compare w, compare (stuffle w u), st, map_smul]
  have hh : H (shuffle w u) = H (stuffle w u) := by
    apply ρ.injective
    simpa only [← compare] using hs
  exact ⟨by rw [map_sub, hs, sub_self], by rw [map_sub, hh, sub_self]⟩

end Thesis.MultipleZeta
