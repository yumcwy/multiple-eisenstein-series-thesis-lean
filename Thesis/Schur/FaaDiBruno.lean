module

public import Thesis.Schur.Transition
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.TensorProduct.Maps

/-! The composition law in the complete homogeneous coordinates of Lemma 3.17. -/
public section
noncomputable section
namespace Thesis.Schur.FaaDiBruno
open PowerSeries
open scoped TensorProduct

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]

/-- `H(0)=1`, with its multiplicative inverse carried as a unit. -/
structure Parameter (A : Type*) [CommRing A] where
  H : (PowerSeries A)ˣ
  normalized : constantCoeff (H : PowerSeries A) = 1

namespace Parameter

@[ext] theorem ext_series (g h : Parameter A) (he : (g.H : PowerSeries A) = h.H) : g=h := by
  cases g; cases h; congr 1; exact Units.ext he

def ofSeries (h : PowerSeries A) (h0 : constantCoeff h=1) : Parameter A :=
  let hu := isUnit_iff_constantCoeff.mpr (h0 ▸ isUnit_one)
  ⟨hu.unit,by simpa using h0⟩

@[simp] theorem ofSeries_coe (h : PowerSeries A) (h0 : constantCoeff h=1) :
    ((ofSeries h h0).H : PowerSeries A) = h := by simp [ofSeries]

/-- The substitution parameter `t/H(t)²`. -/
def U (g : Parameter A) : PowerSeries A := X * (↑g.H⁻¹ : PowerSeries A)^2

private theorem U_zero (g : Parameter A) : constantCoeff g.U = 0 := by simp [U]

private theorem has_U (g : Parameter A) : HasSubst g.U := HasSubst.of_constantCoeff_zero' g.U_zero

private def insert (g : Parameter A) : PowerSeries A →ₐ[A] PowerSeries A := substAlgHom g.has_U

private theorem insert_eq (g : Parameter A) (f : PowerSeries A) : g.insert f = f.subst g.U :=
  congrFun (coe_substAlgHom g.has_U) f

/-- The right side `H_g(t) H_h(U_g(t))` of `p2:eq:fdbcoprod`. -/
def combine (g h : Parameter A) : Parameter A where
  H := g.H * Units.map g.insert.toMonoidHom h.H
  normalized := by
    change constantCoeff ((g.H : PowerSeries A) * g.insert (h.H : PowerSeries A)) = 1
    rw [map_mul,g.normalized,one_mul]
    rw [insert_eq,constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero (by exact g.U_zero)]
    simp [h.normalized]

@[simp] theorem combine_H (g h : Parameter A) :
    ((combine g h).H : PowerSeries A) = g.H * (h.H : PowerSeries A).subst g.U := by
  change _ * g.insert _ = _; rw [insert_eq]

/-- The order of composition is reversed. -/
theorem combine_U (g h : Parameter A) : (combine g h).U = h.U.subst g.U := by
  rw [←insert_eq]
  simp only [U, combine, mul_inv_rev,Units.val_mul, Units.coe_map_inv,
    map_mul,map_pow]
  rw [show g.insert X = g.U from substAlgHom_X g.has_U]
  unfold U
  change X * (g.insert (↑h.H⁻¹ : PowerSeries A) * (↑g.H⁻¹ : PowerSeries A))^2 = _
  ring

/-- Both iterated products give the same three generating factors (Lemma 3.17(i)). -/
theorem combine_assoc (g h k : Parameter A) : combine (combine g h) k = combine g (combine h k) := by
  apply ext_series
  simp only [combine_H,combine_U,subst_mul g.has_U,subst_comp_subst_apply h.has_U g.has_U,mul_assoc]

/-- `H(t)=1` gives the counit values on all complete homogeneous generators. -/
def identity : Parameter A := ⟨1,by simp⟩

@[simp] theorem identity_left (g : Parameter A) : combine identity g = g := by
  apply ext_series; simp [identity,U,X_subst]

@[simp] theorem identity_right (g : Parameter A) : combine g identity = g := by
  apply ext_series; rw [combine_H,←insert_eq]; change _ * g.insert 1 = _; simp

def map (f : A →+* B) (g : Parameter A) : Parameter B where
  H := Units.map (PowerSeries.map f).toMonoidHom g.H
  normalized := by
    change constantCoeff (PowerSeries.map f (g.H : PowerSeries A))=1
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,g.normalized,map_one]

private theorem U_map (f : A →+* B) (g : Parameter A) :
    (map f g).U = PowerSeries.map f g.U := by simp [map,U]

theorem map_combine (f : A →+* B) (g h : Parameter A) :
    map f (combine g h) = combine (map f g) (map f h) := by
  apply ext_series
  change PowerSeries.map f ((combine g h).H : PowerSeries A) = _
  rw [combine_H,combine_H,map_mul,U_map]
  congr 1
  exact PowerSeries.map_subst g.has_U _

theorem U_linear_term (g : Parameter A) : coeff 1 g.U = 1 := by
  have h : constantCoeff (↑g.H⁻¹ : PowerSeries A) = 1 := by
    calc
      _ = constantCoeff (g.H : PowerSeries A) * constantCoeff (↑g.H⁻¹ : PowerSeries A) := by rw [g.normalized,one_mul]
      _ = constantCoeff (1 : PowerSeries A) := by rw [←map_mul,Units.mul_inv]
      _ = 1 := map_one _
  simp [U,h]

/-- The substitutions `U_φ` are formal diffeomorphisms tangent to the identity. -/
theorem U_has_compositional_inverse (g : Parameter A) :
    ∃ V : PowerSeries A, constantCoeff V=0 ∧ g.U.subst V = X ∧ V.subst g.U = X := by
  have h₁ : IsUnit (coeff 1 g.U) := g.U_linear_term ▸ isUnit_one
  exact ⟨_,g.U.constantCoeff_substInvOfIsUnit h₁, g.U.subst_substInvOfIsUnit_right g.U_zero h₁,
    g.U.subst_substInvOfIsUnit_left g.U_zero h₁⟩

end Parameter

/-- The polynomial presentation `R[h₁,h₂,…]` from the start of the written proof. -/
abbrev Complete (R : Type*) [CommRing R] := MvPolynomial ℕ R

variable [Algebra R A] [Algebra R B]

/-- The normalized series `H_φ` with coefficients the values on the free generators. -/
def reading (φ : Complete R →ₐ[R] A) : Parameter A := Parameter.ofSeries
  (mk fun n => match n with | 0 => 1 | k+1 => φ (MvPolynomial.X k)) (by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_mk])

/-- The character associated with a unit series of constant coefficient one. -/
def character (g : Parameter A) : Complete R →ₐ[R] A :=
  MvPolynomial.aeval fun k => coeff (k+1) (g.H : PowerSeries A)

private theorem reassemble (g : Parameter A) : reading (character (R := R) g) = g := by
  apply Parameter.ext_series; ext n
  unfold reading; rw [Parameter.ofSeries_coe,coeff_mk]
  cases n with
  | zero => exact (coeff_zero_eq_constantCoeff_apply _).trans g.normalized |>.symm
  | succ k => simp [character]

private theorem reading_injective : Function.Injective (reading (R := R) (A := A)) := by
  intro φ ψ h; apply MvPolynomial.algHom_ext; intro k
  have e := congrArg (fun p : Parameter A => coeff (k+1) (p.H : PowerSeries A)) h
  simpa [reading] using e

private theorem map_reading (f : A →ₐ[R] B) (φ : Complete R →ₐ[R] A) :
    Parameter.map f.toRingHom (reading φ) = reading (f.comp φ) := by
  apply Parameter.ext_series; ext n
  change coeff n ((PowerSeries.map f.toRingHom) ((reading φ).H : PowerSeries A)) = _
  cases n <;> simp [reading,coeff_map]

/-- The coproduct in equation `p2:eq:fdbcoprod`, in complete homogeneous
coordinates. Its two universal characters land in the tensor product. -/
def coproduct : Complete R →ₐ[R] (Complete R ⊗[R] Complete R) :=
  character (Parameter.combine (reading Algebra.TensorProduct.includeLeft)
    (reading Algebra.TensorProduct.includeRight))

/-- Convolution as multiplication after applying the two characters to the coproduct. -/
def convolution (φ ψ : Complete R →ₐ[R] A) : Complete R →ₐ[R] A :=
  (Algebra.TensorProduct.productMap φ ψ).comp coproduct

/-- The coefficient-generating identity of Lemma 3.17(ii) from the actual tensor coproduct. -/
theorem convolution_reading (φ ψ : Complete R →ₐ[R] A) :
    reading (convolution φ ψ) = Parameter.combine (reading φ) (reading ψ) := by
  unfold convolution
  rw [←map_reading,coproduct,reassemble,Parameter.map_combine,map_reading,map_reading]
  simp

/-- `H_(φ⋆ψ)(t) = H_φ(t) H_ψ(U_φ(t))`. -/
theorem convolution_H (φ ψ : Complete R →ₐ[R] A) :
    ((reading (convolution φ ψ)).H : PowerSeries A) =
      (reading φ).H * ((reading ψ).H : PowerSeries A).subst (reading φ).U := by
  rw [convolution_reading,Parameter.combine_H]

/-- `U_(φ⋆ψ) = U_ψ ∘ U_φ`. -/
theorem convolution_U (φ ψ : Complete R →ₐ[R] A) :
    (reading (convolution φ ψ)).U = (reading ψ).U.subst (reading φ).U := by
  rw [convolution_reading,Parameter.combine_U]

/-- The two tensor iterations have the same value against every three characters. -/
theorem convolution_assoc (φ ψ ω : Complete R →ₐ[R] A) :
    convolution (convolution φ ψ) ω = convolution φ (convolution ψ ω) := by
  apply reading_injective; simp only [convolution_reading,Parameter.combine_assoc]

/-- Counit values in the complete homogeneous presentation. -/
def counit : Complete R →ₐ[R] R := character Parameter.identity

private theorem base_counit : reading ((Algebra.ofId R A).comp (counit (R := R))) = Parameter.identity := by
  rw [←map_reading,counit,reassemble]; apply Parameter.ext_series; exact map_one _

theorem convolution_left_unit (φ : Complete R →ₐ[R] A) :
    convolution ((Algebra.ofId R A).comp counit) φ = φ := by
  apply reading_injective; rw [convolution_reading,base_counit,Parameter.identity_left]

theorem convolution_right_unit (φ : Complete R →ₐ[R] A) :
    convolution φ ((Algebra.ofId R A).comp counit) = φ := by
  apply reading_injective; rw [convolution_reading,base_counit,Parameter.identity_right]

theorem convolution_natural (f : A →ₐ[R] B) (φ ψ : Complete R →ₐ[R] A) :
    f.comp (convolution φ ψ) = convolution (f.comp φ) (f.comp ψ) := by
  apply reading_injective
  rw [←map_reading,convolution_reading,Parameter.map_combine,map_reading,map_reading,convolution_reading]

abbrev Triple (R : Type*) [CommRing R] := Complete R ⊗[R] (Complete R ⊗[R] Complete R)

open Algebra.TensorProduct in
/-- Coassociativity in the common triple tensor product `Λ ⊗ (Λ ⊗ Λ)`.
The three inclusions send `a` to `a⊗1⊗1`, `1⊗a⊗1`, and `1⊗1⊗a`. -/
theorem coproduct_coassoc :
    let i₁ : Complete R →ₐ[R] (Complete R ⊗[R] (Complete R ⊗[R] Complete R)) := includeLeft
    let i₂ : Complete R →ₐ[R] (Complete R ⊗[R] (Complete R ⊗[R] Complete R)) := includeRight.comp includeLeft
    let i₃ : Complete R →ₐ[R] (Complete R ⊗[R] (Complete R ⊗[R] Complete R)) := includeRight.comp includeRight
    (productMap (S := Triple R) ((productMap (S := Triple R) i₁ i₂).comp (coproduct (R := R))) i₃).comp (coproduct (R := R)) =
      (productMap (S := Triple R) i₁ ((productMap (S := Triple R) i₂ i₃).comp (coproduct (R := R)))).comp (coproduct (R := R)) :=
  by
    intro i₁ i₂ i₃
    simpa only [convolution] using convolution_assoc (R := R) (A := Triple R) i₁ i₂ i₃

/-- The two substitutions of the counit into the universal coproduct. -/
theorem coproduct_counital :
    (Algebra.TensorProduct.productMap ((Algebra.ofId R (Complete R)).comp counit) (AlgHom.id R _)).comp coproduct = AlgHom.id R _ ∧
    (Algebra.TensorProduct.productMap (AlgHom.id R _) ((Algebra.ofId R (Complete R)).comp counit)).comp coproduct = AlgHom.id R _ :=
  ⟨convolution_left_unit _,convolution_right_unit _⟩

/-- Left winding with a scalar-valued character, on the integral or rational
symmetric-function algebra. -/
def winding (φ : Complete R →ₐ[R] R) : Complete R →ₐ[R] Complete R :=
  convolution ((Algebra.ofId R _).comp φ) (AlgHom.id R _)

private theorem commutes_base (f : Complete R →ₐ[R] A) :
    f.comp (Algebra.ofId R (Complete R)) = Algebra.ofId R A := by ext

/-- Applying a specialization to a left winding gives convolution, the step
used with `Φ_g` in the first paragraph of the proof of Theorem 3.18. -/
theorem apply_winding (f : Complete R →ₐ[R] A) (φ : Complete R →ₐ[R] R) :
    f.comp (winding φ) = convolution ((Algebra.ofId R A).comp φ) f := by
  unfold winding; rw [convolution_natural,←AlgHom.comp_assoc,commutes_base,AlgHom.comp_id]

/-- `T_φ ∘ T_ψ = T_(ψ⋆φ)` by coassociativity. -/
theorem winding_comp (φ ψ : Complete R →ₐ[R] R) :
    (winding φ).comp (winding ψ) = winding (convolution ψ φ) := by
  rw [apply_winding]; unfold winding
  rw [convolution_natural,convolution_assoc]

/-- Winding by the counit fixes every symmetric function. -/
theorem winding_counit : winding (counit (R := R)) = AlgHom.id R _ := convolution_left_unit _

/-- Two-sided convolution inverses yield inverse winding automorphisms, in the
order used for `Φ_β ∘ S_F` in Theorem 3.18. -/
@[expose] def windingEquiv (φ ψ : Complete R →ₐ[R] R)
    (h₁ : convolution φ ψ = counit) (h₂ : convolution ψ φ = counit) :
    Complete R ≃ₐ[R] Complete R :=
  AlgEquiv.ofAlgHom (winding φ) (winding ψ)
    (by rw [winding_comp,h₂,winding_counit]) (by rw [winding_comp,h₁,winding_counit])

@[simp] theorem windingEquiv_inverse (φ ψ : Complete R →ₐ[R] R)
    (h₁ : convolution φ ψ = counit) (h₂ : convolution ψ φ = counit) :
    (windingEquiv φ ψ h₁ h₂).symm.toAlgHom = winding ψ := rfl

/-- Multiplicativity of a character carries the two antipode identities to
the two scalar convolution inverse identities in the final paragraph of 3.18. -/
theorem antipode_character_inverse (S : Complete R →ₐ[R] Complete R)
    (h₁ : convolution (AlgHom.id R _) S = (Algebra.ofId R _).comp counit)
    (h₂ : convolution S (AlgHom.id R _) = (Algebra.ofId R _).comp counit)
    (φ : Complete R →ₐ[R] R) :
    convolution φ (φ.comp S) = counit ∧ convolution (φ.comp S) φ = counit := by
  constructor
  · simpa [convolution_natural,←AlgHom.comp_assoc,commutes_base] using congrArg (φ.comp ·) h₁
  · simpa [convolution_natural,←AlgHom.comp_assoc,commutes_base] using congrArg (φ.comp ·) h₂

/-- The winding inverse is winding by the composite with the antipode. The two
hypotheses on `S` are the antipode identities cited from Lemma 3.17(i). -/
theorem winding_antipode_inverse (S : Complete R →ₐ[R] Complete R)
    (h₁ : convolution (AlgHom.id R _) S = (Algebra.ofId R _).comp counit)
    (h₂ : convolution S (AlgHom.id R _) = (Algebra.ofId R _).comp counit)
    (φ : Complete R →ₐ[R] R) :
    ∃ T : Complete R ≃ₐ[R] Complete R, T.toAlgHom = winding φ ∧
      T.symm.toAlgHom = winding (φ.comp S) := by
  obtain ⟨a,b⟩ := antipode_character_inverse S h₁ h₂ φ
  exact ⟨windingEquiv φ (φ.comp S) a b,rfl,rfl⟩

section Specializations
open Transition

/-- `E(-t)` in the existing power-sum presentation of the symmetric functions. -/
def signedElementary : Parameter Lambda := Parameter.ofSeries
  (mk fun n => (-1:Lambda)^n * elementary n) (by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_mk]; simp [elementary])

/-- Transfer from complete homogeneous generators to power sums using `H(t)=1/E(-t)`. -/
def completeToPower : Complete ℚ →ₐ[ℚ] Lambda := MvPolynomial.aeval fun k =>
  coeff (k+1) (↑signedElementary.H⁻¹ : PowerSeries Lambda)

/-- The paper's three specializations in complete homogeneous coordinates. -/
def betaCharacter : Complete ℚ →ₐ[ℚ] ℚ := (MvPolynomial.aeval beta).comp completeToPower

def macmahonCharacter : Complete ℚ →ₐ[ℚ] PowerSeries ℚ :=
  (MvPolynomial.aeval macmahonPower).comp completeToPower

def eisensteinCharacter : Complete ℚ →ₐ[ℚ] PowerSeries ℚ :=
  (MvPolynomial.aeval eisenstein).comp completeToPower

/-- The first implication in Theorem 3.18: apply `Φ_g` to the prior Bernoulli
winding identity from the proof of 3.16 and use the proved Fourier transition. -/
theorem eisenstein_convolution_of_winding
    (hβ : theta.toAlgHom.comp completeToPower = completeToPower.comp (winding betaCharacter)) :
    eisensteinCharacter = convolution ((Algebra.ofId ℚ (PowerSeries ℚ)).comp betaCharacter) macmahonCharacter := by
  calc
    eisensteinCharacter = (MvPolynomial.aeval macmahonPower).comp (theta.toAlgHom.comp completeToPower) := by
      unfold eisensteinCharacter; rw [specialization]; rfl
    _ = macmahonCharacter.comp (winding betaCharacter) := by rw [hβ]; rfl
    _ = _ := apply_winding _ _

end Specializations
end Thesis.Schur.FaaDiBruno
