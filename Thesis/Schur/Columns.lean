module

public import Thesis.Schur.Transition
public import Mathlib.RingTheory.PowerSeries.Log

/-! The column-specialization lemma, using the two exponentials and their formal logarithm. -/
public section
noncomputable section
namespace Thesis.Schur.Columns
open Transition PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The exponent in Newton's generating series. Index `r` represents `p_(r+1)`. -/
def powerLog (v : ℕ → A) : PowerSeries A := mk fun n => match n with
  | 0 => 0
  | r+1 => ((-1 : ℚ)^r / (r+1 : ℚ)) • v r

private theorem zero_log (v : ℕ → A) : constantCoeff (powerLog v) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [powerLog]

private theorem can_substitute (v : ℕ → A) : HasSubst (powerLog v) :=
  HasSubst.of_constantCoeff_zero' (zero_log v)

/-- The right side of the Newton/column exponential identity. -/
def columns (v : ℕ → A) : PowerSeries A := (exp A).subst (powerLog v)

private theorem log_columns (v : ℕ → A) : logOf (columns v) = powerLog v := by
  have h := can_substitute v
  have h₁ : ((exp A - 1 : PowerSeries A).subst (powerLog v)) = columns v-1 := by
    rw [subst_sub h]; unfold columns
    have h1 : subst (R := A) (powerLog v) 1 = 1 := by rw [←coe_substAlgHom h (R := A), map_one]
    rw [h1]
  rw [logOf_eq,←h₁,←subst_comp_subst_apply HasSubst.exp_sub_one h,subst_log_exp_sub_one,subst_X h]

private theorem derivative_powerLog (v : ℕ → A) (i : ℕ) :
    coeff i (derivative (powerLog v)) = (-1:A)^i * v i := by
  rw [coeff_derivative,powerLog,coeff_mk]
  change (((-1:ℚ)^i / (i+1:ℚ)) • v i) * _ = _
  rw [Algebra.smul_def]
  have h : (i:A)+1 = algebraMap ℚ A ((i:ℚ)+1) := by simp
  rw [h,mul_right_comm,←map_mul,div_mul_cancel₀ _ (by positivity)]; simp

private theorem coefficient_zero (v : ℕ → A) : coeff 0 (columns v) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  change MvPowerSeries.constantCoeff ((exp A).subst (powerLog v))=1
  rw [constantCoeff_subst_of_constantCoeff_zero (by exact zero_log v)]
  simp [constantCoeff_exp]

private theorem coefficient_step (v : ℕ → A) (r : ℕ) :
    ((r:ℚ)+1) • coeff (r+1) (columns v) =
      ∑ i : Fin (r+1), (-1:A)^i.val * v i.val * coeff (r-i.val) (columns v) := by
  have he : derivative (columns v) = derivative (powerLog v) * columns v := by
    unfold columns; rw [derivative_subst (can_substitute v),derivative_exp,mul_comm]
  have h := congrArg (coeff r) he
  rw [coeff_derivative,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (derivative (powerLog v)) * coeff j (columns v)) r,
    ← Fin.sum_univ_eq_sum_range] at h
  simpa [derivative_powerLog,Algebra.smul_def,mul_comm] using h

/-- Applying a specialization to Newton's identity gives the exponential on
its specialized power sums, the first equality in the proof of Lemma 3.7. -/
theorem newton_specialization (φ : Lambda →ₐ[ℚ] A) (n : ℕ) :
    φ (elementary n) = coeff n (columns (fun i => φ (MvPolynomial.X i))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [elementary,coefficient_zero]
    | succ r =>
      rw [elementary,map_smul,map_sum]
      simp only [map_mul,map_pow,map_neg,map_one]
      have hrec (i : Fin (r+1)) := ih (r-i.val) (by omega)
      simp_rw [hrec]
      rw [←coefficient_step (fun i => φ (MvPolynomial.X i)) r,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

/-- The generating function of the column family determines the specialization:
compare the two exponentials in the proof of `p2:lem:psipn`, apply their formal
logarithm, and read the coefficient of each positive power of `X`. -/
theorem column_specialization (v : ℕ → A) (φ : Lambda →ₐ[ℚ] A)
    (h : ∀ r : ℕ, φ (elementary (r+1)) = coeff (r+1) (columns v)) :
    (∀ r : ℕ, φ (MvPolynomial.X r) = v r) ∧ φ = MvPolynomial.aeval v := by
  have hexp : columns (fun i => φ (MvPolynomial.X i)) = columns v := by
    ext n
    cases n with
    | zero => simp [coefficient_zero]
    | succ r => rw [←newton_specialization, h]
  have he := congrArg logOf hexp
  rw [log_columns,log_columns] at he
  have hp (r : ℕ) : φ (MvPolynomial.X r) = v r := by
    have hcoef := congrArg (fun s => coeff (r+1) s) he
    simp only [powerLog,coeff_mk] at hcoef
    have hmul : (-1:ℚ)^r / (r+1:ℚ) ≠ 0 := div_ne_zero (by simp) (by positivity)
    have hh := congrArg (fun a : A => ((-1:ℚ)^r / (r+1:ℚ))⁻¹ • a) hcoef
    simpa only [smul_smul,inv_mul_cancel₀ hmul,one_smul] using hh
  exact ⟨hp,MvPolynomial.algHom_ext (fun r => by rw [MvPolynomial.aeval_X]; exact hp r)⟩

/-- Lemma 3.7 in Fourier coordinates. The column values are prescribed by the
preceding identity `p2:eq:column-exp` in the manuscript; the target powers are
the actual divisor-sum Eisenstein series with their Bernoulli constant terms. -/
theorem eisenstein_columns (φ : Lambda →ₐ[ℚ] PowerSeries ℚ)
    (h : ∀ r : ℕ, φ (elementary (r+1)) = coeff (r+1) (columns eisenstein)) :
    (∀ r : ℕ, φ (MvPolynomial.X r) = eisenstein r) ∧ φ = MvPolynomial.aeval eisenstein :=
  column_specialization eisenstein φ h

/-- With the analytic column family kept separate, the preceding column
exponential is an explicit input, exactly as cited by the manuscript. -/
theorem eisenstein_columns_of_expansion (Gcol : ℕ → PowerSeries ℚ)
    (column_exp : mk Gcol = columns eisenstein) (φ : Lambda →ₐ[ℚ] PowerSeries ℚ)
    (hφ : ∀ r : ℕ, φ (elementary (r+1)) = Gcol (r+1)) :
    (∀ r : ℕ, φ (MvPolynomial.X r) = eisenstein r) ∧ φ = MvPolynomial.aeval eisenstein := by
  apply eisenstein_columns φ; intro r
  rw [hφ,←column_exp,coeff_mk]

end Thesis.Schur.Columns
