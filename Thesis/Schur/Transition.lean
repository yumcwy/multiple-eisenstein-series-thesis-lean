module

public import Thesis.Schur.DepthOne
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-! The universal Eisenstein–MacMahon transition in power-sum coordinates.
The index `r` denotes `p_(r+1)`. Central factorial transformations are evaluated
by the Newton recurrences at `1²,2²,…`, over any rational algebra. -/
public section
noncomputable section
namespace Thesis.Schur.Transition

abbrev Lambda := MvPolynomial ℕ ℚ

def node (k : ℕ) : ℚ := ((k:ℚ)+1)^2
def scale (k : ℕ) : ℚ := (2*k+1).factorial
def beta (k : ℕ) : ℚ := -bernoulli (2*(k+1)) / (2*((2*(k+1)).factorial:ℚ))

private theorem scale_ne (k : ℕ) : scale k ≠ 0 := by unfold scale; positivity

section Newton
variable {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]

/-- Send a list of evaluations on Newton basis elements to its evaluation on
`X^m ⋅ ∏_{1 ≤ j ≤ k}(X-j²)`. The initial list is indexed starting at zero. -/
def second (v : ℕ → A) (k : ℕ) : ℕ → A
  | 0 => v k
  | m+1 => node k • second v k m + second v (k+1) m

/-- Evaluate `X^m ⋅ ∏_{1 ≤ j ≤ k}(X-j²)` from evaluations on monomials. -/
def first (v : ℕ → A) : ℕ → ℕ → A
  | 0, m => v m
  | k+1, m => first v k (m+1) - node k • first v k m

private theorem first_second (v : ℕ → A) (k m : ℕ) :
    first (second v 0) k m = second v k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [first, ih, second]

private theorem second_first (v : ℕ → A) (k m : ℕ) :
    second (fun j => first v j 0) k m = first v k m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [second,ih,first]

private theorem second_map (f : A →ₗ[ℚ] B) (v : ℕ → A) (k m : ℕ) :
    f (second v k m) = second (fun j => f (v j)) k m := by
  induction m generalizing k with | zero => rfl | succ m ih => simp [second, ih]

private theorem first_map (f : A →ₗ[ℚ] B) (v : ℕ → A) (k m : ℕ) :
    f (first v k m) = first (fun j => f (v j)) k m := by
  induction k generalizing m with | zero => rfl | succ k ih => simp [first, ih]

private def coordinate (j i : ℕ) : ℚ := if i=j then 1 else 0

private theorem second_expand (v : ℕ → A) (k m L : ℕ) (h : k+m<L) :
    second v k m = ∑ j ∈ Finset.range L, second (coordinate j) k m • v j := by
  induction m generalizing k with
  | zero => simp [second,coordinate,ite_smul,Finset.mem_range.mpr (by omega : k<L)]
  | succ m ih =>
    simp only [second,ih k (by omega),ih (k+1) (by omega),add_smul,Finset.sum_add_distrib,Finset.smul_sum,
      smul_smul,smul_eq_mul]

private theorem first_expand (v : ℕ → A) (k m L : ℕ) (h : k+m<L) :
    first v k m = ∑ j ∈ Finset.range L, first (coordinate j) k m • v j := by
  induction k generalizing m with
  | zero => simp [first,coordinate,ite_smul,Finset.mem_range.mpr (by omega : m<L)]
  | succ k ih =>
    simp only [first,ih (m+1) (by omega),ih m (by omega),sub_smul,Finset.sum_sub_distrib,Finset.smul_sum,
      smul_smul,smul_eq_mul]

/-- The rational image of `T(2m+2,2j+2)`. -/
def secondKind (m j : ℕ) := second (coordinate j) 0 m

/-- The rational image of `t(2m+2,2j+2)`. -/
def firstKind (m j : ℕ) := first (coordinate j) m 0

/-- After writing `Y=X²`, this polynomial is `X^[2m+2]/X²`. -/
def centralPolynomial : ℕ → Polynomial ℚ
  | 0 => 1
  | m+1 => (Polynomial.X - Polynomial.C (node m))*centralPolynomial m

private theorem first_polynomial (k m : ℕ) :
    first (fun j => (Polynomial.X : Polynomial ℚ)^j) k m = Polynomial.X^m * centralPolynomial k := by
  induction k generalizing m with
  | zero => simp [first,centralPolynomial]
  | succ k ih => simp only [first,ih,centralPolynomial,pow_succ,Polynomial.smul_eq_C_mul]; ring

/-- Coefficients of the defining first-kind central factorial polynomial. -/
theorem firstKind_spec (m : ℕ) : centralPolynomial m =
    ∑ j ∈ Finset.range (m+1), firstKind m j • (Polynomial.X : Polynomial ℚ)^j := by
  simpa [first_polynomial,firstKind] using
    first_expand (fun j => (Polynomial.X : Polynomial ℚ)^j) m 0 (m+1) (by omega)

/-- Expansion of `Y^m` in the defining polynomial basis of the second kind. -/
theorem secondKind_spec (m : ℕ) : (Polynomial.X : Polynomial ℚ)^m =
    ∑ j ∈ Finset.range (m+1), secondKind m j • centralPolynomial j := by
  have hc : centralPolynomial = fun j => first (fun n => (Polynomial.X : Polynomial ℚ)^n) j 0 := by
    funext j; simp [first_polynomial]
  have hs : second centralPolynomial 0 m = Polynomial.X^m := by rw [hc,second_first]; rfl
  simpa [hs,secondKind] using second_expand centralPolynomial 0 m (m+1) (by omega)

end Newton

section Affine
variable {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

/-- `β_(2r+2) + ∑ (2j+1)!/(2r+1)! T(2r+2,2j+2) v_j` evaluated recursively. -/
def forward (v : ℕ → A) (r : ℕ) : A :=
  algebraMap ℚ A (beta r) + (scale r)⁻¹ • second (fun j => scale j • v j) 0 r

/-- The inverse with first-kind central factorial numbers and translated inputs. -/
def backward (v : ℕ → A) (r : ℕ) : A :=
  (scale r)⁻¹ • first (fun j => scale j • (v j - algebraMap ℚ A (beta j))) r 0

private theorem backward_forward (v : ℕ → A) (r : ℕ) : backward (forward v) r = v r := by
  simp [backward,forward,smul_smul,scale_ne,first_second,second]

private theorem forward_backward (v : ℕ → A) (r : ℕ) : forward (backward v) r = v r := by
  simp [forward,backward,smul_smul,scale_ne,second_first,first]

private theorem forward_map (f : A →ₐ[ℚ] B) (v : ℕ → A) (r : ℕ) :
    f (forward v r) = forward (fun j => f (v j)) r := by
  simp only [forward, map_add, AlgHom.commutes, map_smul]
  rw [←AlgHom.coe_toLinearMap, second_map]; simp

private theorem backward_map (f : A →ₐ[ℚ] B) (v : ℕ → A) (r : ℕ) :
    f (backward v r) = backward (fun j => f (v j)) r := by
  simp only [backward,map_smul]
  rw [←AlgHom.coe_toLinearMap,first_map]; simp

end Affine

/-- The Eisenstein–MacMahon automorphism of the rational symmetric function
algebra `ℚ[p₁,p₂,…]`, `p2:thm:transition` (ii). -/
def theta : Lambda ≃ₐ[ℚ] Lambda := by
  let f : Lambda →ₐ[ℚ] Lambda := MvPolynomial.aeval (forward MvPolynomial.X)
  let g : Lambda →ₐ[ℚ] Lambda := MvPolynomial.aeval (backward MvPolynomial.X)
  refine AlgEquiv.ofAlgHom f g (MvPolynomial.algHom_ext (fun r => ?_))
    (MvPolynomial.algHom_ext (fun r => ?_))
  · change f (g (MvPolynomial.X r)) = MvPolynomial.X r
    simp only [g,MvPolynomial.aeval_X,backward_map,f,backward_forward]
  · change g (f (MvPolynomial.X r)) = MvPolynomial.X r
    simp only [f,MvPolynomial.aeval_X,forward_map,g,forward_backward]

@[simp] theorem theta_X (r : ℕ) : theta (MvPolynomial.X r) = forward MvPolynomial.X r :=
  MvPolynomial.aeval_X _ _

@[simp] theorem theta_symm_X (r : ℕ) : theta.symm (MvPolynomial.X r) = backward MvPolynomial.X r :=
  MvPolynomial.aeval_X _ _

/-- Forward formula `(2j+1)!/(2r+1)! T(2r+2,2j+2)` in `p2:eq:thetap`. -/
theorem theta_X_explicit (r : ℕ) : theta (MvPolynomial.X r) =
    algebraMap ℚ Lambda (beta r) + ∑ j ∈ Finset.range (r+1),
      (scale j / scale r * secondKind r j) • MvPolynomial.X j := by
  rw [theta_X,forward,second_expand _ 0 r (r+1) (by omega),Finset.smul_sum]
  congr 1; apply Finset.sum_congr rfl; intro j _
  simp only [smul_smul,secondKind]; congr 1; ring

/-- Inverse formula `(2j+1)!/(2r+1)! t(2r+2,2j+2)` of the transition theorem. -/
theorem theta_symm_X_explicit (r : ℕ) : theta.symm (MvPolynomial.X r) =
    ∑ j ∈ Finset.range (r+1), (scale j / scale r * firstKind r j) •
      (MvPolynomial.X j - algebraMap ℚ Lambda (beta j)) := by
  rw [theta_symm_X,backward,first_expand _ r 0 (r+1) (by omega),Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  simp only [smul_smul,firstKind]; congr 1; ring

private theorem scale_succ (k : ℕ) : scale (k+1) = (2*(k:ℚ)+2)*(2*k+3)*scale k := by
  unfold scale
  rw [show 2*(k+1)+1=(2*k+1+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

private theorem second_divisors (s : Finset ℕ) (k m : ℕ) :
    second (fun j => scale j * ∑ d ∈ s, (DepthOne.binomial j d : ℚ)) k m =
      ∑ d ∈ s, (d : ℚ)^(2*m) * (scale k * DepthOne.binomial k d) := by
  induction m generalizing k with
  | zero => simp [second, Finset.mul_sum]
  | succ m ih =>
    rw [second,ih,ih]
    simp only [smul_eq_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _
    rw [show 2*(m+1)=2*m+2 by omega,pow_add,scale_succ]; unfold node
    linear_combination -(d:ℚ)^(2*m) * scale k * DepthOne.binomial_step k d

/-- `P_(r+1)` with its Fourier coefficients `∑_{d∣n} binom(d+r,2r+1)`. -/
def macmahonPower (r : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => DepthOne.powerSumCoeff r n

/-- The Eisenstein series `G_(2r+2)` in the normalization of `bg:Gk-expansion`. -/
def eisenstein (r : ℕ) : PowerSeries ℚ :=
  algebraMap ℚ _ (beta r) + (scale r)⁻¹ • PowerSeries.mk
    (fun n => ∑ d ∈ n.divisors, (d : ℚ)^(2*r+1))

/-- Coefficientwise generator identity, including the Bernoulli constant. -/
theorem forward_macmahonPower (r : ℕ) : forward macmahonPower r = eisenstein r := by
  unfold forward eisenstein
  congr 2
  ext n
  rw [second_map]
  simp only [map_smul,macmahonPower,PowerSeries.coeff_mk,DepthOne.powerSumCoeff,Nat.cast_sum,
    smul_eq_mul,second_divisors]
  simp [scale,DepthOne.binomial,pow_succ]

/-- `p2:thm:transition` (i), simultaneously for all rational symmetric functions.
The target is the ring of formal Fourier series with its Cauchy product. -/
theorem specialization : (MvPolynomial.aeval eisenstein : Lambda →ₐ[ℚ] PowerSeries ℚ) =
    (MvPolynomial.aeval macmahonPower).comp theta.toAlgHom := by
  apply MvPolynomial.algHom_ext; intro r
  simp [forward_map,forward_macmahonPower]

/-- Elementary symmetric functions in the power-sum presentation of `Λ`.
Newton's recursion fixes `e₀=1` and `re_r=∑_{i=1}^r (-1)^(i-1) p_i e_(r-i)`. -/
@[expose] def elementary : ℕ → Lambda
  | 0 => 1
  | r+1 => ((r:ℚ)+1)⁻¹ • ∑ i : Fin (r+1),
      (-1:Lambda)^i.val * MvPolynomial.X i.val * elementary (r-i.val)
termination_by r => r

def elementaryAt (i : ℤ) : Lambda := if i<0 then 0 else elementary i.toNat

/-- The dual Jacobi–Trudi presentation of a skew Schur function. `outer` and
`inner` are the column lengths `λ'` and `μ'` on the same padded finite range. -/
def skewSchur {w : ℕ} (outer inner : Fin w → ℕ) : Lambda :=
  Matrix.det fun i j : Fin w => elementaryAt ((outer i:ℤ)-inner j-i.val+j.val)

/-- Skew-shape specialization of the transition, with the dual Jacobi–Trudi
polynomial given explicitly for arbitrary width and column lengths. -/
theorem skew_transition {w : ℕ} (outer inner : Fin w → ℕ) :
    MvPolynomial.aeval eisenstein (skewSchur outer inner) =
      MvPolynomial.aeval macmahonPower (theta (skewSchur outer inner)) :=
  DFunLike.congr_fun specialization _

/-- Evaluating the constant term in the power-sum variables after the transition
specializes those variables to the Bernoulli constants, `p2:thm:transition` (iv). -/
theorem constant_specialization : (MvPolynomial.aeval (fun _ : ℕ => (0:ℚ))).comp theta.toAlgHom =
    MvPolynomial.aeval beta := by
  apply MvPolynomial.algHom_ext; intro r
  have hz (k m : ℕ) : second (fun _ => (0:ℚ)) k m = 0 := by
    induction m generalizing k with | zero => rfl | succ m ih => simp [second,ih]
  simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,theta_X,MvPolynomial.aeval_X]
  rw [forward_map]; simp only [MvPolynomial.aeval_X]; simp [forward,hz]

private theorem first_zero_at_pos (k m : ℕ) : first (coordinate 0) k (m+1) = 0 := by
  induction k generalizing m with
  | zero => simp [first,coordinate]
  | succ k ih => simp [first,ih]

/-- The bottom entry of the first-kind matrix is `(-1)^m (m!)²`. -/
theorem firstKind_zero (m : ℕ) : firstKind m 0 = (-1:ℚ)^m * (m.factorial : ℚ)^2 := by
  induction m with
  | zero => simp [firstKind,first,coordinate]
  | succ m ih =>
    change first (coordinate 0) m 1 - node m * firstKind m 0 = _
    rw [first_zero_at_pos m 0,ih,pow_succ,Nat.factorial_succ]
    unfold node; push_cast; ring

/-- MacMahon lowering operator in the power-sum presentation, obtained by
conjugating `-1/2 ∂/∂p₁` with the universal transition. -/
def lowering (f : Lambda) : Lambda := theta ((-1/2:ℚ) • MvPolynomial.pderiv 0 (theta.symm f))

/-- The closed formula `p2:eq:deltagPower`, for every `m=r+1 ≥ 1`. -/
theorem lowering_X (r : ℕ) : lowering (MvPolynomial.X r) = algebraMap ℚ Lambda
    ((-1:ℚ)^(r+1) * (r.factorial : ℚ)^2 / (2*scale r)) := by
  unfold lowering
  rw [theta_symm_X_explicit,map_sum]
  simp only [Derivation.map_smul,map_sub,Derivation.map_algebraMap,sub_zero,MvPolynomial.pderiv_X]
  have hsum : (∑ j ∈ Finset.range (r+1), (scale j / scale r * firstKind r j) •
      (Pi.single (M := fun _ : ℕ => Lambda) 0 1 j)) =
      (scale 0 / scale r * firstKind r 0) • (1:Lambda) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ h; simp [Pi.single_eq_of_ne h]
    · simp
  rw [hsum, firstKind_zero]
  simp only [Algebra.smul_def,mul_one,map_mul,AlgEquiv.commutes]
  simp only [←map_mul]
  congr 1; rw [show scale 0=1 by norm_num [scale], pow_succ]; ring

end Thesis.Schur.Transition
