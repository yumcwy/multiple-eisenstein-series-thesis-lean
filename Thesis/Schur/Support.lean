module

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.RingDivision

/-! Alternant support for arbitrary partitions in arbitrary finite alphabets. -/
public section
noncomputable section
namespace Thesis.Schur.Support

/-- Ordered exponent comparisons survive sorting. If `target` cannot accommodate
`source`, every permutation of coordinates overflows at least one coordinate. -/
theorem permutation_overflow {N : ℕ} {source target : Fin N → ℕ}
    (hs : Antitone source) (ht : Antitone target) (h : ¬ ∀ i, source i ≤ target i)
    (σ : Equiv.Perm (Fin N)) : ∃ j, target (σ j) < source j := by
  by_contra! hall
  push Not at h
  obtain ⟨i, hi⟩ := h
  have inj : (Finset.Iic i).card ≤ (Finset.Iio i).card := by
    apply Finset.card_le_card_of_injOn σ
    · intro j hj
      apply Finset.mem_Iio.mpr; by_contra! hji
      have h₁ := hs (Finset.mem_Iic.mp hj)
      have h₂ := ht hji
      exact (not_lt_of_ge ((hall j).trans h₂)) (hi.trans_le h₁)
    · exact Set.injOn_of_injective σ.injective
  simp at inj

/-- The strictly descending exponent tuple `λᵢ+N-1-i` of a Schur alternant. -/
def exponents {N : ℕ} (shape : Fin N → ℕ) (i : Fin N) := shape i + (N-1-i.val)

private theorem exponents_anti {N : ℕ} {shape : Fin N → ℕ} (hs : Antitone shape) :
    Antitone (exponents shape) := by
  intro i j hij; unfold exponents
  exact Nat.add_le_add (hs hij) (Nat.sub_le_sub_left hij _)

/-- The numerator alternant evaluated at arbitrary series `U_i`. -/
def alternant {N : ℕ} {R : Type*} [CommRing R] (source : Fin N → ℕ)
    (U : Fin N → MvPowerSeries (Fin N) R) : MvPowerSeries (Fin N) R :=
  (Matrix.of fun i j => (U i)^(exponents source j)).det

/-- The obstruction to subdiagram support, applied directly to coefficients of
the substituted alternant. It holds after multiplication by any power series,
so it also applies to inverse Vandermonde unit factors. -/
theorem alternant_support {N : ℕ} {R : Type*} [CommRing R] {source target : Fin N → ℕ}
    (hs : Antitone source) (ht : Antitone target) (hn : ¬ ∀ i, source i ≤ target i)
    (U : Fin N → MvPowerSeries (Fin N) R) (hu : ∀ i, MvPowerSeries.X i ∣ U i)
    (prefactor : MvPowerSeries (Fin N) R) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (exponents target))
      (prefactor * alternant source U) = 0 := by
  classical
  let d := Finsupp.equivFunOnFinite.symm (exponents target)
  have h : ¬ ∀ i, exponents source i ≤ exponents target i := by
    intro hh; apply hn; intro i; exact Nat.le_of_add_le_add_right (hh i)
  unfold alternant
  rw [Matrix.det_apply',Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero; intro σ _
  obtain ⟨j,hj⟩ := permutation_overflow (exponents_anti hs) (exponents_anti ht) h σ
  have hd := pow_dvd_pow_of_dvd (hu (σ j)) (exponents source j)
  have hp := hd.trans (Finset.dvd_prod_of_mem (fun i => U (σ i) ^ exponents source i)
    (Finset.mem_univ j))
  apply MvPowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp _) _) d
  exact hj

section Variables
variable {N : ℕ} {R : Type*} [CommRing R]

private def onlyOne (i : Fin N) (d : Fin N →₀ ℕ) := ∀ k, k ≠ i → d k = 0
private def onlyTwo (i j : Fin N) (d : Fin N →₀ ℕ) := ∀ k, k ≠ i → k ≠ j → d k = 0

/-- Embed the univariate series with coefficient sequence `u` in variable `X_i`. -/
def variableSeries (u : ℕ → R) (i : Fin N) : MvPowerSeries (Fin N) R := by
  classical
  exact fun d => if onlyOne i d then u (d i) else 0

/-- The divided difference `(U(X_i)-U(X_j))/(X_i-X_j)`. -/
def dividedDifference (u : ℕ → R) (i j : Fin N) : MvPowerSeries (Fin N) R := by
  classical
  exact fun d => if onlyTwo i j d then u (d i+d j+1) else 0

private theorem onlyOne_iff {i j : Fin N} (hij : i ≠ j) (d : Fin N →₀ ℕ) :
    onlyOne i d ↔ onlyTwo i j d ∧ d j=0 := by
  constructor
  · intro h; exact ⟨fun k hki _ => h k hki,h j hij.symm⟩
  · rintro ⟨h,hj⟩ k hki; by_cases e : k=j
    · simpa [e] using hj
    · exact h k hki e

private theorem symmetric_two (i j : Fin N) (d : Fin N →₀ ℕ) : onlyTwo j i d ↔ onlyTwo i j d :=
  ⟨fun h k hki hkj => h k hkj hki, fun h k hkj hki => h k hki hkj⟩

private theorem two_sub {i j q : Fin N} (hq : q=i ∨ q=j) (d : Fin N →₀ ℕ) :
    onlyTwo i j (d-Finsupp.single q 1) ↔ onlyTwo i j d := by
  have he k (hi : k ≠ i) (hj : k ≠ j) : (d-Finsupp.single q 1 : Fin N →₀ ℕ) k=d k := by
    have hk : k ≠ q := by rcases hq with rfl | rfl <;> assumption
    simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hk]
  exact ⟨fun h k hi hj => he k hi hj ▸ h k hi hj,fun h k hi hj => (he k hi hj).symm ▸ h k hi hj⟩

/-- The divided-difference identity for an arbitrary univariate series over `R`. -/
theorem variable_difference (u : ℕ → R) {i j : Fin N} (hij : i ≠ j) :
    variableSeries u i - variableSeries u j =
      (MvPowerSeries.X i - MvPowerSeries.X j) * dividedDifference u i j := by
  classical
  ext d
  rw [sub_mul,map_sub,map_sub]
  simp only [MvPowerSeries.X]
  rw [MvPowerSeries.coeff_monomial_mul,MvPowerSeries.coeff_monomial_mul]
  simp only [Finsupp.single_le_iff,
    one_mul,MvPowerSeries.coeff_apply,variableSeries,dividedDifference,onlyOne_iff hij,
    onlyOne_iff hij.symm,symmetric_two i j,two_sub (Or.inl rfl),two_sub (Or.inr rfl),
    Finsupp.tsub_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hij,Finsupp.single_eq_of_ne hij.symm,
    tsub_zero]
  by_cases h : onlyTwo i j d
  · by_cases hi : d i = 0 <;> by_cases hj : d j = 0
    all_goals simp [h,hi,hj,show (1 ≤ d i) ↔ d i ≠ 0 by omega,show (1 ≤ d j) ↔ d j ≠ 0 by omega]
    rw [show d i-1+d j+1 = d i+(d j-1)+1 by omega,sub_self]
  · simp [h]

private theorem series_X_dvd (u : ℕ → R) (hu : u 0 = 0) (i : Fin N) :
    MvPowerSeries.X i ∣ variableSeries u i := by
  rw [←pow_one (MvPowerSeries.X i), MvPowerSeries.X_pow_dvd_iff]
  intro d hd; have h : d i=0 := by omega
  classical
  simp [MvPowerSeries.coeff_apply,variableSeries,h,hu]

private theorem unit_difference (u : ℕ → R) (hu : u 1=1) (i j : Fin N) :
    IsUnit (dividedDifference u i j) := by
  classical
  rw [MvPowerSeries.isUnit_iff_constantCoeff,←MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [MvPowerSeries.coeff_apply,dividedDifference,onlyTwo,hu]

/-- The descending Vandermonde determinant in the same orientation as `alternant`. -/
def vandermonde {S : Type*} [CommRing S] (v : Fin N → S) : S :=
  ((Matrix.vandermonde v).submatrix id Fin.revPerm).det

private def rootsPolynomial {S : Type*} [CommRing S] (v : Fin N → S) : Polynomial S :=
  ∏ i, (Polynomial.X - Polynomial.C (v i))

private def coefficients {S : Type*} [CommRing S] (shape : Fin N → ℕ) (v : Fin N → S) :
    Matrix (Fin N) (Fin N) S := Matrix.of fun k j =>
    ((Polynomial.X^(exponents shape j)) %ₘ rootsPolynomial v).coeff k.rev.val

/-- Finite-variable Schur polynomial at `v`, constructed by polynomial division
in the bialternant formula, without division by a possibly zero determinant. -/
def finiteSchur {S : Type*} [CommRing S] (shape : Fin N → ℕ) (v : Fin N → S) : S :=
  (coefficients shape v).det

/-- Bialternant identity over any commutative ring, including repeated values. -/
theorem bialternant {S : Type*} [CommRing S] (shape : Fin N → ℕ) (v : Fin N → S) :
    vandermonde v * finiteSchur shape v = (Matrix.of fun i j => v i ^ exponents shape j).det := by
  classical
  unfold vandermonde finiteSchur
  rw [←Matrix.det_mul]
  congr 1; ext i j
  nontriviality S
  let f := (Polynomial.X : Polynomial S)^(exponents shape j)
  let q := rootsPolynomial v
  have hm : q.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (v i))
  have hq : q.natDegree=N := by simp [q,rootsPolynomial]
  have hq1 : q ≠ 1 := by intro h; rw [h] at hq; simp at hq; have := i.isLt; omega
  have hdeg := Polynomial.natDegree_modByMonic_lt f hm hq1
  rw [hq] at hdeg
  have hv : Polynomial.aeval (v i) q = 0 := by
    simp only [q,rootsPolynomial,map_prod,map_sub,Polynomial.aeval_X,Polynomial.aeval_C]
    apply Finset.prod_eq_zero (Finset.mem_univ i); simp
  have hval := Polynomial.aeval_modByMonic_eq_self_of_root (p := f) hv
  rw [Polynomial.coe_aeval_eq_eval,Polynomial.eval_eq_sum_range' hdeg,
    ←Fin.sum_univ_eq_sum_range] at hval
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,id,Matrix.vandermonde_apply,Fin.revPerm_apply,
    coefficients,Matrix.of_apply]
  calc
    ∑ k : Fin N, v i ^ k.rev.val * (f %ₘ q).coeff k.rev.val =
        ∑ k : Fin N, v i ^ k.val * (f %ₘ q).coeff k.val := Equiv.sum_comp Fin.revPerm (fun k => v i ^ k.val * (f %ₘ q).coeff k.val)
    _ = _ := by simpa [f,mul_comm] using hval

/-- Multiplicative unit accounting for the change of the Vandermonde. -/
def vandermondeFactor (u : ℕ → R) : MvPowerSeries (Fin N) R :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, dividedDifference u j i

private theorem vandermonde_change (u : ℕ → R) :
    vandermonde (variableSeries (N := N) u) = vandermonde MvPowerSeries.X * vandermondeFactor u := by
  unfold vandermonde vandermondeFactor
  rw [Matrix.det_permute',Matrix.det_permute',Matrix.det_vandermonde,Matrix.det_vandermonde,mul_assoc]
  congr 1; rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _; rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j hj; exact variable_difference u (Finset.mem_Ioi.mp hj).ne'

/-- Schur coefficient at `λ`, extracted from the descending dominant monomial
of the series times the Vandermonde. -/
def schurCoefficient (shape : Fin N → ℕ) (f : MvPowerSeries (Fin N) R) : R :=
  MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (exponents shape)) (vandermonde MvPowerSeries.X * f)

/-- Vanishing direction of `p2:lem:substitution-support` in every finite rank.
For any normalized formal substitution over any commutative ring, the Schur
coefficient indexed by `target` vanishes unless the source diagram is contained in it. -/
theorem substitution_support {source target : Fin N → ℕ}
    (hs : Antitone source) (ht : Antitone target) (hn : ¬ ∀ i, source i ≤ target i)
    (u : ℕ → R) (hzero : u 0=0) (hone : u 1=1) :
    schurCoefficient target (finiteSchur source (variableSeries u)) = 0 := by
  have hunit : IsUnit (vandermondeFactor (N := N) u) := by
    unfold vandermondeFactor
    apply IsUnit.prod_iff.mpr; intro i _; apply IsUnit.prod_iff.mpr; intro j _
    exact unit_difference u hone _ _
  obtain ⟨q,hq⟩ := hunit
  have hb := bialternant source (variableSeries u)
  rw [vandermonde_change,←hq] at hb
  change _ = alternant source (variableSeries u) at hb
  have h : vandermonde MvPowerSeries.X * finiteSchur source (variableSeries u) =
      (↑q⁻¹ : MvPowerSeries (Fin N) R) * alternant source (variableSeries u) := by
    rw [←hb]; ring_nf; simp
  unfold schurCoefficient; rw [h]
  exact alternant_support hs ht hn _ (series_X_dvd u hzero) _

private theorem expanded_monomial (σ : Equiv.Perm (Fin N)) (b : Fin N → ℕ) :
    (∏ j : Fin N, (MvPowerSeries.X (σ j) : MvPowerSeries (Fin N) R) ^ b j) =
      MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (fun i => b (σ.symm i))) 1 := by
  classical
  simp only [MvPowerSeries.X_pow_eq,MvPowerSeries.prod_monomial,Finset.prod_const_one]
  congr 1
  rw [Finsupp.equivFunOnFinite_symm_eq_sum]
  congr 1; simpa using Equiv.sum_comp σ (fun i => Finsupp.single i (b (σ.symm i)))

private theorem exponents_strict {shape : Fin N → ℕ} (h : Antitone shape) : StrictAnti (exponents shape) := by
  intro i j hij; have h₁ := h hij.le
  have h₂ : i.val < j.val := hij
  have h₃ := j.isLt
  unfold exponents; omega

private theorem perm_identity_of (σ : Equiv.Perm (Fin N)) (hm : StrictMono σ) : σ=1 := by
  apply Equiv.ext; intro i
  exact le_antisymm (by simpa using ((Fin.rev_strictAnti.comp_strictMono hm).comp Fin.rev_strictAnti).id_le i.rev)
    (hm.id_le i)

/-- The coefficient extraction used above is normalized on the actual finite Schur
basis, including the sign of the descending Vandermonde. -/
theorem schurCoefficient_basis {source target : Fin N → ℕ} (hs : Antitone source) (ht : Antitone target) :
    schurCoefficient (R := R) target (finiteSchur source MvPowerSeries.X) = if source=target then 1 else 0 := by
  classical
  unfold schurCoefficient
  rw [bialternant,Matrix.det_apply,map_sum]
  have hc (σ : Equiv.Perm (Fin N)) (hσ : σ ≠ 1) :
      Finsupp.equivFunOnFinite.symm (exponents target) ≠
        Finsupp.equivFunOnFinite.symm (fun i => exponents source (σ.symm i)) := by
    intro he
    have hst := Finsupp.equivFunOnFinite.symm.injective he
    apply hσ; apply perm_identity_of; intro i j hij
    by_contra! hn
    have h := exponents_anti ht hn
    rw [hst] at h; simp only [Equiv.symm_apply_apply] at h
    exact (not_le_of_gt (exponents_strict hs hij)) h
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
  · simp only [Equiv.Perm.sign_one,one_smul,Matrix.of_apply]
    rw [expanded_monomial,MvPowerSeries.coeff_monomial]
    have he : exponents target = exponents source ↔ source=target := by
      constructor
      · intro h; funext i; exact (Nat.add_right_cancel (congrFun h i)).symm
      · rintro rfl; rfl
    simp only [EmbeddingLike.apply_eq_iff_eq]
    change (if exponents target = exponents source then 1 else 0) = _
    simp only [he]
  · intro σ _ hσ
    simp only [Matrix.of_apply,expanded_monomial,Units.smul_def,map_zsmul]
    rw [MvPowerSeries.coeff_monomial_ne (hc σ hσ)]; simp
  · simp

end Variables
end Thesis.Schur.Support
