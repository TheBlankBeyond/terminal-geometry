import RationalTangent
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic

namespace Genesis

variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E] [Module.Finite K V]

theorem finrank_le_of_surjective_quotient_map (R : Submodule K V) (F : V →ₗ[K] E)
    (hR : R ≤ LinearMap.ker F) (hF : Function.Surjective F) :
    Module.finrank K E ≤ Module.finrank K (V ⧸ R) := by
  let lift := R.liftQ F hR
  have hsurj : Function.Surjective lift := by
    intro y
    obtain ⟨x, hx⟩ := hF y
    exact ⟨R.mkQ x, hx⟩
  have hrank := lift.finrank_range_le
  rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank

/-- The alternating identity on the tangent kernel forces the scalar
coordinate to vanish there when the required quotient dimension is too
small. A hypothetical nonzero scalar coordinate allows a linear correction
of F that kills the kernel while preserving all values on ker L. -/
theorem scalarComponent_vanishes_on_tangent
    (R : Submodule K V) (L : V →ₗ[K] K) (F : V →ₗ[K] E)
    (hrank : Module.finrank K (V ⧸ R) < Module.finrank K E)
    (hF : ∀ y, ∃ x, L x = 0 ∧ F x = y)
    (halt : ∀ x ∈ R, ∀ y ∈ R, L x • F y = L y • F x) :
    R ≤ LinearMap.ker L := by
  intro v hv
  change L v = 0
  by_contra hn
  let corrected := F - (L v)⁻¹ • L.smulRight (F v)
  have hker : R ≤ LinearMap.ker corrected := by
    intro x hx
    change F x - (L v)⁻¹ • (L x • F v) = 0
    rw [← halt v hv x hx, smul_smul, inv_mul_cancel₀ hn, one_smul, sub_self]
  have hsurj : Function.Surjective corrected := by
    intro y
    obtain ⟨x, hx, hx'⟩ := hF y
    refine ⟨x, ?_⟩
    change F x - (L v)⁻¹ • (L x • F v) = y
    rw [hx, hx', zero_smul, smul_zero, sub_zero]
  exact (not_le_of_gt hrank) (finrank_le_of_surjective_quotient_map R corrected hker hsurj)

#print axioms scalarComponent_vanishes_on_tangent

end Genesis

namespace Genesis

open MvPolynomial
open scoped BigOperators

noncomputable section

variable {I K L : Type*} [Field K] [Field L] [Algebra K L]
  [Algebra (MvPolynomial I K) L] [IsScalarTower K (MvPolynomial I K) L]

variable (K L) in
def penultimateVariable (i : I) : L :=
  algebraMap (MvPolynomial I K) L (X i)

variable [Fintype I]

private def finiteRow (a : I → L) : (I → L) →ₗ[L] L where
  toFun v := ∑ i, v i * a i
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [mul_assoc, Finset.mul_sum]

variable (K L) in
def penultimateLogSum : (I → L) →ₗ[L] L :=
  finiteRow (fun i => (penultimateVariable K L i)⁻¹)

omit [Algebra K L] [IsScalarTower K (MvPolynomial I K) L] in
@[simp]
theorem penultimateLogSum_apply (v : I → L) :
    penultimateLogSum K L v = ∑ i, v i / penultimateVariable K L i := by
  simp [penultimateLogSum, finiteRow, div_eq_mul_inv]

variable (L) in
def penultimateWeightedLog {r : ℕ} (f : I → Fin r → K) :
    (I → L) →ₗ[L] (Fin r → L) :=
  LinearMap.pi fun z => finiteRow (fun i =>
    (penultimateVariable K L i)⁻¹ * algebraMap K L (f i z))

omit [IsScalarTower K (MvPolynomial I K) L] in
@[simp]
theorem penultimateWeightedLog_apply {r : ℕ} (f : I → Fin r → K) (v : I → L) (z : Fin r) :
    penultimateWeightedLog L f v z =
      ∑ i, algebraMap K L (f i z) * (v i / penultimateVariable K L i) := by
  change (∑ i, v i * ((penultimateVariable K L i)⁻¹ * algebraMap K L (f i z))) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [div_eq_mul_inv]
  ac_rfl

variable (L) in
def penultimateJacobian {d : ℕ} (q : Fin d → MvPolynomial I K) :
    (I → L) →ₗ[L] (Fin d → L) :=
  LinearMap.pi fun j => finiteRow (fun i => algebraMap (MvPolynomial I K) L (pderiv i (q j)))

omit [Algebra K L] [IsScalarTower K (MvPolynomial I K) L] in
@[simp]
theorem penultimateJacobian_apply {d : ℕ} (q : Fin d → MvPolynomial I K)
    (v : I → L) (j : Fin d) :
    penultimateJacobian L q v j = ∑ i, v i * algebraMap (MvPolynomial I K) L (pderiv i (q j)) :=
  rfl

omit [Fintype I] in
private theorem derivation_prod_eq_mul_sum_log {F : Type*} [Field F] [Algebra F L]
    (D : Derivation F L L) (x : I → L) (hx : ∀ i, x i ≠ 0) (s : Finset I) :
    D (∏ i ∈ s, x i) = (∏ i ∈ s, x i) * ∑ i ∈ s, D (x i) / x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz, ih]
      simp only [smul_eq_mul]
      field_simp [hx i]
      ring

private theorem pderiv_prod_X_mul (i : I) :
    (X i : MvPolynomial I K) * pderiv i (∏ j : I, X j) = ∏ j : I, X j := by
  classical
  have hzero (s : Finset I) (hi : i ∉ s) :
      pderiv i (∏ j ∈ s, (X j : MvPolynomial I K)) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have hji : j ≠ i := fun h => hi (h ▸ Finset.mem_insert_self j s)
      have hi' : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hj, pderiv_mul, pderiv_X_of_ne hji, ih hi']
      simp
  have hfactor : (∏ j : I, (X j : MvPolynomial I K)) = X i * ∏ j ∈ Finset.univ.erase i, X j :=
    (Finset.mul_prod_erase Finset.univ X (Finset.mem_univ i)).symm
  conv_lhs => rw [hfactor, pderiv_mul, pderiv_X_self, hzero _ (Finset.not_mem_erase i _)]
  simp [hfactor]

variable [IsFractionRing (MvPolynomial I K) L]

private theorem primitive_fraction_deriv_eq_weightedLog
    {r : ℕ} (F : IntermediateField K L) (D : Derivation F L L)
    (α : I → Fin r → MvPolynomial I K) (φ : Fin r → MvPolynomial I K)
    (f : I → Fin r → K) (z : Fin r)
    (hα : ∀ i, D (algebraMap (MvPolynomial I K) L (α i z)) = 0)
    (hφ : ∀ i, pderiv i (φ z) = α i z - C (f i z) * pderiv i (∏ j : I, X j))
    (hlog : penultimateLogSum K L (fun i : I => D (penultimateVariable K L i)) = 0) :
    D (algebraMap (MvPolynomial I K) L ((∑ i, X i * α i z) - φ z) /
      algebraMap (MvPolynomial I K) L (∏ j : I, X j)) =
      penultimateWeightedLog L f (fun i : I => D (penultimateVariable K L i)) z := by
  classical
  let A := MvPolynomial I K
  let a := algebraMap A L
  let x : I → L := penultimateVariable K L
  let P : A := ∏ i : I, X i
  let v (i : I) := D (x i)
  have hx (i : I) : x i ≠ 0 :=
    fun hz => (X_ne_zero i) ((IsFractionRing.injective A L) (hz.trans (map_zero a).symm))
  have hP : a P = ∏ i, x i := map_prod a X _
  have hPn : a P ≠ 0 := by rw [hP]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
  have hDP : D (a P) = 0 := by
    rw [hP, derivation_prod_eq_mul_sum_log D x hx]
    change (∏ i, x i) * (∑ i, v i / x i) = 0
    rw [← penultimateLogSum_apply, hlog, mul_zero]
  have hPX (i : I) : a (pderiv i P) = a P / x i := by
    have hp := congrArg a (pderiv_prod_X_mul (K := K) i)
    rw [map_mul] at hp
    change x i * a (pderiv i P) = a P at hp
    apply (eq_div_iff (hx i)).mpr
    rwa [mul_comm]
  have hconstant (k : K) : a (C k) = algebraMap K L k := by
    rw [← MvPolynomial.algebraMap_eq]
    exact (IsScalarTower.algebraMap_apply K A L k).symm
  have hφ' : D (a (φ z)) = ∑ i, (v i * a (α i z) -
      (a P * (algebraMap K L (f i z) * (v i / x i)))) := by
    rw [intermediateDerivation_polynomial_eq_sum_pderiv F D (φ z)]
    apply Finset.sum_congr rfl
    intro i _
    change v i * a (pderiv i (φ z)) = _
    rw [hφ i, map_sub, map_mul, hconstant, hPX]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hsum : D (a (∑ i, X i * α i z)) = ∑ i, v i * a (α i z) := by
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, D.leibniz, hα, smul_zero, zero_add, smul_eq_mul, mul_comm]
    rfl
  have hnum : D (a (∑ i, X i * α i z) - a (φ z)) =
      a P * penultimateWeightedLog L f v z := by
    rw [map_sub, hsum, hφ', Finset.sum_sub_distrib, sub_sub_cancel, penultimateWeightedLog_apply,
      Finset.mul_sum]
  change D (a ((∑ i, X i * α i z) - φ z) / a P) = _
  rw [map_sub, D.leibniz_div_const _ _ hDP, hnum, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hPn, one_mul]

/-- Rational-field rank conclusion of the penultimate argument. The polynomial
primitive and alternating tangent identity come from the operator curvature. -/
theorem penultimate_rank_of_rational_curvature [CharZero K] {d r : ℕ}
    (q : Fin d → MvPolynomial I K) (B : I → Fin r → Fin d → K)
    (f : I → Fin r → K) (φ : Fin r → MvPolynomial I K)
    (hsurj : ∀ y : Fin r → L, ∃ v : I → L,
      penultimateLogSum K L v = 0 ∧ penultimateWeightedLog L f v = y)
    (halt : ∀ v ∈ LinearMap.ker (penultimateJacobian L q),
      ∀ w ∈ LinearMap.ker (penultimateJacobian L q),
        penultimateLogSum K L v • penultimateWeightedLog L f w =
          penultimateLogSum K L w • penultimateWeightedLog L f v)
    (hφ : ∀ i z, pderiv i (φ z) = (∑ k : Fin d, C (B i z k) * q k) -
      C (f i z) * pderiv i (∏ j : I, X j)) :
    r ≤ d := by
  classical
  by_contra! hdr
  let R := LinearMap.ker (penultimateJacobian L q)
  have hle : Module.finrank L ((I → L) ⧸ R) ≤ d := by
    rw [(penultimateJacobian L q).quotKerEquivRange.finrank_eq]
    exact (Submodule.finrank_le _).trans (by simp)
  have hlt : Module.finrank L ((I → L) ⧸ R) < Module.finrank L (Fin r → L) := by
    simpa using hle.trans_lt hdr
  have hRlog : R ≤ LinearMap.ker (penultimateLogSum K L) :=
    scalarComponent_vanishes_on_tangent R (penultimateLogSum K L) (penultimateWeightedLog L f)
      hlt hsurj halt
  let A := MvPolynomial I K
  let a := algebraMap A L
  let x : I → L := penultimateVariable K L
  let F := IntermediateField.adjoin K (Set.range (fun j => a (q j)))
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let α (i : I) (z : Fin r) : A := ∑ k : Fin d, C (B i z k) * q k
  let P : A := ∏ i : I, X i
  let g (z : Fin r) : L := a ((∑ i, X i * α i z) - φ z) / a P
  have hx (i : I) : x i ≠ 0 :=
    fun hz => (X_ne_zero i) ((IsFractionRing.injective A L) (hz.trans (map_zero a).symm))
  have hq (D : Derivation F L L) (j : Fin d) : D (a (q j)) = 0 :=
    D.map_algebraMap ⟨a (q j), IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  have hα (D : Derivation F L L) (i : I) (z : Fin r) :
      D (a (α i z)) = 0 := by
    simp only [α, map_sum, map_mul]
    apply Finset.sum_eq_zero
    intro k _
    have hc : D (a (C (B i z k))) = 0 := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K A L,
        IsScalarTower.algebraMap_apply K F L]
      exact D.map_algebraMap _
    rw [D.leibniz, hq, hc, smul_zero, smul_zero, add_zero]
  have hEq (z : Fin r) (D : Derivation F L L) :
      D (g z) = ∑ i, algebraMap F L (algebraMap K F (f i z)) * (D (x i) / x i) := by
    let v (i : I) := D (x i)
    have hv : v ∈ R := by
      apply LinearMap.mem_ker.mpr
      funext j
      rw [penultimateJacobian_apply]
      change (∑ i, D (a (X i)) * a (pderiv i (q j))) = 0
      rw [← intermediateDerivation_polynomial_eq_sum_pderiv F D]
      exact hq D j
    have hp := primitive_fraction_deriv_eq_weightedLog F D α φ f z
      (fun i => hα D i z) (fun i => hφ i z) (hRlog hv)
    simpa only [g, P, penultimateWeightedLog_apply, ← IsScalarTower.algebraMap_apply K F L]
      using hp
  have hRweighted : R ≤ LinearMap.ker (penultimateWeightedLog L f) := by
    intro v hv
    have hv' (j : Fin d) : ∑ i, v i * a (pderiv i (q j)) = 0 := by
      have he := congrFun (LinearMap.mem_ker.mp hv) j
      simpa only [penultimateJacobian_apply, Pi.zero_apply] using he
    obtain ⟨D, hX, _⟩ := exists_derivation_of_rational_jacobian_kernel q v hv'
    obtain ⟨s, hs⟩ := exists_finset_adjoin_rational_eq_top (I := I) F
    apply LinearMap.mem_ker.mpr
    funext z
    have hg := isAlgebraic_of_exactLog s hs (g z) (fun i => algebraMap K F (f i z)) x hx (hEq z)
    have hd := derivation_eq_zero_of_isAlgebraic hg D
    have he := hEq z D
    rw [hd] at he
    have hxD (i : I) : D (x i) = v i := hX i
    simpa only [penultimateWeightedLog_apply, hxD, ← IsScalarTower.algebraMap_apply K F L,
      Pi.zero_apply] using he.symm
  have hrank := finrank_le_of_surjective_quotient_map R (penultimateWeightedLog L f)
    hRweighted (fun y => by obtain ⟨v, _, hv⟩ := hsurj y; exact ⟨v, hv⟩)
  exact (not_le_of_gt hlt) hrank

#print axioms penultimate_rank_of_rational_curvature

end

end Genesis

namespace Genesis
open MvPolynomial
open scoped BigOperators
noncomputable section

variable {I K L : Type*} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [Algebra (MvPolynomial I K) L] [IsScalarTower K (MvPolynomial I K) L]
  [IsFractionRing (MvPolynomial I K) L]

/-- Erased-product curvature gives the alternating log identity on the Jacobian kernel. -/
theorem alternating_on_rational_jacobian_kernel {d r : ℕ}
    (q : Fin d → MvPolynomial I K) (B : I → Fin r → Fin d → K)
    (f : I → Fin r → K)
    (hcurv : ∀ i j : I, i ≠ j → ∀ z : Fin r,
      pderiv j (∑ k : Fin d, C (B i z k) * q k) -
          pderiv i (∑ k : Fin d, C (B j z k) * q k) =
        C (f i z - f j z) * ∏ k ∈ (Finset.univ.erase i).erase j, X k) :
    ∀ v ∈ LinearMap.ker (penultimateJacobian L q),
    ∀ w ∈ LinearMap.ker (penultimateJacobian L q),
      penultimateLogSum K L v • penultimateWeightedLog L f w =
        penultimateLogSum K L w • penultimateWeightedLog L f v := by
  classical
  intro v hv w hw
  funext z
  let A := MvPolynomial I K
  let a := algebraMap A L
  let x : I → L := penultimateVariable K L
  let P : A := ∏ i : I, X i
  let α (i : I) := ∑ k : Fin d, C (B i z k) * q k
  let a' (i j : I) := a (pderiv j (α i))
  let f' (i : I) := algebraMap K L (f i z)
  have hx (i : I) : x i ≠ 0 :=
    fun hz => (X_ne_zero i) ((IsFractionRing.injective A L) (hz.trans (map_zero a).symm))
  have hPn : a P ≠ 0 := by
    rw [show a P = ∏ i, x i from map_prod a X _]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
  have hconstant (k : K) : a (C k) = algebraMap K L k := by
    rw [← MvPolynomial.algebraMap_eq]
    exact (IsScalarTower.algebraMap_apply K A L k).symm
  have hrow (u : I → L) (hu : u ∈ LinearMap.ker (penultimateJacobian L q)) (i : I) :
      ∑ j, u j * a' i j = 0 := by
    have hJ (k : Fin d) : (∑ j, u j * a (pderiv j (q k))) = 0 := by
      have h := congrFun (LinearMap.mem_ker.mp hu) k
      simpa only [penultimateJacobian_apply, Pi.zero_apply] using h
    have he (j : I) : a' i j = ∑ k : Fin d, algebraMap K L (B i z k) *
        a (pderiv j (q k)) := by
      change a (pderiv j (∑ k : Fin d, C (B i z k) * q k)) = _
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, hconstant]
    simp_rw [he, Finset.mul_sum, mul_left_comm (u _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hJ, mul_zero, Finset.sum_const_zero]
  have hskew (i j : I) : a' i j - a' j i =
      a P * ((f' i - f' j) / (x i * x j)) := by
    by_cases hij : i = j
    · subst j
      simp
    have hcur := congrArg a (hcurv i j hij z)
    rw [map_sub, map_mul, hconstant, map_sub] at hcur
    change a' i j - a' j i = (f' i - f' j) *
      a (∏ k ∈ (Finset.univ.erase i).erase j, X k) at hcur
    have hfactor : P = X i * (X j * ∏ k ∈ (Finset.univ.erase i).erase j, X k) := by
      calc
        P = X i * ∏ k ∈ Finset.univ.erase i, X k :=
          (Finset.mul_prod_erase Finset.univ X (Finset.mem_univ i)).symm
        _ = _ := congrArg ((X i : A) * ·)
          (Finset.mul_prod_erase _ X (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)).symm
    have hfact := congrArg a hfactor
    rw [map_mul, map_mul] at hfact
    change a P = x i * (x j * a (∏ k ∈ (Finset.univ.erase i).erase j, X k)) at hfact
    rw [hcur, hfact]
    field_simp [hx i, hx j]
    ring
  have hcancel : (∑ i, ∑ j, v i * w j * (a' i j - a' j i)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hleft : (∑ i, ∑ j, v i * w j * a' i j) = 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hrow w hw, mul_zero, Finset.sum_const_zero]
    have hright : (∑ i, ∑ j, v i * w j * a' j i) = 0 := by
      rw [Finset.sum_comm]
      simp_rw [mul_comm (v _) (w _), mul_assoc, ← Finset.mul_sum, hrow v hv, mul_zero,
        Finset.sum_const_zero]
    rw [hleft, hright, sub_self]
  let t (i : I) := v i / x i
  let s (i : I) := w i / x i
  have hterm (i j : I) : v i * w j * (a' i j - a' j i) =
      a P * ((f' i * t i) * s j - t i * (f' j * s j)) := by
    rw [hskew]
    dsimp [t, s]
    field_simp [hx i, hx j]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib] at hcancel
  have hl : (∑ i, ∑ j, (f' i * t i) * s j) =
      (penultimateWeightedLog L f v) z * penultimateLogSum K L w := by
    rw [penultimateWeightedLog_apply, penultimateLogSum_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  have hr : (∑ i, ∑ j, t i * (f' j * s j)) =
      penultimateLogSum K L v * (penultimateWeightedLog L f w) z := by
    rw [penultimateWeightedLog_apply, penultimateLogSum_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  rw [hl, hr] at hcancel
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hPn)
  change penultimateLogSum K L v * (penultimateWeightedLog L f w) z =
    penultimateLogSum K L w * (penultimateWeightedLog L f v) z
  rw [← he, mul_comm]

#print axioms alternating_on_rational_jacobian_kernel
end
end Genesis
