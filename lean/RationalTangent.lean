import ExactLogRigidity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing

namespace Genesis

open MvPolynomial
open scoped BigOperators

noncomputable section

variable {I K L : Type*} [Field K] [Field L] [Algebra K L]
  [Algebra (MvPolynomial I K) L] [IsScalarTower K (MvPolynomial I K) L]

/-- Compute the derivation with assigned variable values by the polynomial Jacobian. -/
theorem mvPolynomial_mkDerivation_eq_sum_pderiv [Fintype I]
    (v : I → L) (p : MvPolynomial I K) :
    mkDerivation K v p =
      ∑ i, v i * algebraMap (MvPolynomial I K) L (pderiv i p) := by
  classical
  let d (i : I) : Derivation K (MvPolynomial I K) L :=
    (Algebra.linearMap (MvPolynomial I K) L).compDer (pderiv i)
  let eval (p : MvPolynomial I K) : Derivation K (MvPolynomial I K) L →+ L :=
    { toFun := fun D => D p
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsum (p : MvPolynomial I K) :
      (∑ i, v i • d i) p = ∑ i, v i * algebraMap (MvPolynomial I K) L (pderiv i p) := by
    change (eval p) (∑ i, v i • d i) = _
    rw [map_sum]
    congr 1
  have hd : mkDerivation K v = ∑ i, v i • d i := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [mkDerivation_X, hsum]
    simp [pderiv_X, Pi.single_apply, eq_comm]
  rw [hd, hsum]

private def derivationConstants (D : Derivation K L L) : IntermediateField K L where
  carrier := {x | D x = 0}
  zero_mem' := D.map_zero
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro a b ha hb
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  mul_mem' := by
    intro a b ha hb
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a * b) = 0
    simp [D.leibniz, ha, hb]
  algebraMap_mem' := D.map_algebraMap
  inv_mem' := by
    intro a ha
    change D a = 0 at ha
    change D a⁻¹ = 0
    rw [D.leibniz_inv, ha, smul_zero]

private def derivationOverIntermediateField (D : Derivation K L L)
    (F : IntermediateField K L) (h : F ≤ derivationConstants D) : Derivation F L L where
  toFun := D
  map_add' := D.map_add
  map_smul' c x := by
    change D (c • x) = c • D x
    have hc : D (algebraMap F L c) = 0 := h c.property
    rw [Algebra.smul_def, D.leibniz, hc, smul_zero, add_zero]
    exact (Algebra.smul_def _ _).symm
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

/-- Every tangent variation annihilating the coordinate polynomials extends to a
derivation over the intermediate field they generate. -/
theorem exists_derivation_of_rational_jacobian_kernel [Fintype I]
    [IsFractionRing (MvPolynomial I K) L] {J : Type*}
    (q : J → MvPolynomial I K) (v : I → L)
    (hv : ∀ j, ∑ i, v i * algebraMap (MvPolynomial I K) L (pderiv i (q j)) = 0) :
    let F := IntermediateField.adjoin K
      (Set.range (fun j => algebraMap (MvPolynomial I K) L (q j)))
    ∃ D : Derivation F L L,
      (∀ i, D (algebraMap (MvPolynomial I K) L (X i)) = v i) ∧
      (∀ p : MvPolynomial I K, D (algebraMap (MvPolynomial I K) L p) =
        ∑ i, v i * algebraMap (MvPolynomial I K) L (pderiv i p)) := by
  intro F
  obtain ⟨D, hD⟩ := exists_fractionDerivation (mkDerivation K v)
  have hF : F ≤ derivationConstants D := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    change D (algebraMap (MvPolynomial I K) L (q j)) = 0
    rw [hD, mvPolynomial_mkDerivation_eq_sum_pderiv]
    exact hv j
  refine ⟨derivationOverIntermediateField D F hF, ?_, ?_⟩
  · intro i
    change D (algebraMap (MvPolynomial I K) L (X i)) = v i
    rw [hD, mkDerivation_X]
  · intro p
    change D (algebraMap (MvPolynomial I K) L p) = _
    rw [hD, mvPolynomial_mkDerivation_eq_sum_pderiv]

/-- Every intermediate-field derivation obeys the same polynomial Jacobian formula. -/
theorem intermediateDerivation_polynomial_eq_sum_pderiv [Fintype I]
    (F : IntermediateField K L) (D : Derivation F L L) (p : MvPolynomial I K) :
    D (algebraMap (MvPolynomial I K) L p) =
      ∑ i, D (algebraMap (MvPolynomial I K) L (X i)) *
        algebraMap (MvPolynomial I K) L (pderiv i p) := by
  let D' : Derivation K L L := D.restrictScalars K
  let v (i : I) := D (algebraMap (MvPolynomial I K) L (X i))
  have he : D'.compAlgebraMap (MvPolynomial I K) = mkDerivation K v := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [mkDerivation_X]
    rfl
  change D'.compAlgebraMap (MvPolynomial I K) p = _
  rw [he, mvPolynomial_mkDerivation_eq_sum_pderiv]

/-- The images of the polynomial variables generate the rational function field
over any intermediate field containing the scalar field. -/
theorem adjoin_rational_variables_eq_top [Fintype I]
    [IsFractionRing (MvPolynomial I K) L] (F : IntermediateField K L) :
    IntermediateField.adjoin F (Set.range (fun i : I =>
      algebraMap (MvPolynomial I K) L (X i))) = ⊤ := by
  let E := IntermediateField.adjoin F (Set.range (fun i : I =>
    algebraMap (MvPolynomial I K) L (X i)))
  have hX (i : I) : algebraMap (MvPolynomial I K) L (X i) ∈ E :=
    IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hmem (p : MvPolynomial I K) : algebraMap (MvPolynomial I K) L p ∈ E := by
    induction p using MvPolynomial.induction_on with
    | C c =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (MvPolynomial I K) L,
          IsScalarTower.algebraMap_apply K F L]
        exact E.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact E.mul_mem hp (hX i)
  apply top_unique
  intro x _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial I K) x
  exact E.div_mem (hmem a) (hmem b)

/-- A concrete finite generating set for the hypothesis of exact-log rigidity. -/
theorem exists_finset_adjoin_rational_eq_top [Fintype I]
    [IsFractionRing (MvPolynomial I K) L] (F : IntermediateField K L) :
    ∃ s : Finset L, IntermediateField.adjoin F (s : Set L) = ⊤ := by
  classical
  let x (i : I) := algebraMap (MvPolynomial I K) L (X i)
  refine ⟨Finset.univ.image x, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact adjoin_rational_variables_eq_top (I := I) F

#print axioms intermediateDerivation_polynomial_eq_sum_pderiv
#print axioms adjoin_rational_variables_eq_top
#print axioms exists_finset_adjoin_rational_eq_top
#print axioms mvPolynomial_mkDerivation_eq_sum_pderiv
#print axioms exists_derivation_of_rational_jacobian_kernel

end

end Genesis
