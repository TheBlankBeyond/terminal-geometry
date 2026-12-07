import OperatorCurvature
import PenultimateRationalRank

namespace Genesis

open MvPolynomial
open scoped BigOperators

/-- Every vector in the difference span has a presentation with zero total coefficient. -/
theorem exists_zero_sum_coordinates_of_mem_differenceSpan
    {I K V : Type*} [Fintype I] [Field K] [AddCommGroup V] [Module K V]
    (f : I → V) {y : V}
    (hy : y ∈ Submodule.span K {x | ∃ i j, f i - f j = x}) :
    ∃ c : I → K, (∑ i, c i) = 0 ∧ (∑ i, c i • f i) = y := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, j, rfl⟩
    refine ⟨Pi.single i 1 - Pi.single j 1, ?_, ?_⟩
    · simp [Pi.sub_apply, Finset.sum_sub_distrib]
    · simp [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, eq_comm]
  · exact ⟨0, by simp, by simp⟩
  · rintro x y _ _ ⟨cx, hcx, hcx'⟩ ⟨cy, hcy, hcy'⟩
    exact ⟨cx + cy, by simp [Pi.add_apply, Finset.sum_add_distrib, hcx, hcy],
      by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib, hcx', hcy']⟩
  · rintro b x _ ⟨c, hc, hc'⟩
    refine ⟨b • c, ?_, ?_⟩
    · simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hc]
    · simp [Pi.smul_apply, ← smul_smul, ← Finset.smul_sum, hc']

noncomputable section
variable {I K L : Type*} [Fintype I] [Field K] [Field L] [Algebra K L]
  [Algebra (MvPolynomial I K) L] [IsScalarTower K (MvPolynomial I K) L]
  [IsFractionRing (MvPolynomial I K) L]

omit [IsScalarTower K (MvPolynomial I K) L] in
/-- Zero-sum preimages of the coordinate basis give the weighted log preimages after extension
to the rational fraction field. -/
theorem weightedLog_surjective_on_logSum_ker_of_basis {r : ℕ}
    (f : I → Fin r → K)
    (h : ∀ z : Fin r, ∃ c : I → K, (∑ i, c i) = 0 ∧
      (∑ i, c i • f i) = Pi.single z 1) :
    ∀ y : Fin r → L, ∃ v : I → L, penultimateLogSum K L v = 0 ∧
      penultimateWeightedLog L f v = y := by
  classical
  intro y
  choose c hc hc' using h
  let x : I → L := penultimateVariable K L
  let t (i : I) : L := ∑ z, y z * algebraMap K L (c z i)
  have hx (i : I) : x i ≠ 0 :=
    fun h0 => (X_ne_zero i) ((IsFractionRing.injective (MvPolynomial I K) L)
      (h0.trans (map_zero _).symm))
  let v (i : I) := t i * x i
  have hv (i : I) : v i / x i = t i := mul_div_cancel_right₀ _ (hx i)
  refine ⟨v, ?_, ?_⟩
  · rw [penultimateLogSum_apply]
    simp_rw [show penultimateVariable K L = x from rfl, hv]
    change (∑ i, ∑ z, y z * algebraMap K L (c z i)) = 0
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← map_sum, hc, map_zero, mul_zero, Finset.sum_const_zero]
  · funext k
    rw [penultimateWeightedLog_apply]
    simp_rw [show penultimateVariable K L = x from rfl, hv]
    change (∑ i, algebraMap K L (f i k) * ∑ z, y z * algebraMap K L (c z i)) = y k
    simp_rw [Finset.mul_sum, mul_left_comm (algebraMap K L (f _ k)), ← map_mul]
    rw [Finset.sum_comm]
    have ht (z : Fin r) : (∑ i, f i k * c z i) = (Pi.single z (1 : K) : Fin r → K) k := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun (hc' z) k
    simp_rw [← Finset.mul_sum, ← map_sum, ht]
    simp [Pi.single_apply, eq_comm]

#print axioms exists_zero_sum_coordinates_of_mem_differenceSpan
#print axioms weightedLog_surjective_on_logSum_ker_of_basis

end
end Genesis

namespace Genesis.WordSystem

open MvPolynomial
open scoped BigOperators

noncomputable section

variable {𝕜 V I L : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable [Field L] [Algebra 𝕜 L] [Algebra (MvPolynomial I 𝕜) L]
  [IsFractionRing (MvPolynomial I 𝕜) L]
variable (system : WordSystem 𝕜 V I)

local instance completeTerminalCoordinateSubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

/-- The terminal coordinates of each standard basis vector have a zero-sum preimage. -/
theorem terminalCoord_exists_zero_sum_basis (z : Fin system.terminalRank) :
    ∃ c : I → 𝕜, (∑ i, c i) = 0 ∧
      (∑ i, c i • system.terminalCoord i) = Pi.single z 1 := by
  classical
  let E := system.terminalDifferences
  let b := Module.finBasis 𝕜 E
  obtain ⟨c, hc, hc'⟩ :=
    exists_zero_sum_coordinates_of_mem_differenceSpan system.terminal (b z).property
  refine ⟨c, hc, ?_⟩
  funext k
  let l := (b.coord k).comp E.orthogonalProjection.toLinearMap
  have h := congrArg l hc'
  simp only [map_sum, map_smul] at h
  change ∑ i, c i • system.terminalCoord i k = b.coord k (E.orthogonalProjection (b z)) at h
  rw [Submodule.orthogonalProjection_mem_subspace_eq_self, Basis.coord_apply, Basis.repr_self_apply] at h
  simpa [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, eq_comm] using h

/-- The actual terminal coordinates satisfy the rational rank theorem's surjectivity hypothesis. -/
theorem terminalCoord_weightedLog_surjective_on_logSum_ker :
    ∀ y : Fin system.terminalRank → L, ∃ v : I → L,
      penultimateLogSum 𝕜 L v = 0 ∧ penultimateWeightedLog L system.terminalCoord v = y :=
  weightedLog_surjective_on_logSum_ker_of_basis system.terminalCoord
    system.terminalCoord_exists_zero_sum_basis

#print axioms terminalCoord_exists_zero_sum_basis
#print axioms terminalCoord_weightedLog_surjective_on_logSum_ker

end
end Genesis.WordSystem

namespace Genesis.WordSystem

open MvPolynomial

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

theorem penultimateLayer_quotient (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (hearly : system.AgreeThrough (2 * Fintype.card I - 1)) :
    system.terminalRank ≤ system.penultimateDimension := by
  let L := FractionRing (MvPolynomial I 𝕜)
  have hcurv (i j : I) (hij : i ≠ j) (z : Fin system.terminalRank) :
      pderiv j (∑ k : Fin system.penultimateDimension, C (system.penultimateMatrix hm hearly i z k) *
          system.penultimatePolynomial k) -
        pderiv i (∑ k : Fin system.penultimateDimension, C (system.penultimateMatrix hm hearly j z k) *
          system.penultimatePolynomial k) =
        C (system.terminalCoord i z - system.terminalCoord j z) *
          ∏ k ∈ (Finset.univ.erase i).erase j, X k := by
    rw [← system.alphaPolynomial_eq_sum hm hearly i z,
      ← system.alphaPolynomial_eq_sum hm hearly j z]
    exact system.operator_curvature h hm hij z
  exact penultimate_rank_of_rational_curvature (L := L)
    system.penultimatePolynomial (system.penultimateMatrix hm hearly) system.terminalCoord
    system.penultimatePrimitive
    (system.terminalCoord_weightedLog_surjective_on_logSum_ker (L := L))
    (alternating_on_rational_jacobian_kernel (L := L) system.penultimatePolynomial
      (system.penultimateMatrix hm hearly) system.terminalCoord hcurv)
    (system.pderiv_penultimatePrimitive h hm hearly)

/-- Manuscript Theorem 3.1 (P). Its field-theoretic proof works directly
over each of the two characteristic-zero operator fields. -/
theorem penultimateLayer (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (hearly : system.AgreeThrough (2 * Fintype.card I - 1)) :
    system.terminalRank ≤ Module.finrank 𝕜
      (system.filtration (Fintype.card I - 1) ⊓
        (system.filtration (Fintype.card I - 2)).orthogonal : Submodule 𝕜 V) := by
  have hgrade := system.grade_finrank_add (Fintype.card I - 2)
  have hindex : Fintype.card I - 2 + 1 = Fintype.card I - 1 := by omega
  have hgrade' : Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) +
      system.penultimateDimension = Module.finrank 𝕜 (system.filtration (Fintype.card I - 1)) :=
    (add_comm _ _).trans (hgrade.trans
      (congrArg (fun n => Module.finrank 𝕜 (system.filtration n)) hindex))
  have hle : system.filtration (Fintype.card I - 2) ≤ system.filtration (Fintype.card I - 1) :=
    system.filtration_mono (by omega)
  rw [inf_comm, Submodule.finrank_add_inf_finrank_orthogonal' hle hgrade']
  exact system.penultimateLayer_quotient h hm hearly

#print axioms penultimateLayer

end

end Genesis.WordSystem
