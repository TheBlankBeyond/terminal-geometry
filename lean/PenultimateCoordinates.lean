import PolynomialWords
import Grades
import OmissionProjection

namespace Genesis.WordSystem

open MvPolynomial

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

local instance completePenultimateSubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

abbrev Penultimate := system.Grade (Fintype.card I - 2)

abbrev penultimateDimension := Module.finrank 𝕜 system.Penultimate

def penultimateProjectionMap (hm : 3 ≤ Fintype.card I)
    (h : system.AgreeThrough (2 * Fintype.card I - 1)) (i : I) :
    system.Penultimate →ₗ[𝕜] system.terminalDifferences := by
  let p := system.terminalDifferences
  let projected := p.orthogonalProjection.toLinearMap.comp
    ((system.operator i).domRestrict (system.filtration (Fintype.card I - 2 + 1)))
  refine (system.earlierLayer (Fintype.card I - 2)).liftQ projected ?_
  intro x hx
  change p.orthogonalProjection (system.operator i (x : V)) = 0
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_orthogonalProjection]
  apply (p.mem_orthogonal' _).mpr
  intro y hy
  have hx' : system.operator i (x : V) ∈ system.filtration (Fintype.card I - 1) :=
    system.filtration_mono (by omega) (system.operator_mem_next_filtration i hx)
  exact system.terminalDifferences_orthogonal h (by omega) hx' hy

theorem penultimateProjectionMap_gradeVector (hm : 3 ≤ Fintype.card I)
    (h : system.AgreeThrough (2 * Fintype.card I - 1)) (i : I) (word : List I)
    (hlen : word.length ≤ Fintype.card I - 2 + 1) :
    system.penultimateProjectionMap hm h i (system.gradeVector (Fintype.card I - 2) word hlen) =
      system.terminalDifferences.orthogonalProjection (system.operator i (system.vector word)) :=
  rfl

def terminalCoord (i : I) (z : Fin system.terminalRank) : 𝕜 :=
  (Module.finBasis 𝕜 system.terminalDifferences).coord z
    (system.terminalDifferences.orthogonalProjection (system.terminal i))

def penultimateMatrix (hm : 3 ≤ Fintype.card I)
    (h : system.AgreeThrough (2 * Fintype.card I - 1))
    (i : I) (z : Fin system.terminalRank) (k : Fin system.penultimateDimension) : 𝕜 :=
  (Module.finBasis 𝕜 system.terminalDifferences).coord z
    (system.penultimateProjectionMap hm h i (Module.finBasis 𝕜 system.Penultimate k))

def penultimatePolynomial (k : Fin system.penultimateDimension) : MvPolynomial I 𝕜 :=
  polynomialFromDegree (Fintype.card I - 1) fun a =>
    if hlen : (inventoryWord a).length ≤ Fintype.card I - 2 + 1 then
      (exponentialWeight a)⁻¹ * (Module.finBasis 𝕜 system.Penultimate).coord k
        (system.gradeVector (Fintype.card I - 2) (inventoryWord a) hlen)
    else 0

def alphaPolynomial (i : I) (z : Fin system.terminalRank) : MvPolynomial I 𝕜 :=
  polynomialFromDegree (Fintype.card I - 1) fun a =>
    (exponentialWeight a)⁻¹ *
      (Module.finBasis 𝕜 system.terminalDifferences).coord z
        (system.terminalDifferences.orthogonalProjection
          (system.operator i (system.vector (inventoryWord a))))

theorem alphaPolynomial_eq_sum (hm : 3 ≤ Fintype.card I)
    (h : system.AgreeThrough (2 * Fintype.card I - 1)) (i : I) (z : Fin system.terminalRank) :
    system.alphaPolynomial i z =
      ∑ k : Fin system.penultimateDimension,
        C (system.penultimateMatrix hm h i z k) * system.penultimatePolynomial k := by
  ext a
  unfold alphaPolynomial
  rw [coeff_polynomialFromDegree, coeff_sum]
  simp only [coeff_C_mul, penultimatePolynomial, coeff_polynomialFromDegree]
  by_cases ha : a.degree = Fintype.card I - 1
  · have hlen : (inventoryWord a).length ≤ Fintype.card I - 2 + 1 := by
      rw [length_inventoryWord, ha]
      omega
    simp only [if_pos ha, dif_pos hlen]
    let grade := system.gradeVector (Fintype.card I - 2) (inventoryWord a) hlen
    let basis := Module.finBasis 𝕜 system.Penultimate
    let row := ((Module.finBasis 𝕜 system.terminalDifferences).coord z).comp
      (system.penultimateProjectionMap hm h i)
    have hr := congrArg row (basis.sum_repr grade)
    simp only [map_sum, map_smul, smul_eq_mul] at hr
    change (exponentialWeight a)⁻¹ * row grade =
      ∑ k, row (basis k) * ((exponentialWeight a)⁻¹ * basis.coord k grade)
    rw [← hr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (exponentialWeight a)⁻¹ * ((basis.repr grade) k * row (basis k)) =
      row (basis k) * ((exponentialWeight a)⁻¹ * (basis.repr grade) k)
    ring
  · simp [ha]

#print axioms alphaPolynomial_eq_sum

end

end Genesis.WordSystem
