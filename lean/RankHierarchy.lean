import AbsoluteAttainment
import DifferenceLowerBound
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype I] [DecidableEq I]
variable (system : WordSystem 𝕜 V I)

/-- One representative for every terminal value other than a chosen base
bounds the rank by the number of representatives. -/
theorem terminalRank_le_representatives (base : I) (representatives : Finset I)
    (hcover : ∀ i, system.terminal i = system.terminal base ∨
      ∃ j ∈ representatives, system.terminal j = system.terminal i) :
    system.terminalRank ≤ representatives.card := by
  classical
  let columns := representatives.image (fun i => system.terminal i - system.terminal base)
  let U := Submodule.span 𝕜 (↑columns : Set V)
  have hdiff (i : I) : system.terminal i - system.terminal base ∈ U := by
    rcases hcover i with hi | ⟨j, hj, heq⟩
    · rw [hi, sub_self]
      exact U.zero_mem
    · apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨j, hj, by rw [heq]⟩
  have hle : system.terminalDifferences ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, j, rfl⟩
    have hEq : system.terminal i - system.terminal j =
        (system.terminal i - system.terminal base) -
          (system.terminal j - system.terminal base) := by abel
    rw [hEq]
    exact U.sub_mem (hdiff i) (hdiff j)
  have hfin : Module.finrank 𝕜 U ≤ columns.card := finrank_span_finset_le_card _
  exact (Submodule.finrank_mono hle).trans (hfin.trans Finset.card_image_le)

theorem terminalRank_add_coincidenceClass_card_le (base : I) :
    system.terminalRank + (system.coincidenceClass base).card ≤ Fintype.card I := by
  let reps := Finset.univ \ system.coincidenceClass base
  have hrep := system.terminalRank_le_representatives base reps (by
    intro i
    by_cases hi : i ∈ system.coincidenceClass base
    · exact Or.inl (system.mem_coincidenceClass.mp hi)
    · exact Or.inr ⟨i, by simp [reps, hi], rfl⟩)
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (system.coincidenceClass base))
  rw [Finset.card_univ] at hcard
  change reps.card + (system.coincidenceClass base).card = Fintype.card I at hcard
  omega

theorem largestCoincidence_le_card_sub_terminalRank :
    system.largestCoincidence ≤ Fintype.card I - system.terminalRank := by
  apply Finset.sup_le
  intro i _
  have hi := system.terminalRank_add_coincidenceClass_card_le i
  omega

theorem terminalRank_le_card_sub_one (hm : 1 ≤ Fintype.card I) :
    system.terminalRank ≤ Fintype.card I - 1 := by
  have hL := system.largestCoincidence_pos hm
  have hR := system.largestCoincidence_le_card_sub_terminalRank
  omega

theorem exists_coincidenceClass_card_eq_largest (hm : 1 ≤ Fintype.card I) :
    ∃ base : I, (system.coincidenceClass base).card = system.largestCoincidence := by
  classical
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hm
  obtain ⟨b, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun j => (system.coincidenceClass j).card) ⟨i, Finset.mem_univ i⟩
  refine ⟨b, le_antisymm (system.coincidenceClass_card_le b) ?_⟩
  exact Finset.sup_le hmax

theorem coincidenceClass_partition_of_eq_card_sub_rank (hm : 1 ≤ Fintype.card I)
    (hL : system.largestCoincidence = Fintype.card I - system.terminalRank) :
    ∃ base : I, (system.coincidenceClass base).card = Fintype.card I - system.terminalRank ∧
      ∀ i ∉ system.coincidenceClass base, system.coincidenceClass i = {i} := by
  obtain ⟨base, hbase⟩ := system.exists_coincidenceClass_card_eq_largest hm
  refine ⟨base, hbase.trans hL, ?_⟩
  intro i hi
  ext j
  simp only [Finset.mem_singleton]
  constructor
  · intro hj
    by_contra hji
    have heq := system.mem_coincidenceClass.mp hj
    have hjout : j ∉ system.coincidenceClass base := by
      intro hjbase
      exact hi (system.mem_coincidenceClass.mpr (heq.symm.trans (system.mem_coincidenceClass.mp hjbase)))
    let complement := Finset.univ \ system.coincidenceClass base
    let reps := complement.erase j
    have hrep := system.terminalRank_le_representatives base reps (by
      intro k
      by_cases hk : k ∈ system.coincidenceClass base
      · exact Or.inl (system.mem_coincidenceClass.mp hk)
      · by_cases e : k = j
        · subst k
          exact Or.inr ⟨i, by simp [reps, complement, hi, Ne.symm hji], heq.symm⟩
        · exact Or.inr ⟨k, by simp [reps, complement, hk, e], rfl⟩)
    have hjmem : j ∈ complement := by simp [complement, hjout]
    have hcard := Finset.card_erase_add_one hjmem
    change reps.card + 1 = complement.card at hcard
    have hcomp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (system.coincidenceClass base))
    rw [Finset.card_univ] at hcomp
    change complement.card + (system.coincidenceClass base).card = Fintype.card I at hcomp
    have hr := system.terminalRank_le_card_sub_one hm
    omega
  · rintro rfl
    exact system.mem_coincidenceClass.mpr rfl

variable [Module.Finite 𝕜 V]

/-- The lower half of H follows from DL and the largest-class bound. -/
theorem rankHierarchyLowerBound (proper : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hr : 0 < system.terminalRank) :
    2 ^ Fintype.card I - 2 ^ (Fintype.card I - system.terminalRank) +
      system.terminalRank ≤ system.reachableDimension := by
  have hpow : 2 ^ system.largestCoincidence ≤ 2 ^ (Fintype.card I - system.terminalRank) :=
    Nat.pow_le_pow_right (by decide) system.largestCoincidence_le_card_sub_terminalRank
  exact (Nat.add_le_add_right (Nat.sub_le_sub_left hpow _) _).trans
    (system.differenceLowerBound proper hm early hr)

theorem rankHierarchy_optimizer_partition (proper : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hr : 0 < system.terminalRank)
    (hmin : system.reachableDimension =
      2 ^ Fintype.card I - 2 ^ (Fintype.card I - system.terminalRank) + system.terminalRank) :
    ∃ base : I, (system.coincidenceClass base).card = Fintype.card I - system.terminalRank ∧
      ∀ i ∉ system.coincidenceClass base, system.coincidenceClass i = {i} := by
  apply system.coincidenceClass_partition_of_eq_card_sub_rank (by omega)
  apply le_antisymm system.largestCoincidence_le_card_sub_terminalRank
  by_contra! hlt
  have hstrict : 2 ^ system.largestCoincidence < 2 ^ (Fintype.card I - system.terminalRank) :=
    Nat.pow_lt_pow_right (by decide) hlt
  have hpow : 2 ^ (Fintype.card I - system.terminalRank) ≤ 2 ^ Fintype.card I :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hDL := system.differenceLowerBound proper hm early hr
  omega

#print axioms rankHierarchyLowerBound
#print axioms rankHierarchy_optimizer_partition
#print axioms terminalRank_le_card_sub_one

end
end Genesis.WordSystem

namespace Genesis.AbsoluteAttainment

open scoped BigOperators

noncomputable section

variable {𝕜 I : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]

def hierarchyVectors (A : Finset I) (i : I) : EuclideanSpace 𝕜 (↥A) :=
  if h : i ∈ A then EuclideanSpace.single ⟨i, h⟩ 1 else 0

omit [Fintype I] in
theorem hierarchyVectors_ne_zero_iff (A : Finset I) (i : I) :
    hierarchyVectors (𝕜 := 𝕜) A i ≠ 0 ↔ i ∈ A := by
  by_cases h : i ∈ A
  · rw [iff_true_intro h, iff_true]
    intro hz
    have he := congrArg (fun v : EuclideanSpace 𝕜 (↥A) => v ⟨i, h⟩) hz
    simp [hierarchyVectors, h, EuclideanSpace.single_apply] at he
  · simp [hierarchyVectors, h]

def hierarchyData (A : Finset I) (hA : A.Nonempty) : CubeData 𝕜 I (↥A) where
  active := A
  active_nonempty := hA
  f := hierarchyVectors A
  mem_active := fun i => (hierarchyVectors_ne_zero_iff (𝕜 := 𝕜) A i).symm
  t := 0
  t_nonneg := le_rfl
  weights := fun _ => 1
  weights_pos := fun _ => by norm_num
  prod_weights := fun h => (h rfl).elim

omit [Fintype I] in
theorem hierarchyVectors_span (A : Finset I) {base : I} (hbase : base ∉ A) :
    Submodule.span 𝕜 {v : EuclideanSpace 𝕜 (↥A) |
      ∃ i j, hierarchyVectors A i - hierarchyVectors A j = v} = ⊤ := by
  let U := Submodule.span 𝕜 {v : EuclideanSpace 𝕜 (↥A) |
    ∃ i j, hierarchyVectors A i - hierarchyVectors A j = v}
  have hUnit (j : ↥A) : EuclideanSpace.single j (1 : 𝕜) ∈ U := by
    apply Submodule.subset_span
    exact ⟨j.val, base, by simp [hierarchyVectors, j.property, hbase]⟩
  apply le_antisymm le_top
  intro v _
  let b := (EuclideanSpace.basisFun (↥A) 𝕜).toBasis
  rw [← b.sum_repr v]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  change EuclideanSpace.basisFun (↥A) 𝕜 j ∈ U
  rw [EuclideanSpace.basisFun_apply]
  exact hUnit j

namespace CubeData

variable {J : Type*} [Fintype J] [DecidableEq J] (D : CubeData 𝕜 I J)

omit [DecidableEq J] in
theorem ancillaryLift_injective : Function.Injective D.ancillaryLift := by
  intro x y heq
  apply PiLp.ext
  intro j
  exact congrArg (fun z : Space 𝕜 D.active J => z (.inr j)) heq

theorem terminalRank_eq_ancillary_card
    (hspan : Submodule.span 𝕜 {v | ∃ i j, D.f i - D.f j = v} = ⊤) :
    D.system.terminalRank = Fintype.card J := by
  have hRange : D.system.terminalDifferences = LinearMap.range D.ancillaryLift := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, j, rfl⟩
      exact ⟨D.f i - D.f j, (D.terminal_sub i j).symm⟩
    · rintro _ ⟨v, rfl⟩
      have hle : Submodule.span 𝕜 {v | ∃ i j, D.f i - D.f j = v} ≤
          D.system.terminalDifferences.comap D.ancillaryLift := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, j, rfl⟩
        change D.ancillaryLift (D.f i - D.f j) ∈ D.system.terminalDifferences
        rw [← D.terminal_sub]
        exact Submodule.subset_span ⟨i, j, rfl⟩
      rw [hspan] at hle
      exact hle (Submodule.mem_top : v ∈ (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 J)))
  rw [WordSystem.terminalRank, hRange, LinearMap.finrank_range_of_inj D.ancillaryLift_injective,
    finrank_euclideanSpace]

end CubeData

/-- The rank-only sharp example has coordinate-unit terminals on r labels
and one common zero terminal on their complement. -/
theorem rankHierarchyAttainment {r : ℕ} (hr : 0 < r) (hrm : r ≤ Fintype.card I - 1) :
    ∃ A : Finset I, A.card = r ∧
      ∃ system : WordSystem 𝕜 (Space 𝕜 A (↥A)) I,
        system.AgreeOnProper ∧ system.FirstContrast (2 * Fintype.card I) ∧
        system.terminalRank = r ∧
        system.reachableDimension = 2 ^ Fintype.card I - 2 ^ (Fintype.card I - r) + r := by
  classical
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_univ]; omega : r ≤ (Finset.univ : Finset I).card)
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have houtside : (Finset.univ \ A).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff (Finset.subset_univ A), Finset.card_univ, hA]
    omega
  obtain ⟨base, hbase⟩ := houtside
  have hb : base ∉ A := (Finset.mem_sdiff.mp hbase).2
  let D : CubeData 𝕜 I (↥A) := hierarchyData A hAne
  have hspan : Submodule.span 𝕜 {v | ∃ i j, D.f i - D.f j = v} = ⊤ :=
    hierarchyVectors_span A hb
  have hneq : ∃ i j, D.f i ≠ D.f j := by
    obtain ⟨i, hi⟩ := hAne
    have hbase0 : D.f base = 0 := by simp [D, hierarchyData, hierarchyVectors, hb]
    exact ⟨i, base, hbase0.symm ▸ (D.mem_active i).mp hi⟩
  refine ⟨A, hA, D.system, D.agreeOnProper, D.firstContrast hneq, ?_, ?_⟩
  · rw [D.terminalRank_eq_ancillary_card hspan, Fintype.card_coe, hA]
  · rw [D.reachableDimension_eq hspan, Fintype.card_coe]
    change 2 ^ Fintype.card I - 2 ^ (Fintype.card I - A.card) + A.card = _
    rw [hA]

#print axioms rankHierarchyAttainment

end
end Genesis.AbsoluteAttainment

namespace Genesis

universe u

/-- Manuscript Corollary 4.4 (H). Every system of the specified positive
rank satisfies the lower bound, equality forces the stated terminal
partition, and the general cube realizes the bound. -/
theorem positiveRankHierarchy (𝕜 I : Type*) [RCLike 𝕜] [Fintype I] [DecidableEq I]
    (hm : 3 ≤ Fintype.card I) {r : ℕ} (hr : 0 < r) (hrm : r ≤ Fintype.card I - 1) :
    (∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module.Finite 𝕜 V]
      (system : WordSystem 𝕜 V I), system.AgreeOnProper →
      system.FirstContrast (2 * Fintype.card I) → system.terminalRank = r →
      (2 ^ Fintype.card I - 2 ^ (Fintype.card I - r) + r ≤ system.reachableDimension) ∧
      (system.reachableDimension = 2 ^ Fintype.card I - 2 ^ (Fintype.card I - r) + r →
        ∃ base : I, (system.coincidenceClass base).card = Fintype.card I - r ∧
          ∀ i ∉ system.coincidenceClass base, system.coincidenceClass i = {i})) ∧
    (∃ A : Finset I, A.card = r ∧
      ∃ system : WordSystem 𝕜 (AbsoluteAttainment.Space 𝕜 A (↥A)) I,
        system.AgreeOnProper ∧ system.FirstContrast (2 * Fintype.card I) ∧
        system.terminalRank = r ∧
        system.reachableDimension = 2 ^ Fintype.card I - 2 ^ (Fintype.card I - r) + r) := by
  refine ⟨?_, AbsoluteAttainment.rankHierarchyAttainment hr hrm⟩
  intro V _ _ _ system hproper hcontrast hRank
  have hr' : 0 < system.terminalRank := by rwa [hRank]
  constructor
  · simpa only [hRank] using system.rankHierarchyLowerBound hproper hm hcontrast.1 hr'
  · intro hmin
    have hmin' : system.reachableDimension =
        2 ^ Fintype.card I - 2 ^ (Fintype.card I - system.terminalRank) +
          system.terminalRank := by simpa only [hRank] using hmin
    simpa only [hRank] using
      system.rankHierarchy_optimizer_partition hproper hm hcontrast.1 hr' hmin'

#print axioms positiveRankHierarchy

end Genesis
