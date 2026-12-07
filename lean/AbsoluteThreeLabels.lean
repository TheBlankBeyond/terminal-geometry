import DifferenceLowerBound
import OmissionProjection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Card

namespace Genesis

variable {𝕜 K Q I : Type*} [Field 𝕜] [AddCommGroup K] [Module 𝕜 K]
  [AddCommGroup Q] [Module 𝕜 Q] [Module.Finite 𝕜 K]
  [Fintype I] [DecidableEq I]

private theorem range_finrank_le_one_of_noninjective
    (hK : Module.finrank 𝕜 K ≤ 2) (G : K →ₗ[𝕜] Q) (hG : ¬ Function.Injective G) :
    Module.finrank 𝕜 (LinearMap.range G) ≤ 1 := by
  obtain ⟨x, y, heq, hne⟩ := Function.not_injective_iff.mp hG
  have hmem : x - y ∈ LinearMap.ker G := by
    rw [LinearMap.mem_ker, map_sub, heq, sub_self]
  have hz : (⟨x - y, hmem⟩ : LinearMap.ker G) ≠ 0 := by
    intro h
    exact hne (sub_eq_zero.mp (congrArg Subtype.val h))
  have hpos : 0 < Module.finrank 𝕜 (LinearMap.ker G) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hz⟩
  have hsum := G.finrank_range_add_finrank_ker
  omega

private theorem range_le_ker_of_finrank_le_one
    (G : K →ₗ[𝕜] Q) (hG : Module.finrank 𝕜 (LinearMap.range G) ≤ 1)
    {z : Q} (hz : z ≠ 0) (hzrange : z ∈ LinearMap.range G)
    (row : Q →ₗ[𝕜] 𝕜) (hrow : row z = 0) :
    LinearMap.range G ≤ LinearMap.ker row := by
  let zr : LinearMap.range G := ⟨z, hzrange⟩
  have hzr : zr ≠ 0 := fun h => hz (congrArg Subtype.val h)
  have hpos : 0 < Module.finrank 𝕜 (LinearMap.range G) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨zr, hzr⟩
  have hone : Module.finrank 𝕜 (LinearMap.range G) = 1 := by omega
  intro y hy
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hone hzr
    (⟨y, hy⟩ : LinearMap.range G)
  have heq : c • z = y := congrArg Subtype.val hc
  rw [LinearMap.mem_ker, ← heq, map_smul, hrow, smul_zero]

/-- The three-label all-active branch reduces to this obstruction on the
penultimate quotient. The separating rows here concern only the proper cubic
images and the corresponding terminal differences. -/
theorem absoluteThreeLabel_grade_finrank (hm : Fintype.card I = 3)
    (G : I → K →ₗ[𝕜] Q) (α : I → K) (β : I → I → K) (f : I → Q)
    (hactive : ∀ i, f i ≠ 0) (hf : Function.Injective f)
    (hdiag : ∀ i, G i (α i) = f i)
    (hfacet : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → α i = β j k)
    (hsquare : ∀ i, G i (β i i) = 0)
    (hrepeat : ∀ i j, i ≠ j → G i (β i j) = G j (β i i))
    (hrow : ∀ i j, i ≠ j → ∃ row : Q →ₗ[𝕜] 𝕜, row (f i - f j) ≠ 0 ∧
      row (G i (β i j)) = 0) :
    3 ≤ Module.finrank 𝕜 K := by
  classical
  by_contra! hsmall
  have hK : Module.finrank 𝕜 K ≤ 2 := by omega
  have hothers (i : I) : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    have hc := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ, hm] at hc
    obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase i).card)
    exact ⟨j, k, Ne.symm (Finset.mem_erase.mp hj).1, Ne.symm (Finset.mem_erase.mp hk).1, hjk⟩
  have hthird {i j : I} (hij : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ, hm] at h1
    have hj : j ∈ Finset.univ.erase i := by simp [Ne.symm hij]
    have h2 := Finset.card_erase_add_one hj
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega :
      0 < ((Finset.univ.erase i).erase j).card)
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    exact ⟨k, Ne.symm hk.2, Ne.symm hk.1⟩
  have hnotinj (i : I) : ¬ Function.Injective (G i) := by
    intro hinj
    have hβ : β i i = 0 := hinj ((hsquare i).trans (map_zero _).symm)
    have hz (j : I) (hij : i ≠ j) : β i j = 0 :=
      hinj (by rw [hrepeat i j hij, hβ, map_zero, map_zero])
    obtain ⟨j, k, hij, hik, hjk⟩ := hothers i
    have hj : f j = 0 := by
      rw [← hdiag j, hfacet j i k (Ne.symm hij) hjk hik, hz k hik, map_zero]
    have hk : f k = 0 := by
      rw [← hdiag k, hfacet k i j (Ne.symm hik) (Ne.symm hjk) hij, hz j hij, map_zero]
    exact hjk (hf (hj.trans hk.symm))
  have hrange (i : I) : Module.finrank 𝕜 (LinearMap.range (G i)) ≤ 1 :=
    range_finrank_le_one_of_noninjective hK (G i) (hnotinj i)
  have hrepeated (i j : I) (hij : i ≠ j) : G i (β i j) = 0 := by
    by_contra hz
    obtain ⟨test, htest, hzero⟩ := hrow i j hij
    have hi : LinearMap.range (G i) ≤ LinearMap.ker test :=
      range_le_ker_of_finrank_le_one (G i) (hrange i) hz ⟨β i j, rfl⟩ test hzero
    have hj : LinearMap.range (G j) ≤ LinearMap.ker test :=
      range_le_ker_of_finrank_le_one (G j) (hrange j) hz ⟨β i i, (hrepeat i j hij).symm⟩ test hzero
    have hfi : f i ∈ LinearMap.ker test := hi ⟨α i, hdiag i⟩
    have hfj : f j ∈ LinearMap.ker test := hj ⟨α j, hdiag j⟩
    exact htest (LinearMap.mem_ker.mp (Submodule.sub_mem _ hfi hfj))
  have hoff (i j : I) (hij : i ≠ j) : G i (α j) = 0 := by
    obtain ⟨k, hik, hjk⟩ := hthird hij
    rw [hfacet j i k (Ne.symm hij) hjk hik]
    exact hrepeated i k hik
  have hli : LinearIndependent 𝕜 α := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum i
    have heval := congrArg (G i) hsum
    simp only [map_sum, map_smul, map_zero] at heval
    rw [Finset.sum_eq_single i, hdiag] at heval
    · exact (smul_eq_zero.mp heval).resolve_right (hactive i)
    · intro j _ hj
      rw [hoff i j (Ne.symm hj), smul_zero]
    · simp
  have hdim := hli.fintype_card_le_finrank
  omega

#print axioms absoluteThreeLabel_grade_finrank

end Genesis

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

local instance completeThreeLabelSubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

private theorem exists_third_label {i j : I} (hm : Fintype.card I = 3) (hij : i ≠ j) :
    ∃ k : I, i ≠ k ∧ j ≠ k := by
  have h1 := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ, hm] at h1
  have hj : j ∈ Finset.univ.erase i := by simp [Ne.symm hij]
  have h2 := Finset.card_erase_add_one hj
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega :
    0 < ((Finset.univ.erase i).erase j).card)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
  exact ⟨k, Ne.symm hk.2, Ne.symm hk.1⟩

omit [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V] in
private theorem cubic_mem_omission {i j k : I} (hik : i ≠ k) (hjk : j ≠ k) :
    system.vector [i, j, i] ∈ system.omissionSector k := by
  apply Submodule.subset_span
  exact ⟨[i, j, i], by simp [hik, hjk], rfl⟩

private theorem terminalProjection_sub_coe (i j : I) :
    ((system.terminalProjection i - system.terminalProjection j :
      system.terminalDifferences) : V) = system.terminal i - system.terminal j := by
  let d : system.terminalDifferences :=
    ⟨system.terminal i - system.terminal j, Submodule.subset_span ⟨i, j, rfl⟩⟩
  have h := Submodule.orthogonalProjection_mem_subspace_eq_self d
  change system.terminalDifferences.orthogonalProjection
    (system.terminal i - system.terminal j) = d at h
  rw [map_sub] at h
  exact congrArg Subtype.val h

private theorem cubic_pairing_eq_zero (proper : system.AgreeOnProper)
    {i j k : I} (hik : i ≠ k) (hjk : j ≠ k) :
    @inner 𝕜 _ _ (system.terminalProjection i - system.terminalProjection j)
      (system.terminalDifferences.orthogonalProjection (system.vector [i, j, i])) = 0 := by
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left, system.terminalProjection_sub_coe]
  exact system.omission_orthogonality proper k (system.cubic_mem_omission hik hjk)
    (Submodule.subset_span ⟨i, j, hik, hjk, rfl⟩)

private theorem cube_projection_eq_zero (proper : system.AgreeOnProper)
    (hm : Fintype.card I = 3) (i : I) :
    system.terminalDifferences.orthogonalProjection (system.vector [i, i, i]) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_orthogonalProjection]
  apply (system.terminalDifferences.mem_orthogonal _).mpr
  intro y hy
  have hpair (j : I) :
      @inner 𝕜 V _ (system.terminal i - system.terminal j) (system.vector [i, i, i]) = 0 := by
    by_cases hij : i = j
    · simp [hij]
    obtain ⟨k, hik, hjk⟩ := exists_third_label hm hij
    exact system.omission_orthogonality proper k (system.cubic_mem_omission hik hik)
      (Submodule.subset_span ⟨i, j, hik, hjk, rfl⟩)
  change y ∈ Submodule.span 𝕜 _ at hy
  refine Submodule.span_induction (p := fun y _ =>
    @inner 𝕜 V _ y (system.vector [i, i, i]) = 0) ?_ (inner_zero_left _) ?_ ?_ hy
  · rintro _ ⟨a, b, rfl⟩
    have hdiff : system.terminal a - system.terminal b =
        (system.terminal i - system.terminal b) - (system.terminal i - system.terminal a) := by
      abel
    rw [hdiff, inner_sub_left, hpair a, hpair b, sub_zero]
  · intro a b _ _ ha hb
    rw [inner_add_left, ha, hb, add_zero]
  · intro c a _ ha
    rw [inner_smul_left, ha, mul_zero]

theorem absoluteThreeLabel_penultimate_ge (hm : Fintype.card I = 3)
    (proper : system.AgreeOnProper)
    (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hactive : ∀ i, system.terminalProjection i ≠ 0)
    (hinj : Function.Injective system.terminal) :
    3 ≤ system.penultimateDimension := by
  have hm₃ : 3 ≤ Fintype.card I := by omega
  let G := system.penultimateProjectionMap hm₃ early
  let α := system.facetGrade hm₃
  let β (i j : I) : system.Penultimate :=
    system.gradeVector (Fintype.card I - 2) [i,j] (by simp; omega)
  have hG (i j k : I) :
      G i (β j k) = system.terminalDifferences.orthogonalProjection (system.vector [j,k,i]) := by
    change system.penultimateProjectionMap hm₃ early i (system.gradeVector _ [j,k] _) = _
    rw [system.penultimateProjectionMap_gradeVector]
    change system.terminalDifferences.orthogonalProjection
      (system.action [i] (system.vector [j,k])) = _
    rw [← system.vector_append]
    rfl
  have hf : Function.Injective system.terminalProjection :=
    fun _ _ h => hinj (system.terminalProjection_eq_iff.mp h)
  apply Genesis.absoluteThreeLabel_grade_finrank hm G α β system.terminalProjection hactive hf
  · exact system.projectedFacet_diag hm₃ early
  · intro i j k hij hik hjk
    have hmem : ∀ l, l ∈ (facetLabels i).toList ↔ l ∈ [j,k] := by
      intro l
      simp only [facetLabels, Finset.mem_toList, Finset.mem_erase, Finset.mem_univ, and_true,
        List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hli
        by_contra! h
        let S : Finset I := {i,j,k,l}
        have hcard : S.card = 4 := by
          simp [S, hij, hik, hjk, Ne.symm hli, Ne.symm h.1, Ne.symm h.2]
        have hl := Finset.card_le_univ S
        omega
      · rintro (rfl | rfl)
        · exact Ne.symm hij
        · exact Ne.symm hik
    have hp : (facetLabels i).toList.Perm [j,k] :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        (by simp [hjk])).mpr hmem
    have heq := system.proper_vector_eq proper hp ⟨i, by simp [facetLabels]⟩
    change system.gradeVector _ _ _ = system.gradeVector _ _ _
    apply congrArg (system.earlierLayer (Fintype.card I - 2)).mkQ
    exact Subtype.ext heq
  · intro i
    rw [hG]
    exact system.cube_projection_eq_zero proper hm i
  · intro i j hij
    obtain ⟨k, hik, hjk⟩ := exists_third_label hm hij
    rw [hG, hG]
    have hp : ([i,j,i] : List I).Perm [i,i,j] := (List.Perm.swap i j []).cons i
    rw [system.proper_vector_eq proper hp ⟨k, by simp [hik.symm, hjk.symm]⟩]
  · intro i j hij
    obtain ⟨k, hik, hjk⟩ := exists_third_label hm hij
    let d := system.terminalProjection i - system.terminalProjection j
    refine ⟨(innerSL 𝕜 d).toLinearMap, ?_, ?_⟩
    · change @inner 𝕜 _ _ d d ≠ 0
      exact fun h => hij (hf (sub_eq_zero.mp (inner_self_eq_zero.mp h)))
    · rw [hG]
      exact system.cubic_pairing_eq_zero proper hik hjk

/-- Manuscript A's all-coloop exceptional case, for three labels and no
zero terminal projections. The proof only needs injectivity of the terminals. -/
theorem absolute_lower_bound_three_labels_all_active (hm : Fintype.card I = 3)
    (proper : system.AgreeOnProper)
    (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hactive : ∀ i, system.terminalProjection i ≠ 0)
    (hinj : Function.Injective system.terminal) :
    2 ^ Fintype.card I - 1 + system.terminalRank ≤ system.reachableDimension := by
  have hm₃ : 3 ≤ Fintype.card I := by omega
  have hpen := system.absoluteThreeLabel_penultimate_ge hm proper early hactive hinj
  have hTest := system.difference_early_tests proper hm₃ ∅ (by
    rintro i ⟨j, hne, heq⟩ _
    exact False.elim (hne (hinj heq)))
  have hBase := Genesis.DifferenceEarlyGrades.earlyFinrank_ge system ∅ (L := 1)
    hm₃ (by simp) (by omega) hTest
  have hsum := system.early_penultimate_terminal_finrank_le_reachable hm₃ early
  rw [hm] at hBase hsum ⊢
  norm_num at hBase hsum ⊢
  omega

#print axioms absoluteThreeLabel_penultimate_ge
#print axioms absolute_lower_bound_three_labels_all_active

end
end Genesis.WordSystem
