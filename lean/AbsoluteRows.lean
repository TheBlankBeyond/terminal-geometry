import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import OmissionProjection
import Grades
import TriangularCertificates

namespace Genesis.WordSystem

noncomputable section

open scoped BigOperators

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

local instance completeAbsoluteRowSubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

def oppositeFaceSuffix (i : I) (S : Finset I) : List I :=
  ((Finset.univ.erase i) \ S).toList

def oppositeFaceRow (i : I) (S : Finset I) (η : system.terminalDifferences) : V →ₗ[𝕜] 𝕜 :=
  (innerSL 𝕜 η).toLinearMap.comp
    (system.terminalDifferences.orthogonalProjection.toLinearMap.comp
      (system.action (oppositeFaceSuffix i S ++ [i])))

theorem oppositeFaceRow_vector (i : I) (S : Finset I) (η : system.terminalDifferences)
    (w : List I) :
    system.oppositeFaceRow i S η (system.vector w) =
      @inner 𝕜 system.terminalDifferences _ η
        (system.terminalDifferences.orthogonalProjection
          (system.vector (w ++ (oppositeFaceSuffix i S ++ [i])))) := by
  rw [system.vector_append]
  rfl

theorem oppositeFaceSuffix_length_add {i : I} {S : Finset I} (hi : i ∉ S) :
    (oppositeFaceSuffix i S ++ [i]).length + S.card = Fintype.card I := by
  have hsub : S ⊆ Finset.univ.erase i :=
    fun j hj => Finset.mem_erase.mpr ⟨fun he => hi (he ▸ hj), Finset.mem_univ j⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have h := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ] at h
  simp only [oppositeFaceSuffix, List.length_append, List.length_singleton, Finset.length_toList]
  omega

theorem oppositeFaceRow_diag (proper : system.AgreeOnProper)
    {i : I} {S : Finset I} (hi : i ∉ S) (η : system.terminalDifferences) :
    system.oppositeFaceRow i S η (system.vector S.toList) =
      @inner 𝕜 system.terminalDifferences _ η
        (system.terminalDifferences.orthogonalProjection (system.terminal i)) := by
  rw [system.oppositeFaceRow_vector, ← List.append_assoc]
  have hn : (S.toList ++ oppositeFaceSuffix i S).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, List.disjoint_left.mpr ?_⟩
    intro j hj hcontra
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hcontra)).2 (Finset.mem_toList.mp hj)
  have hmem (k : I) : k ∈ S.toList ++ oppositeFaceSuffix i S ↔ k ≠ i := by
    by_cases hk : k ∈ S
    · simp [List.mem_append, hk, show k ≠ i from fun he => hi (he ▸ hk)]
    · simp [List.mem_append, oppositeFaceSuffix, hk]
  rw [system.terminal_of_prefix (fun a b hperm hproper _ =>
    system.proper_vector_eq proper hperm hproper) hn hmem]

theorem oppositeFaceRow_kills_lower (early : system.AgreeThrough (2 * Fintype.card I - 1))
    {i : I} {S : Finset I} (hi : i ∉ S) (η : system.terminalDifferences)
    {x : V} (hx : x ∈ system.filtration (S.card - 1))
    (hS : 0 < S.card) :
    system.oppositeFaceRow i S η x = 0 := by
  have hlen := oppositeFaceSuffix_length_add hi
  have hnext := system.action_mem_add_filtration (oppositeFaceSuffix i S ++ [i]) hx
  have hmem : system.action (oppositeFaceSuffix i S ++ [i]) x ∈
      system.filtration (Fintype.card I - 1) := by
    have hd : (S.card - 1) + (oppositeFaceSuffix i S ++ [i]).length =
        Fintype.card I - 1 := by omega
    rwa [hd] at hnext
  have hzero : system.terminalDifferences.orthogonalProjection
      (system.action (oppositeFaceSuffix i S ++ [i]) x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_orthogonalProjection]
    exact (system.terminalDifferences.mem_orthogonal' _).mpr fun y hy =>
      system.terminalDifferences_orthogonal early (by omega) hmem hy
  change @inner 𝕜 system.terminalDifferences _ η
    (system.terminalDifferences.orthogonalProjection
      (system.action (oppositeFaceSuffix i S ++ [i]) x)) = 0
  rw [hzero, inner_zero_right]

theorem oppositeFaceRow_nonzero_off (proper : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) {i : I} {S T : Finset I} (hi : i ∉ S)
    (hcard : S.card = T.card) (hne : S ≠ T) (η : system.terminalDifferences)
    (hval : system.oppositeFaceRow i S η (system.vector T.toList) ≠ 0) :
    ∃ k : I, S \ T = {k} ∧ system.Coloop k := by
  have hmiss (k : I) (hk : k ∈ S \ T) : system.vector
      (T.toList ++ (oppositeFaceSuffix i S ++ [i])) ∈ system.omissionSector k := by
    have hs := (Finset.mem_sdiff.mp hk).1
    have ht := (Finset.mem_sdiff.mp hk).2
    have hki : k ≠ i := fun he => hi (he ▸ hs)
    exact Submodule.subset_span ⟨_, by
      intro j hj
      change j ≠ k
      rintro rfl
      simp [List.mem_append, oppositeFaceSuffix, hs, ht, hki] at hj, rfl⟩
  let w := T.toList ++ (oppositeFaceSuffix i S ++ [i])
  have hp : system.terminalDifferences.orthogonalProjection (system.vector w) ≠ 0 := by
    intro hz
    apply hval
    rw [system.oppositeFaceRow_vector]
    change @inner 𝕜 system.terminalDifferences _ η
      (system.terminalDifferences.orthogonalProjection (system.vector w)) = 0
    rw [hz, inner_zero_right]
  have hn : (S \ T).Nonempty := by
    by_contra! he
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp he)
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨k, hk⟩ := hn
  have hc : system.Coloop k := by
    intro he
    have hv := system.terminalProjection_mem_omissionLine proper k (hmiss k hk)
    change system.omissionDifferences k = system.terminalDifferences at he
    unfold omissionLine at hv
    rw [he] at hv
    have hi' := ((system.terminalDifferences.mem_orthogonal _).mp hv.2) _ hv.1
    exact hp (Subtype.ext (inner_self_eq_zero.mp hi'))
  refine ⟨k, ?_, hc⟩
  ext l
  constructor
  · intro hl
    apply Finset.mem_singleton.mpr
    by_cases h : l = k
    · exact h
    · exact (hp (system.terminalProjection_eq_zero_of_twoOmissions proper hm h
        (hmiss l hl) (hmiss k hk))).elim
  · intro hl
    simpa [Finset.mem_singleton.mp hl] using hk

theorem ranked_rows_independent
    {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module 𝕜 W]
    (w : ι → W) (row : ι → W →ₗ[𝕜] 𝕜) (rank : ι → ℕ)
    (diag : ∀ i, row i (w i) ≠ 0)
    (off : ∀ i j, i ≠ j → rank j ≤ rank i → row i (w j) = 0) :
    LinearIndependent 𝕜 w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hne
  let support := Finset.univ.filter fun i => c i ≠ 0
  have hj : j ∈ support := by simp [support, hne]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image support rank ⟨j, hj⟩
  have hsum : (∑ k, c k • row i (w k)) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg (row i) hc
  have hone : (∑ k, c k • row i (w k)) = c i • row i (w i) := by
    apply Finset.sum_eq_single i
    · intro k _ hk
      by_cases hc' : c k = 0
      · rw [hc', zero_smul]
      · rw [off i k (Ne.symm hk) (hmax k (by simp [support, hc'])), smul_zero]
    · simp
  rw [hone] at hsum
  have hc' := (smul_eq_zero.mp hsum).resolve_right (diag i)
  simp [support, hc'] at hi

def absoluteInactiveLabels : Finset I := by
  classical
  exact Finset.univ.filter fun i => system.terminalDifferences.orthogonalProjection
    (system.terminal i) = 0

def oppositeFaceTargets : Finset (Finset I) :=
  ((Finset.univ : Finset I).powerset \ system.absoluteInactiveLabels.powerset).map
    ⟨compl, compl_injective⟩

theorem oppositeFaceTargets_card :
    system.oppositeFaceTargets.card = 2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card := by
  rw [oppositeFaceTargets, Finset.card_map, Finset.card_sdiff (Finset.powerset_mono.mpr
    (Finset.subset_univ _)), Finset.card_powerset, Finset.card_powerset, Finset.card_univ]

theorem active_outside_of_mem_oppositeFaceTargets {S : Finset I}
    (hS : S ∈ system.oppositeFaceTargets) :
    ∃ i, i ∉ S ∧ system.terminalDifferences.orthogonalProjection (system.terminal i) ≠ 0 := by
  rcases Finset.mem_map.mp hS with ⟨U, hU, rfl⟩
  have hsub := (Finset.mem_sdiff.mp hU).2
  rw [Finset.mem_powerset] at hsub
  obtain ⟨i, hi, hin⟩ := Finset.not_subset.mp hsub
  exact ⟨i, Finset.not_mem_compl.mpr hi, by simpa [absoluteInactiveLabels] using hin⟩

#print axioms oppositeFaceTargets_card
#print axioms active_outside_of_mem_oppositeFaceTargets

#print axioms oppositeFaceRow_diag
#print axioms oppositeFaceRow_kills_lower
#print axioms oppositeFaceRow_nonzero_off

end
end Genesis.WordSystem
