import ZeroRankMiddle
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

namespace Genesis.WordSystem

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] [Fintype I] [DecidableEq I]
variable (system : WordSystem 𝕜 V I)

/-- A separating functional for a maximal-degree subset in the support of
a relation isolates that subset's coefficient. -/
theorem properSquarefreeVectorsIndependent
    (hTests : ∀ S : Finset I, S ≠ Finset.univ →
      ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector S.toList) ≠ 0 ∧
        ∀ word, word.length ≤ S.card → ¬ SameInventory S.toList word →
          test (system.vector word) = 0) :
    LinearIndependent 𝕜
      (fun S : {S : Finset I // S ≠ Finset.univ} => system.vector S.val.toList) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum i
  by_contra hi
  let support := Finset.univ.filter (fun j => coeff j ≠ 0)
  have hnonempty : support.Nonempty := ⟨i, by simp [support, hi]⟩
  obtain ⟨k, hk, hmax⟩ :=
    Finset.exists_max_image support (fun j => j.val.card) hnonempty
  obtain ⟨test, hdiag, hkill⟩ := hTests k.val k.property
  have heval := congrArg test hsum
  simp only [map_sum, map_smul, map_zero] at heval
  have hsingle :
      (∑ j, coeff j • test (system.vector j.val.toList)) =
        coeff k • test (system.vector k.val.toList) := by
    apply Finset.sum_eq_single k
    · intro j _ hj
      by_cases hzero : coeff j = 0
      · simp [hzero]
      · have hdeg := hmax j (by simp [support, hzero])
        have hnotperm : ¬ SameInventory k.val.toList j.val.toList := by
          intro hp
          apply hj
          apply Subtype.ext
          ext x
          simpa using (hp.mem_iff (a := x)).symm
        rw [hkill _ (by simpa using hdeg) hnotperm, smul_zero]
    · simp
  have hkne : coeff k ≠ 0 := (Finset.mem_filter.mp hk).2
  exact hdiag ((smul_eq_zero.mp (hsingle.symm.trans heval)).resolve_left hkne)

/-- This is Z's lower-bound assembly conditional on the separating tests.
It does not derive the tests from the observation or contrast hypotheses. -/
theorem reachableDimension_ge_of_properSquarefreeTests [Module.Finite 𝕜 V]
    (hTests : ∀ S : Finset I, S ≠ Finset.univ →
      ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector S.toList) ≠ 0 ∧
        ∀ word, word.length ≤ S.card → ¬ SameInventory S.toList word →
          test (system.vector word) = 0) :
    2 ^ Fintype.card I - 1 ≤ system.reachableDimension := by
  let words : {S : Finset I // S ≠ Finset.univ} → system.reachable := fun S =>
    ⟨system.vector S.val.toList, system.vector_mem_reachable _⟩
  have hli : LinearIndependent 𝕜 words :=
    LinearIndependent.of_comp system.reachable.subtype
      (system.properSquarefreeVectorsIndependent hTests)
  have hcard : Fintype.card {S : Finset I // S ≠ Finset.univ} = 2 ^ Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun S : Finset I => S = Finset.univ),
      Fintype.card_subtype_eq, Fintype.card_finset]
  simpa only [hcard, reachableDimension] using hli.fintype_card_le_finrank

#print axioms properSquarefreeVectorsIndependent
#print axioms reachableDimension_ge_of_properSquarefreeTests

end Genesis.WordSystem

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I]
variable (system : WordSystem 𝕜 V I)

def facetLabels (i : I) : Finset I := Finset.univ.erase i

theorem facet_perm_exterior_append {i j : I} (hij : i ≠ j) :
    ((exteriorLabels i j).toList ++ [j]).Perm (facetLabels i).toList := by
  have hn : ((exteriorLabels i j).toList ++ [j]).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, by simp, List.disjoint_left.mpr ?_⟩
    intro k hk hkj
    have he := List.mem_singleton.mp hkj
    subst k
    exact exteriorLabels_misses_right i j hk
  refine (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr ?_
  intro k
  by_cases hk : k = j
  · simp [List.mem_append, facetLabels, hk, hij.symm]
  · simp [List.mem_append, exteriorLabels, facetLabels, hk]

theorem facet_vector (h : system.AgreeOnProper) {i j : I} (hij : i ≠ j) :
    system.vector (facetLabels i).toList = system.operator j (system.exteriorVector i j) := by
  have hp : Proper (facetLabels i).toList := ⟨i, by simp [facetLabels]⟩
  have he := system.proper_vector_eq h (facet_perm_exterior_append hij).symm hp
  rw [system.vector_append _ [j]] at he
  exact he

theorem commutator_kills_short_of_coincident (h : system.AgreeOnProper)
    (hm : 1 ≤ Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    (i j : I) {word : List I} (hlen : word.length + 2 ≤ Fintype.card I) :
    system.commutator i j (system.vector word) = 0 := by
  apply system.commutator_kills_proper i j word
  intro hp
  apply system.vector_eq_through_full_of_coincident h hm hterm hp
  simpa using hlen

/-- Every context through degree m−1 other than the desired facet inventory
is killed by the row pairing with the opposite endpoint. -/
theorem facet_pairing_kills_other (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (hterm : ∀ i j, system.terminal i = system.terminal j) {i j : I} (hij : i ≠ j)
    {word : List I} (hlen : word.length ≤ Fintype.card I - 1)
    (hother : ¬ word.Perm (facetLabels i).toList) :
    @inner 𝕜 V _ (system.operator i (system.exteriorVector i j))
      (system.commutator i j (system.vector word)) = 0 := by
  by_cases hshort : word.length + 2 ≤ Fintype.card I
  · rw [system.commutator_kills_short_of_coincident h (by omega) hterm i j hshort,
      inner_zero_right]
  by_cases hcover : ∀ k ∈ exteriorLabels i j, k ∈ word
  · obtain ⟨a, hperm, ha⟩ := system.middle_context_vector h hm hij (by omega) hcover
    have haj : a ≠ j := fun he => hother (he ▸ hperm |>.trans (facet_perm_exterior_append hij))
    rw [ha]
    exact system.middlePair_left_eq_zero h hm hterm hij haj
  · obtain ⟨k, hk⟩ := Classical.not_forall.mp hcover
    obtain ⟨hke, hkw⟩ := Classical.not_imp.mp hk
    have hn : k ≠ i ∧ k ≠ j := by simpa [exteriorLabels, and_comm] using hke
    rw [system.commutator_word_eq_zero_if_exterior_missing h hn.1 hn.2 hkw,
      inner_zero_right]

theorem facet_completion_perm {i : I} (target : Finset I) (hi : i ∉ target) :
    (target.toList ++ ((facetLabels i) \ target).toList).Perm (facetLabels i).toList := by
  have hsub : target ⊆ facetLabels i := by
    intro k hk
    have hki : k ≠ i := fun he => hi (he ▸ hk)
    simp [facetLabels, hki]
  have hnodup : (target.toList ++ ((facetLabels i) \ target).toList).Nodup :=
    List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
      List.disjoint_left.mpr fun k hk ht =>
        (Finset.mem_sdiff.mp (Finset.mem_toList.mp ht)).2 (Finset.mem_toList.mp hk)⟩
  refine (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).mpr ?_
  intro k
  by_cases hk : k ∈ target
  · simp [List.mem_append, hk, hsub hk]
  · simp [List.mem_append, hk]

theorem zeroRank_properSquarefreeTests (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    (hcontrast : system.FirstContrast (2 * Fintype.card I)) :
    ∀ target : Finset I, target ≠ Finset.univ →
      ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector target.toList) ≠ 0 ∧
        ∀ word, word.length ≤ target.card → ¬ SameInventory target.toList word →
          test (system.vector word) = 0 := by
  intro target ht
  have hex : ∃ i, i ∉ target := by
    apply Classical.byContradiction
    intro hn
    apply ht
    exact Finset.eq_univ_of_forall fun i => Classical.byContradiction
      (fun hi => hn ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hex
  have hc : 0 < (facetLabels i).card := by
    have he := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ] at he
    unfold facetLabels
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hc
  have hij : i ≠ j := by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact hji.symm
  let tail := ((facetLabels i) \ target).toList
  have hperm : (target.toList ++ tail).Perm (facetLabels i).toList :=
    facet_completion_perm target hi
  have hlength : target.card + tail.length = Fintype.card I - 1 := by
    have he := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ] at he
    have hp := hperm.length_eq
    simp only [List.length_append, Finset.length_toList, facetLabels] at hp
    omega
  refine ⟨system.exteriorFunctional i j tail (system.operator i (system.exteriorVector i j)),
    ?_, ?_⟩
  · change @inner 𝕜 V _ (system.operator i (system.exteriorVector i j))
      (system.commutator i j (system.action tail (system.vector target.toList))) ≠ 0
    rw [← system.vector_append,
      system.proper_vector_eq h hperm
        (proper_of_length_lt_card (by
          rw [List.length_append, Finset.length_toList, hlength]
          omega)),
      system.facet_vector h hij, system.commutator_pairing_mixed h hm hterm hij]
    exact system.balancedDefect_nonzero h hm hterm hcontrast i
  · intro word hw hother
    change @inner 𝕜 V _ (system.operator i (system.exteriorVector i j))
      (system.commutator i j (system.action tail (system.vector word))) = 0
    rw [← system.vector_append]
    apply system.facet_pairing_kills_other h hm hterm hij
    · rw [List.length_append]
      omega
    · intro hbad
      exact hother ((List.perm_append_right_iff tail).mp (hbad.trans hperm.symm).symm)

theorem coincidentTerminalLowerBound [Module.Finite 𝕜 V]
    (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (hterm : ∀ i j, system.terminal i = system.terminal j)
    (hcontrast : system.FirstContrast (2 * Fintype.card I)) :
    2 ^ Fintype.card I - 1 ≤ system.reachableDimension :=
  system.reachableDimension_ge_of_properSquarefreeTests
    (system.zeroRank_properSquarefreeTests h hm hterm hcontrast)

#print axioms coincidentTerminalLowerBound

end

end Genesis.WordSystem
