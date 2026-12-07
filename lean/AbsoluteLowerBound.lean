import AbsoluteSeveralColoops
import AbsoluteThreeLabels
import AbsoluteTwoColoops

namespace Genesis.WordSystem
noncomputable section
open scoped BigOperators Pointwise

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

omit [Module.Finite 𝕜 V] in
theorem terminal_injective_of_all_coloops (h : ∀ i, system.Coloop i) :
    Function.Injective system.terminal := by
  intro i j hij
  exact (system.coloop_value_singleton (h i) hij).symm

theorem terminalRank_ge_of_all_coloops (hm : 3 ≤ Fintype.card I)
    (h : ∀ i, system.Coloop i) : Fintype.card I - 1 ≤ system.terminalRank := by
  obtain ⟨ref⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  have hi := (affineIndependent_iff_linearIndependent_vsub 𝕜 system.terminal ref).mp
    (system.affineIndependent_of_all_coloops ref h)
  let v (i : {j : I // j ≠ ref}) : system.terminalDifferences :=
    ⟨system.terminal i.val - system.terminal ref, Submodule.subset_span ⟨i.val, ref, rfl⟩⟩
  have hl : LinearIndependent 𝕜 v := LinearIndependent.of_comp system.terminalDifferences.subtype hi
  have hr := hl.fintype_card_le_finrank
  have he : Fintype.card {j : I // j ≠ ref} = Fintype.card ↥((Finset.univ : Finset I).erase ref) :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun j => by simp))
  rw [he, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ ref), Finset.card_univ] at hr
  exact hr

omit [Module.Finite 𝕜 V] in
theorem largestCoincidence_eq_one_of_injective (hm : 3 ≤ Fintype.card I)
    (h : Function.Injective system.terminal) : system.largestCoincidence = 1 := by
  apply le_antisymm _ (system.largestCoincidence_pos (by omega))
  unfold largestCoincidence
  apply Finset.sup_le
  intro i _
  have hclass : system.coincidenceClass i = {i} := by
    ext j
    simpa only [system.mem_coincidenceClass, Finset.mem_singleton] using h.eq_iff
  rw [hclass, Finset.card_singleton]

theorem absoluteInactiveLabels_eq_zeroProjectionLabels :
    system.absoluteInactiveLabels = system.zeroProjectionLabels := by
  classical
  rfl

theorem absolute_lower_bound_of_all_coloops_inactive
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) (hall : ∀ i, system.Coloop i)
    (hz : 0 < system.absoluteInactiveLabels.card) :
    2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card + system.terminalRank ≤
      system.reachableDimension := by
  have hL := system.largestCoincidence_eq_one_of_injective hm (system.terminal_injective_of_all_coloops hall)
  have hzle := system.zeroProjectionLabels_card_le
  rw [← system.absoluteInactiveLabels_eq_zeroProjectionLabels, hL] at hzle
  have hz' : system.absoluteInactiveLabels.card = system.largestCoincidence := by omega
  rw [hz']
  apply system.differenceLowerBound proper hm early
  have hr := system.terminalRank_ge_of_all_coloops hm hall
  omega

theorem earlierOppositeFace_card_add_active (hm : 3 ≤ Fintype.card I) :
    system.earlierOppositeFaceTargets.card + system.absoluteActiveLabels.card =
      2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card := by
  classical
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := system.oppositeFaceTargets)
    (fun S : Finset I => S.card ≤ Fintype.card I - 2)
  rw [system.oppositeFaceTargets_top_eq_active_image hm, Finset.card_image_of_injective _
    (fun x y hxy => (Finset.erase_inj (Finset.univ : Finset I) (Finset.mem_univ x)).mp hxy),
    system.oppositeFaceTargets_card] at h
  exact h

theorem absolute_lower_bound_of_all_coloops_at_least_four
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm₄ : 4 ≤ Fintype.card I) (hall : ∀ i, system.Coloop i) :
    2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card + system.terminalRank ≤
      system.reachableDimension := by
  have hm : 3 ≤ Fintype.card I := by omega
  have hreach := system.early_penultimate_terminal_finrank_le_reachable hm early
  have hpartition := system.earlierOppositeFace_card_add_active hm
  by_cases hoff : ∀ i j, i ≠ j →
      system.penultimateProjectionMap hm early j (system.facetGrade hm i) = 0
  · rw [← hpartition]
    have he := system.earlierOppositeFaceTargets_card_le_filtration proper early hm
    have hd := system.absoluteActiveLabels_card_le_penultimate_of_offDiagonal_zero hm early hoff
    omega
  · push_neg at hoff
    obtain ⟨i, j, hij, hval⟩ := hoff
    obtain ⟨w, hlen, hcount, hn, hnew⟩ :=
      system.exists_repeated_word_outside_filtration_of_offDiagonal hm proper early hij
        (by rw [facetLength i]; omega) hval 2 le_rfl (by omega)
    have hAllJ : ∀ k ∈ w, k = j := by
      intro k hk
      by_contra hkj
      have hh := List.count_lt_length_iff.mpr ⟨k, hk, hkj⟩
      omega
    let C := (Finset.univ : Finset I).erase j
    have hCard : 1 < C.card := by simp [C]; omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    obtain ⟨l, hl, hlk⟩ := Finset.exists_ne_of_one_lt_card hCard k
    have hk' : k ∉ w := fun hkw => (Finset.mem_erase.mp hk).1 (hAllJ k hkw)
    have hl' : l ∉ w := fun hlw => (Finset.mem_erase.mp hl).1 (hAllJ l hlw)
    have hExtra := system.absolute_early_lower_bound_add_repeated_omissions proper early hm
      ({2} : Finset ℕ)
      (fun s hs => by
        have he := Finset.mem_singleton.mp hs
        subst s
        exact ⟨le_rfl, by omega⟩)
      (fun s hs => by
        have he := Finset.mem_singleton.mp hs
        subst s
        exact ⟨w, hlen, hn, hnew, k, l, Ne.symm hlk, hall k, hall l, hk', hl'⟩)
    rw [← system.earlierOppositeFaceTargets_card hm, Finset.card_singleton] at hExtra
    have hdimension := system.penultimateLayer_quotient proper hm early
    have hr := system.terminalRank_ge_of_all_coloops hm hall
    have ha := Finset.card_le_univ system.absoluteActiveLabels
    rw [← hpartition]
    omega

omit [Module.Finite 𝕜 V] in
/-- Two distinct affine coloops among three labels force distinct terminal values. -/
theorem terminal_injective_of_two_coloops_three_labels
    (hm : Fintype.card I = 3) {k l : I} (hk : system.Coloop k) (hl : system.Coloop l)
    (hkl : k ≠ l) : Function.Injective system.terminal := by
  intro a b hab
  by_contra hne
  have ha : ¬ system.Coloop a := fun h => hne (system.coloop_value_singleton h hab).symm
  have hb : ¬ system.Coloop b := fun h => hne (system.coloop_value_singleton h hab.symm)
  have hak : a ≠ k := fun h => ha (h.symm ▸ hk)
  have hal : a ≠ l := fun h => ha (h.symm ▸ hl)
  have hbk : b ≠ k := fun h => hb (h.symm ▸ hk)
  have hbl : b ≠ l := fun h => hb (h.symm ▸ hl)
  have hcard : ({a, b, k, l} : Finset I).card = 4 := by
    rw [Finset.card_insert_of_not_mem (by simp [hne, hak, hal]),
      Finset.card_insert_of_not_mem (by simp [hbk, hbl]), Finset.card_pair hkl]
  have hc := Finset.card_le_univ ({a, b, k, l} : Finset I)
  omega

/-- The three-label lower bound in the two-coloop case. -/
theorem absolute_lower_bound_of_two_coloops_three_labels
    (hm : Fintype.card I = 3) (proper : system.AgreeOnProper)
    (early : system.AgreeThrough (2 * Fintype.card I - 1))
    {k l : I} (hk : system.Coloop k) (hl : system.Coloop l) (hkl : k ≠ l) :
    2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card + system.terminalRank ≤
      system.reachableDimension := by
  have hm₃ : 3 ≤ Fintype.card I := by omega
  have hinj := system.terminal_injective_of_two_coloops_three_labels hm hk hl hkl
  by_cases hz : 0 < system.absoluteInactiveLabels.card
  · have hL := system.largestCoincidence_eq_one_of_injective hm₃ hinj
    have hzle := system.zeroProjectionLabels_card_le
    rw [← system.absoluteInactiveLabels_eq_zeroProjectionLabels, hL] at hzle
    have hz' : system.absoluteInactiveLabels.card = system.largestCoincidence := by omega
    rw [hz']
    apply system.differenceLowerBound proper hm₃ early
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    let d : system.terminalDifferences :=
      ⟨system.terminal k - system.terminal l, Submodule.subset_span ⟨k, l, rfl⟩⟩
    exact ⟨d, fun h => hkl (hinj (sub_eq_zero.mp (congrArg Subtype.val h)))⟩
  · have hz' : system.absoluteInactiveLabels.card = 0 := by omega
    have hactive (i : I) : system.terminalProjection i ≠ 0 := by
      intro hi
      have hzi : i ∈ system.zeroProjectionLabels := (system.mem_zeroProjectionLabels i).mpr hi
      rw [← system.absoluteInactiveLabels_eq_zeroProjectionLabels] at hzi
      exact hz (Finset.card_pos.mpr ⟨i, hzi⟩)
    rw [hz', pow_zero]
    exact system.absolute_lower_bound_three_labels_all_active hm proper early hactive hinj

#print axioms terminal_injective_of_two_coloops_three_labels
#print axioms absolute_lower_bound_of_two_coloops_three_labels

/-- The absolute lower bound across all possible affine coloop configurations. -/
theorem absoluteLowerBound
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) :
    2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card + system.terminalRank ≤
      system.reachableDimension := by
  have twoCase {k l : I} (hk : system.Coloop k) (hl : system.Coloop l) (hkl : k ≠ l)
      (hcases : ∀ i, system.Coloop i → i = k ∨ i = l) :
      2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card + system.terminalRank ≤
        system.reachableDimension := by
    by_cases hm₄ : 4 ≤ Fintype.card I
    · exact system.absolute_lower_bound_of_two_coloops_at_least_four proper early hm hm₄ hk hl hkl hcases
    · exact system.absolute_lower_bound_of_two_coloops_three_labels (by omega) proper early hk hl hkl
  classical
  by_cases hall : ∀ i, system.Coloop i
  · by_cases hz : 0 < system.absoluteInactiveLabels.card
    · exact system.absolute_lower_bound_of_all_coloops_inactive proper early hm hall hz
    · by_cases hm₄ : 4 ≤ Fintype.card I
      · exact system.absolute_lower_bound_of_all_coloops_at_least_four proper early hm₄ hall
      · have hm₃ : Fintype.card I = 3 := by omega
        have hz' : system.absoluteInactiveLabels.card = 0 := by omega
        have hactive (i : I) : system.terminalProjection i ≠ 0 := by
          intro hi
          have hzi : i ∈ system.zeroProjectionLabels := (system.mem_zeroProjectionLabels i).mpr hi
          rw [← system.absoluteInactiveLabels_eq_zeroProjectionLabels] at hzi
          have hh := Finset.card_pos.mpr ⟨i, hzi⟩
          omega
        rw [hz', pow_zero]
        exact system.absolute_lower_bound_three_labels_all_active hm₃ proper early hactive
          (system.terminal_injective_of_all_coloops hall)
  · push_neg at hall
    obtain ⟨b, hb⟩ := hall
    by_cases hone : ∀ i j, system.Coloop i → system.Coloop j → i = j
    · exact system.absolute_lower_bound_of_atMostOne_coloop proper early hm hone
    · push_neg at hone
      obtain ⟨k, l, hk, hl, hkl⟩ := hone
      by_cases hcases : ∀ i, system.Coloop i → i = k ∨ i = l
      · exact twoCase hk hl hkl hcases
      · push_neg at hcases
        obtain ⟨t, ht, htk, htl⟩ := hcases
        have hsub : ({t, k, l} : Finset I) ⊆ system.absoluteColoops := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl
          exacts [system.mem_absoluteColoops.mpr ht, system.mem_absoluteColoops.mpr hk,
            system.mem_absoluteColoops.mpr hl]
        have hcard₃ : ({t, k, l} : Finset I).card = 3 := by
          rw [Finset.card_insert_of_not_mem (by simp [htk, htl]),
            Finset.card_pair hkl]
        have hc : 3 ≤ system.absoluteColoops.card := by
          rw [← hcard₃]
          exact Finset.card_le_card hsub
        exact system.absolute_lower_bound_of_several_coloops_with_noncoloop proper early hm hc b hb

#print axioms terminalRank_ge_of_all_coloops
#print axioms absolute_lower_bound_of_all_coloops_inactive
#print axioms absolute_lower_bound_of_all_coloops_at_least_four
#print axioms absoluteLowerBound
end
end Genesis.WordSystem
