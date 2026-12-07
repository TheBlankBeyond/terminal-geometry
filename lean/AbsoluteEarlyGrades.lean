import AbsoluteRows
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Genesis.WordSystem

noncomputable section

open scoped BigOperators

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

local instance completeAbsoluteEarlySubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

def HasExteriorPair (S : Finset I) : Prop :=
  ∃ i j, i ∉ S ∧ j ∉ S ∧ system.terminal i ≠ system.terminal j

def earlierOppositeFaceTargets : Finset (Finset I) :=
  system.oppositeFaceTargets.filter fun S => S.card ≤ Fintype.card I - 2

omit [Module.Finite 𝕜 V] in
theorem coloop_mem_early_target_without_exteriorPair {S : Finset I}
    (hs : S.card ≤ Fintype.card I - 2) (hm : 3 ≤ Fintype.card I)
    (hweak : ¬ system.HasExteriorPair S) {k : I} (hk : system.Coloop k) : k ∈ S := by
  by_contra hnot
  have hlarge : 1 < Sᶜ.card := by
    rw [Finset.card_compl]
    omega
  obtain ⟨j, hj, hjk⟩ := Finset.exists_ne_of_one_lt_card hlarge k
  have hTerminal : system.terminal k = system.terminal j := by
    by_contra hne
    exact hweak ⟨k, j, hnot, Finset.mem_compl.mp hj, hne⟩
  exact hjk (system.coloop_value_singleton hk hTerminal)

theorem exists_early_oppositeFace_row
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I)
    {S : Finset I} (hS : S ∈ system.earlierOppositeFaceTargets) :
    ∃ row : V →ₗ[𝕜] 𝕜,
      row (system.vector S.toList) ≠ 0 ∧
      (∀ n < S.card, system.filtration n ≤ LinearMap.ker row) ∧
      (system.HasExteriorPair S → ∀ w, w.length ≤ S.card →
        ¬ SameInventory S.toList w → row (system.vector w) = 0) ∧
      (¬ system.HasExteriorPair S → ∃ i, i ∉ S ∧
        row = system.oppositeFaceRow i S
          (system.terminalDifferences.orthogonalProjection (system.terminal i))) := by
  classical
  by_cases hstrong : system.HasExteriorPair S
  · have hstrong' := hstrong
    obtain ⟨i, j, hi, hj, hne⟩ := hstrong'
    have hij : i ≠ j := fun he => hne (congrArg system.terminal he)
    obtain ⟨row, hd, hkill, hlower⟩ :=
      (system.wordAndGradeTests hm proper early).2.2.2 i j hij hne S hi hj
    exact ⟨row, hd, hlower, fun _ => hkill, fun hn => (hn hstrong).elim⟩
  · obtain ⟨i, hi, hactive⟩ := system.active_outside_of_mem_oppositeFaceTargets
      (Finset.mem_filter.mp hS).1
    let η := system.terminalDifferences.orthogonalProjection (system.terminal i)
    let row := system.oppositeFaceRow i S η
    refine ⟨row, ?_, ?_, fun hs => (hstrong hs).elim, fun _ => ⟨i, hi, rfl⟩⟩
    · change system.oppositeFaceRow i S η (system.vector S.toList) ≠ 0
      rw [system.oppositeFaceRow_diag proper hi]
      exact fun h => hactive (inner_self_eq_zero.mp h)
    · intro n hn x hx
      apply LinearMap.mem_ker.mpr
      exact system.oppositeFaceRow_kills_lower early hi η (system.filtration_mono (by omega) hx)
        (by omega)

/-- The earlier active squarefree words are independent even with several coloops. -/
theorem earlierOppositeFaceTargets_card_le_filtration
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) :
    system.earlierOppositeFaceTargets.card ≤
      Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) := by
  classical
  let H := system.filtration (Fintype.card I - 2)
  let Targets := ↥system.earlierOppositeFaceTargets
  let col (S : Targets) : H := ⟨system.vector S.val.toList, system.vector_mem_filtration
    (by simpa using (Finset.mem_filter.mp S.property).2)⟩
  have hrows (S : Targets) := system.exists_early_oppositeFace_row proper early hm S.property
  choose tests hdiag hlower hstrong hweak using hrows
  let row (S : Targets) : H →ₗ[𝕜] 𝕜 := (tests S).domRestrict H
  let rank (S : Targets) : ℕ := 2 * S.val.card + if system.HasExteriorPair S.val then 1 else 0
  have hoff (S T : Targets) (hne : S ≠ T) (hord : rank T ≤ rank S) :
      row S (col T) = 0 := by
    change tests S (system.vector T.val.toList) = 0
    have hle : T.val.card ≤ S.val.card := by
      change 2 * T.val.card + (if system.HasExteriorPair T.val then 1 else 0) ≤
        2 * S.val.card + (if system.HasExteriorPair S.val then 1 else 0) at hord
      split at hord <;> split at hord <;> omega
    by_cases heq : S.val.card = T.val.card
    · by_cases hs : system.HasExteriorPair S.val
      · apply hstrong S hs _ (by simpa)
        intro hp
        apply hne
        apply Subtype.ext
        ext i
        simpa using hp.mem_iff (a := i)
      · have ht : ¬ system.HasExteriorPair T.val := by
          intro ht'
          simp [rank, hs, ht', heq] at hord
        obtain ⟨i, hi, hrow⟩ := hweak S hs
        rw [hrow]
        by_contra hval
        obtain ⟨k, hk, hc⟩ := system.oppositeFaceRow_nonzero_off proper hm hi heq
          (fun e => hne (Subtype.ext e)) _ hval
        have hmiss : k ∈ S.val \ T.val := by rw [hk]; simp
        exact (Finset.mem_sdiff.mp hmiss).2
          (system.coloop_mem_early_target_without_exteriorPair
            (Finset.mem_filter.mp T.property).2 hm ht hc)
    · apply LinearMap.mem_ker.mp
      apply hlower S T.val.card (by omega)
      apply system.vector_mem_filtration
      simp
  have h := (ranked_rows_independent col row rank hdiag hoff).fintype_card_le_finrank
  simpa [Targets, H] using h

def absoluteActiveLabels : Finset I := Finset.univ \ system.absoluteInactiveLabels

theorem activeLabels_card :
    system.absoluteActiveLabels.card = Fintype.card I - system.absoluteInactiveLabels.card := by
  rw [absoluteActiveLabels, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]

theorem mem_oppositeFaceTargets_of_active_outside {i : I} {S : Finset I}
    (hi : i ∉ S) (hactive : i ∈ system.absoluteActiveLabels) :
    S ∈ system.oppositeFaceTargets := by
  apply Finset.mem_map.mpr
  refine ⟨Sᶜ, Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩,
    compl_compl S⟩
  intro h
  exact (Finset.mem_sdiff.mp hactive).2 (Finset.mem_powerset.mp h (Finset.mem_compl.mpr hi))

theorem oppositeFaceTargets_top_eq_active_image (hm : 3 ≤ Fintype.card I) :
    (system.oppositeFaceTargets.filter fun S => ¬ S.card ≤ Fintype.card I - 2) =
      system.absoluteActiveLabels.image (Finset.univ.erase ·) := by
  ext S
  constructor
  · intro hS
    obtain ⟨hS, hcard⟩ := Finset.mem_filter.mp hS
    obtain ⟨i, hi, hactive⟩ := system.active_outside_of_mem_oppositeFaceTargets hS
    apply Finset.mem_image.mpr
    refine ⟨i, ?_, ?_⟩
    · simp [absoluteActiveLabels, absoluteInactiveLabels, hactive]
    · symm
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        exact Finset.mem_erase.mpr ⟨fun he => hi (he ▸ hj), Finset.mem_univ j⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        omega
  · intro hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    refine Finset.mem_filter.mpr ⟨system.mem_oppositeFaceTargets_of_active_outside (by simp) hi, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega

theorem earlierOppositeFaceTargets_card (hm : 3 ≤ Fintype.card I) :
    system.earlierOppositeFaceTargets.card =
      2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card -
        system.absoluteActiveLabels.card := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := system.oppositeFaceTargets)
    (fun S : Finset I => S.card ≤ Fintype.card I - 2)
  change system.earlierOppositeFaceTargets.card +
    (system.oppositeFaceTargets.filter fun S => ¬ S.card ≤ Fintype.card I - 2).card =
      system.oppositeFaceTargets.card at h
  rw [system.oppositeFaceTargets_top_eq_active_image hm, Finset.card_image_of_injective _
    (fun x y hxy => (Finset.erase_inj (Finset.univ : Finset I) (Finset.mem_univ x)).mp hxy),
    system.oppositeFaceTargets_card] at h
  omega

theorem absolute_early_lower_bound
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) :
    2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card - system.absoluteActiveLabels.card ≤
      Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) := by
  rw [← system.earlierOppositeFaceTargets_card hm]
  exact system.earlierOppositeFaceTargets_card_le_filtration proper early hm

/-- A weak opposite-face row still omits two coloops omitted by its input word. -/
theorem oppositeFaceRow_kills_two_missing_coloops
    (proper : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    {S : Finset I} {i : I} (hi : i ∉ S)
    (hS : ∀ k, system.Coloop k → k ∈ S)
    (η : system.terminalDifferences) {w : List I} {k l : I}
    (hkl : k ≠ l) (hk : system.Coloop k) (hl : system.Coloop l)
    (hkw : k ∉ w) (hlw : l ∉ w) :
    system.oppositeFaceRow i S η (system.vector w) = 0 := by
  let completed := w ++ (oppositeFaceSuffix i S ++ [i])
  have hmiss (j : I) (hj : j ∈ S) (hjw : j ∉ w) :
      system.vector completed ∈ system.omissionSector j := by
    have hji : j ≠ i := fun he => hi (he ▸ hj)
    exact Submodule.subset_span ⟨completed, by
      intro a ha
      change a ≠ j
      rintro rfl
      simp [completed, List.mem_append, oppositeFaceSuffix, hjw, hj, hji] at ha, rfl⟩
  have hz := system.terminalProjection_eq_zero_of_twoOmissions proper hm hkl
    (hmiss k (hS k hk) hkw) (hmiss l (hS l hl) hlw)
  rw [system.oppositeFaceRow_vector]
  change @inner 𝕜 system.terminalDifferences _ η
    (system.terminalDifferences.orthogonalProjection (system.vector completed)) = 0
  rw [hz, inner_zero_right]

#print axioms oppositeFaceRow_kills_two_missing_coloops

#print axioms earlierOppositeFaceTargets_card
#print axioms absolute_early_lower_bound
#print axioms coloop_mem_early_target_without_exteriorPair
#print axioms exists_early_oppositeFace_row
#print axioms earlierOppositeFaceTargets_card_le_filtration


theorem absoluteEarly_add_active (hm : 3 ≤ Fintype.card I) :
    system.earlierOppositeFaceTargets.card + system.absoluteActiveLabels.card =
      system.oppositeFaceTargets.card := by
  classical
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := system.oppositeFaceTargets)
    (fun S : Finset I => S.card ≤ Fintype.card I - 2)
  rw [system.oppositeFaceTargets_top_eq_active_image hm, Finset.card_image_of_injective _
    (fun x y hxy => (Finset.erase_inj (Finset.univ : Finset I) (Finset.mem_univ x)).mp hxy)] at h
  exact h

/-- Repeated words supply independent directions in the specified grades when the
non-exterior rows for those grades also annihilate the repeated words. -/
theorem absolute_early_lower_bound_add_with_rows
    (proper : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (D : Finset ℕ)
    (hD : ∀ s ∈ D, 2 ≤ s ∧ s ≤ Fintype.card I - 2)
    (w : ↥D → List I) (hlen : ∀ s, (w s).length = s.val) (hn : ∀ s, ¬ (w s).Nodup)
    (hnew : ∀ s, system.vector (w s) ∉ system.filtration (s.val - 1))
    (hrows : ∀ S : ↥system.earlierOppositeFaceTargets,
      ∃ row : V →ₗ[𝕜] 𝕜,
        row (system.vector S.val.toList) ≠ 0 ∧
        (∀ n < S.val.card, system.filtration n ≤ LinearMap.ker row) ∧
        (system.HasExteriorPair S.val → ∀ word, word.length ≤ S.val.card →
          ¬ SameInventory S.val.toList word → row (system.vector word) = 0) ∧
        (¬ system.HasExteriorPair S.val →
          (∃ i η, i ∉ S.val ∧ row = system.oppositeFaceRow i S.val η) ∧
          ∀ s : ↥D, s.val = S.val.card → row (system.vector (w s)) = 0)) :
    (2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card -
      system.absoluteActiveLabels.card) + D.card ≤
      Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) := by
  classical
  let H := system.filtration (Fintype.card I - 2)
  let Targets := ↥system.earlierOppositeFaceTargets
  let Extra := ↥D
  let Index := Targets ⊕ Extra
  let words : Index → List I := Sum.elim (fun S => S.val.toList) w
  have hbound (j : Index) : (words j).length ≤ Fintype.card I - 2 := by
    cases j with
    | inl S => simpa [words] using (Finset.mem_filter.mp S.property).2
    | inr s => simp [words, hlen, (hD s.val s.property).2]
  let col (j : Index) : H := ⟨system.vector (words j), system.vector_mem_filtration (hbound j)⟩
  choose tests hdiag hlower hstrong hweak using hrows
  have hExtraRows (s : Extra) : ∃ row : V →ₗ[𝕜] 𝕜, row (system.vector (w s)) ≠ 0 ∧
      system.filtration (s.val - 1) ≤ LinearMap.ker row := by
    obtain ⟨f, hf, he⟩ :=
      (system.filtration (s.val - 1)).exists_dual_map_eq_bot_of_nmem (hnew s) inferInstance
    refine ⟨f, hf, ?_⟩
    intro x hx
    apply LinearMap.mem_ker.mpr
    have h : f x ∈ (system.filtration (s.val - 1)).map f := Submodule.mem_map_of_mem hx
    simpa [he] using h
  choose repeatTest hrepeatDiag hrepeatLower using hExtraRows
  let row (j : Index) : H →ₗ[𝕜] 𝕜 := (Sum.elim tests repeatTest j).domRestrict H
  let rank : Index → ℕ := Sum.elim
    (fun S => 3 * S.val.card + if system.HasExteriorPair S.val then 2 else 1)
    (fun s => 3 * s.val)
  have hd (j : Index) : row j (col j) ≠ 0 := by
    cases j with
    | inl S => exact hdiag S
    | inr s => exact hrepeatDiag s
  have hoff (i j : Index) (hne : i ≠ j) (hor : rank j ≤ rank i) : row i (col j) = 0 := by
    cases i with
    | inl S =>
      cases j with
      | inl T =>
        change tests S (system.vector T.val.toList) = 0
        have hle : T.val.card ≤ S.val.card := by
          change 3 * T.val.card + (if system.HasExteriorPair T.val then 2 else 1) ≤
            3 * S.val.card + (if system.HasExteriorPair S.val then 2 else 1) at hor
          split at hor <;> split at hor <;> omega
        by_cases heq : S.val.card = T.val.card
        · by_cases hs : system.HasExteriorPair S.val
          · apply hstrong S hs _ (by simpa)
            intro hp
            apply hne
            congr 1
            apply Subtype.ext
            ext a
            simpa using hp.mem_iff (a := a)
          · have ht : ¬ system.HasExteriorPair T.val := by
              intro ht'
              simp [rank, hs, ht', heq] at hor
            obtain ⟨i, η, hi, hrow⟩ := (hweak S hs).1
            rw [hrow]
            by_contra hz
            have hne' : S.val ≠ T.val := fun he => hne (congrArg Sum.inl (Subtype.ext he))
            obtain ⟨k, hk, hc⟩ := system.oppositeFaceRow_nonzero_off proper hm hi heq hne' _ hz
            have hk' : k ∈ S.val \ T.val := by rw [hk]; simp
            exact (Finset.mem_sdiff.mp hk').2 (system.coloop_mem_early_target_without_exteriorPair
              (Finset.mem_filter.mp T.property).2 hm ht hc)
        · apply LinearMap.mem_ker.mp
          exact hlower S T.val.card (by omega) (system.vector_mem_filtration (by simp))
      | inr s =>
        change tests S (system.vector (w s)) = 0
        have hle : s.val ≤ S.val.card := by
          change 3 * s.val ≤ 3 * S.val.card + (if system.HasExteriorPair S.val then 2 else 1) at hor
          split at hor <;> omega
        by_cases he : s.val = S.val.card
        · by_cases hs : system.HasExteriorPair S.val
          · apply hstrong S hs _ ((hlen s).trans_le hle)
            intro hp
            exact hn s (hp.nodup_iff.mp (Finset.nodup_toList _))
          · exact (hweak S hs).2 s he
        · apply LinearMap.mem_ker.mp
          exact hlower S s.val (by omega) (system.vector_mem_filtration (by rw [hlen]))
    | inr s =>
      apply LinearMap.mem_ker.mp
      apply hrepeatLower s
      apply system.vector_mem_filtration
      cases j with
      | inl T =>
        change 3 * T.val.card + (if system.HasExteriorPair T.val then 2 else 1) ≤ 3 * s.val at hor
        change T.val.toList.length ≤ s.val - 1
        rw [Finset.length_toList]
        split at hor <;> omega
      | inr t =>
        change 3 * t.val ≤ 3 * s.val at hor
        change (w t).length ≤ s.val - 1
        have hne' : t.val ≠ s.val := fun he => hne (congrArg Sum.inr (Subtype.ext he.symm))
        rw [hlen]
        omega
  have h := (ranked_rows_independent col row rank hd hoff).fintype_card_le_finrank
  have hcard : Fintype.card Index = system.earlierOppositeFaceTargets.card + D.card := by
    simp [Index, Targets, Extra]
  rw [hcard, system.earlierOppositeFaceTargets_card hm] at h
  exact h

#print axioms absolute_early_lower_bound_add_with_rows


/-- Repeated words that omit two coloops are killed by every earlier row in their grade. -/
theorem absolute_early_lower_bound_add_repeated_omissions
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) (D : Finset ℕ)
    (hD : ∀ s ∈ D, 2 ≤ s ∧ s ≤ Fintype.card I - 2)
    (hwords : ∀ s ∈ D, ∃ w : List I, w.length = s ∧ ¬w.Nodup ∧
      system.vector w ∉ system.filtration (s - 1) ∧
      ∃ k l : I, k ≠ l ∧ system.Coloop k ∧ system.Coloop l ∧ k ∉ w ∧ l ∉ w) :
    (2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card -
      system.absoluteActiveLabels.card) + D.card ≤
      Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) := by
  classical
  have hchoice (s : ↥D) := hwords s.val s.property
  choose w hlen hn hnew hmiss using hchoice
  apply system.absolute_early_lower_bound_add_with_rows proper hm D hD w hlen hn hnew
  intro S
  obtain ⟨row, hd, hlow, hstrong, hweak⟩ := system.exists_early_oppositeFace_row proper early hm S.property
  refine ⟨row, hd, hlow, hstrong, fun hs => ?_⟩
  obtain ⟨i, hi, hrow⟩ := hweak hs
  refine ⟨⟨i, _, hi, hrow⟩, fun s _ => ?_⟩
  obtain ⟨k, l, hkl, hk, hl, hkw, hlw⟩ := hmiss s
  rw [hrow]
  exact system.oppositeFaceRow_kills_two_missing_coloops proper hm hi
    (fun a ha => system.coloop_mem_early_target_without_exteriorPair
      (Finset.mem_filter.mp S.property).2 hm hs ha) _ hkl hk hl hkw hlw

#print axioms absolute_early_lower_bound_add_repeated_omissions

end
end Genesis.WordSystem
