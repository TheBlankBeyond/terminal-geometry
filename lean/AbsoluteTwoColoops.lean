import AbsoluteEarlyGrades
import DifferenceLowerBound
import Mathlib.Data.List.Perm.Subperm

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

local instance completeAbsoluteTwoSubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

omit [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V] in
private theorem vector_mem_omission_of_not_mem {w : List I} {k : I} (hk : k ∉ w) :
    system.vector w ∈ system.omissionSector k :=
  Submodule.subset_span ⟨w, fun _ hi he => hk (he ▸ hi), rfl⟩

theorem projectedFacet_mem_omissionLine (proper : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    {i j : I} (hne : i ≠ j) :
    (system.penultimateProjectionMap hm early j (system.facetGrade hm i) : V) ∈
      system.omissionLine i := by
  rw [facetGrade, system.penultimateProjectionMap_gradeVector]
  change (system.terminalDifferences.orthogonalProjection
    (system.action [j] (system.vector (facetLabels i).toList)) : V) ∈ _
  rw [← system.vector_append]
  apply system.terminalProjection_mem_omissionLine proper i
  apply system.vector_mem_omission_of_not_mem
  simp [facetLabels, hne]

theorem projectedFacet_offDiagonal_zero_of_not_coloop (proper : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    {i j : I} (hne : i ≠ j) (hi : ¬ system.Coloop i) :
    system.penultimateProjectionMap hm early j (system.facetGrade hm i) = 0 := by
  have h := system.projectedFacet_mem_omissionLine proper hm early hne
  have he : system.omissionDifferences i = system.terminalDifferences := not_ne_iff.mp hi
  rw [omissionLine, he] at h
  apply Subtype.ext
  exact inner_self_eq_zero.mp ((system.terminalDifferences.mem_orthogonal _).mp h.2 _ h.1)

private theorem absoluteActiveLabels_eq : system.absoluteActiveLabels = system.activeLabels := by
  classical
  ext i
  simp [absoluteActiveLabels, absoluteInactiveLabels, terminalProjection]

/-- Active facets with at most one coloop in the chosen family are independent. -/
theorem penultimateDimension_ge_of_atMostOne_coloop_subset (proper : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (B : Finset I) (hB : B ⊆ system.absoluteActiveLabels)
    (hBcoloop : ∀ i ∈ B, ∀ j ∈ B, system.Coloop i → system.Coloop j → i = j) :
    B.card ≤ system.penultimateDimension := by
  classical
  let v (i : B) := system.facetGrade hm i.val
  let G (i : B) := system.penultimateProjectionMap hm early i.val
  let side (i : B) := decide (¬ system.Coloop i.val)
  have hdiag (i : B) : G i (v i) ≠ 0 := by
    have hi := hB i.property
    rw [system.absoluteActiveLabels_eq, system.mem_activeLabels] at hi
    simpa only [G, v, system.projectedFacet_diag hm early] using hi
  have hoff (i j : B) (hne : i ≠ j) (hside : side i = false ∨ side j = true) :
      G i (v j) = 0 := by
    have hj : ¬ system.Coloop j.val := by
      rcases hside with hi | hj
      · have hi' : system.Coloop i.val := by simpa [side] using hi
        exact fun hj' => hne (Subtype.ext (hBcoloop i.val i.property j.val j.property hi' hj'))
      · simpa [side] using hj
    exact system.projectedFacet_offDiagonal_zero_of_not_coloop proper hm early
      (fun he => hne (Subtype.ext he.symm)) hj
  have h := Genesis.triangularWordFinrank v G side hdiag hoff
  simpa only [Fintype.card_coe] using h

/-- The projected value of a length-m word missing just one label is a projected facet entry. -/
theorem exists_facetProjection_eq_of_exact_omission (proper : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    {k : I} {w : List I} (hlen : w.length = Fintype.card I)
    (hw : ∀ i, i ∈ w ↔ i ≠ k) :
    ∃ j, k ≠ j ∧ system.terminalDifferences.orthogonalProjection (system.vector w) =
      system.penultimateProjectionMap hm early j (system.facetGrade hm k) := by
  let facet := (facetLabels k).toList
  have hsub : List.Subperm facet w := (Finset.nodup_toList _).subperm (by
    intro i hi
    exact (hw i).mpr (by simpa [facet, facetLabels] using hi))
  obtain ⟨w', hp, hs⟩ := List.subperm_iff.mp hsub
  obtain ⟨r, hr⟩ := hs.exists_perm_append
  have hperm := hp.symm.trans hr
  have hlength := hperm.length_eq
  rw [hlen, List.length_append, show facet.length = Fintype.card I - 1 from facetLength k] at hlength
  have hrl : r.length = 1 := by omega
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hrl
  have hj : k ≠ j := by
    intro he
    exact ((hw j).mp (hperm.mem_iff.mpr (by simp))) he.symm
  refine ⟨j, hj, ?_⟩
  have hpw : Proper w := ⟨k, fun h => ((hw k).mp h) rfl⟩
  rw [system.proper_vector_eq proper hperm hpw, facetGrade, system.penultimateProjectionMap_gradeVector]
  rw [system.vector_append]
  rfl

private theorem oppositeFaceRow_zero_of_omission_without_projectedFacet
    (proper : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (early : system.AgreeThrough (2 * Fintype.card I - 1)) {i k : I} {S T : Finset I}
    (hi : i ∉ S) (hcard : S.card = T.card) (hk : S \ T = {k})
    (hoff : ∀ j, k ≠ j → system.penultimateProjectionMap hm early j (system.facetGrade hm k) = 0)
    (η : system.terminalDifferences) :
    system.oppositeFaceRow i S η (system.vector T.toList) = 0 := by
  let w := T.toList ++ (oppositeFaceSuffix i S ++ [i])
  have hlen : w.length = Fintype.card I := by
    have h := oppositeFaceSuffix_length_add hi
    rw [show w = T.toList ++ (oppositeFaceSuffix i S ++ [i]) from rfl, List.length_append]
    rw [Finset.length_toList, ← hcard, add_comm]
    exact h
  have hw (j : I) : j ∈ w ↔ j ≠ k := by
    have hmiss : j ∉ w ↔ j ∈ S \ T := by
      by_cases hji : j = i
      · subst j
        simp [w, hi]
      · by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;>
          simp [w, oppositeFaceSuffix, hji, hS, hT]
    rw [hk, Finset.mem_singleton] at hmiss
    exact not_iff_not.mp (hmiss.trans (not_not.symm))
  obtain ⟨j, hkj, hj⟩ := system.exists_facetProjection_eq_of_exact_omission proper hm early hlen hw
  rw [system.oppositeFaceRow_vector]
  change @inner 𝕜 system.terminalDifferences _ η
    (system.terminalDifferences.orthogonalProjection (system.vector w)) = 0
  rw [hj, hoff j hkj, inner_zero_right]

private theorem oppositeFaceTargets_card_le_filtration_of_one_possible_omission
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) (k : I)
    (hcoloop : ∀ i, system.Coloop i → i ≠ k → ∀ j, i ≠ j →
      system.penultimateProjectionMap hm early j (system.facetGrade hm i) = 0) :
    system.oppositeFaceTargets.card ≤ Module.finrank 𝕜 (system.filtration (Fintype.card I - 1)) := by
  classical
  let Targets := ↥system.oppositeFaceTargets
  let H := system.filtration (Fintype.card I - 1)
  have hactive (S : Targets) := system.active_outside_of_mem_oppositeFaceTargets S.property
  choose pick hpick hnz using hactive
  have hcard (S : Targets) : S.val.card ≤ Fintype.card I - 1 := by
    have hsub : S.val ⊆ Finset.univ.erase (pick S) := fun j hj =>
      Finset.mem_erase.mpr ⟨fun h => hpick S (h ▸ hj), Finset.mem_univ j⟩
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  let col (S : Targets) : H := ⟨system.vector S.val.toList, system.vector_mem_filtration
    (by simpa using hcard S)⟩
  let η (S : Targets) := system.terminalDifferences.orthogonalProjection (system.terminal (pick S))
  let row (S : Targets) : H →ₗ[𝕜] 𝕜 :=
    (system.oppositeFaceRow (pick S) S.val (η S)).domRestrict H
  let rank (S : Targets) : ℕ := 2 * S.val.card + if k ∈ S.val then 0 else 1
  have hdiag (S : Targets) : row S (col S) ≠ 0 := by
    change system.oppositeFaceRow (pick S) S.val (η S) (system.vector S.val.toList) ≠ 0
    rw [system.oppositeFaceRow_diag proper (hpick S)]
    exact fun hz => hnz S (inner_self_eq_zero.mp hz)
  have hoff (S T : Targets) (hne : S ≠ T) (hord : rank T ≤ rank S) :
      row S (col T) = 0 := by
    change system.oppositeFaceRow (pick S) S.val (η S) (system.vector T.val.toList) = 0
    have hle : T.val.card ≤ S.val.card := by
      change 2 * T.val.card + (if k ∈ T.val then 0 else 1) ≤
        2 * S.val.card + (if k ∈ S.val then 0 else 1) at hord
      split at hord <;> split at hord <;> omega
    by_cases heq : S.val.card = T.val.card
    · by_cases hz : system.oppositeFaceRow (pick S) S.val (η S) (system.vector T.val.toList) = 0
      · exact hz
      · obtain ⟨j, hj, hc⟩ := system.oppositeFaceRow_nonzero_off proper hm (hpick S)
          heq (fun e => hne (Subtype.ext e)) (η S) hz
        have hjk : j = k := by
          by_contra hn
          exact hz (system.oppositeFaceRow_zero_of_omission_without_projectedFacet
            proper hm early (hpick S) heq hj (hcoloop j hc hn) (η S))
        have hk : k ∈ S.val \ T.val := by
          rw [hj, hjk]
          simp
        have hs := (Finset.mem_sdiff.mp hk).1
        have ht := (Finset.mem_sdiff.mp hk).2
        simp [rank, hs, ht, heq] at hord
    · apply system.oppositeFaceRow_kills_lower early (hpick S) (η S)
      · apply system.vector_mem_filtration
        rw [Finset.length_toList]
        omega
      · omega
  have h := (ranked_rows_independent col row rank hdiag hoff).fintype_card_le_finrank
  simpa [Targets, H] using h


private theorem absolute_lower_bound_of_one_possible_omission
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) (k : I)
    (hcoloop : ∀ i, system.Coloop i → i ≠ k → ∀ j, i ≠ j →
      system.penultimateProjectionMap hm early j (system.facetGrade hm i) = 0) :
    2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card + system.terminalRank ≤
      system.reachableDimension := by
  let H := system.filtration (Fintype.card I - 1)
  let E := system.terminalDifferences
  have horth : Disjoint H E := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    exact inner_self_eq_zero.mp (system.terminalDifferences_orthogonal early (by omega) hx hy)
  have hsup : H ⊔ E ≤ system.reachable :=
    sup_le (system.filtration_le_reachable _) system.terminalDifferences_le_reachable
  have hrank := Submodule.finrank_mono hsup
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H E
  rw [horth.eq_bot, finrank_bot, add_zero] at hsum
  have hH := system.oppositeFaceTargets_card_le_filtration_of_one_possible_omission proper early hm k hcoloop
  rw [system.oppositeFaceTargets_card] at hH
  change _ + Module.finrank 𝕜 E ≤ Module.finrank 𝕜 system.reachable
  exact ((Nat.add_le_add_right hH _).trans_eq hsum.symm).trans hrank

omit [Module.Finite 𝕜 V] in
private theorem eq_zero_of_mem_two_omissionLines (hm : 3 ≤ Fintype.card I)
    {k l : I} (hkl : k ≠ l) {x : V}
    (hk : x ∈ system.omissionLine k) (hl : x ∈ system.omissionLine l) : x = 0 := by
  have hcard : 0 < ((Finset.univ : Finset I) \ ({k, l} : Finset I)).card := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hkl]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
  have hbkl : b ≠ k ∧ b ≠ l := by simpa using (Finset.mem_sdiff.mp hb).2
  have hbase (i : I) : @inner 𝕜 V _ (system.terminal i - system.terminal b) x = 0 := by
    by_cases hi : i = k
    · exact ((system.omissionDifferences l).mem_orthogonal _).mp hl.2 _
        (Submodule.subset_span ⟨i, b, hi.trans_ne hkl, hbkl.2, rfl⟩)
    · exact ((system.omissionDifferences k).mem_orthogonal _).mp hk.2 _
        (Submodule.subset_span ⟨i, b, hi, hbkl.1, rfl⟩)
  have hx : x ∈ system.terminalDifferences := hk.1
  change x ∈ Submodule.span 𝕜 _ at hx
  have hz := Submodule.span_induction (p := fun y _ => @inner 𝕜 V _ y x = 0)
    ?_ (inner_zero_left _) ?_ ?_ hx
  · exact inner_self_eq_zero.mp hz
  · rintro _ ⟨i, j, rfl⟩
    rw [← sub_sub_sub_cancel_right (system.terminal i) (system.terminal j) (system.terminal b),
      inner_sub_left, hbase i, hbase j, sub_self]
  · intro u v _ _ hu hv
    simp [inner_add_left, hu, hv]
  · intro c u _ hu
    simp [inner_smul_left, hu]

private theorem weak_degree_two_eq_pair (hm : 3 ≤ Fintype.card I) {k l : I}
    (hkl : k ≠ l) (hk : system.Coloop k) (hl : system.Coloop l)
    {S : Finset I} (hS : S ∈ system.earlierOppositeFaceTargets) (hdeg : S.card = 2)
    (hweak : ¬ system.HasExteriorPair S) : S = {k, l} := by
  have hmem (x : I) (hx : system.Coloop x) : x ∈ S :=
    system.coloop_mem_early_target_without_exteriorPair (Finset.mem_filter.mp hS).2 hm hweak hx
  apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_pair hkl, hdeg]) |>.symm
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact hmem _ hk
  · exact hmem _ hl

private theorem exists_two_coloop_order (hm : 3 ≤ Fintype.card I) {k l : I}
    (hkl : k ≠ l) (hk : system.Coloop k) (hl : system.Coloop l)
    (hcases : ∀ i, system.Coloop i → i = k ∨ i = l) :
    ∃ k l : I, k ≠ l ∧ system.Coloop k ∧ system.Coloop l ∧
      (∀ i, system.Coloop i → i = k ∨ i = l) ∧
      ∀ S ∈ system.earlierOppositeFaceTargets, S.card = 2 → ¬ system.HasExteriorPair S →
        ∀ i, i ∉ S → (system.terminalProjection i : V) ∉ system.omissionLine l := by
  classical
  by_cases hex : ∃ S ∈ system.earlierOppositeFaceTargets, S.card = 2 ∧ ¬ system.HasExteriorPair S
  · obtain ⟨S, hS, hdeg, hweak⟩ := hex
    obtain ⟨b, hb, hactive⟩ := system.active_outside_of_mem_oppositeFaceTargets (Finset.mem_filter.mp hS).1
    have hpair := system.weak_degree_two_eq_pair hm hkl hk hl hS hdeg hweak
    have hnonzero : (system.terminalProjection b : V) ≠ 0 :=
      fun h => hactive (Subtype.ext h)
    have heq {T : Finset I} (hT : T ∈ system.earlierOppositeFaceTargets) (hdegT : T.card = 2)
        (hweakT : ¬ system.HasExteriorPair T) {i : I} (hi : i ∉ T) :
        system.terminalProjection i = system.terminalProjection b := by
      have hTS : T = S := (system.weak_degree_two_eq_pair hm hkl hk hl hT hdegT hweakT).trans hpair.symm
      have ht : system.terminal i = system.terminal b := by
        by_contra hn
        exact hweak ⟨i, b, hTS ▸ hi, hb, hn⟩
      exact (system.terminalProjection_eq_iff).mpr ht
    by_cases hline : (system.terminalProjection b : V) ∈ system.omissionLine l
    · have hother : (system.terminalProjection b : V) ∉ system.omissionLine k :=
        fun h => hnonzero (system.eq_zero_of_mem_two_omissionLines hm hkl h hline)
      refine ⟨l, k, hkl.symm, hl, hk, fun i hi => (hcases i hi).symm, ?_⟩
      intro T hT hdegT hweakT i hi
      rwa [heq hT hdegT hweakT hi]
    · refine ⟨k, l, hkl, hk, hl, hcases, ?_⟩
      intro T hT hdegT hweakT i hi
      rwa [heq hT hdegT hweakT hi]
  · refine ⟨k, l, hkl, hk, hl, hcases, ?_⟩
    intro S hS hdeg hweak i _
    exact (hex ⟨S, hS, hdeg, hweak⟩).elim

private theorem exists_avoid_one_coloop_row
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) {S : Finset I} (hS : S ∈ system.earlierOppositeFaceTargets)
    (hweak : ¬ system.HasExteriorPair S) {l : I} (hl : system.Coloop l)
    (houtside : ∀ i, i ∉ S → (system.terminalProjection i : V) ∉ system.omissionLine l) :
    ∃ (i : I) (η : system.terminalDifferences), i ∉ S ∧
      system.oppositeFaceRow i S η (system.vector S.toList) ≠ 0 ∧
      (∀ n < S.card, system.filtration n ≤ LinearMap.ker (system.oppositeFaceRow i S η)) ∧
      ∀ w : List I, l ∉ w → system.oppositeFaceRow i S η (system.vector w) = 0 := by
  let E := system.terminalDifferences
  let L := (system.omissionLine l).comap E.subtype
  obtain ⟨i, hi, _⟩ := system.active_outside_of_mem_oppositeFaceTargets (Finset.mem_filter.mp hS).1
  let f : E := system.terminalProjection i
  let p := L.orthogonalProjection f
  let η := f - (p : E)
  have hη := L.sub_orthogonalProjection_mem_orthogonal f
  have hηne : η ≠ 0 := by
    intro hz
    have h : f ∈ L := sub_eq_zero.mp hz ▸ p.property
    exact houtside i hi h
  have hkill (u : E) (hu : u ∈ L) : @inner 𝕜 E _ η u = 0 :=
    inner_eq_zero_symm.mp ((L.mem_orthogonal _).mp hη _ hu)
  refine ⟨i, η, hi, ?_, ?_, ?_⟩
  · rw [system.oppositeFaceRow_diag proper hi]
    change @inner 𝕜 E _ η f ≠ 0
    have hf : f = η + (p : E) := (sub_add_cancel f (p : E)).symm
    rw [hf, inner_add_right, hkill _ p.property, add_zero]
    exact fun hz => hηne (inner_self_eq_zero.mp hz)
  · intro n hn x hx
    exact LinearMap.mem_ker.mpr (system.oppositeFaceRow_kills_lower early hi η
      (system.filtration_mono (by omega) hx) (by omega))
  · intro w hw
    have hlS := system.coloop_mem_early_target_without_exteriorPair
      (Finset.mem_filter.mp hS).2 hm hweak hl
    have hli : l ≠ i := fun he => hi (he ▸ hlS)
    rw [system.oppositeFaceRow_vector]
    apply hkill
    apply system.terminalProjection_mem_omissionLine proper l
    apply system.vector_mem_omission_of_not_mem
    simp [List.mem_append, oppositeFaceSuffix, hw, hlS, hli]

private theorem absolute_early_add_one_if_detected_omitting
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) (hm₄ : 4 ≤ Fintype.card I) {l j : I} (hl : system.Coloop l)
    (hlj : l ≠ j)
    (hprojected : system.penultimateProjectionMap hm early j (system.facetGrade hm l) ≠ 0)
    (houtside : ∀ S ∈ system.earlierOppositeFaceTargets, S.card = 2 → ¬ system.HasExteriorPair S →
        ∀ i, i ∉ S → (system.terminalProjection i : V) ∉ system.omissionLine l) :
    2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card - system.absoluteActiveLabels.card + 1 ≤
      Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) := by
  classical
  obtain ⟨w, hlength, hcount, hrepeat, hnew⟩ :=
    system.exists_repeated_word_outside_filtration_of_offDiagonal hm proper early hlj
      (by rw [facetLength]; omega) hprojected 2 (by omega) (by omega)
  have hw : l ∉ w := by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlength
    have ha : a = j := by
      by_contra h
      simp [List.count_cons, Ne.symm h] at hcount
      split at hcount <;> omega
    have hb : b = j := by
      by_contra h
      simp [List.count_cons, ha, Ne.symm h] at hcount
    simp [ha, hb, hlj]
  let D : Finset ℕ := {2}
  have hD (s : ↥D) : s.val = 2 := Finset.mem_singleton.mp s.property
  have hbound := system.absolute_early_lower_bound_add_with_rows proper hm D
    (fun s hs => by have he : s = 2 := Finset.mem_singleton.mp hs; omega)
    (fun _ => w) (fun s => hlength.trans (hD s).symm) (fun _ => hrepeat)
    (fun s => by rw [hD s]; exact hnew)
  rw [show D.card = 1 by simp [D]] at hbound
  apply hbound
  intro S
  obtain ⟨row, hd, hlow, hstrong, hweak⟩ := system.exists_early_oppositeFace_row proper early hm S.property
  by_cases ht : ¬ system.HasExteriorPair S.val ∧ S.val.card = 2
  · obtain ⟨i, η, hi, hdiag, hLower, hKill⟩ := system.exists_avoid_one_coloop_row proper early hm
      S.property ht.1 hl (houtside S.val S.property ht.2 ht.1)
    exact ⟨_, hdiag, hLower, fun h => (ht.1 h).elim,
      fun _ => ⟨⟨i, η, hi, rfl⟩, fun _ _ => hKill w hw⟩⟩
  · refine ⟨row, hd, hlow, hstrong, fun h => ?_⟩
    obtain ⟨i, hi, hr⟩ := hweak h
    exact ⟨⟨i, _, hi, hr⟩, fun s hs => (ht ⟨h, hs.symm.trans (hD s)⟩).elim⟩

/-- With two coloops, either one omission is silent, or a repeated square supplies
one extra direction in addition to the active facets with one coloop removed. -/
theorem absolute_lower_bound_of_two_coloops_at_least_four
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) (hm₄ : 4 ≤ Fintype.card I)
    {k l : I} (hk : system.Coloop k) (hl : system.Coloop l) (hkl : k ≠ l)
    (hcases : ∀ i, system.Coloop i → i = k ∨ i = l) :
    2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card + system.terminalRank ≤
      system.reachableDimension := by
  classical
  obtain ⟨k, l, hkl, hk, hl, hcases, houtside⟩ := system.exists_two_coloop_order hm hkl hk hl hcases
  by_cases hoff : ∀ j, l ≠ j → system.penultimateProjectionMap hm early j (system.facetGrade hm l) = 0
  · apply system.absolute_lower_bound_of_one_possible_omission proper early hm k
    intro i hi hik
    have hil := (hcases i hi).resolve_left hik
    simpa [hil] using hoff
  · obtain ⟨j, hj⟩ := Classical.not_forall.mp hoff
    obtain ⟨hlj, hprojected⟩ := Classical.not_imp.mp hj
    have hextra := system.absolute_early_add_one_if_detected_omitting proper early hm hm₄ hl
      hlj hprojected houtside
    let B := system.absoluteActiveLabels.erase l
    have hB : B ⊆ system.absoluteActiveLabels := Finset.erase_subset _ _
    have htop := system.penultimateDimension_ge_of_atMostOne_coloop_subset proper hm early B hB (by
      intro i hi j hj hci hcj
      have hi' := (hcases i hci).resolve_right (Finset.mem_erase.mp hi).1
      have hj' := (hcases j hcj).resolve_right (Finset.mem_erase.mp hj).1
      exact hi'.trans hj'.symm)
    have hcard : system.absoluteActiveLabels.card ≤ B.card + 1 := by
      by_cases h : l ∈ system.absoluteActiveLabels
      · exact (Finset.card_erase_add_one h).ge
      · rw [show B = system.absoluteActiveLabels from Finset.erase_eq_of_not_mem h]
        omega
    have htot := system.absoluteEarly_add_active hm
    rw [system.oppositeFaceTargets_card, system.earlierOppositeFaceTargets_card hm] at htot
    have hreach := system.early_penultimate_terminal_finrank_le_reachable hm early
    omega

#print axioms absolute_lower_bound_of_two_coloops_at_least_four


/-- When there is at most one coloop, every off-diagonal opposite-face entry
must omit that label. -/
theorem absolute_lower_bound_of_atMostOne_coloop
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I)
    (hcoloop : ∀ i j, system.Coloop i → system.Coloop j → i = j) :
    2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card + system.terminalRank ≤
      system.reachableDimension := by
  classical
  by_cases h : ∃ k, system.Coloop k
  · obtain ⟨k, hk⟩ := h
    exact system.absolute_lower_bound_of_one_possible_omission proper early hm k
      (fun i hi hn => (hn (hcoloop i k hi hk)).elim)
  · obtain ⟨k⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    exact system.absolute_lower_bound_of_one_possible_omission proper early hm k
      (fun i hi _ => (h ⟨i, hi⟩).elim)

#print axioms absolute_lower_bound_of_atMostOne_coloop

end
end Genesis.WordSystem
