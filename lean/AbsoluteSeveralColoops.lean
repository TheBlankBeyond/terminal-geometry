import DifferenceLowerBound
import DifferenceTests
import PenultimateLayer
import AbsoluteEarlyGrades
import PenultimateCoordinates
import ZeroRankLower

namespace Genesis.WordSystem

noncomputable section

open scoped BigOperators

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

local instance completeAbsoluteSeveralSubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

def absoluteColoops : Finset I := by
  classical
  exact Finset.univ.filter system.Coloop

def absoluteNoncoloops : Finset I := system.absoluteColoopsᶜ

omit [Module.Finite 𝕜 V] in
theorem mem_absoluteColoops {i : I} :
    i ∈ system.absoluteColoops ↔ system.Coloop i := by
  classical
  simp [absoluteColoops]

omit [Module.Finite 𝕜 V] in
theorem mem_absoluteNoncoloops {i : I} :
    i ∈ system.absoluteNoncoloops ↔ ¬ system.Coloop i := by
  rw [absoluteNoncoloops, Finset.mem_compl, system.mem_absoluteColoops]

omit [Module.Finite 𝕜 V] in
theorem absoluteColoop_noncoloop_card :
    system.absoluteColoops.card + system.absoluteNoncoloops.card = Fintype.card I := by
  have h := Finset.card_compl system.absoluteColoops
  have hle := Finset.card_le_univ system.absoluteColoops
  change system.absoluteNoncoloops.card = _ at h
  omega

/-- Put the repeated pair first, then all available noncoloops. Every intermediate
prefix through degree n+1 still omits at least two coloops. -/
theorem exists_repeated_prefixes_omitting_two_coloops
    (hm : 3 ≤ Fintype.card I) (proper : system.AgreeOnProper)
    (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hc₃ : 3 ≤ system.absoluteColoops.card)
    {i j : I} (hij : i ≠ j) (hci : system.Coloop i)
    (hlen : (facetLabels i).toList.length ≤ Fintype.card I - 2 + 1)
    (hnonzero : system.penultimateProjectionMap hm early j
      (system.gradeVector (Fintype.card I - 2) (facetLabels i).toList hlen) ≠ 0)
    (s : ℕ) (hs₂ : 2 ≤ s) (hsn : s ≤ system.absoluteNoncoloops.card + 1) :
    ∃ w : List I, w.length = s ∧ ¬w.Nodup ∧ system.vector w ∉ system.filtration (s - 1) ∧
      ∃ k l : I, k ≠ l ∧ system.Coloop k ∧ system.Coloop l ∧ k ∉ w ∧ l ∉ w := by
  classical
  let facet := (facetLabels i).toList
  let completed := facet ++ [j]
  let base := (Finset.univ.erase i).erase j
  let n := system.absoluteNoncoloops.erase j
  let c := base \ n
  let reordered := j :: j :: (n.toList ++ c.toList)
  have hsub : n ⊆ base := by
    intro k hk
    obtain ⟨hkj, hn⟩ := Finset.mem_erase.mp hk
    have hki : k ≠ i := fun he => (system.mem_absoluteNoncoloops.mp hn) (he ▸ hci)
    exact Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
  have htail (k : I) : k ∈ n.toList ++ c.toList ↔ k ≠ i ∧ k ≠ j := by
    simp only [List.mem_append, Finset.mem_toList, c, Finset.mem_sdiff]
    constructor
    · rintro (hn | hb)
      · have hh := hsub hn
        simpa [base, and_comm] using hh
      · simpa [base, and_comm] using hb.1
    · intro h
      have hb : k ∈ base := by simp [base, h.1, h.2]
      by_cases hh : k ∈ n
      · exact Or.inl hh
      · exact Or.inr ⟨hb, hh⟩
  have hfacet : facet.Perm (j :: (n.toList ++ c.toList)) := by
    have hnodup : (j :: (n.toList ++ c.toList)).Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun hj => (htail j).mp hj |>.2 rfl,
        Finset.nodup_toList _, Finset.nodup_toList _, List.disjoint_left.mpr ?_⟩
      intro k hk hcontra
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hcontra)).2 (Finset.mem_toList.mp hk)
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnodup).mpr ?_
    intro k
    by_cases he : k = j
    · simp [facet, facetLabels, he, Ne.symm hij]
    · simp [facet, facetLabels, List.mem_cons, htail, he]
  have hperm : completed.Perm reordered :=
    List.perm_append_comm.trans (hfacet.cons j)
  have hproper : Proper completed := ⟨i, by simp [completed, facet, facetLabels, List.mem_append, hij]⟩
  have hv := system.proper_vector_eq proper hperm hproper
  have hlenReordered : reordered.length = Fintype.card I := by
    rw [← hperm.length_eq]
    simpa [completed, facet, facetLabels, Finset.length_toList] using
      Finset.card_erase_add_one (Finset.mem_univ i)
  have hsBound : s ≤ Fintype.card I - 2 := by
    have := system.absoluteColoop_noncoloop_card
    omega
  let word := reordered.take s
  have hwordLen : word.length = s := by
    rw [List.length_take, min_eq_left (by omega : s ≤ reordered.length)]
  have hword : word = j :: j :: n.toList.take (s - 2) := by
    have he : s = (s - 2) + 1 + 1 := by omega
    have hn : s - 2 ≤ n.toList.length := by
      have h := Finset.pred_card_le_card_erase (s := system.absoluteNoncoloops) (a := j)
      simp only [Finset.length_toList, n]
      omega
    change reordered.take s = _
    conv_lhs => rw [he]
    change j :: j :: (n.toList ++ c.toList).take (s - 2) = _
    rw [List.take_append_of_le_length hn]
  have hn : ¬word.Nodup := by simp [hword, List.nodup_cons]
  refine ⟨word, hwordLen, hn, ?_, ?_⟩
  · intro hprev
    have hmem := system.action_mem_add_filtration (reordered.drop s) hprev
    rw [← system.vector_append, List.take_append_drop] at hmem
    have hd : (s - 1) + (reordered.drop s).length = Fintype.card I - 1 := by
      rw [List.length_drop, hlenReordered]
      omega
    rw [hd] at hmem
    apply hnonzero
    rw [system.penultimateProjectionMap_gradeVector]
    change system.terminalDifferences.orthogonalProjection (system.action [j] (system.vector facet)) = 0
    rw [← system.vector_append, hv]
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_orthogonalProjection]
    exact (system.terminalDifferences.mem_orthogonal' _).mpr fun y hy =>
      system.terminalDifferences_orthogonal early (by omega) hmem hy
  · let C := system.absoluteColoops.erase j
    have hCard : 1 < C.card := by
      have h := Finset.pred_card_le_card_erase (s := system.absoluteColoops) (a := j)
      change 1 < (system.absoluteColoops.erase j).card
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    obtain ⟨l, hl, hlk⟩ := Finset.exists_ne_of_one_lt_card hCard k
    have hm' (a : I) (ha : a ∈ C) : system.Coloop a ∧ a ∉ word := by
      obtain ⟨haj, hco⟩ := Finset.mem_erase.mp ha
      have hc' := system.mem_absoluteColoops.mp hco
      refine ⟨hc', ?_⟩
      rw [hword]
      simp only [List.mem_cons, haj, false_or]
      intro hw
      have hn' : a ∈ n := Finset.mem_toList.mp (List.mem_of_mem_take hw)
      exact (system.mem_absoluteNoncoloops.mp (Finset.mem_erase.mp hn').2) hc'
    exact ⟨k, l, Ne.symm hlk, (hm' k hk).1, (hm' l hl).1, (hm' k hk).2, (hm' l hl).2⟩

theorem absoluteColoops_card_le_rank {b : I} (hb : ¬ system.Coloop b) :
    system.absoluteColoops.card ≤ system.terminalRank := by
  have he : Nat.card ↥system.absoluteColoops = Nat.card {i : I // system.Coloop i} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => system.mem_absoluteColoops))
  have hh := system.coloop_count_le_terminalRank b hb
  rw [← he, Nat.card_eq_fintype_card, Fintype.card_coe] at hh
  exact hh

theorem absoluteActiveLabels_card_le_penultimate_of_offDiagonal_zero
    (hm : 3 ≤ Fintype.card I) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hoff : ∀ i j, i ≠ j → system.penultimateProjectionMap hm early j (system.facetGrade hm i) = 0) :
    system.absoluteActiveLabels.card ≤ system.penultimateDimension := by
  let v (i : system.absoluteActiveLabels) := system.facetGrade hm i.val
  let G (i : system.absoluteActiveLabels) := system.penultimateProjectionMap hm early i.val
  have hd (i : system.absoluteActiveLabels) : G i (v i) ≠ 0 := by
    change system.penultimateProjectionMap hm early i.val (system.facetGrade hm i.val) ≠ 0
    rw [system.projectedFacet_diag]
    exact fun hz => (Finset.mem_sdiff.mp i.property).2 (by
      classical
      change system.terminalDifferences.orthogonalProjection (system.terminal i.val) = 0 at hz
      unfold absoluteInactiveLabels
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
  have h := triangularWordFinrank v G (fun _ => false) hd
    (fun i j hij _ => hoff j.val i.val (fun hji => hij (Subtype.ext hji.symm)))
  simpa only [Fintype.card_coe] using h

theorem coloop_of_projected_facet_offDiagonal_ne_zero
    (proper : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (early : system.AgreeThrough (2 * Fintype.card I - 1))
    {i j : I} (hij : i ≠ j)
    (hn : system.penultimateProjectionMap hm early j (system.facetGrade hm i) ≠ 0) :
    system.Coloop i := by
  let w := (facetLabels i).toList ++ [j]
  have hnonzero : system.terminalDifferences.orthogonalProjection (system.vector w) ≠ 0 := by
    intro hz
    apply hn
    rw [facetGrade, system.penultimateProjectionMap_gradeVector]
    change system.terminalDifferences.orthogonalProjection
      (system.action [j] (system.vector (facetLabels i).toList)) = 0
    rw [← system.vector_append]
    exact hz
  have hsector : system.vector w ∈ system.omissionSector i := by
    apply Submodule.subset_span
    refine ⟨w, ?_, rfl⟩
    intro k hk
    change k ≠ i
    rintro rfl
    simp [w, facetLabels, List.mem_append, hij] at hk
  intro h
  have hv := system.terminalProjection_mem_omissionLine proper i hsector
  change system.omissionDifferences i = system.terminalDifferences at h
  unfold omissionLine at hv
  rw [h] at hv
  have hi := ((system.terminalDifferences.mem_orthogonal _).mp hv.2) _ hv.1
  exact hnonzero (Subtype.ext (inner_self_eq_zero.mp hi))

/-- Complete absolute lower bound in the branch with at least three coloops and a noncoloop. -/
theorem absolute_lower_bound_of_several_coloops_with_noncoloop
    (proper : system.AgreeOnProper) (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 3 ≤ Fintype.card I) (hc₃ : 3 ≤ system.absoluteColoops.card)
    (b : I) (hb : ¬ system.Coloop b) :
    2 ^ Fintype.card I - 2 ^ system.absoluteInactiveLabels.card + system.terminalRank ≤
      system.reachableDimension := by
  let m := Fintype.card I
  let n := system.absoluteNoncoloops.card
  let a := system.absoluteActiveLabels.card
  let U := system.earlierOppositeFaceTargets.card
  let d := system.penultimateDimension
  let e := Module.finrank 𝕜 (system.filtration (m - 2))
  have htot := system.absoluteEarly_add_active hm
  rw [system.oppositeFaceTargets_card] at htot
  change U + a = 2 ^ m - 2 ^ system.absoluteInactiveLabels.card at htot
  have hreach := system.early_penultimate_terminal_finrank_le_reachable hm early
  change e + d + system.terminalRank ≤ system.reachableDimension at hreach
  suffices hh : U + a ≤ e + d by
    rw [← htot]
    exact (Nat.add_le_add_right hh _).trans hreach
  by_cases hoff : ∀ i j, i ≠ j →
      system.penultimateProjectionMap hm early j (system.facetGrade hm i) = 0
  · exact Nat.add_le_add (system.earlierOppositeFaceTargets_card_le_filtration proper early hm)
      (system.absoluteActiveLabels_card_le_penultimate_of_offDiagonal_zero hm early hoff)
  · push_neg at hoff
    obtain ⟨i, j, hij, hne⟩ := hoff
    have hi := system.coloop_of_projected_facet_offDiagonal_ne_zero proper hm early hij hne
    let D := Finset.Icc 2 (n + 1)
    have hD (s : ℕ) (hs : s ∈ D) : 2 ≤ s ∧ s ≤ m - 2 := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
      have hsum := system.absoluteColoop_noncoloop_card
      change system.absoluteColoops.card + n = m at hsum
      exact ⟨hl, by omega⟩
    have hExtra := system.absolute_early_lower_bound_add_repeated_omissions proper early hm D hD
      (fun s hs => system.exists_repeated_prefixes_omitting_two_coloops hm proper early hc₃
        hij hi (by rw [facetLength i]; omega) hne s (Finset.mem_Icc.mp hs).1
        (Finset.mem_Icc.mp hs).2)
    have hcount : D.card = n := by rw [Nat.card_Icc]; omega
    rw [← system.earlierOppositeFaceTargets_card hm, hcount] at hExtra
    change U + n ≤ e at hExtra
    have hRank := system.absoluteColoops_card_le_rank hb
    have hDim := system.penultimateLayer_quotient proper hm early
    change system.terminalRank ≤ d at hDim
    have hsum := system.absoluteColoop_noncoloop_card
    change system.absoluteColoops.card + n = m at hsum
    have ha : a ≤ m := Finset.card_le_univ _
    omega

#print axioms absolute_lower_bound_of_several_coloops_with_noncoloop

#print axioms absoluteActiveLabels_card_le_penultimate_of_offDiagonal_zero
#print axioms coloop_of_projected_facet_offDiagonal_ne_zero

#print axioms exists_repeated_prefixes_omitting_two_coloops

end
end Genesis.WordSystem
