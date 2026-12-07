import DifferenceTests
import DifferenceEarlyGrades

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

local instance completeDifferenceRepeatedSubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

/-- A nonzero off-diagonal facet projection forces a repeated-letter vector in every
intermediate grade from degree two through the antepenultimate degree. -/
theorem exists_repeated_word_outside_filtration_of_offDiagonal
    (hm : 3 ≤ Fintype.card I) (proper : system.AgreeOnProper)
    (early : system.AgreeThrough (2 * Fintype.card I - 1))
    {i j : I} (hij : i ≠ j)
    (hlen : (facetLabels i).toList.length ≤ Fintype.card I - 2 + 1)
    (hnonzero : system.penultimateProjectionMap hm early j
      (system.gradeVector (Fintype.card I - 2) (facetLabels i).toList hlen) ≠ 0)
    (s : ℕ) (hs₂ : 2 ≤ s) (hsm : s ≤ Fintype.card I - 2) :
    ∃ word : List I, word.length = s ∧ 2 ≤ word.count j ∧ ¬word.Nodup ∧
      system.vector word ∉ system.filtration (s - 1) := by
  classical
  let facet := (facetLabels i).toList
  have hj : j ∈ facet := by simp [facet, facetLabels, Ne.symm hij]
  have hlength : facet.length + 1 = Fintype.card I := by
    simpa [facet, facetLabels, Finset.length_toList] using
      Finset.card_erase_add_one (Finset.mem_univ i)
  let completed := facet ++ [j]
  let rest := facet.erase j
  let reordered := j :: j :: rest
  have hperm : completed.Perm reordered :=
    List.perm_append_comm.trans ((List.perm_cons_erase hj).cons j)
  have hp : Proper completed := by
    refine ⟨i, ?_⟩
    simp [completed, facet, facetLabels, List.mem_append, hij]
  have hv := system.proper_vector_eq proper hperm hp
  have hreordered : reordered.length = Fintype.card I := by
    rw [← hperm.length_eq]
    simpa [completed] using hlength
  let word := reordered.take s
  have hwordLen : word.length = s := by
    rw [List.length_take, min_eq_left (by omega : s ≤ reordered.length)]
  have hword : word = j :: j :: rest.take (s - 2) := by
    have he : s = (s - 2) + 1 + 1 := by omega
    change reordered.take s = _
    conv_lhs => rw [he]
    rfl
  have hcount : 2 ≤ word.count j := by
    rw [hword]
    simp only [List.count_cons_self]
    omega
  have hn : ¬word.Nodup := by
    intro hd
    have h := (List.nodup_iff_count_le_one.mp hd) j
    omega
  refine ⟨word, hwordLen, hcount, hn, ?_⟩
  intro hprev
  have hmem := system.action_mem_add_filtration (reordered.drop s) hprev
  rw [← system.vector_append, List.take_append_drop] at hmem
  have hdeg : (s - 1) + (reordered.drop s).length = Fintype.card I - 1 := by
    rw [List.length_drop, hreordered]
    omega
  rw [hdeg] at hmem
  apply hnonzero
  rw [system.penultimateProjectionMap_gradeVector]
  change system.terminalDifferences.orthogonalProjection (system.action [j] (system.vector facet)) = 0
  rw [← system.vector_append, hv]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_orthogonalProjection]
  apply (system.terminalDifferences.mem_orthogonal' _).mpr
  intro y hy
  exact system.terminalDifferences_orthogonal early (by omega) hmem hy

#print axioms exists_repeated_word_outside_filtration_of_offDiagonal

end
end Genesis.WordSystem

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

omit [Module.Finite 𝕜 V] in
theorem terminalDifferences_le_reachable :
    system.terminalDifferences ≤ system.reachable := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, j, rfl⟩
  exact Submodule.sub_mem _ (system.vector_mem_reachable (terminalWord i))
    (system.vector_mem_reachable (terminalWord j))

theorem early_penultimate_terminal_finrank_le_reachable (hm : 3 ≤ Fintype.card I)
    (hearly : system.AgreeThrough (2 * Fintype.card I - 1)) :
    Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) +
        system.penultimateDimension + system.terminalRank ≤ system.reachableDimension := by
  let H := system.filtration (Fintype.card I - 1)
  let E := system.terminalDifferences
  have hd : Disjoint H E := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    exact inner_self_eq_zero.mp
      (system.terminalDifferences_orthogonal hearly (by omega) hx hy)
  have hu : H ⊔ E ≤ system.reachable :=
    sup_le (system.filtration_le_reachable _) system.terminalDifferences_le_reachable
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H E
  rw [hd.eq_bot, finrank_bot, add_zero] at hsum
  have hgrade := system.grade_finrank_add (Fintype.card I - 2)
  have hindex : Fintype.card I - 2 + 1 = Fintype.card I - 1 := by omega
  have hgrade' : Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) +
      system.penultimateDimension = Module.finrank 𝕜 H :=
    (add_comm _ _).trans (hgrade.trans
      (congrArg (fun n => Module.finrank 𝕜 (system.filtration n)) hindex))
  rw [hgrade']
  exact hsum.symm.le.trans (Submodule.finrank_mono hu)

private theorem early_count_add_active {m L : ℕ} (hm : 1 ≤ m) (hL : L < m) :
    (2 ^ m - m - 2 ^ L + L) + (m - L) = 2 ^ m - 2 ^ L := by
  have hp (n : ℕ) : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hpowL : 2 ^ L ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpowm := hp (m - 1)
  have hmstep : m = (m - 1) + 1 := by omega
  have hmul : 2 ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [hmstep]
    rw [pow_succ]
  omega

/-- Manuscript Proposition 4.1 (DL), the minimum-dimension lower bound for
positive terminal discrepancy and largest coincidence multiplicity L. -/
theorem differenceLowerBound (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (hearly : system.AgreeThrough (2 * Fintype.card I - 1))
    (hr : 0 < system.terminalRank) :
    2 ^ Fintype.card I - 2 ^ system.largestCoincidence + system.terminalRank ≤
      system.reachableDimension := by
  have hL := system.largestCoincidence_lt_card (by omega) hr
  have hLpos := system.largestCoincidence_pos (by omega)
  obtain ⟨C, hC, hException⟩ := system.exists_exceptional_coincidenceClass
  have hTests := system.difference_early_tests h hm C hException
  have hreach := system.early_penultimate_terminal_finrank_le_reachable hm hearly
  have hbase := early_count_add_active (by omega) hL
  rw [← hbase]
  by_cases hoff : ∀ i j, i ≠ j →
      system.penultimateProjectionMap hm hearly j (system.facetGrade hm i) = 0
  · have hearlyCount := DifferenceEarlyGrades.earlyFinrank_ge system C hm hC hL hTests
    have hactive := system.penultimateDimension_ge_of_offDiagonal_zero hm hearly hoff
    omega
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp hoff
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hi
    obtain ⟨hij, hne⟩ := Classical.not_imp.mp hj
    have hRepeat : ∀ s ∈ Finset.Icc 2 (Fintype.card I - 2),
        ∃ word : List I, word.length = s ∧ ¬ word.Nodup ∧
          system.vector word ∉ system.filtration (s - 1) := by
      intro s hs
      obtain ⟨hs₂, hsm⟩ := Finset.mem_Icc.mp hs
      obtain ⟨word, hlen, _, hn, houtside⟩ :=
        system.exists_repeated_word_outside_filtration_of_offDiagonal hm h hearly hij
          (by rw [facetLength i]; omega) hne s hs₂ hsm
      exact ⟨word, hlen, hn, houtside⟩
    have hearlyCount := DifferenceEarlyGrades.earlyFinrank_ge_add_repeats system C hm hC hL
      hTests hRepeat
    have hd := system.penultimateLayer_quotient h hm hearly
    have hcharge : Fintype.card I - system.largestCoincidence ≤
        Fintype.card I - 3 + system.penultimateDimension := by
      by_cases hr2 : 2 ≤ system.terminalRank
      · omega
      by_cases hL2 : 2 ≤ system.largestCoincidence
      · omega
      · exact (hne (system.offDiagonal_zero_of_rank_one_distinct h hm hearly
          (by omega) (by omega) hij)).elim
    omega

#print axioms differenceLowerBound

end

end Genesis.WordSystem
