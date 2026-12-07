import PenultimateLayer
import ZeroRankMinimum
import TriangularCertificates

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

local instance completeDifferenceSubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

def coincidenceClass (i : I) : Finset I := by
  classical
  exact Finset.univ.filter (fun j => system.terminal j = system.terminal i)

omit [Module.Finite 𝕜 V] in
@[simp] theorem mem_coincidenceClass {i j : I} :
    j ∈ system.coincidenceClass i ↔ system.terminal j = system.terminal i := by
  classical
  simp [coincidenceClass]

def largestCoincidence : ℕ := Finset.univ.sup fun i : I => (system.coincidenceClass i).card

omit [Module.Finite 𝕜 V] in
theorem coincidenceClass_card_le (i : I) : (system.coincidenceClass i).card ≤ system.largestCoincidence :=
  Finset.le_sup (f := fun i => (system.coincidenceClass i).card) (Finset.mem_univ i)

omit [Module.Finite 𝕜 V] in
theorem largestCoincidence_pos (hm : 1 ≤ Fintype.card I) : 1 ≤ system.largestCoincidence := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hm
  have hmem : i ∈ system.coincidenceClass i := (system.mem_coincidenceClass).mpr rfl
  exact (Finset.card_pos.mpr ⟨i, hmem⟩).trans_le (system.coincidenceClass_card_le i)

theorem largestCoincidence_lt_card (hm : 1 ≤ Fintype.card I) (hr : 0 < system.terminalRank) :
    system.largestCoincidence < Fintype.card I := by
  apply (Finset.sup_lt_iff (by exact hm : (⊥ : ℕ) < Fintype.card I)).mpr
  intro i _
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
  intro he
  have hall (j : I) : system.terminal j = system.terminal i :=
    system.mem_coincidenceClass.mp (he ▸ Finset.mem_univ j)
  exact hr.ne' ((terminalRank_zero_iff system).mpr (fun a b => (hall a).trans (hall b).symm))

def repeatedProjection (i : I) : system.repeatedDifferences :=
  system.repeatedDifferences.orthogonalProjection (system.terminal i)

theorem repeatedProjection_eq_terminal_eq {i j : I} (hi : system.RepeatedTerminal i)
    (hj : system.RepeatedTerminal j) (h : system.repeatedProjection i = system.repeatedProjection j) :
    system.terminal i = system.terminal j := by
  let d : system.repeatedDifferences :=
    ⟨system.terminal i - system.terminal j, Submodule.subset_span ⟨i, j, hi, hj, rfl⟩⟩
  have hp : system.repeatedDifferences.orthogonalProjection (d : V) = d :=
    Submodule.orthogonalProjection_mem_subspace_eq_self d
  change system.repeatedDifferences.orthogonalProjection
    (system.terminal i - system.terminal j) = d at hp
  rw [map_sub] at hp
  change system.repeatedProjection i - system.repeatedProjection j = d at hp
  rw [h, sub_self] at hp
  exact sub_eq_zero.mp (congrArg Subtype.val hp.symm)

theorem exists_exceptional_coincidenceClass :
    ∃ C : Finset I, C.card ≤ system.largestCoincidence ∧
      ∀ i, system.RepeatedTerminal i → system.repeatedProjection i = 0 →
        system.coincidenceClass i ⊆ C := by
  classical
  by_cases h : ∃ i, system.RepeatedTerminal i ∧ system.repeatedProjection i = 0
  · obtain ⟨b, hb, hb0⟩ := h
    refine ⟨system.coincidenceClass b, system.coincidenceClass_card_le b, ?_⟩
    intro i hi hi0 k hk
    have he := system.repeatedProjection_eq_terminal_eq hi hb (hi0.trans hb0.symm)
    exact system.mem_coincidenceClass.mpr ((system.mem_coincidenceClass.mp hk).trans he)
  · exact ⟨∅, by simp, fun i hi hi0 => (h ⟨i, hi, hi0⟩).elim⟩

omit [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V] in
private theorem exists_missing_of_not_perm {target word : List I}
    (hn : target.Nodup) (hlen : word.length ≤ target.length) (hp : ¬ target.Perm word) :
    ∃ i ∈ target, i ∉ word := by
  apply Classical.byContradiction
  intro hno
  have hs : target ⊆ word := fun i hi => Classical.byContradiction
    (fun hword => hno ⟨i, hi, hword⟩)
  obtain ⟨w, hw, hsub⟩ := hn.subperm hs
  have heq : w = word := hsub.eq_of_length_le (by simpa only [hw.length_eq] using hlen)
  exact hp (by simpa only [heq] using hw.symm)

/-- A repeated value with nonzero projection onto the repeated-difference
space detects its facet and every squarefree subword of that facet. -/
theorem repeatedFacet_test (h : system.AgreeOnProper) {i : I}
    (hη : system.repeatedProjection i ≠ 0) (target : Finset I) (hi : i ∉ target) :
    ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector target.toList) ≠ 0 ∧
      ∀ word, word.length ≤ target.card → ¬ SameInventory target.toList word →
        test (system.vector word) = 0 := by
  let tail := ((facetLabels i) \ target).toList
  let η := system.repeatedProjection i
  let act := (system.operator i).comp (system.action tail)
  let test : V →ₗ[𝕜] 𝕜 := {
    toFun := fun x => @inner 𝕜 V _ (η : V) (act x)
    map_add' := fun _ _ => by rw [map_add, inner_add_right]
    map_smul' := fun _ _ => by rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hp : (target.toList ++ tail).Perm (facetLabels i).toList := facet_completion_perm target hi
  refine ⟨test, ?_, ?_⟩
  · change @inner 𝕜 V _ (η : V) (system.operator i
      (system.action tail (system.vector target.toList))) ≠ 0
    rw [← system.vector_append]
    have hstem : Proper (target.toList ++ tail) :=
      ⟨i, fun hc => (by simp [facetLabels] : i ∉ (facetLabels i).toList) (hp.mem_iff.mp hc)⟩
    rw [system.proper_vector_eq h hp hstem]
    change @inner 𝕜 V _ (η : V) (system.action [i] (system.vector (facetLabels i).toList)) ≠ 0
    rw [← system.vector_append]
    change @inner 𝕜 V _ (η : V) (system.terminal i) ≠ 0
    have he : @inner 𝕜 system.repeatedDifferences _ η η =
        @inner 𝕜 V _ (η : V) (system.terminal i) :=
      Submodule.inner_orthogonalProjection_eq_of_mem_left system.repeatedDifferences η (system.terminal i)
    rw [← he]
    exact fun hz => hη (inner_self_eq_zero.mp hz)
  · intro word hlen hperm
    have hwordlen : word.length ≤ target.toList.length := by simpa using hlen
    obtain ⟨k, hk, hkw⟩ := exists_missing_of_not_perm (Finset.nodup_toList _) hwordlen hperm
    have hkt : k ∈ target := Finset.mem_toList.mp hk
    have hki : k ≠ i := fun he => hi (he ▸ hkt)
    have htail : k ∉ tail := by simp [tail, hkt]
    have hx : system.vector ((word ++ tail) ++ [i]) ∈ system.omissionSector k := by
      apply Submodule.subset_span
      refine ⟨(word ++ tail) ++ [i], ?_, rfl⟩
      intro a ha
      exact fun he => by
        subst a
        simp [List.mem_append, hkw, htail, hki] at ha
    change @inner 𝕜 V _ (η : V) (system.operator i
      (system.action tail (system.vector word))) = 0
    rw [← system.vector_append]
    rw [system.vector_append (word ++ tail) [i]] at hx
    exact system.repeatedDifferences_orthogonal h k hx η.property

theorem difference_early_tests (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (C : Finset I)
    (hexception : ∀ i, system.RepeatedTerminal i → system.repeatedProjection i = 0 →
      system.coincidenceClass i ⊆ C) :
    ∀ target : Finset I, target.card ≤ Fintype.card I - 2 → ¬ targetᶜ ⊆ C →
    ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector target.toList) ≠ 0 ∧
      ∀ word, word.length ≤ target.card → ¬ SameInventory target.toList word →
        test (system.vector word) = 0 := by
  intro target hlen htarget
  by_cases hdiff : ∃ i ∈ targetᶜ, ∃ j ∈ targetᶜ, system.terminal i ≠ system.terminal j
  · obtain ⟨i, hi, j, hj, hij⟩ := hdiff
    exact system.terminal_exterior_separation
      (fun _ _ hp hproper _ => system.proper_vector_eq h hp hproper)
      (fun he : i = j => hij (congrArg system.terminal he)) hij target (Finset.mem_compl.mp hi) (Finset.mem_compl.mp hj)
  · have hc : 1 < targetᶜ.card := by
      rw [Finset.card_compl]
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hc
    have hclass : targetᶜ ⊆ system.coincidenceClass i := by
      intro k hk
      apply system.mem_coincidenceClass.mpr
      exact Classical.byContradiction (fun hne => hdiff ⟨k, hk, i, hi, hne⟩)
    have hr : system.RepeatedTerminal i := ⟨j, hij.symm,
      system.mem_coincidenceClass.mp (hclass hj)⟩
    have hη : system.repeatedProjection i ≠ 0 :=
      fun hz => htarget (hclass.trans (hexception i hr hz))
    exact system.repeatedFacet_test h hη target (Finset.mem_compl.mp hi)

#print axioms difference_early_tests

end

end Genesis.WordSystem

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

local instance completeDifferenceTopSubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

def terminalProjection (i : I) : system.terminalDifferences :=
  system.terminalDifferences.orthogonalProjection (system.terminal i)

theorem terminalProjection_eq_iff {i j : I} :
    system.terminalProjection i = system.terminalProjection j ↔
      system.terminal i = system.terminal j := by
  refine ⟨fun h => ?_, fun h => by simp [terminalProjection, h]⟩
  let d : system.terminalDifferences :=
    ⟨system.terminal i - system.terminal j, Submodule.subset_span ⟨i, j, rfl⟩⟩
  have hp : system.terminalDifferences.orthogonalProjection (d : V) = d :=
    Submodule.orthogonalProjection_mem_subspace_eq_self d
  change system.terminalDifferences.orthogonalProjection
    (system.terminal i - system.terminal j) = d at hp
  rw [map_sub] at hp
  change system.terminalProjection i - system.terminalProjection j = d at hp
  rw [h, sub_self] at hp
  exact sub_eq_zero.mp (congrArg Subtype.val hp.symm)

def zeroProjectionLabels : Finset I := by
  classical
  exact Finset.univ.filter (fun i => system.terminalProjection i = 0)

@[simp] theorem mem_zeroProjectionLabels (i : I) :
    i ∈ system.zeroProjectionLabels ↔ system.terminalProjection i = 0 := by
  classical
  simp [zeroProjectionLabels]

def activeLabels : Finset I := Finset.univ \ system.zeroProjectionLabels

@[simp] theorem mem_activeLabels (i : I) :
    i ∈ system.activeLabels ↔ system.terminalProjection i ≠ 0 := by
  simp [activeLabels]

theorem zeroProjectionLabels_card_le :
    system.zeroProjectionLabels.card ≤ system.largestCoincidence := by
  by_cases h : system.zeroProjectionLabels.Nonempty
  · obtain ⟨i, hi⟩ := h
    have hsub : system.zeroProjectionLabels ⊆ system.coincidenceClass i := by
      intro j hj
      have he := ((system.mem_zeroProjectionLabels j).mp hj).trans
        ((system.mem_zeroProjectionLabels i).mp hi).symm
      exact system.mem_coincidenceClass.mpr (system.terminalProjection_eq_iff.mp he)
    exact (Finset.card_le_card hsub).trans (system.coincidenceClass_card_le i)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

theorem activeLabels_card_ge :
    Fintype.card I - system.largestCoincidence ≤ system.activeLabels.card := by
  unfold activeLabels
  rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]
  exact Nat.sub_le_sub_left system.zeroProjectionLabels_card_le _

theorem facetLength (i : I) :
    (facetLabels i).toList.length = Fintype.card I - 1 := by
  have hc := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ] at hc
  rw [Finset.length_toList, facetLabels]
  omega

def facetGrade (hm : 3 ≤ Fintype.card I) (i : I) : system.Penultimate :=
  system.gradeVector (Fintype.card I - 2) (facetLabels i).toList
    (by rw [facetLength i]; omega)

theorem projectedFacet_diag (hm : 3 ≤ Fintype.card I)
    (hearly : system.AgreeThrough (2 * Fintype.card I - 1)) (i : I) :
    system.penultimateProjectionMap hm hearly i (system.facetGrade hm i) =
      system.terminalProjection i := by
  rw [facetGrade, system.penultimateProjectionMap_gradeVector]
  change system.terminalDifferences.orthogonalProjection
    (system.action [i] (system.vector (facetLabels i).toList)) = system.terminalProjection i
  rw [← system.vector_append]
  rfl

theorem penultimateDimension_ge_of_offDiagonal_zero (hm : 3 ≤ Fintype.card I)
    (hearly : system.AgreeThrough (2 * Fintype.card I - 1))
    (hoff : ∀ i j, i ≠ j →
      system.penultimateProjectionMap hm hearly j (system.facetGrade hm i) = 0) :
    Fintype.card I - system.largestCoincidence ≤ system.penultimateDimension := by
  let v (i : system.activeLabels) := system.facetGrade hm i.val
  let G (i : system.activeLabels) := system.penultimateProjectionMap hm hearly i.val
  have hdiag (i : system.activeLabels) : (G i) (v i) ≠ 0 := by
    change system.penultimateProjectionMap hm hearly i.val (system.facetGrade hm i.val) ≠ 0
    rw [system.projectedFacet_diag hm hearly]
    exact (system.mem_activeLabels i.val).mp i.property
  have htri (i j : system.activeLabels) (hij : i ≠ j) : (G i) (v j) = 0 :=
    hoff j.val i.val (fun hji => hij (Subtype.ext hji.symm))
  have hr := Genesis.triangularWordFinrank v G (fun _ => false) hdiag
    (fun i j hij _ => htri i j hij)
  exact system.activeLabels_card_ge.trans (by simpa only [Fintype.card_coe] using hr)

omit [Module.Finite 𝕜 V] in
theorem terminal_injective_of_largestCoincidence_one
    (hL : system.largestCoincidence = 1) : Function.Injective system.terminal := by
  intro i j he
  by_contra hij
  have hmem₁ : i ∈ system.coincidenceClass i := system.mem_coincidenceClass.mpr rfl
  have hmem₂ : j ∈ system.coincidenceClass i := system.mem_coincidenceClass.mpr he.symm
  have hc := Finset.one_lt_card.mpr ⟨i, hmem₁, j, hmem₂, hij⟩
  have hmax := system.coincidenceClass_card_le i
  omega

theorem offDiagonal_zero_of_rank_one_distinct (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (hearly : system.AgreeThrough (2 * Fintype.card I - 1))
    (hr : system.terminalRank = 1) (hL : system.largestCoincidence = 1)
    {i j : I} (hij : i ≠ j) :
    system.penultimateProjectionMap hm hearly j (system.facetGrade hm i) = 0 := by
  have hlarge : 1 < (facetLabels i).card := by
    have hlen := facetLength i
    rw [Finset.length_toList] at hlen
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlarge
  have hdiff : system.terminal a - system.terminal b ≠ 0 :=
    fun he => hab (system.terminal_injective_of_largestCoincidence_one hL (sub_eq_zero.mp he))
  have hae : a ≠ i := (Finset.mem_erase.mp ha).1
  have hbe : b ≠ i := (Finset.mem_erase.mp hb).1
  have hmem : system.terminal a - system.terminal b ∈ system.omissionDifferences i :=
    Submodule.subset_span ⟨a, b, hae, hbe, rfl⟩
  have hn : system.omissionDifferences i ≠ ⊥ := by
    intro hz
    rw [hz, Submodule.mem_bot] at hmem
    exact hdiff hmem
  have h1 : 0 < Module.finrank 𝕜 (system.omissionDifferences i) :=
    Nat.pos_of_ne_zero (fun h0 => hn (Submodule.finrank_eq_zero.mp h0))
  have hle := system.omissionDifferences_le i
  have hfin := Submodule.finrank_mono hle
  change Module.finrank 𝕜 (system.omissionDifferences i) ≤ system.terminalRank at hfin
  have heq : system.omissionDifferences i = system.terminalDifferences :=
    Submodule.eq_of_le_of_finrank_eq hle (by change _ = system.terminalRank; omega)
  rw [facetGrade, system.penultimateProjectionMap_gradeVector]
  change system.terminalDifferences.orthogonalProjection
    (system.action [j] (system.vector (facetLabels i).toList)) = 0
  rw [← system.vector_append]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_orthogonalProjection]
  apply (system.terminalDifferences.mem_orthogonal _).mpr
  intro y hy
  have hx : system.vector ((facetLabels i).toList ++ [j]) ∈ system.omissionSector i := by
    apply Submodule.subset_span
    refine ⟨(facetLabels i).toList ++ [j], ?_, rfl⟩
    intro k hk he
    subst k
    simp [List.mem_append, facetLabels, hij] at hk
  exact system.omission_orthogonality h i hx (heq ▸ hy)

#print axioms penultimateDimension_ge_of_offDiagonal_zero
#print axioms offDiagonal_zero_of_rank_one_distinct

end

end Genesis.WordSystem
