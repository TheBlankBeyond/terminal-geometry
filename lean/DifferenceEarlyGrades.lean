import Words
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

namespace Genesis.DifferenceEarlyGrades

variable {I : Type*} [Fintype I] [DecidableEq I]

def largeSubsets (A : Finset I) : Finset (Finset I) :=
  A.powerset.filter (fun T => 2 ≤ T.card)

omit [Fintype I] in
theorem card_largeSubsets (A : Finset I) :
    (largeSubsets A).card = 2 ^ A.card - 1 - A.card := by
  have hdisj : Disjoint (A.powersetCard 0) (A.powersetCard 1) := by
    rw [Finset.disjoint_left]
    intro S h0 h1
    have e0 := (Finset.mem_powersetCard.mp h0).2
    have e1 := (Finset.mem_powersetCard.mp h1).2
    omega
  have hsmall : A.powerset.filter (fun T => ¬ 2 ≤ T.card) =
      A.powersetCard 0 ∪ A.powersetCard 1 := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTA, hc⟩
      have h : T.card = 0 ∨ T.card = 1 := by omega
      exact h.elim (fun e => Or.inl ⟨hTA, e⟩) (fun e => Or.inr ⟨hTA, e⟩)
    · rintro (⟨hTA, hc⟩ | ⟨hTA, hc⟩) <;> exact ⟨hTA, by omega⟩
  have hcard := Finset.filter_card_add_filter_neg_card_eq_card
    (s := A.powerset) (p := fun T => 2 ≤ T.card)
  rw [hsmall, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard,
    Nat.choose_zero_right, Finset.card_powersetCard, Nat.choose_one_right, Finset.card_powerset]
    at hcard
  change (largeSubsets A).card + (1 + A.card) = 2 ^ A.card at hcard
  omega

def complementEmbedding : Finset I ↪ Finset I where
  toFun S := Sᶜ
  inj' := fun S T h => by
    change Sᶜ = Tᶜ at h
    simpa only [compl_compl] using congrArg (fun U : Finset I => Uᶜ) h

/-- Early squarefree inventories whose complements avoid the exceptional-class condition. -/
def inventories (C : Finset I) : Finset (Finset I) :=
  (largeSubsets Finset.univ \ largeSubsets C).map complementEmbedding

theorem mem_inventories {C S : Finset I} (hm : 2 ≤ Fintype.card I) :
    S ∈ inventories C ↔ S.card ≤ Fintype.card I - 2 ∧ ¬ Sᶜ ⊆ C := by
  have hcard : 2 ≤ Sᶜ.card ↔ S.card ≤ Fintype.card I - 2 := by
    rw [Finset.card_compl]
    omega
  have hcomp : S ∈ inventories C ↔ Sᶜ ∈ largeSubsets Finset.univ \ largeSubsets C := by
    unfold inventories
    rw [Finset.mem_map]
    constructor
    · rintro ⟨T, hT, hTS⟩
      have hEq : T = Sᶜ := by
        change Tᶜ = S at hTS
        simpa only [compl_compl] using congrArg (fun U : Finset I => Uᶜ) hTS
      simpa only [hEq] using hT
    · intro h
      refine ⟨Sᶜ, h, ?_⟩
      exact compl_compl S
  rw [hcomp]
  simp only [Finset.mem_sdiff, largeSubsets, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and]
  tauto

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ]
      omega

theorem card_inventories (C : Finset I) :
    (inventories C).card =
      (2 ^ Fintype.card I - Fintype.card I) - (2 ^ C.card - C.card) := by
  have hsubset : largeSubsets C ⊆ largeSubsets (Finset.univ : Finset I) := by
    intro T hT
    simp only [largeSubsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and] at *
    exact hT.2
  rw [inventories, Finset.card_map, Finset.card_sdiff hsubset, card_largeSubsets,
    card_largeSubsets, Finset.card_univ]
  have hm := succ_le_two_pow (Fintype.card I)
  have hc := succ_le_two_pow C.card
  omega

private theorem two_pow_sub_monotone : Monotone (fun n : ℕ => 2 ^ n - n) := by
  apply monotone_nat_of_le_succ
  intro n
  dsimp
  rw [pow_succ]
  have hn := succ_le_two_pow n
  omega

theorem card_inventories_ge (C : Finset I) {L : ℕ} (hC : C.card ≤ L) :
    (2 ^ Fintype.card I - Fintype.card I) - (2 ^ L - L) ≤ (inventories C).card := by
  rw [card_inventories]
  exact Nat.sub_le_sub_left (two_pow_sub_monotone hC) _

theorem early_count_eq_sequential {m L : ℕ} (hm : 1 ≤ m) (hL : L < m) :
    (2 ^ m - m) - (2 ^ L - L) = 2 ^ m - m - 2 ^ L + L := by
  have hpowL : 2 ^ L ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpowm := succ_le_two_pow (m - 1)
  have hmstep : m = (m - 1) + 1 := by omega
  have hmul : 2 ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [hmstep]
    rw [pow_succ]
  have hLpow := succ_le_two_pow L
  omega

section
variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (system : WordSystem 𝕜 V I)

theorem inventories_independent (C : Finset I)
    (hTests : ∀ S ∈ inventories C,
      ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector S.toList) ≠ 0 ∧
        ∀ word, word.length ≤ S.card → ¬ WordSystem.SameInventory S.toList word →
          test (system.vector word) = 0) :
    LinearIndependent 𝕜
      (fun S : inventories C => system.vector S.val.toList) := by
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
        have hnotperm : ¬ WordSystem.SameInventory k.val.toList j.val.toList := by
          intro hp
          apply hj
          apply Subtype.ext
          ext x
          simpa using (hp.mem_iff (a := x)).symm
        rw [hkill _ (by simpa using hdeg) hnotperm, smul_zero]
    · simp
  have hkne : coeff k ≠ 0 := (Finset.mem_filter.mp hk).2
  exact hdiag ((smul_eq_zero.mp (hsingle.symm.trans heval)).resolve_left hkne)

theorem earlyFinrank_ge_tests [Module.Finite 𝕜 V] (C : Finset I)
    (hm : 2 ≤ Fintype.card I)
    (hTests : ∀ S : Finset I, S.card ≤ Fintype.card I - 2 → ¬ Sᶜ ⊆ C →
      ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector S.toList) ≠ 0 ∧
        ∀ word, word.length ≤ S.card → ¬ WordSystem.SameInventory S.toList word →
          test (system.vector word) = 0) :
    (inventories C).card ≤ Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) := by
  let words : inventories C → system.filtration (Fintype.card I - 2) := fun S =>
    ⟨system.vector S.val.toList, system.vector_mem_filtration
      (by simpa using ((mem_inventories hm).mp S.property).1)⟩
  have hli : LinearIndependent 𝕜 words :=
    LinearIndependent.of_comp (system.filtration (Fintype.card I - 2)).subtype
      (inventories_independent system C (fun S hS =>
        hTests S ((mem_inventories hm).mp hS).1 ((mem_inventories hm).mp hS).2))
  simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank

theorem earlyFinrank_ge_grouped [Module.Finite 𝕜 V] (C : Finset I) {L : ℕ}
    (hm : 2 ≤ Fintype.card I) (hC : C.card ≤ L)
    (hTests : ∀ S : Finset I, S.card ≤ Fintype.card I - 2 → ¬ Sᶜ ⊆ C →
      ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector S.toList) ≠ 0 ∧
        ∀ word, word.length ≤ S.card → ¬ WordSystem.SameInventory S.toList word →
          test (system.vector word) = 0) :
    (2 ^ Fintype.card I - Fintype.card I) - (2 ^ L - L) ≤
      Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) :=
  (card_inventories_ge C hC).trans (earlyFinrank_ge_tests system C hm hTests)

theorem earlyFinrank_ge [Module.Finite 𝕜 V] (C : Finset I) {L : ℕ}
    (hm : 3 ≤ Fintype.card I) (hC : C.card ≤ L) (hL : L < Fintype.card I)
    (hTests : ∀ S : Finset I, S.card ≤ Fintype.card I - 2 → ¬ Sᶜ ⊆ C →
      ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector S.toList) ≠ 0 ∧
        ∀ word, word.length ≤ S.card → ¬ WordSystem.SameInventory S.toList word →
          test (system.vector word) = 0) :
    2 ^ Fintype.card I - Fintype.card I - 2 ^ L + L ≤
      Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) := by
  rw [← early_count_eq_sequential (by omega : 1 ≤ Fintype.card I) hL]
  exact earlyFinrank_ge_grouped system C (by omega) hC hTests

/-- Lower-grade squarefree tests and one new repeated word at each eligible
degree jointly furnish independent directions in the early filtration. -/
theorem earlyFinrank_ge_tests_add_repeats [Module.Finite 𝕜 V] (C : Finset I)
    (hm : 3 ≤ Fintype.card I)
    (hTests : ∀ S : Finset I, S.card ≤ Fintype.card I - 2 → ¬ Sᶜ ⊆ C →
      ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector S.toList) ≠ 0 ∧
        ∀ word, word.length ≤ S.card → ¬ WordSystem.SameInventory S.toList word →
          test (system.vector word) = 0)
    (hRepeats : ∀ s ∈ Finset.Icc 2 (Fintype.card I - 2),
      ∃ word : List I, word.length = s ∧ ¬ word.Nodup ∧
        system.vector word ∉ system.filtration (s - 1)) :
    (inventories C).card + (Fintype.card I - 3) ≤
      Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) := by
  classical
  let degrees := Finset.Icc 2 (Fintype.card I - 2)
  have hchoice : ∀ s : degrees, ∃ word : List I, word.length = s.val ∧ ¬ word.Nodup ∧
      system.vector word ∉ system.filtration (s.val - 1) :=
    fun s => hRepeats s.val s.property
  choose repeated hlength hdup hnew using hchoice
  let Index := (↥(inventories C)) ⊕ (↥degrees)
  let word : Index → List I := Sum.elim (fun S => S.val.toList) repeated
  let degree : Index → ℕ := fun j => (word j).length
  have hleft (S : inventories C) : degree (.inl S) = S.val.card := by
    change S.val.toList.length = _
    simp
  have hright (s : degrees) : degree (.inr s) = s.val := hlength s
  have htestable (S : inventories C) :
      S.val.card ≤ Fintype.card I - 2 ∧ ¬ S.valᶜ ⊆ C :=
    (mem_inventories (by omega)).mp S.property
  have hbound (j : Index) : degree j ≤ Fintype.card I - 2 := by
    cases j with
    | inl S => rw [hleft]; exact (htestable S).1
    | inr s => rw [hright]; exact (Finset.mem_Icc.mp s.property).2
  have hli : LinearIndependent 𝕜 (fun j : Index => system.vector (word j)) := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum i
    by_contra hi
    let support := Finset.univ.filter (fun j => coeff j ≠ 0)
    have hnonempty : support.Nonempty := ⟨i, by simp [support, hi]⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image support degree hnonempty
    have hkne : coeff k ≠ 0 := (Finset.mem_filter.mp hk).2
    have squarefree_zero (S : inventories C) (hD : degree (.inl S) = degree k) :
        coeff (.inl S) = 0 := by
      obtain ⟨test, hdiag, hkill⟩ :=
        hTests S.val (htestable S).1 (htestable S).2
      have heval := congrArg test hsum
      simp only [map_sum, map_smul, map_zero] at heval
      have hsingle :
          (∑ j, coeff j • test (system.vector (word j))) =
            coeff (.inl S) • test (system.vector (word (.inl S))) := by
        apply Finset.sum_eq_single (Sum.inl S : Index)
        · intro j _ hj
          by_cases hzero : coeff j = 0
          · simp [hzero]
          · have hdeg := hmax j (by simp [support, hzero])
            rw [← hD, hleft] at hdeg
            have hnotperm : ¬ WordSystem.SameInventory S.val.toList (word j) := by
              intro hp
              cases j with
              | inl T =>
                  apply hj
                  congr 1
                  apply Subtype.ext
                  ext x
                  simpa only [word, Sum.elim_inl, Finset.mem_toList] using (hp.mem_iff (a := x)).symm
              | inr s => exact hdup s (hp.nodup_iff.mp (Finset.nodup_toList _))
            rw [hkill _ hdeg hnotperm, smul_zero]
        · simp
      exact (smul_eq_zero.mp (hsingle.symm.trans heval)).resolve_right hdiag
    cases k with
    | inl S => exact hkne (squarefree_zero S rfl)
    | inr s =>
        let lower := ∑ j ∈ (Finset.univ.erase (Sum.inr s : Index)),
          coeff j • system.vector (word j)
        have lower_mem : lower ∈ system.filtration (s.val - 1) := by
          apply Submodule.sum_mem
          intro j hj
          by_cases hc : coeff j = 0
          · simp [hc]
          · have hle := hmax j (by simp [support, hc])
            have hne : degree j ≠ degree (.inr s) := by
              intro he
              cases j with
              | inl S => exact hc (squarefree_zero S he)
              | inr t =>
                  rw [hright, hright] at he
                  exact (Finset.mem_erase.mp hj).1 (congrArg Sum.inr (Subtype.ext he))
            rw [hright] at hle hne
            apply Submodule.smul_mem
            apply system.vector_mem_filtration
            change degree j ≤ s.val - 1
            omega
        have hadd : lower + coeff (.inr s) • system.vector (repeated s) = 0 :=
          (Finset.sum_erase_add _ _ (Finset.mem_univ (Sum.inr s : Index))).trans hsum
        have hterm : coeff (.inr s) • system.vector (repeated s) ∈
            system.filtration (s.val - 1) := by
          rw [eq_neg_of_add_eq_zero_right hadd]
          exact Submodule.neg_mem _ lower_mem
        have hscaled := Submodule.smul_mem _ (coeff (.inr s))⁻¹ hterm
        exact hnew s (by simpa [smul_smul, hkne] using hscaled)
  let vectors : Index → system.filtration (Fintype.card I - 2) := fun j =>
    ⟨system.vector (word j), system.vector_mem_filtration (hbound j)⟩
  have hvectors : LinearIndependent 𝕜 vectors :=
    LinearIndependent.of_comp (system.filtration (Fintype.card I - 2)).subtype hli
  have hcard : Fintype.card Index = (inventories C).card + (Fintype.card I - 3) := by
    dsimp [Index, degrees]
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Nat.card_Icc]
    omega
  simpa only [hcard] using hvectors.fintype_card_le_finrank

theorem earlyFinrank_ge_add_repeats [Module.Finite 𝕜 V] (C : Finset I) {L : ℕ}
    (hm : 3 ≤ Fintype.card I) (hC : C.card ≤ L) (hL : L < Fintype.card I)
    (hTests : ∀ S : Finset I, S.card ≤ Fintype.card I - 2 → ¬ Sᶜ ⊆ C →
      ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector S.toList) ≠ 0 ∧
        ∀ word, word.length ≤ S.card → ¬ WordSystem.SameInventory S.toList word →
          test (system.vector word) = 0)
    (hRepeats : ∀ s ∈ Finset.Icc 2 (Fintype.card I - 2),
      ∃ word : List I, word.length = s ∧ ¬ word.Nodup ∧
        system.vector word ∉ system.filtration (s - 1)) :
    2 ^ Fintype.card I - Fintype.card I - 2 ^ L + L + (Fintype.card I - 3) ≤
      Module.finrank 𝕜 (system.filtration (Fintype.card I - 2)) := by
  rw [← early_count_eq_sequential (by omega : 1 ≤ Fintype.card I) hL]
  exact (Nat.add_le_add_right (card_inventories_ge C hC) _).trans
    (earlyFinrank_ge_tests_add_repeats system C hm hTests hRepeats)


end

#print axioms card_inventories
#print axioms earlyFinrank_ge_grouped
#print axioms earlyFinrank_ge
#print axioms earlyFinrank_ge_tests_add_repeats
#print axioms earlyFinrank_ge_add_repeats

end Genesis.DifferenceEarlyGrades
