import Words

namespace Genesis.WordSystem

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I]
variable (system : WordSystem 𝕜 V I)

theorem proper_of_length_lt_card {word : List I} (hlen : word.length < Fintype.card I) :
    Proper word := by
  apply Classical.byContradiction
  intro hn
  have heq : word.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i =>
    List.mem_toFinset.mpr (Classical.byContradiction (fun hi => hn ⟨i, hi⟩))
  have hc := List.toFinset_card_le word
  rw [heq, Finset.card_univ] at hc
  omega

theorem full_pass_of_not_proper {word : List I} (h : ¬ Proper word)
    (hlen : word.length ≤ Fintype.card I) :
    word.Nodup ∧ ∀ i : I, i ∈ word := by
  have hall (i : I) : i ∈ word := Classical.byContradiction (fun hi => h ⟨i, hi⟩)
  have heq : word.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i =>
    List.mem_toFinset.mpr (hall i)
  have hc : word.toFinset.card = word.length := by
    rw [heq, Finset.card_univ]
    apply Nat.le_antisymm _ hlen
    simpa only [heq, Finset.card_univ] using List.toFinset_card_le word
  exact ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp hc, hall⟩

theorem terminal_of_full_pass (h : system.AgreeOnProper) (hm : 0 < Fintype.card I)
    {word : List I} (hcover : ¬ Proper word) (hlen : word.length ≤ Fintype.card I) :
    ∃ i, system.vector word = system.terminal i := by
  cases word using List.reverseRecOn with
  | nil =>
      exact False.elim (hcover (proper_of_length_lt_card (by simpa using hm)))
  | append_singleton stem i =>
      obtain ⟨hn, hall⟩ := full_pass_of_not_proper hcover hlen
      obtain ⟨hstem, _, hdis⟩ := List.nodup_append.mp hn
      refine ⟨i, system.terminal_of_prefix
        (fun _ _ hp hproper _ => system.proper_vector_eq h hp hproper) hstem ?_⟩
      intro k
      constructor
      · intro hk he
        subst k
        exact List.disjoint_left.mp hdis hk (by simp)
      · intro hk
        simpa [List.mem_append, hk] using hall k

/-- With coincident terminals, full passes and proper words together give
inventory invariance of vectors through the full alphabet length. -/
theorem vector_eq_through_full_of_coincident (h : system.AgreeOnProper)
    (hm : 0 < Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    {a b : List I} (hab : SameInventory a b) (hlen : a.length ≤ Fintype.card I) :
    system.vector a = system.vector b := by
  by_cases ha : Proper a
  · exact system.proper_vector_eq h hab ha
  · have hb : ¬ Proper b := by
      rintro ⟨i, hi⟩
      exact ha ⟨i, fun hmem => hi (hab.mem_iff.mp hmem)⟩
    obtain ⟨i, hi⟩ := system.terminal_of_full_pass h hm ha hlen
    obtain ⟨j, hj⟩ := system.terminal_of_full_pass h hm hb (hab.length_eq ▸ hlen)
    exact hi.trans ((hterm i j).trans hj.symm)

#print axioms vector_eq_through_full_of_coincident

end Genesis.WordSystem
