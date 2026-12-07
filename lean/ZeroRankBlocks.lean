import Words

namespace Genesis.WordSystem

theorem eq_of_contextual_adjacent_swaps {I R : Type*} (value : List I → R) (n : ℕ)
    (hSwap : ∀ (p q : List I) (i j : I), (p ++ i :: j :: q).length = n →
      value (p ++ i :: j :: q) = value (p ++ j :: i :: q))
    {a b : List I} (hab : a.Perm b) (hlen : a.length = n) :
    value a = value b := by
  have aux : ∀ (p : List I), (p ++ a).length = n → value (p ++ a) = value (p ++ b) := by
    clear hlen
    induction hab with
    | nil => intro p _; rfl
    | cons i _ ih =>
        intro p hp
        simpa only [List.append_assoc, List.singleton_append] using
          ih (p ++ [i]) (by simpa only [List.append_assoc, List.singleton_append] using hp)
    | swap i j q => exact fun p hp => hSwap p q j i hp
    | trans hab _ ihAB ihBC =>
        intro p hp
        exact (ihAB p hp).trans (ihBC p (by rwa [List.length_append, ← hab.length_eq,
          ← List.length_append]))
  simpa using aux [] hlen

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (system : WordSystem 𝕜 V I)

theorem star_observation_eq_reverse (w : List I) :
    star (system.observation w) = system.observation w.reverse := by
  have h := system.wordToGram w []
  change @inner 𝕜 V _ (system.vector w) system.probe =
    system.observation w.reverse at h
  rw [← h, observation]
  exact inner_conj_symm _ _
#print axioms eq_of_contextual_adjacent_swaps
#print axioms star_observation_eq_reverse

end Genesis.WordSystem

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (system : WordSystem 𝕜 V I)

/-- A swap of adjacent blocks preserves the observation if both blocks and
one of the exterior contexts omit a common label. The two cases use the
same proper-vector identity, applied from opposite ends. -/
theorem observation_swap_blocks (h : system.AgreeOnProper)
    (before a b after : List I) {k : I} (ha : k ∉ a) (hb : k ∉ b)
    (hcontext : k ∉ before ∨ k ∉ after) :
    system.observation ((before ++ (a ++ b)) ++ after) =
      system.observation ((before ++ (b ++ a)) ++ after) := by
  have fromStart (l x y r : List I) (hl : k ∉ l) (hx : k ∉ x) (hy : k ∉ y) :
      system.observation ((l ++ (x ++ y)) ++ r) =
        system.observation ((l ++ (y ++ x)) ++ r) := by
    have hp : Proper (l ++ (x ++ y)) := ⟨k, by simp [List.mem_append, hl, hx, hy]⟩
    have hperm : SameInventory (l ++ (x ++ y)) (l ++ (y ++ x)) :=
      List.Perm.append_left l List.perm_append_comm
    unfold observation
    rw [system.vector_append (l ++ (x ++ y)) r, system.vector_append (l ++ (y ++ x)) r,
      system.proper_vector_eq h hperm hp]
  obtain hbefore | hafter := hcontext
  · exact fromStart _ _ _ _ hbefore ha hb
  · have heq := fromStart after.reverse b.reverse a.reverse before.reverse
      (by simpa using hafter) (by simpa using hb) (by simpa using ha)
    have hrev :
        system.observation (((before ++ (a ++ b)) ++ after).reverse) =
          system.observation (((before ++ (b ++ a)) ++ after).reverse) := by
      simpa only [List.reverse_append, List.append_assoc] using heq
    rw [← system.star_observation_eq_reverse, ← system.star_observation_eq_reverse] at hrev
    exact star_injective hrev

#print axioms observation_swap_blocks

end

end Genesis.WordSystem

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I]
variable (system : WordSystem 𝕜 V I)

def blockWord (weight : I → ℕ) (labels : List I) : List I :=
  labels.flatMap fun i => List.replicate (weight i) i

private theorem exists_outside_pair (hm : 3 ≤ Fintype.card I) {i j : I} (hij : i ≠ j) :
    ∃ k : I, k ≠ i ∧ k ≠ j := by
  have hc : 0 < ((Finset.univ : Finset I) \ ({i, j} : Finset I)).card := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hij]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hc
  exact ⟨k, by simpa using (Finset.mem_sdiff.mp hk).2⟩

omit [Fintype I] [DecidableEq I] in
private theorem eq_of_nodup_contextual_adjacent_swaps {R : Type*} (value : List I → R)
    (hSwap : ∀ (p q : List I) (i j : I), (p ++ i :: j :: q).Nodup →
      value (p ++ i :: j :: q) = value (p ++ j :: i :: q))
    {a b : List I} (hab : a.Perm b) (hn : a.Nodup) :
    value a = value b := by
  have aux : ∀ (p : List I), (p ++ a).Nodup → value (p ++ a) = value (p ++ b) := by
    clear hn
    induction hab with
    | nil => intro p _; rfl
    | cons i _ ih =>
        intro p hp
        simpa only [List.append_assoc, List.singleton_append] using
          ih (p ++ [i]) (by simpa only [List.append_assoc, List.singleton_append] using hp)
    | swap i j q => exact fun p hp => hSwap p q j i hp
    | trans hab _ ihAB ihBC =>
        intro p hp
        exact (ihAB p hp).trans (ihBC p ((hab.append_left p).nodup_iff.mp hp))
  simpa using aux [] hn

/-- The scalar reading of one block per label is independent of block order.
The distinct-label lists ensure that the exterior contexts omit a common
third label on one side of every adjacent swap. -/
theorem observation_blockWord_perm (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (weight : I → ℕ) {a b : List I} (hab : a.Perm b) (hn : a.Nodup) :
    system.observation (blockWord weight a) = system.observation (blockWord weight b) := by
  apply eq_of_nodup_contextual_adjacent_swaps (fun w => system.observation (blockWord weight w))
    _ hab hn
  intro p q i j hp
  have htail := (List.nodup_append.mp hp).2.1
  have hij : i ≠ j := fun he => (List.nodup_cons.mp htail).1 (by simp [he])
  obtain ⟨k, hki, hkj⟩ := exists_outside_pair hm hij
  have hdis := (List.nodup_append.mp hp).2.2
  have hctx : k ∉ blockWord weight p ∨ k ∉ blockWord weight q := by
    have hnot : k ∉ p ∨ k ∉ q := by
      by_cases hkp : k ∈ p
      · exact Or.inr (fun hkq => (List.disjoint_left.mp hdis) hkp
          (List.mem_cons_of_mem i (List.mem_cons_of_mem j hkq)))
      · exact Or.inl hkp
    apply hnot.imp <;> intro hk hmem <;>
      obtain ⟨i, hi, hki'⟩ := List.mem_flatMap.mp hmem <;>
      exact hk (by
        have hi' := (List.mem_replicate.mp hki').2
        exact hi' ▸ hi)
  have hs := system.observation_swap_blocks h (blockWord weight p)
    (List.replicate (weight i) i) (List.replicate (weight j) j) (blockWord weight q)
    (by simp [hki]) (by simp [hkj]) hctx
  simpa [blockWord, List.flatMap_append, List.append_assoc] using hs

omit [Fintype I] [DecidableEq I] in
theorem blockWord_reverse (weight : I → ℕ) (labels : List I) :
    (blockWord weight labels).reverse = blockWord weight labels.reverse := by
  induction labels with
  | nil => rfl
  | cons i labels ih =>
      change (List.replicate (weight i) i ++ blockWord weight labels).reverse =
        blockWord weight (i :: labels).reverse
      rw [List.reverse_append, ih, List.reverse_replicate, List.reverse_cons]
      simp [blockWord, List.flatMap_append]

theorem star_observation_blockWord (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (weight : I → ℕ) {labels : List I} (hn : labels.Nodup) :
    star (system.observation (blockWord weight labels)) =
      system.observation (blockWord weight labels) := by
  rw [system.star_observation_eq_reverse, blockWord_reverse]
  exact system.observation_blockWord_perm h hm weight labels.reverse_perm (labels.reverse_perm.nodup_iff.mpr hn)

#print axioms observation_blockWord_perm
#print axioms star_observation_blockWord

end

end Genesis.WordSystem

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I]
variable (system : WordSystem 𝕜 V I)

omit [Fintype I] [DecidableEq I] in
theorem observation_perm_proper_prefix (h : system.AgreeOnProper)
    {a b : List I} (hab : a.Perm b) (ha : Proper a) (r : List I) :
    system.observation (a ++ r) = system.observation (b ++ r) := by
  unfold observation
  rw [system.vector_append a r, system.vector_append b r, system.proper_vector_eq h hab ha]

omit [Fintype I] [DecidableEq I] in
theorem observation_perm_proper_suffix (h : system.AgreeOnProper)
    {a b : List I} (hab : a.Perm b) (ha : Proper a) (l : List I) :
    system.observation (l ++ a) = system.observation (l ++ b) := by
  obtain ⟨i, hi⟩ := ha
  apply star_injective
  rw [system.star_observation_eq_reverse, system.star_observation_eq_reverse,
    List.reverse_append, List.reverse_append]
  exact system.observation_perm_proper_prefix h
    ((a.reverse_perm.trans hab).trans b.reverse_perm.symm) ⟨i, by simpa using hi⟩ l.reverse

omit [Fintype I] in
theorem count_blockWord (weight : I → ℕ) {labels : List I} (hn : labels.Nodup) (k : I) :
    (blockWord weight labels).count k = if k ∈ labels then weight k else 0 := by
  induction labels with
  | nil => simp [blockWord]
  | cons i labels ih =>
    have h := List.nodup_cons.mp hn
    change (List.replicate (weight i) i ++ blockWord weight labels).count k = _
    rw [List.count_append, ih h.2, List.count_replicate]
    by_cases he : k = i
    · subst k
      simp [h.1]
    · simp [he, Ne.symm he]

def exteriorLabels (i j : I) : Finset I := (Finset.univ.erase i).erase j

def endpointWeight (i j : I) (r s : ℕ) (x y : List I) (k : I) : ℕ :=
  if k = i then r else if k = j then s else (y ++ x.reverse).count k

/-- Transfer each exterior context across its own endpoint and group its
letters. The resulting observation is a single block for each label. -/
theorem inner_exterior_normal_form (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (r s : ℕ) {x y : List I}
    (hxi : i ∉ x) (hxj : j ∉ x) (hyi : i ∉ y) (hyj : j ∉ y) :
    @inner 𝕜 V _ (system.vector (x ++ List.replicate r i))
        (system.vector (y ++ List.replicate s j)) =
      system.observation (blockWord (endpointWeight i j r s x y) Finset.univ.toList) := by
  let bi := List.replicate r i
  let bj := List.replicate s j
  let wt := endpointWeight i j r s x y
  let ext := (exteriorLabels i j).toList
  have hmem (k : I) : k ∈ ext ↔ k ≠ i ∧ k ≠ j := by
    simp [ext, exteriorLabels, and_comm]
  have hiwt : wt i = r := by simp [wt, endpointWeight]
  have hjwt : wt j = s := by simp [wt, endpointWeight, hij.symm]
  have hp : Proper (y ++ bj) := ⟨i, by simp [bj, hyi, hij]⟩
  have hs : Proper (bi ++ x.reverse) := ⟨j, by simp [bi, hxj, hij.symm]⟩
  have hmproper : Proper (bj ++ (y ++ x.reverse)) :=
    ⟨i, by simp [bj, hyi, hxi, hij]⟩
  have hgroup : (y ++ x.reverse).Perm (blockWord wt ext) := by
    apply List.perm_iff_count.mpr
    intro k
    rw [count_blockWord wt (Finset.nodup_toList _) k]
    change (y ++ x.reverse).count k = if k ∈ ext then wt k else 0
    simp only [hmem]
    by_cases hki : k = i
    · subst k
      simp [hyi, hxi, List.count_eq_zero]
    · by_cases hkj : k = j
      · subst k
        simp [hyj, hxj, hki, List.count_eq_zero]
      · simp [hki, hkj, wt, endpointWeight]
  have hlabel : (j :: (ext ++ [i])).Perm (Finset.univ : Finset I).toList := by
    have hn : (j :: (ext ++ [i])).Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, Finset.nodup_toList _, by simp, List.disjoint_left.mpr ?_⟩
      · simp [List.mem_append, hmem, hij.symm]
      · intro k hk hki
        exact (hmem k).mp hk |>.1 (List.mem_singleton.mp hki)
    refine (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr ?_
    intro k
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [List.mem_append, hmem, hki, hkj]
  rw [system.wordToGram, List.reverse_append, List.reverse_replicate]
  change system.observation ((y ++ bj) ++ (bi ++ x.reverse)) =
    system.observation (blockWord wt (Finset.univ : Finset I).toList)
  calc
    _ = system.observation ((bj ++ y) ++ (bi ++ x.reverse)) :=
      system.observation_perm_proper_prefix h List.perm_append_comm hp _
    _ = system.observation ((bj ++ y) ++ (x.reverse ++ bi)) :=
      system.observation_perm_proper_suffix h List.perm_append_comm hs _
    _ = system.observation ((bj ++ (y ++ x.reverse)) ++ bi) := by
      simp only [List.append_assoc]
    _ = system.observation ((bj ++ blockWord wt ext) ++ bi) :=
      system.observation_perm_proper_prefix h (hgroup.append_left _) hmproper _
    _ = system.observation (blockWord wt (j :: (ext ++ [i]))) := by
      simp [blockWord, List.flatMap_append, List.append_assoc, bi, bj, hiwt, hjwt]
    _ = _ := system.observation_blockWord_perm h hm wt hlabel
      (hlabel.nodup_iff.mpr (Finset.nodup_toList _))

theorem inner_exterior_swap_endpoints (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (r s : ℕ) {x y : List I}
    (hxi : i ∉ x) (hxj : j ∉ x) (hyi : i ∉ y) (hyj : j ∉ y) :
    @inner 𝕜 V _ (system.vector (x ++ List.replicate r i))
        (system.vector (y ++ List.replicate s j)) =
      @inner 𝕜 V _ (system.vector (x ++ List.replicate s j))
        (system.vector (y ++ List.replicate r i)) := by
  rw [system.inner_exterior_normal_form h hm hij r s hxi hxj hyi hyj,
    system.inner_exterior_normal_form h hm hij.symm s r hxj hxi hyj hyi]
  congr 2
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp_all [endpointWeight]

#print axioms inner_exterior_normal_form
#print axioms inner_exterior_swap_endpoints

end

end Genesis.WordSystem
