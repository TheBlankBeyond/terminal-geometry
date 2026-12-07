import FullPasses
import Omission
import ZeroRankBlocks

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I]
variable (system : WordSystem 𝕜 V I)

omit [Fintype I] [DecidableEq I] in
private theorem observation_append_congr_vector {a b : List I} (r : List I)
    (hv : system.vector a = system.vector b) :
    system.observation (a ++ r) = system.observation (b ++ r) := by
  unfold observation
  rw [system.vector_append a r, system.vector_append b r, hv]

theorem observation_swap_of_short_prefix (h : system.AgreeOnProper)
    (hm : 0 < Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    (p q : List I) (i j : I) (hp : p.length + 2 ≤ Fintype.card I) :
    system.observation (p ++ i :: j :: q) = system.observation (p ++ j :: i :: q) := by
  rw [show p ++ i :: j :: q = (p ++ [i, j]) ++ q by simp [List.append_assoc],
    show p ++ j :: i :: q = (p ++ [j, i]) ++ q by simp [List.append_assoc]]
  apply system.observation_append_congr_vector q
  apply system.vector_eq_through_full_of_coincident h hm hterm
  · exact List.Perm.append_left p (List.Perm.swap j i [])
  · simpa using hp

theorem observation_swap_of_short_suffix (h : system.AgreeOnProper)
    (hm : 0 < Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    (p q : List I) (i j : I) (hq : q.length + 2 ≤ Fintype.card I) :
    system.observation (p ++ i :: j :: q) = system.observation (p ++ j :: i :: q) := by
  have hs := system.observation_swap_of_short_prefix h hm hterm q.reverse p.reverse j i
    (by simpa using hq)
  apply star_injective
  rw [system.star_observation_eq_reverse, system.star_observation_eq_reverse]
  simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using hs

/-- At the first even horizon, a contrast with coincident terminals must
arise from a swap across the middle. -/
theorem exists_nonzero_middle_swap (h : system.AgreeOnProper)
    (hm : 1 ≤ Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    (hcontrast : system.FirstContrast (2 * Fintype.card I)) :
    ∃ (p q : List I) (i j : I),
      p.length = Fintype.card I - 1 ∧ q.length = Fintype.card I - 1 ∧
      system.observation (p ++ i :: j :: q) ≠ system.observation (p ++ j :: i :: q) := by
  obtain ⟨_, a, b, ha, hab, hne⟩ := hcontrast
  apply Classical.byContradiction
  intro hn
  apply hne
  apply eq_of_contextual_adjacent_swaps system.observation (2 * Fintype.card I) _ hab ha
  intro p q i j hlen
  by_cases hp : p.length + 2 ≤ Fintype.card I
  · exact system.observation_swap_of_short_prefix h hm hterm p q i j hp
  by_cases hq : q.length + 2 ≤ Fintype.card I
  · exact system.observation_swap_of_short_suffix h hm hterm p q i j hq
  simp only [List.length_append, List.length_cons] at hlen
  exact Classical.byContradiction (fun hne => hn ⟨p, q, i, j, by omega, by omega, hne⟩)

/-- The middle swap can be written as the commutator paired with the two
words of length one less than the full alphabet. -/
theorem exists_nonzero_middle_pairing (h : system.AgreeOnProper)
    (hm : 1 ≤ Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    (hcontrast : system.FirstContrast (2 * Fintype.card I)) :
    ∃ (p q : List I) (i j : I),
      p.length = Fintype.card I - 1 ∧ q.length = Fintype.card I - 1 ∧
      @inner 𝕜 V _ (system.vector q) (system.commutator i j (system.vector p)) ≠ 0 := by
  obtain ⟨p, q, i, j, hp, hq, hne⟩ := system.exists_nonzero_middle_swap h hm hterm hcontrast
  refine ⟨p, q.reverse, j, i, hp, by simpa using hq, ?_⟩
  rw [system.commutator_vector, inner_sub_right, system.wordToGram,
    system.wordToGram, List.reverse_reverse, sub_ne_zero]
  simpa [List.append_assoc] using hne

#print axioms exists_nonzero_middle_pairing

end

end Genesis.WordSystem

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I]
variable (system : WordSystem 𝕜 V I)

def exteriorVector (i j : I) : V := system.vector (exteriorLabels i j).toList

omit [Fintype I] [DecidableEq I] in
def repeatVector (word : List I) (i : I) (n : ℕ) : V :=
  system.vector (word ++ List.replicate n i)

omit [Fintype I] [DecidableEq I] in
theorem repeatVector_succ (word : List I) (i : I) (n : ℕ) :
    system.repeatVector word i (n + 1) = system.operator i (system.repeatVector word i n) := by
  rw [repeatVector, List.replicate_add, ← List.append_assoc, system.vector_append]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem repeatVector_one (word : List I) (i : I) :
    system.repeatVector word i 1 = system.operator i (system.vector word) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, system.repeatVector_succ]
  simp [repeatVector]

theorem exteriorLabels_misses_left (i j : I) : i ∉ (exteriorLabels i j).toList := by
  simp [exteriorLabels]

theorem exteriorLabels_misses_right (i j : I) : j ∉ (exteriorLabels i j).toList := by
  simp [exteriorLabels]

theorem exteriorLabels_comm (i j : I) : exteriorLabels i j = exteriorLabels j i := by
  ext k
  simp [exteriorLabels, and_comm]

theorem exteriorVector_comm (i j : I) : system.exteriorVector i j = system.exteriorVector j i := by
  unfold exteriorVector
  rw [exteriorLabels_comm]

theorem exterior_terminal_products_eq (h : system.AgreeOnProper)
    (hterm : ∀ i j, system.terminal i = system.terminal j) {i j : I} (hij : i ≠ j) :
    system.operator i (system.operator j (system.exteriorVector i j)) =
      system.operator j (system.operator i (system.exteriorVector i j)) := by
  apply sub_eq_zero.mp
  change system.commutator i j (system.exteriorVector i j) = 0
  unfold exteriorVector exteriorLabels
  rw [← system.terminal_sub_eq_commutator
    (fun _ _ hp hproper _ => system.proper_vector_eq h hp hproper) hij, hterm i j, sub_self]

omit [Fintype I] [DecidableEq I] in
theorem inner_commutator_split (i j : I) (x y : V) :
    @inner 𝕜 V _ x (system.commutator i j y) =
      @inner 𝕜 V _ (system.operator i x) (system.operator j y) -
        @inner 𝕜 V _ (system.operator j x) (system.operator i y) := by
  unfold commutator
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_right, system.selfAdjoint]

omit [Fintype I] [DecidableEq I] in
theorem inner_commutator_flip (i j : I) (x y : V) :
    @inner 𝕜 V _ y (system.commutator i j x) =
      -star (@inner 𝕜 V _ x (system.commutator i j y)) := by
  have hs : star (@inner 𝕜 V _ x (system.commutator i j y)) =
      - @inner 𝕜 V _ y (system.commutator i j x) :=
    (inner_conj_symm _ _).trans (system.commutator_skewAdjoint i j y x)
  rw [hs, neg_neg]

omit [Fintype I] [DecidableEq I] in
theorem commutator_flip (i j : I) : system.commutator j i = -system.commutator i j := by
  ext x
  simp only [commutator, LinearMap.sub_apply, LinearMap.neg_apply, neg_sub]

theorem exterior_pairing_real (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (r s : ℕ) {x y : List I}
    (hxi : i ∉ x) (hxj : j ∉ x) (hyi : i ∉ y) (hyj : j ∉ y) :
    star (@inner 𝕜 V _ (system.repeatVector x i r) (system.repeatVector y j s)) =
      @inner 𝕜 V _ (system.repeatVector x i r) (system.repeatVector y j s) := by
  unfold repeatVector
  rw [system.inner_exterior_normal_form h hm hij r s hxi hxj hyi hyj]
  exact system.star_observation_blockWord h hm _ (Finset.nodup_toList _)

theorem commutator_pairing_of_exterior (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) {x y : List I}
    (hxi : i ∉ x) (hxj : j ∉ x) (hyi : i ∉ y) (hyj : j ∉ y) :
    @inner 𝕜 V _ (system.vector x) (system.commutator i j (system.vector y)) = 0 := by
  rw [system.inner_commutator_split, sub_eq_zero]
  have he := system.inner_exterior_swap_endpoints h hm hij 1 1 hxi hxj hyi hyj
  change @inner 𝕜 V _ (system.repeatVector x i 1) (system.repeatVector y j 1) =
    @inner 𝕜 V _ (system.repeatVector x j 1) (system.repeatVector y i 1) at he
  simpa only [system.repeatVector_one] using he

theorem commutator_pairing_endpoint_exterior (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    {i j : I} (hij : i ≠ j) {y : List I} (hyi : i ∉ y) (hyj : j ∉ y) :
    @inner 𝕜 V _ (system.operator i (system.exteriorVector i j))
      (system.commutator i j (system.vector y)) = 0 := by
  let x := (exteriorLabels i j).toList
  have he := system.inner_exterior_swap_endpoints h hm hij 2 1
    (x := x) (exteriorLabels_misses_left i j) (exteriorLabels_misses_right i j)
    hyi hyj
  change @inner 𝕜 V _ (system.repeatVector x i (1 + 1)) (system.repeatVector y j 1) =
    @inner 𝕜 V _ (system.repeatVector x j 1) (system.repeatVector y i (1 + 1)) at he
  simp only [system.repeatVector_succ x i 1, system.repeatVector_succ y i 1,
    system.repeatVector_one] at he
  rw [system.inner_commutator_split, sub_eq_zero,
    ← system.exterior_terminal_products_eq h hterm hij,
    system.selfAdjoint i (system.operator j (system.exteriorVector i j)) _]
  exact he

theorem commutator_pairing_endpoint_diagonal (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    {i j : I} (hij : i ≠ j) :
    @inner 𝕜 V _ (system.operator i (system.exteriorVector i j))
      (system.commutator i j (system.operator i (system.exteriorVector i j))) = 0 := by
  let v := system.exteriorVector i j
  let a := system.operator i (system.operator i v)
  let b := system.operator j (system.operator i v)
  have hreal := system.exterior_pairing_real h hm hij 3 1
    (exteriorLabels_misses_left i j) (exteriorLabels_misses_right i j)
    (exteriorLabels_misses_left i j) (exteriorLabels_misses_right i j)
  change star (@inner 𝕜 V _ (system.repeatVector (exteriorLabels i j).toList i ((1 + 1) + 1))
      (system.repeatVector (exteriorLabels i j).toList j 1)) = _ at hreal
  simp only [system.repeatVector_succ (exteriorLabels i j).toList i (1 + 1),
    system.repeatVector_succ (exteriorLabels i j).toList i 1, system.repeatVector_one] at hreal
  have heq : @inner 𝕜 V _ a b = @inner 𝕜 V _ (system.operator i a) (system.operator j v) := by
    change @inner 𝕜 V _ a (system.operator j (system.operator i (system.exteriorVector i j))) = _
    rw [← system.exterior_terminal_products_eq h hterm hij, ← system.selfAdjoint]
  rw [system.inner_commutator_split, sub_eq_zero]
  change @inner 𝕜 V _ a b = @inner 𝕜 V _ b a
  calc
    _ = star (@inner 𝕜 V _ a b) := by
      rw [heq]
      exact hreal.symm
    _ = _ := inner_conj_symm _ _

theorem terminal_eq_exterior_product (h : system.AgreeOnProper) {i j : I} (hij : i ≠ j) :
    system.terminal i = system.operator i (system.operator j (system.exteriorVector i j)) := by
  let ext := (exteriorLabels i j).toList
  have hmem (k : I) : k ∈ ext ↔ k ≠ i ∧ k ≠ j := by simp [ext, exteriorLabels, and_comm]
  have hs : system.vector ((ext ++ [j]) ++ [i]) = system.terminal i := by
    apply system.terminal_of_prefix
      (fun _ _ hp hproper _ => system.proper_vector_eq h hp hproper)
    · refine List.nodup_append.mpr ⟨Finset.nodup_toList _, by simp, List.disjoint_left.mpr ?_⟩
      intro k hk hkj
      exact (hmem k).mp hk |>.2 (List.mem_singleton.mp hkj)
    · intro k
      simp only [List.mem_append, List.mem_singleton, hmem]
      by_cases hk : k = j
      · simp [hk, hij.symm]
      · simp [hk]
  rw [system.vector_append (ext ++ [j]) [i], system.vector_append ext [j]] at hs
  exact hs.symm

def balancedReading : 𝕜 :=
  system.observation (blockWord (fun _ : I => 2) (Finset.univ : Finset I).toList)

def balancedDefect (i : I) : 𝕜 :=
  system.balancedReading - @inner 𝕜 V _ (system.terminal i) (system.terminal i)

theorem commutator_pairing_mixed (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (hterm : ∀ i j, system.terminal i = system.terminal j) {i j : I} (hij : i ≠ j) :
    @inner 𝕜 V _ (system.operator i (system.exteriorVector i j))
      (system.commutator i j (system.operator j (system.exteriorVector i j))) =
    system.balancedDefect i := by
  let ext := (exteriorLabels i j).toList
  have hwt : endpointWeight i j 2 2 ext ext = fun _ => 2 := by
    funext k
    by_cases hki : k = i
    · simp [endpointWeight, hki]
    · by_cases hkj : k = j
      · simp [endpointWeight, hki, hkj]
      · have hk : k ∈ ext := by simp [ext, exteriorLabels, hki, hkj]
        rw [endpointWeight, if_neg hki, if_neg hkj, List.count_append, List.count_reverse,
          List.count_eq_one_of_mem (Finset.nodup_toList _) hk]
  have hn := system.inner_exterior_normal_form h hm hij 2 2
    (x := ext) (y := ext) (exteriorLabels_misses_left i j) (exteriorLabels_misses_right i j)
    (exteriorLabels_misses_left i j) (exteriorLabels_misses_right i j)
  rw [hwt] at hn
  change @inner 𝕜 V _ (system.repeatVector ext i (1 + 1))
    (system.repeatVector ext j (1 + 1)) = system.balancedReading at hn
  simp only [system.repeatVector_succ ext i 1, system.repeatVector_succ ext j 1,
    system.repeatVector_one] at hn
  change @inner 𝕜 V _ (system.operator i (system.operator i (system.exteriorVector i j)))
    (system.operator j (system.operator j (system.exteriorVector i j))) =
      system.balancedReading at hn
  have hijEq := system.terminal_eq_exterior_product h hij
  have hjiEq := system.terminal_eq_exterior_product h hij.symm
  rw [system.exteriorVector_comm j i] at hjiEq
  rw [system.inner_commutator_split, hn, ← hjiEq, ← hijEq, hterm j i, balancedDefect]

#print axioms commutator_pairing_mixed

end

end Genesis.WordSystem

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I]
variable (system : WordSystem 𝕜 V I)

def middlePair (i j a b : I) : 𝕜 :=
  @inner 𝕜 V _ (system.operator a (system.exteriorVector i j))
    (system.commutator i j (system.operator b (system.exteriorVector i j)))

theorem middlePair_flip (i j a b : I) :
    system.middlePair i j b a = -star (system.middlePair i j a b) :=
  system.inner_commutator_flip i j _ _

theorem middlePair_reverse_labels (i j a b : I) :
    system.middlePair j i a b = -system.middlePair i j a b := by
  unfold middlePair
  rw [system.exteriorVector_comm j i, system.commutator_flip i j,
    LinearMap.neg_apply, inner_neg_right]

theorem middlePair_left_eq_zero (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    {i j b : I} (hij : i ≠ j) (hb : b ≠ j) :
    system.middlePair i j i b = 0 := by
  by_cases hbi : b = i
  · subst b
    exact system.commutator_pairing_endpoint_diagonal h hm hterm hij
  · let ext := (exteriorLabels i j).toList
    have hbi' : i ∉ ext ++ [b] := by simp [ext, exteriorLabels, List.mem_append, Ne.symm hbi]
    have hbj' : j ∉ ext ++ [b] := by simp [ext, exteriorLabels, List.mem_append, hb.symm]
    have hp := system.commutator_pairing_endpoint_exterior h hm hterm hij hbi' hbj'
    rw [system.vector_append ext [b]] at hp
    exact hp

theorem middlePair_eq_zero_of_defect (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    {i j : I} (hij : i ≠ j) (hd : system.balancedDefect i = 0) (a b : I) :
    system.middlePair i j a b = 0 := by
  have hleft (i j : I) (hij : i ≠ j) (hd : system.balancedDefect i = 0) (b : I) :
      system.middlePair i j i b = 0 := by
    by_cases hb : b = j
    · subst b
      exact (system.commutator_pairing_mixed h hm hterm hij).trans hd
    · exact system.middlePair_left_eq_zero h hm hterm hij hb
  have hi (b : I) := hleft i j hij hd b
  have hj (b : I) : system.middlePair i j j b = 0 := by
    have hd' : system.balancedDefect j = 0 := by
      unfold balancedDefect at hd ⊢
      rwa [hterm j i]
    have hp := hleft j i hij.symm hd' b
    rw [system.middlePair_reverse_labels, neg_eq_zero] at hp
    exact hp
  by_cases hai : a = i
  · subst a
    exact hi b
  by_cases haj : a = j
  · subst a
    exact hj b
  by_cases hbi : b = i
  · subst b
    rw [system.middlePair_flip, hi a, star_zero, neg_zero]
  by_cases hbj : b = j
  · subst b
    rw [system.middlePair_flip, hj a, star_zero, neg_zero]
  let ext := (exteriorLabels i j).toList
  have ha₁ : i ∉ ext ++ [a] := by simp [ext, exteriorLabels, List.mem_append, Ne.symm hai]
  have ha₂ : j ∉ ext ++ [a] := by simp [ext, exteriorLabels, List.mem_append, Ne.symm haj]
  have hb₁ : i ∉ ext ++ [b] := by simp [ext, exteriorLabels, List.mem_append, Ne.symm hbi]
  have hb₂ : j ∉ ext ++ [b] := by simp [ext, exteriorLabels, List.mem_append, Ne.symm hbj]
  have hp := system.commutator_pairing_of_exterior h hm hij ha₁ ha₂ hb₁ hb₂
  rw [system.vector_append ext [a], system.vector_append ext [b]] at hp
  exact hp

omit [Fintype I] [DecidableEq I] in
theorem commutator_word_eq_zero_if_exterior_missing (h : system.AgreeOnProper)
    {i j k : I} (hki : k ≠ i) (hkj : k ≠ j) {p : List I} (hk : k ∉ p) :
    system.commutator i j (system.vector p) = 0 := by
  apply system.commutator_kills_proper i j p
  intro hp
  exact system.proper_vector_eq h hp ⟨k, by simp [List.mem_append, hk, hki, hkj]⟩

theorem exteriorLabels_card {i j : I} (hij : i ≠ j) :
    (exteriorLabels i j).card = Fintype.card I - 2 := by
  have hi := Finset.card_erase_add_one (Finset.mem_univ i)
  have hj := Finset.card_erase_add_one
    (show j ∈ (Finset.univ : Finset I).erase i by simp [hij.symm])
  rw [Finset.card_univ] at hi
  change ((Finset.univ.erase i).erase j).card = _
  omega

theorem middle_context_vector (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) {word : List I} (hlen : word.length = Fintype.card I - 1)
    (hcover : ∀ k ∈ exteriorLabels i j, k ∈ word) :
    ∃ a, word.Perm ((exteriorLabels i j).toList ++ [a]) ∧
      system.vector word = system.operator a (system.exteriorVector i j) := by
  let ext := (exteriorLabels i j).toList
  have hn : ext.Nodup := Finset.nodup_toList _
  have hsub : ext ⊆ word := fun k hk => hcover k (Finset.mem_toList.mp hk)
  obtain ⟨v, hv, he⟩ := List.subperm_iff.mp (hn.subperm hsub)
  obtain ⟨tail, ht⟩ := he.exists_perm_append
  have hp := ht.symm.trans hv
  have htail : tail.length = 1 := by
    have hlen' := hp.length_eq
    have hext : ext.length = Fintype.card I - 2 := by
      exact (Finset.length_toList _).trans (exteriorLabels_card hij)
    rw [List.length_append, hext, hlen] at hlen'
    omega
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp htail
  refine ⟨a, hp.symm, ?_⟩
  have heq := system.proper_vector_eq h hp.symm
    (proper_of_length_lt_card (by omega : word.length < Fintype.card I))
  rw [system.vector_append ext [a]] at heq
  exact heq

theorem balancedDefect_nonzero (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (hterm : ∀ i j, system.terminal i = system.terminal j)
    (hcontrast : system.FirstContrast (2 * Fintype.card I)) (reference : I) :
    system.balancedDefect reference ≠ 0 := by
  obtain ⟨p, q, i, j, hp, hq, hne⟩ :=
    system.exists_nonzero_middle_pairing h (by omega) hterm hcontrast
  have hij : i ≠ j := by
    intro he
    subst j
    apply hne
    simp [commutator]
  have hcoverp (k : I) (hk : k ∈ exteriorLabels i j) : k ∈ p := by
    by_contra hk'
    have hnk : k ≠ i ∧ k ≠ j := by simpa [exteriorLabels, and_comm] using hk
    exact hne (by
      rw [system.commutator_word_eq_zero_if_exterior_missing h hnk.1 hnk.2 hk',
        inner_zero_right])
  have hcoverq (k : I) (hk : k ∈ exteriorLabels i j) : k ∈ q := by
    by_contra hk'
    have hnk : k ≠ i ∧ k ≠ j := by simpa [exteriorLabels, and_comm] using hk
    have hz := system.commutator_word_eq_zero_if_exterior_missing h hnk.1 hnk.2 hk'
    have hv := system.commutator_skewAdjoint i j (system.vector q) (system.vector p)
    rw [hz, inner_zero_left] at hv
    exact hne (neg_eq_zero.mp hv.symm)
  obtain ⟨a, _, ha⟩ := system.middle_context_vector h hm hij hq hcoverq
  obtain ⟨b, _, hb⟩ := system.middle_context_vector h hm hij hp hcoverp
  intro hd
  have hd' : system.balancedDefect i = 0 := by
    unfold balancedDefect at hd ⊢
    rwa [hterm i reference]
  apply hne
  rw [ha, hb]
  exact system.middlePair_eq_zero_of_defect h hm hterm hij hd' a b

#print axioms balancedDefect_nonzero

end

end Genesis.WordSystem
