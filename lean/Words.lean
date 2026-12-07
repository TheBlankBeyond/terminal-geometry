import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finite

namespace Genesis

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- A probe and a family of operators. The adjoint identity uses the full scalar
inner product, which in Mathlib is linear in the second argument. -/
structure WordSystem (𝕜 V I : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] where
  operator : I → V →ₗ[𝕜] V
  probe : V
  probe_unit : ‖probe‖ = 1
  selfAdjoint : ∀ i x y, @inner 𝕜 V _ (operator i x) y = @inner 𝕜 V _ x (operator i y)

namespace WordSystem

variable (system : WordSystem 𝕜 V I)

/-- Lists are chronological: the head acts first. -/
def action (system : WordSystem 𝕜 V I) : List I → V →ₗ[𝕜] V
  | [] => LinearMap.id
  | i :: word => (action system word).comp (system.operator i)

def vector (word : List I) : V := system.action word system.probe

def observation (word : List I) : 𝕜 := @inner 𝕜 V _ system.probe (system.vector word)

/-- List permutation identifies exactly the words with equal inventories. -/
def SameInventory (a b : List I) : Prop := a.Perm b

def inventory [DecidableEq I] (word : List I) (label : I) : ℕ := word.count label

theorem sameInventory_iff [DecidableEq I] (a b : List I) :
    SameInventory a b ↔ inventory a = inventory b :=
  List.perm_iff_count.trans funext_iff.symm

def Proper (word : List I) : Prop := ∃ i, i ∉ word

def AgreeThrough (bound : ℕ) : Prop :=
  ∀ a b, SameInventory a b → a.length ≤ bound → system.observation a = system.observation b

def ProperVectorsThrough (bound : ℕ) : Prop :=
  ∀ a b, SameInventory a b → Proper a → a.length ≤ bound →
    system.vector a = system.vector b

def AgreeOnProper : Prop :=
  ∀ a b, SameInventory a b → Proper a → system.observation a = system.observation b

theorem action_append (a b : List I) (x : V) :
    system.action (a ++ b) x = system.action b (system.action a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons i a ih =>
      exact ih (system.operator i x)

theorem vector_append (a b : List I) :
    system.vector (a ++ b) = system.action b (system.vector a) :=
  system.action_append a b system.probe

theorem action_adjoint (word : List I) (x y : V) :
    @inner 𝕜 V _ (system.action word x) y = @inner 𝕜 V _ x (system.action word.reverse y) := by
  induction word generalizing x y with
  | nil => rfl
  | cons i word ih =>
      change @inner 𝕜 V _ (system.action word (system.operator i x)) y = _
      rw [ih, system.selfAdjoint, List.reverse_cons, system.action_append]
      rfl

theorem wordToGram (a b : List I) :
    @inner 𝕜 V _ (system.vector a) (system.vector b) = system.observation (b ++ a.reverse) := by
  rw [observation, system.vector_append]
  exact system.action_adjoint a system.probe (system.vector b)

theorem normSquareSwap (a b : List I) :
    (‖system.vector a - system.vector b‖ : 𝕜) ^ 2 =
      system.observation (a ++ a.reverse) - system.observation (b ++ a.reverse) -
      (system.observation (a ++ b.reverse) - system.observation (b ++ b.reverse)) := by
  rw [← inner_self_eq_norm_sq_to_K, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [system.wordToGram]

/-- The four readings in the squared distance have one inventory. For a finite
observation model the caller only needs equality for these three comparisons. -/
theorem vector_eq_of_swap_readings (a b : List I)
    (haa : system.observation (a ++ a.reverse) = system.observation (a ++ b.reverse))
    (hab : system.observation (a ++ a.reverse) = system.observation (b ++ a.reverse))
    (hbb : system.observation (a ++ a.reverse) = system.observation (b ++ b.reverse)) :
    system.vector a = system.vector b := by
  have h := system.normSquareSwap a b
  rw [← haa, ← hab, ← hbb, sub_self] at h
  rw [← inner_self_eq_norm_sq_to_K] at h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

theorem proper_vector_eq (h : system.AgreeOnProper)
    {a b : List I} (hab : SameInventory a b) (ha : Proper a) :
    system.vector a = system.vector b := by
  obtain ⟨i, hi⟩ := ha
  have hproper : Proper (a ++ a.reverse) :=
    ⟨i, by simpa [List.mem_append] using hi⟩
  apply system.vector_eq_of_swap_readings
  · exact h _ _ (List.Perm.append_left _ ((a.reverse_perm.trans hab).trans b.reverse_perm.symm)) hproper
  · exact h _ _ (List.Perm.append_right _ hab) hproper
  · exact h _ _ (hab.append ((a.reverse_perm.trans hab).trans b.reverse_perm.symm)) hproper

/-- A cutoff of twice the vector length suffices on proper scalar words.
The finite four-label witness uses the cutoff eight. -/
theorem proper_vector_eq_through (bound : ℕ)
    (h : ∀ a b, SameInventory a b → Proper a → a.length ≤ 2 * bound →
      system.observation a = system.observation b)
    {a b : List I} (hab : SameInventory a b) (ha : Proper a) (hlen : a.length ≤ bound) :
    system.vector a = system.vector b := by
  obtain ⟨i, hi⟩ := ha
  have hproper : Proper (a ++ a.reverse) :=
    ⟨i, by simpa [List.mem_append] using hi⟩
  have hlength : (a ++ a.reverse).length ≤ 2 * bound := by
    simp only [List.length_append, List.length_reverse]
    omega
  have hrev : a.reverse.Perm b.reverse := (a.reverse_perm.trans hab).trans b.reverse_perm.symm
  exact system.vector_eq_of_swap_readings a b
    (h _ _ (List.Perm.append_left _ hrev) hproper hlength)
    (h _ _ (List.Perm.append_right _ hab) hproper hlength)
    (h _ _ (hab.append hrev) hproper hlength)

def filtration (degree : ℕ) : Submodule 𝕜 V :=
  Submodule.span 𝕜 {v | ∃ word, word.length ≤ degree ∧ system.vector word = v}

def reachable : Submodule 𝕜 V := Submodule.span 𝕜 (Set.range system.vector)

theorem vector_mem_filtration {word : List I} {degree : ℕ} (h : word.length ≤ degree) :
    system.vector word ∈ system.filtration degree :=
  Submodule.subset_span ⟨word, h, rfl⟩

theorem vector_mem_reachable (word : List I) : system.vector word ∈ system.reachable :=
  Submodule.subset_span ⟨word, rfl⟩

theorem filtration_mono {first last : ℕ} (h : first ≤ last) :
    system.filtration first ≤ system.filtration last :=
  Submodule.span_le.mpr (by
    rintro _ ⟨word, hword, rfl⟩
    exact system.vector_mem_filtration (hword.trans h))

theorem filtration_le_reachable (degree : ℕ) : system.filtration degree ≤ system.reachable :=
  Submodule.span_le.mpr (by
    rintro _ ⟨word, _, rfl⟩
    exact system.vector_mem_reachable word)

theorem operator_mem_next_filtration (i : I) {degree : ℕ} {x : V}
    (hx : x ∈ system.filtration degree) :
    system.operator i x ∈ system.filtration (degree + 1) := by
  change x ∈ Submodule.span 𝕜 _ at hx
  refine Submodule.span_induction (p := fun x _ =>
    system.operator i x ∈ system.filtration (degree + 1))
    ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨word, hword, rfl⟩
    change system.action [i] (system.vector word) ∈ system.filtration (degree + 1)
    rw [← system.vector_append]
    apply system.vector_mem_filtration
    simpa using hword
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

theorem action_mem_add_filtration (word : List I) {degree : ℕ} {x : V}
    (hx : x ∈ system.filtration degree) :
    system.action word x ∈ system.filtration (degree + word.length) := by
  induction word generalizing degree x with
  | nil => simpa [action] using hx
  | cons i word ih =>
      have h := ih (system.operator_mem_next_filtration i hx)
      change system.action word (system.operator i x) ∈ system.filtration
        (degree + (i :: word).length)
      have hdegree : degree + 1 + word.length = degree + (i :: word).length := by
        simp only [List.length_cons]
        omega
      exact hdegree ▸ h

def reachableDimension : ℕ := Module.finrank 𝕜 system.reachable

/-- Equal-inventory words agree at every smaller degree, with a pair of
equal-inventory readings differing at the given degree. -/
def FirstContrast (degree : ℕ) : Prop :=
  system.AgreeThrough (degree - 1) ∧
    ∃ a b, a.length = degree ∧ SameInventory a b ∧
      system.observation a ≠ system.observation b

def restrictedCyclic (alphabet : Set I) : Submodule 𝕜 V :=
  Submodule.span 𝕜 {v | ∃ word, (∀ i ∈ word, i ∈ alphabet) ∧ system.vector word = v}

/-- Pairing with a short word annihilates the difference of two matched passes
whenever their combined length lies within the scalar observation horizon. -/
theorem inner_vector_sub_eq_zero (bound : ℕ) (h : system.AgreeThrough bound)
    {a b context : List I} (hab : SameInventory a b)
    (hlen : a.length + context.length ≤ bound) :
    @inner 𝕜 V _ (system.vector context) (system.vector a - system.vector b) = 0 := by
  rw [inner_sub_right, system.wordToGram, system.wordToGram, sub_eq_zero]
  apply h _ _ (List.Perm.append_right _ hab)
  simpa using hlen

/-- The operator difference in the order corresponding to terminals ending in
`i` and `j`, respectively. -/
def commutator (i j : I) : V →ₗ[𝕜] V :=
  (system.operator i).comp (system.operator j) -
    (system.operator j).comp (system.operator i)

theorem commutator_vector (i j : I) (word : List I) :
    system.commutator i j (system.vector word) =
      system.vector (word ++ [j, i]) - system.vector (word ++ [i, j]) := by
  simp only [commutator, LinearMap.sub_apply, LinearMap.comp_apply, system.vector_append]
  rfl

theorem commutator_kills_proper (i j : I) (word : List I)
    (h : SameInventory (word ++ [j, i]) (word ++ [i, j]) →
      system.vector (word ++ [j, i]) = system.vector (word ++ [i, j])) :
    system.commutator i j (system.vector word) = 0 := by
  rw [system.commutator_vector, sub_eq_zero]
  exact h (List.Perm.append_left word (List.Perm.swap i j []))

theorem commutator_kills_cyclic (h : system.AgreeOnProper)
    {alphabet : Set I} (ha : ∃ k, k ∉ alphabet) {i j : I}
    (hi : i ∈ alphabet) (hj : j ∈ alphabet) {x : V}
    (hx : x ∈ system.restrictedCyclic alphabet) : system.commutator i j x = 0 := by
  obtain ⟨k, hk⟩ := ha
  change x ∈ Submodule.span 𝕜 _ at hx
  refine Submodule.span_induction (p := fun y _ => system.commutator i j y = 0)
    ?_ (map_zero _) ?_ ?_ hx
  · rintro _ ⟨word, hw, rfl⟩
    apply system.commutator_kills_proper _ _ _
    intro hperm
    apply system.proper_vector_eq h hperm
    refine ⟨k, ?_⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (hkw | rfl | rfl)
    · exact hk (hw _ hkw)
    · exact hk hj
    · exact hk hi
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

/-- Pair the appended commutator against the difference it produces on its
exterior facet. This is a linear functional over the entire scalar field. -/
def exteriorFunctional (i j : I) (suffix : List I) (difference : V) : V →ₗ[𝕜] 𝕜 where
  toFun x := @inner 𝕜 V _ difference (system.commutator i j (system.action suffix x))
  map_add' x y := by simp only [map_add, inner_add_right]
  map_smul' c x := by simp only [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]

/-- The exterior test isolates its squarefree inventory among all words of at
most that degree. The two lists split the exterior of the terminal pair. -/
theorem exterior_separation {i j : I} {target suffix : List I}
    (h : ∀ a b, SameInventory a b → Proper a → a.length ≤ target.length + suffix.length + 2 →
      system.vector a = system.vector b)
    (hn : (target ++ suffix).Nodup) (hi : i ∉ target ++ suffix)
    (hj : j ∉ target ++ suffix)
    (hne : system.vector ((target ++ suffix) ++ [j, i]) ≠
      system.vector ((target ++ suffix) ++ [i, j])) :
    ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector target) ≠ 0 ∧
      ∀ word, word.length ≤ target.length → ¬ SameInventory target word →
        test (system.vector word) = 0 := by
  let difference := system.commutator i j (system.vector (target ++ suffix))
  have hd : difference ≠ 0 := by
    dsimp [difference]
    rw [system.commutator_vector]
    exact fun hz => hne (sub_eq_zero.mp hz)
  refine ⟨system.exteriorFunctional i j suffix difference, ?_, ?_⟩
  · change @inner 𝕜 V _ difference
      (system.commutator i j (system.action suffix (system.vector target))) ≠ 0
    rw [← system.vector_append]
    exact fun hz => hd (inner_self_eq_zero.mp hz)
  · intro word hlen hperm
    classical
    have hmissing : ∃ k ∈ target, k ∉ word := by
      apply Classical.byContradiction
      intro hno
      have hs : target ⊆ word := fun k hk => Classical.byContradiction
        (fun hkw => hno ⟨k, hk, hkw⟩)
      have htarget := (List.nodup_append.mp hn).1
      obtain ⟨w, hp, hsub⟩ := htarget.subperm hs
      have hw : w = word := hsub.eq_of_length_le (by simpa only [hp.length_eq] using hlen)
      exact hperm (by simpa only [hw] using hp.symm)
    obtain ⟨k, hkt, hkw⟩ := hmissing
    have hks : k ∉ suffix := fun hks => (List.disjoint_left.mp
      (List.disjoint_of_nodup_append hn)) hkt hks
    have hki : k ≠ i := fun he => hi (he ▸ List.mem_append_left suffix hkt)
    have hkj : k ≠ j := fun he => hj (he ▸ List.mem_append_left suffix hkt)
    have hproper : Proper ((word ++ suffix) ++ [j, i]) :=
      ⟨k, by simp [List.mem_append, hkw, hks, hki, hkj]⟩
    change @inner 𝕜 V _ difference (system.commutator i j
      (system.action suffix (system.vector word))) = 0
    rw [← system.vector_append, system.commutator_kills_proper i j _ (fun hp =>
      h _ _ hp hproper (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)),
      inner_zero_right]

section Terminals

variable [Fintype I] [DecidableEq I]

/-- A full pass ends in the specified label. Its stem lists the other labels
once, in the order supplied by the finite alphabet. -/
def terminalWord (i : I) : List I := (Finset.univ.erase i).toList ++ [i]

def terminal (i : I) : V := system.vector (terminalWord i)

def terminalDifferences : Submodule 𝕜 V :=
  Submodule.span 𝕜 {v | ∃ i j, system.terminal i - system.terminal j = v}

def terminalRank : ℕ := Module.finrank 𝕜 system.terminalDifferences

def absoluteGram (i j : I) : 𝕜 := @inner 𝕜 V _ (system.terminal i) (system.terminal j)

def differenceGram (reference i j : I) : 𝕜 :=
  @inner 𝕜 V _ (system.terminal i - system.terminal reference)
    (system.terminal j - system.terminal reference)

theorem terminalWord_nodup (i : I) : (terminalWord i).Nodup := by
  rw [terminalWord, List.nodup_append]
  exact ⟨Finset.nodup_toList _, by simp, by simp [List.disjoint_left]⟩

theorem mem_terminalWord (i k : I) : k ∈ terminalWord i := by
  by_cases hk : k = i <;> simp [terminalWord, hk]

theorem terminalWord_perm (i j : I) : (terminalWord i).Perm (terminalWord j) :=
  (List.perm_ext_iff_of_nodup (terminalWord_nodup i) (terminalWord_nodup j)).mpr
    (fun k => iff_of_true (mem_terminalWord i k) (mem_terminalWord j k))

theorem length_terminalWord (i : I) : (terminalWord i).length = Fintype.card I := by
  have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ i
  simpa [terminalWord, Finset.length_toList] using Finset.card_erase_add_one hi

/-- The canonical pass agrees with any full pass ending in the same label. -/
theorem terminal_of_prefix (h : system.ProperVectorsThrough (Fintype.card I)) {i : I} {stem : List I}
    (hp : stem.Nodup) (hmem : ∀ k, k ∈ stem ↔ k ≠ i) :
    system.vector (stem ++ [i]) = system.terminal i := by
  have hperm : stem.Perm (Finset.univ.erase i).toList :=
    (List.perm_ext_iff_of_nodup hp (Finset.nodup_toList _)).mpr (by simp [hmem])
  have hlen : stem.length ≤ Fintype.card I := by
    rw [hperm.length_eq, ← length_terminalWord i]
    simp [terminalWord]
  rw [terminal, terminalWord, system.vector_append, system.vector_append,
    h _ _ hperm ⟨i, fun hi => (hmem i).mp hi rfl⟩ hlen]

theorem terminalDifferences_orthogonal
    (h : system.AgreeThrough (2 * Fintype.card I - 1))
    (hm : 1 ≤ Fintype.card I)
    {x y : V} (hx : x ∈ system.filtration (Fintype.card I - 1))
    (hy : y ∈ system.terminalDifferences) : @inner 𝕜 V _ x y = 0 := by
  change y ∈ Submodule.span 𝕜 _ at hy
  refine Submodule.span_induction (p := fun y _ => @inner 𝕜 V _ x y = 0)
    ?_ (inner_zero_right _) ?_ ?_ hy
  · rintro _ ⟨i, j, rfl⟩
    change x ∈ Submodule.span 𝕜 _ at hx
    refine Submodule.span_induction (p := fun x _ => @inner 𝕜 V _ x _ = 0)
      ?_ (inner_zero_left _) ?_ ?_ hx
    · rintro _ ⟨word, hlen, rfl⟩
      exact system.inner_vector_sub_eq_zero _ h (terminalWord_perm i j)
        (by rw [length_terminalWord]; omega)
    · intro a b _ _ ha hb
      simp [inner_add_left, ha, hb]
    · intro a b _ hb
      simp [inner_smul_left, hb]
  · intro a b _ _ ha hb
    simp [inner_add_right, ha, hb]
  · intro a b _ hb
    simp [inner_smul_right, hb]

theorem terminal_exterior_separation (h : system.ProperVectorsThrough (Fintype.card I))
    {i j : I} (hij : i ≠ j) (hne : system.terminal i ≠ system.terminal j)
    (target : Finset I) (hi : i ∉ target) (hj : j ∉ target) :
    ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector target.toList) ≠ 0 ∧
      ∀ word, word.length ≤ target.card → ¬ SameInventory target.toList word →
        test (system.vector word) = 0 := by
  let suffix := ((Finset.univ.erase i).erase j) \ target
  let exterior := target.toList ++ suffix.toList
  have hmem (k : I) : k ∈ exterior ↔ k ≠ i ∧ k ≠ j := by
    simp only [exterior, suffix, List.mem_append, Finset.mem_toList, Finset.mem_sdiff,
      Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hk : k ∈ target
    · have hki : k ≠ i := fun he => hi (he ▸ hk)
      have hkj : k ≠ j := fun he => hj (he ▸ hk)
      simp [hk, hki, hkj]
    · simp [hk, and_comm]
  have hn : exterior.Nodup := by
    refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, List.disjoint_left.mpr ?_⟩
    intro k hk hks
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hks)).2 (Finset.mem_toList.mp hk)
  have hpass (a b : I) (hab : a ≠ b) (hm : ∀ k, k ∈ exterior ↔ k ≠ a ∧ k ≠ b) :
      system.vector (exterior ++ [b, a]) = system.terminal a := by
    change system.vector (exterior ++ ([b] ++ [a])) = _
    rw [← List.append_assoc]
    apply system.terminal_of_prefix h
    · refine List.nodup_append.mpr ⟨hn, by simp, List.disjoint_left.mpr ?_⟩
      intro k hk hkb
      exact (hm k).mp hk |>.2 (List.mem_singleton.mp hkb)
    · intro k
      simp only [List.mem_append, List.mem_singleton, hm]
      by_cases he : k = b
      · simp [he, hab.symm]
      · simp [he]
  have hleft := hpass i j hij hmem
  have hright := hpass j i hij.symm (fun k => (hmem k).trans and_comm)
  have hd : system.vector (exterior ++ [j, i]) ≠ system.vector (exterior ++ [i, j]) :=
    by simpa only [hleft, hright] using hne
  have hfull : (exterior ++ [j, i]).Perm (terminalWord i) := by
    refine (List.perm_ext_iff_of_nodup ?_ (terminalWord_nodup i)).mpr ?_
    · refine List.nodup_append.mpr ⟨hn, by simp [hij.symm], List.disjoint_left.mpr ?_⟩
      intro k hk hki
      have h := (hmem k).mp hk
      simp [h.1, h.2] at hki
    · intro k
      rw [iff_true_intro (mem_terminalWord i k)]
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [List.mem_append, hmem, hki, hkj]
  have hlength : target.toList.length + suffix.toList.length + 2 = Fintype.card I := by
    simpa [exterior, length_terminalWord] using hfull.length_eq
  simpa only [Finset.length_toList] using
    system.exterior_separation (fun a b hp hproper hlen =>
      h a b hp hproper (by rwa [← hlength])) hn (show i ∉ exterior from fun hx => (hmem i).mp hx |>.1 rfl)
      (show j ∉ exterior from fun hx => (hmem j).mp hx |>.2 rfl) hd

/-- Manuscript Lemma 2.1 (W). An equal-length or shorter competing word is
annihilated unless it has the target inventory. In particular the functional
vanishes on the preceding filtration layer, which is zero in degree zero. -/
theorem wordAndGradeTests (hm : 3 ≤ Fintype.card I)
    (h : system.AgreeOnProper)
    (hearly : system.AgreeThrough (2 * Fintype.card I - 1)) :
    (∀ a b, SameInventory a b → Proper a → system.vector a = system.vector b) ∧
    (∀ alphabet : Set I, (∃ k, k ∉ alphabet) →
      ∀ i ∈ alphabet, ∀ j ∈ alphabet, ∀ x ∈ system.restrictedCyclic alphabet,
        system.operator i (system.operator j x) = system.operator j (system.operator i x)) ∧
    (∀ x ∈ system.filtration (Fintype.card I - 1),
      ∀ y ∈ system.terminalDifferences, @inner 𝕜 V _ x y = 0) ∧
    (∀ i j, i ≠ j → system.terminal i ≠ system.terminal j →
      ∀ target : Finset I, i ∉ target → j ∉ target →
      ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector target.toList) ≠ 0 ∧
        (∀ word, word.length ≤ target.card → ¬ SameInventory target.toList word →
          test (system.vector word) = 0) ∧
        (∀ degree < target.card, system.filtration degree ≤ LinearMap.ker test)) := by
  refine ⟨fun _ _ => system.proper_vector_eq h, ?_,
    fun _ hx _ hy => system.terminalDifferences_orthogonal hearly (by omega) hx hy, ?_⟩
  · intro alphabet ha i hi j hj x hx
    exact sub_eq_zero.mp (system.commutator_kills_cyclic h ha hi hj hx)
  · intro i j hij hne target hi hj
    obtain ⟨test, htest, hkill⟩ := system.terminal_exterior_separation
      (fun _ _ hp hproper _ => system.proper_vector_eq h hp hproper) hij hne target hi hj
    refine ⟨test, htest, hkill, fun degree hdegree => Submodule.span_le.mpr ?_⟩
    rintro _ ⟨word, hlen, rfl⟩
    apply LinearMap.mem_ker.mpr
    refine hkill _ (by omega) (fun hperm => ?_)
    have heq := hperm.length_eq
    rw [Finset.length_toList] at heq
    omega

end Terminals

#print axioms wordToGram
#print axioms normSquareSwap
#print axioms proper_vector_eq_through
#print axioms wordAndGradeTests

end WordSystem
end
end Genesis
