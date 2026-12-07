import Words
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup

namespace Genesis.ZeroRankAttainment

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Site (I : Type*) [Fintype I] := {s : Finset I // s ≠ Finset.univ}
abbrev Space (𝕜 I : Type*) [RCLike 𝕜] [Fintype I] := EuclideanSpace 𝕜 (Site I)

def toggle (i : I) (s : Finset I) : Finset I :=
  if i ∈ s then s.erase i else insert i s

omit [Fintype I] in
theorem toggle_involutive (i : I) : Function.Involutive (toggle i) := by
  intro s
  by_cases h : i ∈ s
  · simp [toggle, h, Finset.insert_erase h]
  · simp [toggle, h]

omit [Fintype I] in
theorem toggle_eq_iff (i : I) (s t : Finset I) : toggle i s = t ↔ toggle i t = s := by
  constructor <;> intro h <;> rw [← h, toggle_involutive]

theorem card_site : Fintype.card (Site I) = 2 ^ Fintype.card I - 1 := by
  rw [Fintype.card_subtype_compl (fun s : Finset I => s = Finset.univ),
    Fintype.card_subtype_eq, Fintype.card_finset]

noncomputable section

variable (𝕜 : Type*) [RCLike 𝕜]

theorem finrank_space : Module.finrank 𝕜 (Space 𝕜 I) = 2 ^ Fintype.card I - 1 := by
  rw [finrank_euclideanSpace, card_site]

def basisVector (s : Site I) : Space 𝕜 I := EuclideanSpace.single s 1

def operatorMatrix (i : I) : Matrix (Site I) (Site I) 𝕜 :=
  fun s t => if toggle i t.val = s.val then 1 else 0

theorem operatorMatrix_conjTranspose (i : I) :
    (operatorMatrix 𝕜 i).conjTranspose = operatorMatrix 𝕜 i := by
  ext s t
  simp [operatorMatrix, Matrix.conjTranspose_apply, apply_ite, toggle_eq_iff i s.val t.val]

def operator (i : I) : Space 𝕜 I →ₗ[𝕜] Space 𝕜 I :=
  Matrix.toEuclideanLin (operatorMatrix 𝕜 i)

theorem operator_selfAdjoint (i : I) (x y : Space 𝕜 I) :
    @inner 𝕜 _ _ (operator 𝕜 i x) y = @inner 𝕜 _ _ x (operator 𝕜 i y) := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (operatorMatrix 𝕜 i)
  rw [operatorMatrix_conjTranspose] at h
  exact (LinearMap.adjoint_inner_right (operator 𝕜 i) x y).symm.trans
    (congrArg (fun A : Space 𝕜 I →ₗ[𝕜] Space 𝕜 I => @inner 𝕜 _ _ x (A y)) h.symm)

theorem operator_basis_apply (i : I) (s t : Site I) :
    operator 𝕜 i (basisVector 𝕜 s) t = if toggle i s.val = t.val then 1 else 0 := by
  rw [operator, Matrix.toEuclideanLin_apply]
  change (∑ b : Site I, operatorMatrix 𝕜 i t b * basisVector 𝕜 s b) = _
  simp [basisVector, EuclideanSpace.single_apply, mul_ite, operatorMatrix]

theorem operator_basisVector (i : I) (s : Site I) (h : toggle i s.val ≠ Finset.univ) :
    operator 𝕜 i (basisVector 𝕜 s) = basisVector 𝕜 ⟨toggle i s.val, h⟩ := by
  ext t
  rw [operator_basis_apply, basisVector, EuclideanSpace.single_apply]
  simp [Subtype.ext_iff, eq_comm]

theorem operator_basisVector_missing (i : I) (s : Site I)
    (h : toggle i s.val = Finset.univ) :
    operator 𝕜 i (basisVector 𝕜 s) = 0 := by
  ext t
  simp [operator_basis_apply, h, Ne.symm t.property]

def emptySite (hI : Nonempty I) : Site I := ⟨∅, by
  obtain ⟨i⟩ := hI
  intro h
  have hi : i ∈ (∅ : Finset I) := h.symm ▸ Finset.mem_univ i
  simp at hi⟩

def system (hI : Nonempty I) : WordSystem 𝕜 (Space 𝕜 I) I where
  operator := operator 𝕜
  probe := basisVector 𝕜 (emptySite hI)
  probe_unit := by simp [basisVector, EuclideanSpace.norm_single]
  selfAdjoint := operator_selfAdjoint 𝕜

def parity (w : List I) : Finset I := Finset.univ.filter (fun i => w.count i % 2 = 1)

theorem parity_ne_univ_of_proper {w : List I} (h : WordSystem.Proper w) :
    parity w ≠ Finset.univ := by
  obtain ⟨i, hi⟩ := h
  intro heq
  have hm : i ∈ parity w := heq.symm ▸ Finset.mem_univ i
  simp [parity, List.count_eq_zero_of_not_mem hi] at hm

@[simp] theorem parity_nil : parity ([] : List I) = ∅ := by
  ext i
  simp [parity]

theorem parity_snoc (w : List I) (i : I) : parity (w ++ [i]) = toggle i (parity w) := by
  ext j
  by_cases h : j = i
  · subst j
    by_cases hi : i ∈ parity w
    · have hmod : w.count i % 2 = 1 := by simpa [parity] using hi
      rw [toggle, if_pos hi]
      simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        parity, Finset.mem_filter, Finset.mem_univ, true_and, List.count_append,
        List.count_singleton, beq_self_eq_true, if_true, iff_false, iff_true]
      rw [Nat.add_mod, hmod]
      decide
    · have hmod : w.count i % 2 ≠ 1 := by simpa [parity] using hi
      rw [toggle, if_neg hi]
      simp only [Finset.mem_insert, true_or,
        parity, Finset.mem_filter, Finset.mem_univ, true_and, List.count_append,
        List.count_singleton, beq_self_eq_true, if_true, iff_false, iff_true]
      have hzero : w.count i % 2 = 0 := by
        have hlt := Nat.mod_lt (w.count i) (by decide : 0 < 2)
        omega
      rw [Nat.add_mod, hzero]
  · by_cases hi : i ∈ parity w
    · rw [toggle, if_pos hi]
      simp [parity, List.count_append, List.count_singleton, h, Ne.symm h]
    · rw [toggle, if_neg hi]
      simp [parity, List.count_append, List.count_singleton, h, Ne.symm h]

theorem parity_of_nodup {w : List I} (h : w.Nodup) : parity w = w.toFinset := by
  ext j
  by_cases hj : j ∈ w
  · simp [parity, hj, List.count_eq_one_of_mem h hj]
  · simp [parity, hj, List.count_eq_zero_of_not_mem hj]

theorem vector_proper (hI : Nonempty I) {w : List I} (hw : WordSystem.Proper w) :
    (system 𝕜 hI).vector w = basisVector 𝕜 ⟨parity w, parity_ne_univ_of_proper hw⟩ := by
  induction w using List.reverseRecOn with
  | nil =>
      change basisVector 𝕜 (emptySite hI) = _
      exact congrArg (basisVector 𝕜) (Subtype.ext parity_nil.symm)
  | append_singleton w i ih =>
      obtain ⟨j, hj⟩ := hw
      have hproper : WordSystem.Proper w := ⟨j, fun h => hj (List.mem_append_left _ h)⟩
      rw [WordSystem.vector_append]
      change operator 𝕜 i ((system 𝕜 hI).vector w) = _
      rw [ih hproper, operator_basisVector _ _ _
        (parity_snoc w i ▸ parity_ne_univ_of_proper (show WordSystem.Proper (w ++ [i]) from
          ⟨j, hj⟩))]
      exact congrArg (basisVector 𝕜) (Subtype.ext (parity_snoc w i).symm)


theorem toFinset_eq_univ_of_not_proper {w : List I} (h : ¬ WordSystem.Proper w) :
    w.toFinset = Finset.univ := by
  ext i
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  by_contra hi
  exact h ⟨i, hi⟩

theorem full_length_nodup {w : List I} (h : ¬ WordSystem.Proper w)
    (hlen : w.length ≤ Fintype.card I) :
    w.length = Fintype.card I ∧ w.Nodup := by
  have hset := toFinset_eq_univ_of_not_proper h
  have hle := List.toFinset_card_le (l := w)
  rw [hset, Finset.card_univ] at hle
  have heq := hlen.antisymm hle
  refine ⟨heq, ?_⟩
  change (↑w : Multiset I).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change w.toFinset.card = w.length
  rw [hset, Finset.card_univ, heq]

theorem vector_full_pass (hI : Nonempty I) {w : List I}
    (h : ¬ WordSystem.Proper w) (hlen : w.length ≤ Fintype.card I) :
    (system 𝕜 hI).vector w = 0 := by
  have hn := (full_length_nodup h hlen).2
  have hp : parity w = Finset.univ := (parity_of_nodup hn).trans (toFinset_eq_univ_of_not_proper h)
  induction w using List.reverseRecOn with
  | nil =>
      exact False.elim (h ⟨Classical.choice hI, by simp⟩)
  | append_singleton w i _ =>
      have hstem : WordSystem.Proper w := ⟨i, fun hi => (List.disjoint_left.mp (List.nodup_append.mp hn).2.2) hi (by simp)⟩
      rw [WordSystem.vector_append]
      change operator 𝕜 i ((system 𝕜 hI).vector w) = 0
      rw [vector_proper 𝕜 hI hstem]
      exact operator_basisVector_missing 𝕜 i _ ((parity_snoc w i).symm.trans hp)

theorem terminal_eq_zero (hI : Nonempty I) (i : I) : (system 𝕜 hI).terminal i = 0 := by
  apply vector_full_pass 𝕜 hI
  · rintro ⟨j, hj⟩
    exact hj (WordSystem.mem_terminalWord i j)
  · exact (WordSystem.length_terminalWord i).le

theorem terminalRank_eq_zero (hI : Nonempty I) : (system 𝕜 hI).terminalRank = 0 := by
  have h : (system 𝕜 hI).terminalDifferences = ⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨i, j, rfl⟩
    simp [terminal_eq_zero]
  simp [WordSystem.terminalRank, h]

theorem basisVector_mem_reachable (hI : Nonempty I) (s : Site I) :
    basisVector 𝕜 s ∈ (system 𝕜 hI).reachable := by
  have hs : WordSystem.Proper s.val.toList := by
    by_contra h
    exact s.property (by simpa using toFinset_eq_univ_of_not_proper h)
  have hpar : parity s.val.toList = s.val := by
    rw [parity_of_nodup (Finset.nodup_toList _), Finset.toList_toFinset]
  have hv := vector_proper 𝕜 hI hs
  rw [show (⟨parity s.val.toList, parity_ne_univ_of_proper hs⟩ : Site I) = s from
    Subtype.ext hpar] at hv
  rw [← hv]
  exact (system 𝕜 hI).vector_mem_reachable _

theorem reachable_eq_top (hI : Nonempty I) : (system 𝕜 hI).reachable = ⊤ := by
  apply le_antisymm le_top
  intro v _
  have hv : (∑ s : Site I, v s • basisVector 𝕜 s) = v := by
    ext t
    change EuclideanSpace.projₗ t (∑ s : Site I, v s • basisVector 𝕜 s) = v t
    rw [map_sum]
    change (∑ s : Site I, (v s • basisVector 𝕜 s) t) = v t
    simp [basisVector, EuclideanSpace.single_apply, PiLp.smul_apply, smul_eq_mul, mul_ite]
  rw [← hv]
  apply Submodule.sum_mem
  intro s _
  exact Submodule.smul_mem _ _ (basisVector_mem_reachable 𝕜 hI s)

theorem reachableDimension_eq (hI : Nonempty I) :
    (system 𝕜 hI).reachableDimension = 2 ^ Fintype.card I - 1 := by
  rw [WordSystem.reachableDimension, reachable_eq_top, finrank_top, finrank_space]

def classicalReading (w : List I) : 𝕜 := if parity w = ∅ then 1 else 0

theorem parity_perm {a b : List I} (h : a.Perm b) : parity a = parity b := by
  ext i
  simp [parity, h.count_eq i]

theorem observation_proper (hI : Nonempty I) {w : List I} (hw : WordSystem.Proper w) :
    (system 𝕜 hI).observation w = classicalReading 𝕜 w := by
  rw [WordSystem.observation, vector_proper 𝕜 hI hw]
  change @inner 𝕜 _ _ (basisVector 𝕜 (emptySite hI)) _ = _
  rw [basisVector, basisVector, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
  simp [classicalReading, emptySite, Subtype.ext_iff, eq_comm]

theorem agreeOnProper (hI : Nonempty I) : (system 𝕜 hI).AgreeOnProper := by
  intro a b hab ha
  obtain ⟨i, hi⟩ := ha
  have hb : WordSystem.Proper b := ⟨i, fun h => hi (hab.mem_iff.mpr h)⟩
  rw [observation_proper _ _ ⟨i, hi⟩, observation_proper _ _ hb, classicalReading,
    classicalReading, parity_perm hab]

theorem parity_append_reverse_eq_empty (a b : List I) :
    parity (b ++ a.reverse) = ∅ ↔ parity a = parity b := by
  simp only [Finset.ext_iff, parity, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.not_mem_empty, iff_false, List.count_append, List.count_reverse]
  constructor <;> intro h i
  · have hi := h i
    rw [Nat.add_mod] at hi
    omega
  · have hi := h i
    rw [Nat.add_mod]
    omega

theorem parity_eq_univ_of_full {w : List I} (h : ¬ WordSystem.Proper w)
    (hlen : w.length ≤ Fintype.card I) : parity w = Finset.univ :=
  (parity_of_nodup (full_length_nodup h hlen).2).trans (toFinset_eq_univ_of_not_proper h)

theorem observation_split (hI : Nonempty I) (a b : List I)
    (ha : a.length ≤ Fintype.card I) (hb : b.length ≤ Fintype.card I)
    (hab : a.length + b.length < 2 * Fintype.card I) :
    (system 𝕜 hI).observation (b ++ a.reverse) = classicalReading 𝕜 (b ++ a.reverse) := by
  rw [← (system 𝕜 hI).wordToGram, classicalReading]
  simp only [parity_append_reverse_eq_empty]
  by_cases hap : WordSystem.Proper a <;> by_cases hbp : WordSystem.Proper b
  · rw [vector_proper 𝕜 hI hap, vector_proper 𝕜 hI hbp]
    rw [basisVector, basisVector, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
    simp [Subtype.ext_iff, eq_comm]
  · rw [vector_proper 𝕜 hI hap, vector_full_pass 𝕜 hI hbp hb,
      parity_eq_univ_of_full hbp hb]
    simp [parity_ne_univ_of_proper hap]
  · rw [vector_full_pass 𝕜 hI hap ha, vector_proper 𝕜 hI hbp,
      parity_eq_univ_of_full hap ha]
    simp [Ne.symm (parity_ne_univ_of_proper hbp)]
  · have hla := (full_length_nodup hap ha).1
    have hlb := (full_length_nodup hbp hb).1
    omega

theorem observation_short (hI : Nonempty I) {w : List I}
    (hw : w.length < 2 * Fintype.card I) :
    (system 𝕜 hI).observation w = classicalReading 𝕜 w := by
  let m := Fintype.card I
  have hsplit : w = w.take m ++ (w.drop m).reverse.reverse := by
    simp
  have hleft : (w.take m).length ≤ m := by simp
  have hright : (w.drop m).reverse.length ≤ m := by
    simp only [List.length_reverse, List.length_drop]
    omega
  have hsum : (w.drop m).reverse.length + (w.take m).length < 2 * m := by
    simp only [List.length_reverse, List.length_drop, List.length_take]
    omega
  rw [hsplit]
  exact observation_split 𝕜 hI _ _ hright hleft hsum

theorem agreeThrough (hI : Nonempty I) : (system 𝕜 hI).AgreeThrough (2 * Fintype.card I - 1) := by
  intro a b h hab
  have hm : 0 < Fintype.card I := Fintype.card_pos_iff.mpr hI
  have ha : a.length < 2 * Fintype.card I := by omega
  have hb : b.length < 2 * Fintype.card I := h.length_eq ▸ ha
  rw [observation_short 𝕜 hI ha, observation_short 𝕜 hI hb, classicalReading,
    classicalReading, parity_perm h]


def doubled : List I → List I
  | [] => []
  | i :: w => i :: i :: doubled w

omit [Fintype I] [DecidableEq I] in
theorem length_doubled (w : List I) : (doubled w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [doubled, List.length_cons, ih]; omega

omit [Fintype I] in
theorem count_doubled (w : List I) (i : I) :
    (doubled w).count i = w.count i + w.count i := by
  induction w with
  | nil => rfl
  | cons j w ih =>
      by_cases hij : i = j
      · subst j
        simp only [doubled, List.count_cons, beq_self_eq_true, if_true, ih]
        omega
      · simp [doubled, List.count_cons, hij, Ne.symm hij, ih]

omit [Fintype I] in
theorem doubled_perm (w : List I) : (w ++ w.reverse).Perm (doubled w) := by
  rw [List.perm_iff_count]
  intro i
  rw [List.count_append, List.count_reverse, count_doubled]

theorem vector_pair (hI : Nonempty I) (hm : 3 ≤ Fintype.card I) (i : I) :
    (system 𝕜 hI).vector [i, i] = (system 𝕜 hI).probe := by
  have hproper : WordSystem.Proper [i, i] := by
    by_contra h
    have hl : ([i,i] : List I).length ≤ Fintype.card I := by simp; omega
    have hlen := (full_length_nodup h hl).1
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  have hpar : parity [i, i] = ∅ := by
    rw [show [i, i] = (([] ++ [i]) ++ [i]) from rfl, parity_snoc, parity_snoc,
      toggle_involutive, parity_nil]
  rw [vector_proper 𝕜 hI hproper]
  change basisVector 𝕜 _ = basisVector 𝕜 (emptySite hI)
  exact congrArg (basisVector 𝕜) (Subtype.ext hpar)

theorem vector_doubled (hI : Nonempty I) (hm : 3 ≤ Fintype.card I) (w : List I) :
    (system 𝕜 hI).vector (doubled w) = (system 𝕜 hI).probe := by
  induction w with
  | nil => rfl
  | cons i w ih =>
      change (system 𝕜 hI).vector ([i, i] ++ doubled w) = _
      rw [WordSystem.vector_append, vector_pair 𝕜 hI hm]
      exact ih

theorem firstContrast (hI : Nonempty I) (hm : 3 ≤ Fintype.card I) :
    (system 𝕜 hI).FirstContrast (2 * Fintype.card I) := by
  let i : I := Classical.choice hI
  let pass := WordSystem.terminalWord i
  refine ⟨agreeThrough 𝕜 hI, pass ++ pass.reverse, doubled pass, ?_, doubled_perm pass, ?_⟩
  · simp [pass, WordSystem.length_terminalWord, two_mul]
  · have hzero : (system 𝕜 hI).observation (pass ++ pass.reverse) = 0 := by
      rw [← (system 𝕜 hI).wordToGram pass pass]
      change @inner 𝕜 _ _ ((system 𝕜 hI).terminal i) ((system 𝕜 hI).terminal i) = _
      simp [terminal_eq_zero]
    have hone : (system 𝕜 hI).observation (doubled pass) = 1 := by
      rw [WordSystem.observation, vector_doubled 𝕜 hI hm,
        inner_self_eq_norm_sq_to_K, (system 𝕜 hI).probe_unit]
      simp
    rw [hzero, hone]
    exact zero_ne_one

theorem attainment (hI : Nonempty I) (hm : 3 ≤ Fintype.card I) :
    (system 𝕜 hI).AgreeOnProper ∧
    (system 𝕜 hI).FirstContrast (2 * Fintype.card I) ∧
    (system 𝕜 hI).terminalRank = 0 ∧
    (system 𝕜 hI).reachableDimension = 2 ^ Fintype.card I - 1 :=
  ⟨agreeOnProper 𝕜 hI, firstContrast 𝕜 hI hm, terminalRank_eq_zero 𝕜 hI,
    reachableDimension_eq 𝕜 hI⟩

#print axioms finrank_space
#print axioms system
#print axioms vector_proper
#print axioms terminalRank_eq_zero
#print axioms reachableDimension_eq
#print axioms agreeOnProper
#print axioms agreeThrough
#print axioms attainment

end
end Genesis.ZeroRankAttainment
