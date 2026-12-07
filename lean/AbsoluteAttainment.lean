import FullPasses
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.NormNum

namespace Genesis.AbsoluteAttainment

open scoped BigOperators

noncomputable section

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- Parameters of the core sign-cube realization, with ancillary coordinates
in any orthonormal basis of the prescribed terminal difference space. -/
structure CubeData (𝕜 I J : Type*) [RCLike 𝕜] [Fintype I] [Fintype J] where
  active : Finset I
  active_nonempty : active.Nonempty
  f : I → EuclideanSpace 𝕜 J
  mem_active : ∀ i, i ∈ active ↔ f i ≠ 0
  t : ℝ
  t_nonneg : 0 ≤ t
  weights : I → ℝ
  weights_pos : ∀ i, 0 < weights i
  prod_weights : t ≠ 0 → ∏ i, weights i = t

abbrev Cube (I : Type*) := I → Bool
abbrev Site (active : Finset I) := {x : Cube I // ∃ i ∈ active, x i = false}
abbrev Coord (active : Finset I) (J : Type*) := Site active ⊕ J
abbrev Space (𝕜 : Type*) (active : Finset I) (J : Type*) [RCLike 𝕜] [Fintype J] :=
  EuclideanSpace 𝕜 (Coord active J)

variable (𝕜) in
def realSign (x : Cube I) (i : I) : 𝕜 := RCLike.ofReal (if x i then 1 else -1)

def sign (x : Cube I) (i : I) : ℝ := if x i then 1 else -1

omit [Fintype I] [DecidableEq I] in
@[simp] theorem sign_mul_self (x : Cube I) (i : I) : sign x i * sign x i = 1 := by
  by_cases h : x i = true <;> simp [sign, h]

def character (x : Cube I) (S : Finset I) : ℝ := ∏ i ∈ S, sign x i

omit [Fintype I] [DecidableEq I] in
@[simp] theorem character_mul_self (x : Cube I) (S : Finset I) :
    character x S * character x S = 1 := by
  simp [character, ← Finset.prod_mul_distrib]

namespace CubeData

variable (D : CubeData 𝕜 I J)

omit [DecidableEq I] [DecidableEq J] in
theorem site_nonempty : Nonempty (Site D.active) := by
  obtain ⟨i, hi⟩ := D.active_nonempty
  exact ⟨⟨fun _ => false, i, hi, rfl⟩⟩

def radius : ℝ := (Real.sqrt (Fintype.card (Site D.active)))⁻¹

omit [DecidableEq J] in
theorem radius_pos : 0 < D.radius := by
  have hc : 0 < Fintype.card (Site D.active) := Fintype.card_pos_iff.mpr D.site_nonempty
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hc))

def mulValue (i : I) (x : Cube I) : ℝ :=
  if D.t = 0 then 1 + sign x i else D.weights i * sign x i

def classicalCore (w : List I) (x : Site D.active) : ℝ :=
  D.radius * (w.map (fun i => D.mulValue i x.val)).prod

def rawCoupling (i : I) (x : Site D.active) : ℝ :=
  if x.val i = false then character x.val (Finset.univ.erase i) else 0

/-- The uniform signed slice evaluation on the classical facet.
Dividing the slice functional by it fixes the terminal amplitude. -/
def sliceMass (i : I) : ℝ :=
  ∑ x : Site D.active, D.rawCoupling i x * D.classicalCore (Finset.univ.erase i).toList x

def coupling (i : I) (x : Site D.active) : ℝ :=
  (D.sliceMass i)⁻¹ * D.rawCoupling i x

def operatorMatrix (i : I) : Matrix (Coord D.active J) (Coord D.active J) 𝕜
  | .inl x, .inl y => if x = y then RCLike.ofReal (D.mulValue i x.val) else 0
  | .inl x, .inr j => RCLike.ofReal (D.coupling i x) * star (D.f i j)
  | .inr j, .inl x => RCLike.ofReal (D.coupling i x) * D.f i j
  | .inr _, .inr _ => 0

omit [DecidableEq J] in
theorem operatorMatrix_conjTranspose (i : I) :
    (D.operatorMatrix i).conjTranspose = D.operatorMatrix i := by
  ext a b
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      by_cases h : x = y
      · subst y
        simp [operatorMatrix, Matrix.conjTranspose_apply, RCLike.conj_ofReal]
      · simp [operatorMatrix, Matrix.conjTranspose_apply, h, Ne.symm h]
    | inr j =>
        simp [operatorMatrix, Matrix.conjTranspose_apply, star_mul, RCLike.conj_ofReal, mul_comm]
  | inr j =>
      cases b <;> simp [operatorMatrix, Matrix.conjTranspose_apply, star_mul,
        RCLike.conj_ofReal, mul_comm]

def operator (i : I) : Space 𝕜 D.active J →ₗ[𝕜] Space 𝕜 D.active J :=
  Matrix.toEuclideanLin (D.operatorMatrix i)

theorem operator_selfAdjoint (i : I) (x y : Space 𝕜 D.active J) :
    @inner 𝕜 _ _ (D.operator i x) y = @inner 𝕜 _ _ x (D.operator i y) := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (D.operatorMatrix i)
  rw [D.operatorMatrix_conjTranspose] at h
  exact (LinearMap.adjoint_inner_right (D.operator i) x y).symm.trans
    (congrArg (fun A : Space 𝕜 D.active J →ₗ[𝕜] Space 𝕜 D.active J =>
      @inner 𝕜 _ _ x (A y)) h.symm)

def join (core : Site D.active → 𝕜) (anc : EuclideanSpace 𝕜 J) : Space 𝕜 D.active J :=
  (WithLp.equiv 2 (Coord D.active J → 𝕜)).symm (Sum.elim core (fun j => anc j))

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem join_core (core : Site D.active → 𝕜) (anc : EuclideanSpace 𝕜 J) (x : Site D.active) :
    D.join core anc (.inl x) = core x := rfl

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem join_ancillary (core : Site D.active → 𝕜) (anc : EuclideanSpace 𝕜 J) (j : J) :
    D.join core anc (.inr j) = anc j := rfl

def probe : Space 𝕜 D.active J := D.join (fun _ => RCLike.ofReal D.radius) 0

omit [DecidableEq J] in
theorem probe_unit : ‖D.probe‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_sum_type]
  have hr : 0 ≤ D.radius := D.radius_pos.le
  have hc : (Fintype.card (Site D.active) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr D.site_nonempty).ne'
  simp only [probe, join_core, join_ancillary, PiLp.zero_apply, norm_zero, zero_pow,
    OfNat.ofNat_ne_zero, not_false_eq_true, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg hr]
  rw [radius, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ hc]
  simp

def system : WordSystem 𝕜 (Space 𝕜 D.active J) I where
  operator := D.operator
  probe := D.probe
  probe_unit := D.probe_unit
  selfAdjoint := D.operator_selfAdjoint

private theorem operator_apply (i : I) (v : Space 𝕜 D.active J) (a : Coord D.active J) :
    D.operator i v a = ∑ b : Coord D.active J, D.operatorMatrix i a b * v b := by
  rw [operator, Matrix.toEuclideanLin_apply]
  rfl

theorem operator_core (i : I) (v : Space 𝕜 D.active J) (x : Site D.active) :
    D.operator i v (.inl x) = RCLike.ofReal (D.mulValue i x.val) * v (.inl x) +
      ∑ j : J, (RCLike.ofReal (D.coupling i x) * star (D.f i j)) * v (.inr j) := by
  rw [D.operator_apply, Fintype.sum_sum_type]
  simp [operatorMatrix, ite_mul]

theorem operator_ancillary (i : I) (v : Space 𝕜 D.active J) (j : J) :
    D.operator i v (.inr j) =
      ∑ x : Site D.active, (RCLike.ofReal (D.coupling i x) * D.f i j) * v (.inl x) := by
  rw [D.operator_apply, Fintype.sum_sum_type]
  simp [operatorMatrix]

def classicalVector (w : List I) : Space 𝕜 D.active J :=
  D.join (fun x => RCLike.ofReal (D.classicalCore w x)) 0

theorem operator_classicalVector (i : I) (w : List I) :
    D.operator i (D.classicalVector w) =
      D.join (fun x => RCLike.ofReal (D.classicalCore (w ++ [i]) x))
        ((RCLike.ofReal (∑ x : Site D.active, D.coupling i x * D.classicalCore w x) : 𝕜) • D.f i) := by
  ext a
  rcases a with x | j
  · rw [D.operator_core]
    simp [classicalVector, classicalCore, List.prod_append, mul_left_comm, mul_comm,
      mul_assoc, RCLike.ofReal_mul]
  · rw [D.operator_ancillary]
    simp only [classicalVector, join_core, join_ancillary, PiLp.smul_apply, smul_eq_mul]
    rw [RCLike.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [RCLike.ofReal_mul]
    ac_rfl

private def flip (x : Cube I) (i : I) : Cube I := Function.update x i (!x i)

omit [Fintype I] in
private theorem flip_at (x : Cube I) (i : I) : flip x i i = !x i := by
  simp [flip]

omit [Fintype I] in
private theorem flip_elsewhere (x : Cube I) {i j : I} (h : j ≠ i) :
    flip x i j = x j := by
  simp [flip, h]

omit [Fintype I] in
private theorem flip_twice (x : Cube I) (i : I) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip_at]
  · simp [flip_elsewhere, h]

omit [Fintype I] in
private theorem sign_flip_at (x : Cube I) (i : I) :
    sign (flip x i) i = -sign x i := by
  cases h : x i <;> simp [sign, flip_at, h]

omit [Fintype I] in
private theorem sign_flip_elsewhere (x : Cube I) {i j : I} (h : j ≠ i) :
    sign (flip x i) j = sign x j := by
  simp [sign, flip_elsewhere, h]

omit [Fintype I] in
private theorem character_flip (x : Cube I) {target : Finset I} {k : I} (hk : k ∈ target) :
    character (flip x k) target = -character x target := by
  unfold character
  rw [← Finset.mul_prod_erase _ (sign (flip x k)) hk, ← Finset.mul_prod_erase _ (sign x) hk]
  have hprod : (∏ i ∈ target.erase k, sign (flip x k) i) =
      ∏ i ∈ target.erase k, sign x i :=
    Finset.prod_congr rfl fun i hi => sign_flip_elsewhere _ (Finset.mem_erase.mp hi).1
  rw [sign_flip_at, hprod, neg_mul]

omit [DecidableEq J] in
private theorem classicalCore_flip (x : Site D.active) {k : I} {w : List I}
    (hk : k ∉ w) (hsite : ∃ i ∈ D.active, flip x.val k i = false) :
    D.classicalCore w ⟨flip x.val k, hsite⟩ = D.classicalCore w x := by
  unfold classicalCore
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  have hik : i ≠ k := fun h => hk (h ▸ hi)
  change D.mulValue i (flip x.val k) = D.mulValue i x.val
  rw [mulValue, mulValue, sign_flip_elsewhere x.val hik]

private def flipOnSlice (i k : I) (hi : i ∈ D.active) (hik : i ≠ k)
    (x : Site D.active) : Site D.active :=
  if h : x.val i = false then
    ⟨flip x.val k, i, hi, by rwa [flip_elsewhere x.val hik]⟩
  else x

omit [DecidableEq J] in
private theorem flipOnSlice_twice (i k : I) (hi : i ∈ D.active) (hik : i ≠ k) (x : Site D.active) :
    D.flipOnSlice i k hi hik (D.flipOnSlice i k hi hik x) = x := by
  by_cases hx : x.val i = false
  · have hx' : flip x.val k i = false := (flip_elsewhere x.val hik).trans hx
    apply Subtype.ext
    simp [flipOnSlice, hx, hx', flip_twice]
  · simp [flipOnSlice, hx]

private def flipOnSliceEquiv (i k : I) (hi : i ∈ D.active) (hik : i ≠ k) :
    Site D.active ≃ Site D.active :=
  ⟨D.flipOnSlice i k hi hik, D.flipOnSlice i k hi hik, D.flipOnSlice_twice i k hi hik,
    D.flipOnSlice_twice i k hi hik⟩

omit [DecidableEq J] in
theorem coupling_sum_zero_of_missing (i k : I) (hi : i ∈ D.active) (hik : i ≠ k)
    (w : List I) (hk : k ∉ w) : ∑ x : Site D.active, D.coupling i x * D.classicalCore w x = 0 := by
  let term (x : Site D.active) := D.coupling i x * D.classicalCore w x
  let toggle := D.flipOnSliceEquiv i k hi hik
  have hneg (x : Site D.active) : term (toggle x) = -term x := by
    by_cases hx : x.val i = false
    · have hki : k ∈ (Finset.univ : Finset I).erase i := by simp [hik.symm]
      have hx' : flip x.val k i = false := (flip_elsewhere x.val hik).trans hx
      simp [term, toggle, flipOnSliceEquiv, flipOnSlice, hx, hx', coupling, rawCoupling,
        character_flip x.val hki, D.classicalCore_flip x hk, mul_neg, neg_mul]
    · simp [term, toggle, flipOnSliceEquiv, flipOnSlice, hx, coupling, rawCoupling]
  have hsum := Fintype.sum_equiv toggle (fun x => -term x) term (fun x => (hneg x).symm)
  rw [Finset.sum_neg_distrib] at hsum
  linarith

theorem operator_classicalVector_of_missing (i k : I) (hik : i ≠ k) (w : List I)
    (hk : k ∉ w) : D.operator i (D.classicalVector w) = D.classicalVector (w ++ [i]) := by
  rw [D.operator_classicalVector]
  by_cases hi : i ∈ D.active
  · simp [D.coupling_sum_zero_of_missing i k hi hik w hk, classicalVector]
  · have hf : D.f i = 0 := by simpa [D.mem_active i] using hi
    simp [hf, classicalVector]

omit [DecidableEq J] in
@[simp] theorem classicalVector_nil : D.classicalVector [] = D.probe := by
  simp [classicalVector, classicalCore, probe]

theorem vector_proper {word : List I} (h : WordSystem.Proper word) :
    D.system.vector word = D.classicalVector word := by
  induction word using List.reverseRecOn with
  | nil => exact D.classicalVector_nil.symm
  | append_singleton word i ih =>
      obtain ⟨k, hk⟩ := h
      have hkw : k ∉ word := fun h => hk (List.mem_append_left [i] h)
      have hik : i ≠ k := fun h => hk (by simp [h])
      rw [WordSystem.vector_append, ih ⟨k, hkw⟩]
      exact D.operator_classicalVector_of_missing i k hik word hkw

theorem vector_core_le_card {word : List I} (hlen : word.length ≤ Fintype.card I)
    (x : Site D.active) :
    D.system.vector word (.inl x) = D.classicalVector word (.inl x) := by
  cases word using List.reverseRecOn with
  | nil => exact congrFun (congrArg (fun v : Space 𝕜 D.active J => (fun a => v a))
      D.classicalVector_nil.symm) (.inl x)
  | append_singleton stem i =>
      have hstem : stem.length < Fintype.card I := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      rw [WordSystem.vector_append, D.vector_proper (WordSystem.proper_of_length_lt_card hstem)]
      change D.operator i (D.classicalVector stem) (.inl x) = _
      rw [D.operator_classicalVector]
      rfl

def classicalReading (word : List I) : 𝕜 :=
  ∑ x : Site D.active, RCLike.ofReal (D.radius ^ 2 * (word.map (fun i => D.mulValue i x.val)).prod)

omit [DecidableEq J] in
theorem classicalReading_perm {a b : List I} (h : WordSystem.SameInventory a b) :
    D.classicalReading a = D.classicalReading b := by
  unfold classicalReading
  apply Finset.sum_congr rfl
  intro x _
  rw [(h.map _).prod_eq]

omit [DecidableEq J] in
theorem inner_classicalVector_eq_classical (a b : List I) (v : Space 𝕜 D.active J)
    (hv : ∀ x : Site D.active, v (.inl x) = D.classicalVector b (.inl x)) :
    @inner 𝕜 _ _ (D.classicalVector a) v = D.classicalReading (b ++ a.reverse) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ z : Coord D.active J, v z * star (D.classicalVector a z)) = _
  rw [Fintype.sum_sum_type]
  simp only [classicalVector, join_ancillary, PiLp.zero_apply, star_zero, mul_zero,
    Finset.sum_const_zero, add_zero]
  unfold classicalReading
  apply Finset.sum_congr rfl
  intro x _
  rw [hv]
  have hstar (q : ℝ) : star (RCLike.ofReal q : 𝕜) = RCLike.ofReal q :=
    RCLike.conj_ofReal q
  simp only [classicalVector, join_core, hstar, ← RCLike.ofReal_mul,
    classicalCore, List.map_append, List.prod_append,
    (a.reverse_perm.map (fun i => D.mulValue i x.val)).prod_eq]
  congr 1
  ring

theorem observation_proper_eq_classical {word : List I} (h : WordSystem.Proper word) :
    D.system.observation word = D.classicalReading word := by
  change @inner 𝕜 _ _ D.probe (D.system.vector word) = _
  rw [← D.classicalVector_nil, D.vector_proper h]
  simpa using D.inner_classicalVector_eq_classical [] word (D.classicalVector word) (fun _ => rfl)

theorem observation_short_eq_classical {word : List I} (hlen : word.length < 2 * Fintype.card I) :
    D.system.observation word = D.classicalReading word := by
  let b := word.take (Fintype.card I)
  let a := (word.drop (Fintype.card I)).reverse
  have ha : a.length < Fintype.card I := by
    dsimp [a]
    rw [List.length_reverse, List.length_drop]
    omega
  have hb : b.length ≤ Fintype.card I := by simp [b, List.length_take]
  have hw : b ++ a.reverse = word := by simp [a, b]
  rw [← hw, ← D.system.wordToGram, D.vector_proper (WordSystem.proper_of_length_lt_card ha)]
  exact D.inner_classicalVector_eq_classical a b _ (D.vector_core_le_card hb)

theorem agreeOnProper : D.system.AgreeOnProper := by
  intro a b hp ha
  obtain ⟨i, hi⟩ := ha
  have hb : WordSystem.Proper b := ⟨i, fun h => hi (hp.mem_iff.mpr h)⟩
  rw [D.observation_proper_eq_classical ⟨i, hi⟩, D.observation_proper_eq_classical hb]
  exact D.classicalReading_perm hp

theorem agreeThrough : D.system.AgreeThrough (2 * Fintype.card I - 1) := by
  obtain ⟨i, _⟩ := D.active_nonempty
  have hm : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  intro a b hp ha
  have hb : b.length ≤ 2 * Fintype.card I - 1 := hp.length_eq ▸ ha
  rw [D.observation_short_eq_classical (by omega), D.observation_short_eq_classical (by omega)]
  exact D.classicalReading_perm hp

omit [DecidableEq J] in
private theorem classicalCore_facet (i : I) (x : Site D.active) :
    D.classicalCore (Finset.univ.erase i).toList x =
      D.radius * ∏ j ∈ Finset.univ.erase i, D.mulValue j x.val := by
  unfold classicalCore
  rw [Finset.prod_map_toList]

omit [DecidableEq J] in
private theorem rawCoupling_mul_facet_nonneg (i : I) (x : Site D.active) :
    0 ≤ D.rawCoupling i x * D.classicalCore (Finset.univ.erase i).toList x := by
  rw [rawCoupling, classicalCore_facet]
  split
  · rw [mul_left_comm, character, ← Finset.prod_mul_distrib]
    apply mul_nonneg D.radius_pos.le
    apply Finset.prod_nonneg
    intro j _
    by_cases ht : D.t = 0 <;> cases hx : x.val j <;>
      simp [mulValue, ht, sign, hx, (D.weights_pos j).le]
  · simp

omit [DecidableEq J] in
private theorem rawCoupling_mul_facet_pos (i : I) (hi : i ∈ D.active) :
    ∃ x : Site D.active, 0 < D.rawCoupling i x * D.classicalCore (Finset.univ.erase i).toList x := by
  let x : Site D.active := ⟨fun j => if j = i then false else true, i, hi, by simp⟩
  refine ⟨x, ?_⟩
  rw [rawCoupling, if_pos (by simp [x]), classicalCore_facet, mul_left_comm, character,
    ← Finset.prod_mul_distrib]
  apply mul_pos D.radius_pos
  apply Finset.prod_pos
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  by_cases ht : D.t = 0 <;> simp [x, hji, mulValue, ht, sign, D.weights_pos j]

omit [DecidableEq J] in
theorem sliceMass_pos (i : I) (hi : i ∈ D.active) : 0 < D.sliceMass i := by
  obtain ⟨x, hx⟩ := D.rawCoupling_mul_facet_pos i hi
  exact Finset.sum_pos' (fun y _ => D.rawCoupling_mul_facet_nonneg i y) ⟨x, Finset.mem_univ _, hx⟩

omit [DecidableEq J] in
theorem coupling_sum_facet (i : I) (hi : i ∈ D.active) :
    ∑ x : Site D.active, D.coupling i x * D.classicalCore (Finset.univ.erase i).toList x = 1 := by
  simp only [coupling, mul_assoc, ← Finset.mul_sum]
  change (D.sliceMass i)⁻¹ * D.sliceMass i = 1
  exact inv_mul_cancel₀ (D.sliceMass_pos i hi).ne'

theorem terminal_join (i : I) :
    D.system.terminal i = D.join
      (fun x => RCLike.ofReal (D.classicalCore (Finset.univ.toList : List I) x)) (D.f i) := by
  rw [WordSystem.terminal, WordSystem.terminalWord, WordSystem.vector_append,
    D.vector_proper ⟨i, by simp⟩]
  change D.operator i (D.classicalVector (Finset.univ.erase i).toList) = _
  rw [D.operator_classicalVector]
  have hperm : ((Finset.univ.erase i).toList ++ [i]).Perm (Finset.univ.toList : List I) := by
    have hni : ((Finset.univ.erase i).toList ++ [i]).Nodup := WordSystem.terminalWord_nodup i
    apply (List.perm_ext_iff_of_nodup hni (Finset.nodup_toList _)).mpr
    intro j
    exact iff_of_true (WordSystem.mem_terminalWord i j) (by simp)
  have hcore (x : Site D.active) :
      D.classicalCore ((Finset.univ.erase i).toList ++ [i]) x =
        D.classicalCore (Finset.univ.toList : List I) x := by
    unfold classicalCore
    rw [(hperm.map _).prod_eq]
  by_cases hi : i ∈ D.active
  · simp [hcore, D.coupling_sum_facet i hi]
  · have hf : D.f i = 0 := by simpa [D.mem_active i] using hi
    simp [hcore, hf]

def commonCore (x : Site D.active) : ℝ :=
  D.classicalCore (Finset.univ.toList : List I) x

omit [DecidableEq J] in
theorem commonCore_square (x : Site D.active) : D.commonCore x ^ 2 = D.radius ^ 2 * D.t ^ 2 := by
  unfold commonCore classicalCore
  rw [Finset.prod_map_toList]
  by_cases ht : D.t = 0
  · obtain ⟨i, _, hi⟩ := x.property
    have hzero : D.mulValue i x.val = 0 := by simp [mulValue, ht, sign, hi]
    have hprod : (∏ j, D.mulValue j x.val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [hprod, ht]
  · simp only [mulValue, if_neg ht, Finset.prod_mul_distrib, D.prod_weights ht, mul_pow]
    change D.radius ^ 2 * (D.t ^ 2 * character x.val Finset.univ ^ 2) = _
    rw [pow_two (character x.val Finset.univ), character_mul_self, mul_one]

omit [DecidableEq J] in
theorem join_inner (a b : Site D.active → 𝕜) (f g : EuclideanSpace 𝕜 J) :
    @inner 𝕜 _ _ (D.join a f) (D.join b g) =
      (∑ x, b x * star (a x)) + @inner 𝕜 _ _ f g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ z : Coord D.active J, D.join b g z * star (D.join a f z)) =
    (∑ x, b x * star (a x)) + ∑ j, g j * star (f j)
  rw [Fintype.sum_sum_type]
  rfl

theorem absoluteGram (i j : I) : D.system.absoluteGram i j =
    RCLike.ofReal (D.t ^ 2) + @inner 𝕜 _ _ (D.f i) (D.f j) := by
  rw [WordSystem.absoluteGram, D.terminal_join, D.terminal_join, D.join_inner]
  congr 1
  have hstar (q : ℝ) : star (RCLike.ofReal q : 𝕜) = RCLike.ofReal q := RCLike.conj_ofReal q
  change (∑ x : Site D.active, RCLike.ofReal (D.commonCore x) *
    star (RCLike.ofReal (D.commonCore x))) = _
  have hsquare (x : Site D.active) :
      D.commonCore x * D.commonCore x = D.radius ^ 2 * D.t ^ 2 := by
    rw [← pow_two, D.commonCore_square]
  simp only [hstar, ← RCLike.ofReal_mul, hsquare, ← RCLike.ofReal_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  have hc : (Fintype.card (Site D.active) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr D.site_nonempty).ne'
  rw [← mul_assoc, radius, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_inv_cancel₀ hc, one_mul]

theorem firstContrast (hne : ∃ i j, D.f i ≠ D.f j) :
    D.system.FirstContrast (2 * Fintype.card I) := by
  obtain ⟨i, j, hij⟩ := hne
  let a := WordSystem.terminalWord i
  let b := WordSystem.terminalWord j
  have hterm : D.system.vector a ≠ D.system.vector b := by
    intro h
    change D.system.terminal i = D.system.terminal j at h
    rw [D.terminal_join, D.terminal_join] at h
    apply hij
    ext j
    exact congrArg (fun v : Space 𝕜 D.active J => v (.inr j)) h
  have hperm : a.Perm b := WordSystem.terminalWord_perm i j
  refine ⟨D.agreeThrough, ?_⟩
  by_contra h
  have hEq (w : List I) (hp : (a ++ a.reverse).Perm w) :
      D.system.observation (a ++ a.reverse) = D.system.observation w := by
    by_contra hne
    exact h ⟨a ++ a.reverse, w, by simp [a, WordSystem.length_terminalWord, two_mul], hp, hne⟩
  have hrev : a.reverse.Perm b.reverse := (a.reverse_perm.trans hperm).trans b.reverse_perm.symm
  exact hterm (D.system.vector_eq_of_swap_readings a b
    (hEq _ (List.Perm.append_left _ hrev)) (hEq _ (List.Perm.append_right _ hperm))
    (hEq _ (hperm.append hrev)))

/-- The deleted sites are precisely the cube on the inactive coordinates. -/
private def omittedSiteEquiv (A : Finset I) :
    {x : Cube I // ∀ i ∈ A, x i = true} ≃ ({i : I // i ∉ A} → Bool) where
  toFun x i := x.val i.val
  invFun y := ⟨fun i => if h : i ∈ A then true else y ⟨i, h⟩, by
    intro i hi
    simp [hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ A
    · simpa [dif_pos hi] using (x.property i hi).symm
    · simp [dif_neg hi]
  right_inv y := by
    funext i
    exact dif_neg i.property

omit [Fintype I] [DecidableEq I] in
private theorem exists_active_negative_iff (A : Finset I) (x : Cube I) :
    (∃ i ∈ A, x i = false) ↔ ¬ ∀ i ∈ A, x i = true := by
  constructor
  · rintro ⟨i, hi, hx⟩ h
    have := h i hi
    simp [hx] at this
  · intro h
    by_contra hn
    apply h
    intro i hi
    cases hx : x i
    · exact False.elim (hn ⟨i, hi, hx⟩)
    · rfl

theorem card_site (A : Finset I) :
    Fintype.card (Site A) = 2 ^ Fintype.card I - 2 ^ (Fintype.card I - A.card) := by
  let siteEquiv : Site A ≃ {x : Cube I // ¬ ∀ i ∈ A, x i = true} :=
    Equiv.subtypeEquivRight (exists_active_negative_iff A)
  rw [Fintype.card_congr siteEquiv, Fintype.card_subtype_compl (fun x : Cube I =>
    ∀ i ∈ A, x i = true), Fintype.card_congr (omittedSiteEquiv A)]
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl (fun i => i ∈ A), Fintype.card_coe]

omit [DecidableEq J] in
theorem finrank_space :
    Module.finrank 𝕜 (Space 𝕜 D.active J) =
      2 ^ Fintype.card I - 2 ^ (Fintype.card I - D.active.card) + Fintype.card J := by
  rw [finrank_euclideanSpace, Fintype.card_sum, card_site]

def realCore (q : Site D.active → ℝ) : Space 𝕜 D.active J :=
  D.join (fun x => RCLike.ofReal (q x)) 0

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem realCore_core (q : Site D.active → ℝ) (x : Site D.active) :
    D.realCore q (.inl x) = RCLike.ofReal (q x) := rfl

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem realCore_ancillary (q : Site D.active → ℝ) (j : J) :
    D.realCore q (.inr j) = 0 := rfl

omit [DecidableEq J] in
theorem realCore_sum {A : Type*} (T : Finset A) (c : A → ℝ) (q : A → Site D.active → ℝ) :
    D.realCore (fun x => ∑ a ∈ T, c a * q a x) =
      ∑ a ∈ T, (RCLike.ofReal (c a) : 𝕜) • D.realCore (q a) := by
  apply PiLp.ext
  intro p
  let coord : Space 𝕜 D.active J →ₗ[𝕜] 𝕜 := PiLp.projₗ 2 (fun _ : Coord D.active J => 𝕜) p
  change coord (D.realCore (fun x => ∑ a ∈ T, c a * q a x)) =
    coord (∑ a ∈ T, (RCLike.ofReal (c a) : 𝕜) • D.realCore (q a))
  rw [map_sum]
  change D.realCore _ p = ∑ a ∈ T, ((RCLike.ofReal (c a) : 𝕜) • D.realCore (q a)) p
  cases p <;> simp [RCLike.ofReal_sum, RCLike.ofReal_mul, PiLp.smul_apply, smul_eq_mul]

private def weightCoeff (i : I) : ℝ := if D.t = 0 then 1 else (D.weights i)⁻¹

private def shift : ℝ := if D.t = 0 then -1 else 0

omit [DecidableEq I] [DecidableEq J] in
private theorem sign_eq_weight_mul_add (i : I) (x : Cube I) :
    sign x i = D.weightCoeff i * D.mulValue i x + D.shift := by
  by_cases ht : D.t = 0
  · simp [weightCoeff, mulValue, shift, ht]
  · simp [weightCoeff, mulValue, shift, ht, ← mul_assoc, (D.weights_pos i).ne']

theorem realCore_character_mem_reachable (S : Finset I) (hS : S ≠ Finset.univ) :
    D.realCore (fun x => character x.val S) ∈ D.system.reachable := by
  classical
  let c (T : Finset I) :=
    ((∏ i ∈ T, D.weightCoeff i) * ∏ _i ∈ S \ T, D.shift) / D.radius
  have hchar (x : Site D.active) :
      character x.val S = ∑ T ∈ S.powerset, c T * D.classicalCore T.toList x := by
    unfold character
    simp_rw [D.sign_eq_weight_mul_add]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro T _
    rw [classicalCore, Finset.prod_map_toList, Finset.prod_mul_distrib]
    dsimp [c]
    field_simp [D.radius_pos.ne']
    ring
  have heq : (fun x : Site D.active => character x.val S) =
      fun x => ∑ T ∈ S.powerset, c T * D.classicalCore T.toList x := funext hchar
  rw [heq, D.realCore_sum]
  apply Submodule.sum_mem
  intro T hT
  have hsub : T ⊆ S := Finset.mem_powerset.mp hT
  have hproper : WordSystem.Proper T.toList := by
    by_contra hn
    apply hS
    apply Finset.eq_univ_of_forall
    intro i
    apply hsub
    apply Finset.mem_toList.mp
    by_contra hi
    exact hn ⟨i, hi⟩
  apply Submodule.smul_mem
  change D.classicalVector T.toList ∈ _
  rw [← D.vector_proper hproper]
  exact D.system.vector_mem_reachable _

private def deltaProduct (y x : Cube I) : ℝ :=
  ∏ i, (sign y i * sign x i + 1)

omit [DecidableEq I] in
private theorem deltaProduct_eq (y x : Cube I) :
    deltaProduct y x = if x = y then (2 : ℝ) ^ Fintype.card I else 0 := by
  by_cases h : x = y
  · subst y
    simp [deltaProduct, show (1 + 1 : ℝ) = 2 by norm_num]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp [sign, hx, hy] at hi ⊢

private theorem deltaProduct_sum (y x : Cube I) :
    deltaProduct y x =
      ∑ S ∈ (Finset.univ : Finset I).powerset, character y S * character x S := by
  unfold deltaProduct character
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]

omit [DecidableEq I] [DecidableEq J] in
private theorem trueCube_not_site : ¬ ∃ i ∈ D.active, (fun _ : I => true) i = false := by
  rintro ⟨i, hi, hf⟩
  exact Bool.noConfusion hf

private theorem core_basis_mem_reachable (y : Site D.active) :
    EuclideanSpace.single (Sum.inl y : Coord D.active J) (1 : 𝕜) ∈ D.system.reachable := by
  let z : Cube I := fun _ => true
  let coef (S : Finset I) := character y.val S - character y.val Finset.univ
  let subsets := (Finset.univ : Finset I).powerset.erase Finset.univ
  have hsum (x : Site D.active) :
      (∑ S ∈ subsets, coef S * character x.val S) =
        if x = y then (2 : ℝ) ^ Fintype.card I else 0 := by
    have hz : x.val ≠ z := by
      intro h
      apply D.trueCube_not_site
      change ∃ i ∈ D.active, z i = false
      rw [← h]
      exact x.property
    have hchar (S : Finset I) : character z S = 1 := by simp [character, sign, z]
    have hsumuniv := Finset.sum_erase_add
      ((Finset.univ : Finset I).powerset) (fun S => coef S * character x.val S)
      (Finset.mem_powerset.mpr (Finset.Subset.rfl : Finset.univ ⊆ (Finset.univ : Finset I)))
    change (∑ S ∈ subsets, coef S * character x.val S) +
      coef Finset.univ * character x.val Finset.univ =
      (∑ S ∈ (Finset.univ : Finset I).powerset, coef S * character x.val S) at hsumuniv
    have hf : coef Finset.univ = 0 := sub_self _
    rw [hf, zero_mul, add_zero] at hsumuniv
    rw [hsumuniv]
    simp only [coef, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hzsum := deltaProduct_sum z x.val
    simp only [hchar, one_mul, deltaProduct_eq, if_neg hz] at hzsum
    rw [← deltaProduct_sum, ← hzsum, mul_zero, sub_zero, deltaProduct_eq]
    simp [Subtype.ext_iff]
  let c : ℝ := (2 : ℝ) ^ Fintype.card I
  have hc : c ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmem : D.realCore (fun x => if x = y then c else 0) ∈ D.system.reachable := by
    have hf := funext hsum
    change (fun x : Site D.active => ∑ S ∈ subsets, coef S * character x.val S) =
      (fun x => if x = y then c else 0) at hf
    rw [← hf, D.realCore_sum]
    apply Submodule.sum_mem
    intro S hS
    exact Submodule.smul_mem _ _ (D.realCore_character_mem_reachable S (Finset.mem_erase.mp hS).1)
  have heq : D.realCore (fun x => if x = y then c else 0) =
      (RCLike.ofReal c : 𝕜) • EuclideanSpace.single (Sum.inl y : Coord D.active J) 1 := by
    apply PiLp.ext
    intro p
    cases p with
    | inl x => by_cases h : x = y <;> simp [EuclideanSpace.single_apply, PiLp.smul_apply, h]
    | inr j => simp [EuclideanSpace.single_apply, PiLp.smul_apply]
  rw [heq] at hmem
  have hcast : (RCLike.ofReal c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc
  have hscaled := Submodule.smul_mem D.system.reachable (RCLike.ofReal c : 𝕜)⁻¹ hmem
  rw [smul_smul, inv_mul_cancel₀ hcast, one_smul] at hscaled
  exact hscaled

def ancillaryLift : EuclideanSpace 𝕜 J →ₗ[𝕜] Space 𝕜 D.active J where
  toFun v := D.join (fun _ => 0) v
  map_add' x y := by
    ext p
    cases p <;> simp [PiLp.add_apply]
  map_smul' c x := by
    ext p
    cases p <;> simp [PiLp.smul_apply]

theorem terminal_sub (i j : I) :
    D.system.terminal i - D.system.terminal j = D.ancillaryLift (D.f i - D.f j) := by
  rw [D.terminal_join, D.terminal_join]
  ext p
  cases p <;> simp [ancillaryLift, PiLp.sub_apply]

theorem reachable_eq_top
    (hspan : Submodule.span 𝕜 {v | ∃ i j, D.f i - D.f j = v} = ⊤) :
    D.system.reachable = ⊤ := by
  have hAncillary : ∀ v : EuclideanSpace 𝕜 J, D.ancillaryLift v ∈ D.system.reachable := by
    have hle : Submodule.span 𝕜 {v | ∃ i j, D.f i - D.f j = v} ≤
        D.system.reachable.comap D.ancillaryLift := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, j, rfl⟩
      change D.ancillaryLift (D.f i - D.f j) ∈ D.system.reachable
      rw [← D.terminal_sub]
      exact Submodule.sub_mem _ (D.system.vector_mem_reachable _) (D.system.vector_mem_reachable _)
    rw [hspan] at hle
    exact fun v => hle (Submodule.mem_top : v ∈ (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 J)))
  have hBasis (p : Coord D.active J) : EuclideanSpace.single p (1 : 𝕜) ∈ D.system.reachable := by
    cases p with
    | inl y => exact D.core_basis_mem_reachable y
    | inr j =>
        convert hAncillary (EuclideanSpace.single j 1) using 1
        ext p
        cases p <;> simp [ancillaryLift, EuclideanSpace.single_apply]
  apply le_antisymm le_top
  intro v _
  have hv : (∑ p : Coord D.active J, v p • EuclideanSpace.single p 1) = v := by
    ext t
    change EuclideanSpace.projₗ t (∑ p : Coord D.active J, v p • EuclideanSpace.single p 1) = v t
    rw [map_sum]
    change (∑ p : Coord D.active J, (v p • EuclideanSpace.single p 1 : Space 𝕜 D.active J) t) = v t
    simp [EuclideanSpace.single_apply, PiLp.smul_apply, smul_eq_mul, mul_ite]
  rw [← hv]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hBasis p)

theorem reachableDimension_eq
    (hspan : Submodule.span 𝕜 {v | ∃ i j, D.f i - D.f j = v} = ⊤) :
    D.system.reachableDimension =
      2 ^ Fintype.card I - 2 ^ (Fintype.card I - D.active.card) + Fintype.card J := by
  rw [WordSystem.reachableDimension, D.reachable_eq_top hspan, finrank_top, D.finrank_space]

#print axioms system
#print axioms operator_classicalVector
#print axioms agreeOnProper
#print axioms agreeThrough
#print axioms terminal_join
#print axioms absoluteGram
#print axioms firstContrast
#print axioms finrank_space
#print axioms reachableDimension_eq

end CubeData
end
end Genesis.AbsoluteAttainment
