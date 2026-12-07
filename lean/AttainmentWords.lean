import AttainmentCarrier
import FourLabel
import FullPasses

namespace Genesis.FiniteAttainment

open scoped BigOperators
open WordSystem

noncomputable section

variable (𝕜 : Type*) [RCLike 𝕜]

def wordSign (x : Cube) (word : List Label) : 𝕜 :=
  (word.map (sign 𝕜 x)).prod

def coreWord (word : List Label) : Space 𝕜 :=
  (WithLp.equiv 2 (Coord → 𝕜)).symm fun coord =>
    match coord with
    | .inl x => scale 𝕜 * wordSign 𝕜 x.val word
    | .inr _ => 0

@[simp] theorem coreWord_core (word : List Label) (x : Site) :
    coreWord 𝕜 word (.inl x) = scale 𝕜 * wordSign 𝕜 x.val word := rfl

@[simp] theorem coreWord_ancillary (word : List Label) (j : Active) :
    coreWord 𝕜 word (.inr j) = 0 := rfl

theorem wordSign_append (x : Cube) (a b : List Label) :
    wordSign 𝕜 x (a ++ b) = wordSign 𝕜 x a * wordSign 𝕜 x b := by
  simp [wordSign]

theorem wordSign_perm (x : Cube) {a b : List Label} (h : a.Perm b) :
    wordSign 𝕜 x a = wordSign 𝕜 x b :=
  (h.map _).prod_eq

private theorem star_wordSign (x : Cube) (word : List Label) :
    star (wordSign 𝕜 x word) = wordSign 𝕜 x word := by
  induction word with
  | nil => simp [wordSign]
  | cons i word ih =>
      change star (sign 𝕜 x i * wordSign 𝕜 x word) = sign 𝕜 x i * wordSign 𝕜 x word
      rw [star_mul', star_sign, ih]

private def flip (x : Cube) (i : Label) : Cube :=
  Function.update x i (!x i)

private theorem flip_at (x : Cube) (i : Label) : flip x i i = !x i := by
  simp [flip]

private theorem flip_elsewhere (x : Cube) {i j : Label} (h : j ≠ i) :
    flip x i j = x j := by
  simp [flip, h]

private theorem flip_twice (x : Cube) (i : Label) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip_at]
  · simp [flip_elsewhere, h]

private theorem sign_flip_at (x : Cube) (i : Label) :
    sign 𝕜 (flip x i) i = -sign 𝕜 x i := by
  cases h : x i <;> simp [sign, flip_at, h]

private theorem sign_flip_elsewhere (x : Cube) {i j : Label} (h : j ≠ i) :
    sign 𝕜 (flip x i) j = sign 𝕜 x j := by
  simp [sign, flip_elsewhere, h]

private theorem wordSign_flip (x : Cube) {k : Label} {word : List Label}
    (hk : k ∉ word) : wordSign 𝕜 (flip x k) word = wordSign 𝕜 x word := by
  induction word with
  | nil => rfl
  | cons i word ih =>
      have hki : i ≠ k := fun h => hk (h ▸ List.mem_cons_self)
      have hkw : k ∉ word := fun h => hk (List.mem_cons_of_mem i h)
      change sign 𝕜 (flip x k) i * wordSign 𝕜 (flip x k) word =
        sign 𝕜 x i * wordSign 𝕜 x word
      rw [sign_flip_elsewhere _ _ hki, ih hkw]

private theorem character_flip (x : Cube) {target : Finset Label} {k : Label} (hk : k ∈ target) :
    character 𝕜 (flip x k) target = -character 𝕜 x target := by
  unfold character
  rw [← Finset.mul_prod_erase _ (sign 𝕜 (flip x k)) hk, ← Finset.mul_prod_erase _ (sign 𝕜 x) hk]
  have hprod : (∏ i ∈ target.erase k, sign 𝕜 (flip x k) i) =
      ∏ i ∈ target.erase k, sign 𝕜 x i :=
    Finset.prod_congr rfl fun i hi => sign_flip_elsewhere _ _ (Finset.mem_erase.mp hi).1
  rw [sign_flip_at, hprod, neg_mul]

private def flipOnSlice (i k : Label) (hi : i ≠ 3) (hik : i ≠ k) (x : Site) : Site :=
  if h : x.val i = false then
    ⟨flip x.val k, site_of_active_negative ⟨i, hi⟩ (by rwa [flip_elsewhere x.val hik])⟩
  else x

private theorem flipOnSlice_twice (i k : Label) (hi : i ≠ 3) (hik : i ≠ k) (x : Site) :
    flipOnSlice i k hi hik (flipOnSlice i k hi hik x) = x := by
  by_cases hx : x.val i = false
  · apply Subtype.ext
    simp [flipOnSlice, hx, flip_elsewhere _ hik, flip_twice]
  · simp [flipOnSlice, hx]

private def flipOnSliceEquiv (i k : Label) (hi : i ≠ 3) (hik : i ≠ k) : Site ≃ Site :=
  ⟨flipOnSlice i k hi hik, flipOnSlice i k hi hik, flipOnSlice_twice i k hi hik,
    flipOnSlice_twice i k hi hik⟩

/-- A missing exterior letter cancels the ancillary coupling on the whole slice. -/
theorem coreWord_coupling_zero (i k : Label) (hik : i ≠ k) (word : List Label) (hk : k ∉ word)
    (j : Active) :
    ∑ x : Site, coupling 𝕜 i x j * coreWord 𝕜 word (.inl x) = 0 := by
  by_cases hj : j.val = i
  · have hi : i ≠ 3 := hj ▸ j.property
    let term (x : Site) := coupling 𝕜 i x j * coreWord 𝕜 word (.inl x)
    let toggle := flipOnSliceEquiv i k hi hik
    have hneg (x : Site) : term (toggle x) = -term x := by
      by_cases hx : x.val i = false
      · have hki : k ∈ (Finset.univ : Finset Label).erase i := by simp [hik.symm]
        simp [term, toggle, flipOnSliceEquiv, flipOnSlice, hx, coupling, hj,
          flip_elsewhere _ hik, character_flip 𝕜 x.val hki,
          wordSign_flip 𝕜 x.val hk, neg_mul]
      · simp [term, toggle, flipOnSliceEquiv, flipOnSlice, hx, coupling, hj]
    have hsum := Fintype.sum_equiv toggle (fun x => -term x) term (fun x => (hneg x).symm)
    rw [Finset.sum_neg_distrib] at hsum
    have hd : (2 : 𝕜) * ∑ x, term x = 0 := by
      calc
        _ = (∑ x, term x) + (∑ x, term x) := two_mul _
        _ = -(∑ x, term x) + (∑ x, term x) :=
          congrArg (fun z => z + ∑ x, term x) hsum.symm
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp hd).resolve_left two_ne_zero
  · simp [coupling, hj]

theorem operator_coreWord_core (i : Label) (word : List Label) (x : Site) :
    (operator 𝕜 i (coreWord 𝕜 word)) (.inl x) = coreWord 𝕜 (word ++ [i]) (.inl x) := by
  rw [operator_core, coreWord_core, coreWord_core, wordSign_append]
  simp [wordSign, mul_assoc, mul_left_comm, mul_comm]

theorem operator_coreWord_of_missing (i k : Label) (hik : i ≠ k) (word : List Label)
    (hk : k ∉ word) : operator 𝕜 i (coreWord 𝕜 word) = coreWord 𝕜 (word ++ [i]) := by
  apply PiLp.ext
  intro coord
  cases coord with
  | inl x => exact operator_coreWord_core 𝕜 i word x
  | inr j =>
      rw [operator_ancillary, coreWord_ancillary]
      exact coreWord_coupling_zero 𝕜 i k hik word hk j

theorem vector_proper {word : List Label} (h : Proper word) :
    (system 𝕜).vector word = coreWord 𝕜 word := by
  induction word using List.reverseRecOn with
  | nil =>
      apply PiLp.ext
      intro coord
      change probe 𝕜 coord = coreWord 𝕜 [] coord
      cases coord <;> simp [probe_core, probe_ancillary, wordSign]
  | append_singleton word i ih =>
      obtain ⟨k, hk⟩ := h
      have hkw : k ∉ word := fun h => hk (List.mem_append_left [i] h)
      have hik : i ≠ k := fun h => hk (by simp [h])
      rw [WordSystem.vector_append, ih ⟨k, hkw⟩]
      exact operator_coreWord_of_missing 𝕜 i k hik word hkw

theorem coreWord_nil : coreWord 𝕜 [] = probe 𝕜 := by
  apply PiLp.ext
  intro coord
  cases coord <;> simp [probe_core, probe_ancillary, wordSign]

private theorem label_proper_short {word : List Label} (hlen : word.length ≤ 3) : Proper word :=
  proper_of_length_lt_card (by rw [Fintype.card_fin]; omega)

theorem vector_core_le_four {word : List Label} (hlen : word.length ≤ 4) (x : Site) :
    (system 𝕜).vector word (.inl x) = coreWord 𝕜 word (.inl x) := by
  induction word using List.reverseRecOn with
  | nil =>
      change probe 𝕜 (.inl x) = coreWord 𝕜 [] (.inl x)
      rw [coreWord_nil]
  | append_singleton stem i _ =>
      have hstem : stem.length ≤ 3 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      rw [WordSystem.vector_append, vector_proper 𝕜 (label_proper_short hstem)]
      exact operator_coreWord_core 𝕜 i stem x

def classicalReading (word : List Label) : 𝕜 :=
  ∑ x : Site, (scale 𝕜 * scale 𝕜) * wordSign 𝕜 x.val word

theorem classicalReading_perm {a b : List Label} (h : SameInventory a b) :
    classicalReading 𝕜 a = classicalReading 𝕜 b := by
  unfold classicalReading
  apply Finset.sum_congr rfl
  intro x _
  rw [wordSign_perm 𝕜 _ h]

theorem inner_coreWord_eq_classical (a b : List Label) (v : Space 𝕜)
    (hv : ∀ x : Site, v (.inl x) = coreWord 𝕜 b (.inl x)) :
    @inner 𝕜 (Space 𝕜) _ (coreWord 𝕜 a) v = classicalReading 𝕜 (b ++ a.reverse) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ z : Coord, v z * star (coreWord 𝕜 a z)) = _
  rw [Fintype.sum_sum_type]
  simp only [coreWord_ancillary, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
  unfold classicalReading
  apply Finset.sum_congr rfl
  intro x _
  rw [hv, coreWord_core, coreWord_core, star_mul', star_wordSign, wordSign_append,
    wordSign_perm 𝕜 x.val a.reverse_perm]
  rw [star_scale]
  ring

theorem observation_proper_eq_classical {word : List Label} (h : Proper word) :
    (system 𝕜).observation word = classicalReading 𝕜 word := by
  change @inner 𝕜 (Space 𝕜) _ (probe 𝕜) ((system 𝕜).vector word) = _
  rw [← coreWord_nil 𝕜, vector_proper 𝕜 h]
  simpa using inner_coreWord_eq_classical 𝕜 [] word (coreWord 𝕜 word) (fun _ => rfl)

theorem observation_le_seven_eq_classical {word : List Label} (hlen : word.length ≤ 7) :
    (system 𝕜).observation word = classicalReading 𝕜 word := by
  let b := word.take 4
  let a := (word.drop 4).reverse
  have ha : a.length ≤ 3 := by
    dsimp [a]
    rw [List.length_reverse, List.length_drop]
    omega
  have hb : b.length ≤ 4 := by simp [b, List.length_take]
  have hw : b ++ a.reverse = word := by simp [a, b]
  rw [← hw, ← (system 𝕜).wordToGram, vector_proper 𝕜 (label_proper_short ha)]
  exact inner_coreWord_eq_classical 𝕜 a b _ (vector_core_le_four 𝕜 hb)

theorem agreeThrough_seven : (system 𝕜).AgreeThrough 7 := by
  intro a b hp ha
  have hb : b.length ≤ 7 := hp.length_eq ▸ ha
  rw [observation_le_seven_eq_classical 𝕜 ha, observation_le_seven_eq_classical 𝕜 hb]
  exact classicalReading_perm 𝕜 hp

theorem agreeOnProper : (system 𝕜).AgreeOnProper := by
  intro a b hp ha
  obtain ⟨i, hi⟩ := ha
  have hb : Proper b := ⟨i, fun h => hi (hp.mem_iff.mpr h)⟩
  rw [observation_proper_eq_classical 𝕜 ⟨i, hi⟩, observation_proper_eq_classical 𝕜 hb]
  exact classicalReading_perm 𝕜 hp

end

end Genesis.FiniteAttainment
