import AttainmentWords

namespace Genesis.FiniteAttainment

open scoped BigOperators
open WordSystem

noncomputable section

variable (𝕜 : Type*) [RCLike 𝕜]

private theorem slice_count (i : Label) (hi : i ≠ 3) :
    ((Finset.univ : Finset Site).filter fun x => x.val i = false).card = 8 := by
  fin_cases i <;> first | decide | simp_all

private theorem wordSign_facet (x : Cube) (i : Label) :
    wordSign 𝕜 x (Finset.univ.erase i).toList = character 𝕜 x (Finset.univ.erase i) :=
  Finset.prod_map_toList _ _

theorem terminal_ancillary (i : Label) (j : Active) :
    (system 𝕜).terminal i (.inr j) =
      if j.val = i then 8 * scale 𝕜 else 0 := by
  unfold WordSystem.terminal WordSystem.terminalWord
  have hp : Proper (Finset.univ.erase i).toList := ⟨i, by simp⟩
  rw [WordSystem.vector_append, vector_proper 𝕜 hp]
  change (operator 𝕜 i (coreWord 𝕜 (Finset.univ.erase i).toList)) (.inr j) = _
  rw [operator_ancillary]
  by_cases hj : j.val = i
  · have hi : i ≠ 3 := hj ▸ j.property
    rw [if_pos hj]
    calc
      _ = ∑ x : Site, if x.val i = false then scale 𝕜 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [coreWord_core, wordSign_facet, coupling]
        by_cases hx : x.val i = false
        · rw [if_pos ⟨hj, hx⟩, if_pos hx]
          rw [← mul_left_comm, character_mul_self 𝕜 x.val, mul_one]
        · simp [hx]
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, slice_count i hi]
        simp [nsmul_eq_mul]
  · simp [coupling, hj]

theorem positiveDifferenceGram : (system 𝕜).PositiveDifferenceGram 3 := by
  classical
  intro coefficient hcoefficient
  let diff (i : Active) := (system 𝕜).terminal i.val - (system 𝕜).terminal 3
  let v : Space 𝕜 := ∑ i : Active, coefficient i • diff i
  have hv : v ≠ 0 := by
    intro hz
    have hex : ∃ j : Active, coefficient j ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      apply hcoefficient
      funext j
      exact Classical.byContradiction (fun hj => hno ⟨j, hj⟩)
    obtain ⟨j, hj⟩ := hex
    let coord : Space 𝕜 →ₗ[𝕜] 𝕜 := PiLp.projₗ 2 (fun _ : Coord => 𝕜) (Sum.inr j)
    have hcoord (i : Active) : coord (diff i) = if i = j then 8 * scale 𝕜 else 0 := by
      change coord ((system 𝕜).terminal i.val - (system 𝕜).terminal 3) = _
      rw [map_sub]
      change (system 𝕜).terminal i.val (.inr j) - (system 𝕜).terminal 3 (.inr j) = _
      rw [terminal_ancillary, terminal_ancillary, if_neg j.property, sub_zero]
      simp [Subtype.ext_iff, eq_comm]
    have hs := congrArg coord hz
    change coord (∑ i : Active, coefficient i • diff i) = coord 0 at hs
    simp only [map_sum, map_smul, map_zero, hcoord] at hs
    rw [Finset.sum_eq_single j] at hs
    · simp only [if_pos rfl, smul_eq_mul] at hs
      exact hj ((mul_eq_zero.mp hs).resolve_right
        (mul_ne_zero (by norm_num) (scale_ne_zero 𝕜)))
    · intro i _ hi
      rw [if_neg hi, smul_zero]
    · simp
  have hform : @inner 𝕜 (Space 𝕜) _ v v =
      ∑ i : Active, ∑ j : Active, star (coefficient i) *
        ((system 𝕜).differenceGram 3 i.val j.val * coefficient j) := by
    unfold v
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, mul_comm (coefficient j)]
    rfl
  rw [← hform]
  exact re_inner_self_pos.mpr hv

theorem proper_eight :
    ∀ a b, SameInventory a b → Proper a → a.length = 8 →
      (system 𝕜).observation a = (system 𝕜).observation b :=
  fun a b hab ha _ => agreeOnProper 𝕜 a b hab ha

/-- An attaining four-label model. The ambient dimension and the lower bound
give the claim about the reachable submodule. -/
theorem finiteFourLabelAttainment :
    ∃ s : WordSystem 𝕜 (Space 𝕜) Label,
      s.AgreeThrough 7 ∧
      (∀ a b, SameInventory a b → Proper a → a.length = 8 →
        s.observation a = s.observation b) ∧
      s.PositiveDifferenceGram 3 ∧ s.reachableDimension = 17 := by
  refine ⟨system 𝕜, agreeThrough_seven 𝕜, proper_eight 𝕜, positiveDifferenceGram 𝕜, ?_⟩
  apply Nat.le_antisymm
  · rw [← finrank_space 𝕜]
    exact Submodule.finrank_le _
  · exact (system 𝕜).finiteFourLabelLowerBound
      (agreeThrough_seven 𝕜) (proper_eight 𝕜) (positiveDifferenceGram 𝕜)

/-- Manuscript Theorem 6.1 (F), with the lower bound and its attainment. -/
theorem finiteFourLabelWitness :
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module.Finite 𝕜 V]
      (s : WordSystem 𝕜 V Label), s.AgreeThrough 7 →
      (∀ a b, SameInventory a b → Proper a → a.length = 8 →
        s.observation a = s.observation b) →
      s.PositiveDifferenceGram 3 → 17 ≤ s.reachableDimension) ∧
    (∃ s : WordSystem 𝕜 (Space 𝕜) Label, s.AgreeThrough 7 ∧
      (∀ a b, SameInventory a b → Proper a → a.length = 8 →
        s.observation a = s.observation b) ∧
      s.PositiveDifferenceGram 3 ∧ s.reachableDimension = 17) := by
  refine ⟨?_, finiteFourLabelAttainment 𝕜⟩
  intro V _ _ _ s h7 h8 hgram
  exact s.finiteFourLabelLowerBound h7 h8 hgram

#print axioms finiteFourLabelAttainment
#print axioms finiteFourLabelWitness

end

end Genesis.FiniteAttainment
