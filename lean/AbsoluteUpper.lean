import TerminalGram
import AbsoluteAttainment

namespace Genesis

noncomputable section
open scoped Matrix ComplexOrder

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]

def gramFootLabels (T : Matrix I I 𝕜) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, T i j = T i i)

theorem exists_absolute_realization (t : I → V) (b : I)
    (hr : 0 < Module.finrank 𝕜 (differenceSpace (𝕜 := 𝕜) t)) :
    ∃ (S : Finset I)
      (system : WordSystem 𝕜 (AbsoluteAttainment.Space 𝕜 S
        (Fin (Module.finrank 𝕜 (differenceSpace (𝕜 := 𝕜) t)))) I),
      system.AgreeOnProper ∧ system.FirstContrast (2 * Fintype.card I) ∧
      gramOf (𝕜 := 𝕜) system.terminal = gramOf t ∧
      system.reachableDimension = 2 ^ Fintype.card I -
        2 ^ (gramFootLabels (gramOf (𝕜 := 𝕜) t)).card +
        Module.finrank 𝕜 (differenceSpace (𝕜 := 𝕜) t) := by
  classical
  let E := differenceSpace (𝕜 := 𝕜) t
  let e := (stdOrthonormalBasis 𝕜 E).repr
  let f (i : I) := e (projectedTerminals (𝕜 := 𝕜) t i)
  let a := Finset.univ.filter (fun i => f i ≠ 0)
  let q := ‖t b - (projectedTerminals (𝕜 := 𝕜) t b : V)‖
  have hne : ∃ i j, f i ≠ f j := by
    by_contra! h
    have hspan : E ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro v ⟨i, j, rfl⟩
      change t i - t j ∈ (⊥ : Submodule 𝕜 V)
      rw [Submodule.mem_bot, ← projectedTerminals_sub (𝕜 := 𝕜) t i j]
      have he := e.injective (h i j)
      rw [he, sub_self]
      rfl
    have hz : E = ⊥ := le_antisymm hspan bot_le
    change 0 < Module.finrank 𝕜 E at hr
    rw [hz, finrank_bot] at hr
    exact Nat.lt_irrefl 0 hr
  obtain ⟨i, j, hij⟩ := hne
  have ha : a.Nonempty := by
    by_cases hi : f i = 0
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        fun hj => hij (hi.trans hj.symm)⟩⟩
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let weights (k : I) : ℝ := if k = b ∧ q ≠ 0 then q else 1
  let D : AbsoluteAttainment.CubeData 𝕜 I (Fin (Module.finrank 𝕜 E)) :=
    { active := a
      active_nonempty := ha
      f := f
      mem_active := by intro k; simp [a]
      t := q
      t_nonneg := norm_nonneg _
      weights := weights
      weights_pos := by
        intro k
        by_cases h : k = b ∧ q ≠ 0
        · simpa [weights, h, q] using (lt_of_le_of_ne (norm_nonneg _) h.2.symm)
        · simp [weights, h]
      prod_weights := by
        intro h
        change ∏ k, weights k = q
        rw [Finset.prod_eq_single b]
        · simp [weights, h]
        · intro k _ hk
          simp [weights, hk]
        · simp }
  have hdiff : differenceSpace (𝕜 := 𝕜) f = ⊤ := by
    have hmap : (differenceSpace (𝕜 := 𝕜) (projectedTerminals (𝕜 := 𝕜) t)).map
        e.toLinearEquiv.toLinearMap = differenceSpace (𝕜 := 𝕜) f := by
      unfold differenceSpace
      rw [Submodule.map_span]
      congr 1
      ext v
      constructor
      · rintro ⟨_, ⟨k, l, rfl⟩, rfl⟩
        exact ⟨k, l, (map_sub e _ _).symm⟩
      · rintro ⟨k, l, rfl⟩
        exact ⟨_, ⟨k, l, rfl⟩, map_sub e _ _⟩
    rw [← hmap, projectedTerminals_differenceSpace, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  have hcount : Fintype.card I - a.card = (gramFootLabels (gramOf (𝕜 := 𝕜) t)).card := by
    have he : a = Finset.univ \ gramFootLabels (gramOf (𝕜 := 𝕜) t) := by
      ext k
      simp only [a, gramFootLabels, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      apply not_congr
      exact ⟨fun hk => (projectedTerminals_eq_zero_iff t k).mp (e.injective (hk.trans (map_zero e).symm)),
        fun hk => by unfold f; rw [(projectedTerminals_eq_zero_iff t k).mpr hk, map_zero]⟩
    rw [he, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]
    exact Nat.sub_sub_self (Finset.card_le_univ _)
  refine ⟨a, D.system, D.agreeOnProper, D.firstContrast ⟨i, j, hij⟩, ?_, ?_⟩
  · ext k l
    change D.system.absoluteGram k l = _
    rw [D.absoluteGram, gramOf_projection t b k l]
    congr 1
    exact e.inner_map_map _ _
  · rw [D.reachableDimension_eq hdiff]
    change 2 ^ Fintype.card I - 2 ^ (Fintype.card I - a.card) + Fintype.card (Fin _) = _
    rw [hcount, Fintype.card_fin]

#print axioms exists_absolute_realization

end
end Genesis
