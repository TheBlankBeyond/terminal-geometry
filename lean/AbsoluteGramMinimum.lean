import AbsoluteUpper
import AbsoluteLowerBound

namespace Genesis

noncomputable section
open scoped Matrix ComplexOrder

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]

namespace WordSystem

theorem absoluteInactiveLabels_eq_gramFootLabels (system : WordSystem 𝕜 V I) :
    system.absoluteInactiveLabels = gramFootLabels (gramOf (𝕜 := 𝕜) system.terminal) := by
  classical
  ext i
  simp only [system.absoluteInactiveLabels_eq_zeroProjectionLabels, system.mem_zeroProjectionLabels,
    gramFootLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  exact system.terminalProjection_eq_zero_iff_constant_gram i

/-- The lower bound for a prescribed absolute terminal Gram, with the foot count
computed from its constant rows and the rank computed after taking differences. -/
theorem absoluteGramLowerBound (system : WordSystem 𝕜 V I) (T : Matrix I I 𝕜) (reference : I)
    (hm : 3 ≤ Fintype.card I) (proper : system.AgreeOnProper)
    (early : system.AgreeThrough (2 * Fintype.card I - 1))
    (hGram : gramOf (𝕜 := 𝕜) system.terminal = T) :
    2 ^ Fintype.card I - 2 ^ (gramFootLabels T).card + (basedGram T reference).rank ≤
      system.reachableDimension := by
  have hh := system.absoluteLowerBound proper early hm
  rw [system.absoluteInactiveLabels_eq_gramFootLabels, hGram] at hh
  have hr := rank_basedGram (𝕜 := 𝕜) system.terminal reference
  rw [hGram] at hr
  exact hr.symm ▸ hh

end WordSystem

theorem absoluteGramAttainment (T : Matrix I I 𝕜) (reference : I)
    (hT : T.PosSemidef) (hr : 0 < (basedGram T reference).rank) :
    ∃ (S : Finset I) (system : WordSystem 𝕜
      (AbsoluteAttainment.Space 𝕜 S (Fin (basedGram T reference).rank)) I),
      system.AgreeOnProper ∧ system.FirstContrast (2 * Fintype.card I) ∧
      gramOf (𝕜 := 𝕜) system.terminal = T ∧
      system.reachableDimension =
        2 ^ Fintype.card I - 2 ^ (gramFootLabels T).card + (basedGram T reference).rank := by
  obtain ⟨t, ht⟩ := exists_vectors_of_posSemidef T hT
  have hrank := rank_basedGram (𝕜 := 𝕜) t reference
  rw [ht] at hrank
  obtain ⟨S, system, hp, hc, hg, hd⟩ := exists_absolute_realization t reference (hrank ▸ hr)
  have hh : ∃ (S : Finset I) (system : WordSystem 𝕜
      (AbsoluteAttainment.Space 𝕜 S (Fin (Module.finrank 𝕜 (differenceSpace (𝕜 := 𝕜) t)))) I),
      system.AgreeOnProper ∧ system.FirstContrast (2 * Fintype.card I) ∧
      gramOf (𝕜 := 𝕜) system.terminal = T ∧
      system.reachableDimension = 2 ^ Fintype.card I - 2 ^ (gramFootLabels T).card +
        Module.finrank 𝕜 (differenceSpace (𝕜 := 𝕜) t) := by
    rw [ht] at hd
    exact ⟨S, system, hp, hc, hg.trans ht, hd⟩
  rwa [← hrank] at hh

universe u

/-- Manuscript Theorem 4.2 (A). Every realizing system satisfies the lower bound,
and a finite-dimensional system realizes the Gram with exact reachable dimension. -/
theorem prescribedAbsoluteGram (T : Matrix I I 𝕜) (reference : I)
    (hm : 3 ≤ Fintype.card I) (hT : T.PosSemidef) (hr : 0 < (basedGram T reference).rank) :
    (∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module.Finite 𝕜 V]
      (system : WordSystem 𝕜 V I), system.AgreeOnProper →
      system.FirstContrast (2 * Fintype.card I) → gramOf (𝕜 := 𝕜) system.terminal = T →
      2 ^ Fintype.card I - 2 ^ (gramFootLabels T).card + (basedGram T reference).rank ≤
        system.reachableDimension) ∧
    (∃ (S : Finset I) (system : WordSystem 𝕜
      (AbsoluteAttainment.Space 𝕜 S (Fin (basedGram T reference).rank)) I),
      system.AgreeOnProper ∧ system.FirstContrast (2 * Fintype.card I) ∧
      gramOf (𝕜 := 𝕜) system.terminal = T ∧ system.reachableDimension =
        2 ^ Fintype.card I - 2 ^ (gramFootLabels T).card + (basedGram T reference).rank) :=
  ⟨fun S proper contrast hGram => S.absoluteGramLowerBound T reference hm proper contrast.1 hGram,
    absoluteGramAttainment T reference hT hr⟩

#print axioms WordSystem.absoluteGramLowerBound
#print axioms absoluteGramAttainment
#print axioms prescribedAbsoluteGram

end
end Genesis
