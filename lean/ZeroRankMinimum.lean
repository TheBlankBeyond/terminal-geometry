import ZeroRankLower
import ZeroRankAttainment

namespace Genesis.WordSystem

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [Fintype I] [DecidableEq I]

theorem terminalRank_zero_iff [Module.Finite 𝕜 V] (s : WordSystem 𝕜 V I) :
    s.terminalRank = 0 ↔ ∀ i j, s.terminal i = s.terminal j := by
  rw [terminalRank, Submodule.finrank_eq_zero]
  constructor
  · intro he i j
    have hm : s.terminal i - s.terminal j ∈ s.terminalDifferences :=
      Submodule.subset_span ⟨i, j, rfl⟩
    rw [he, Submodule.mem_bot] at hm
    exact sub_eq_zero.mp hm
  · intro h
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨i, j, rfl⟩
    rw [h i j, sub_self]
    exact Submodule.zero_mem _

/-- Manuscript Theorem 5.1 (Z), with the lower bound and an attaining model. -/
theorem coincidentTerminalMinimum (𝕜 : Type*) [RCLike 𝕜] {I : Type*}
    [Fintype I] [DecidableEq I] (hm : 3 ≤ Fintype.card I) :
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module.Finite 𝕜 V]
      (s : WordSystem 𝕜 V I), s.AgreeOnProper → s.FirstContrast (2 * Fintype.card I) →
      s.terminalRank = 0 → 2 ^ Fintype.card I - 1 ≤ s.reachableDimension) ∧
    (∃ s : WordSystem 𝕜 (ZeroRankAttainment.Space 𝕜 I) I, s.AgreeOnProper ∧
      s.FirstContrast (2 * Fintype.card I) ∧ s.terminalRank = 0 ∧
      s.reachableDimension = 2 ^ Fintype.card I - 1) := by
  have hI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_, ZeroRankAttainment.system 𝕜 hI, ZeroRankAttainment.attainment 𝕜 hI hm⟩
  intro V _ _ _ s hproper hcontrast hrank
  exact s.coincidentTerminalLowerBound hproper hm ((terminalRank_zero_iff s).mp hrank) hcontrast

#print axioms coincidentTerminalMinimum

end Genesis.WordSystem
