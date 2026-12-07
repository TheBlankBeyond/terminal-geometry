import AbsoluteUpper
import DifferenceLowerBound

namespace Genesis

open scoped Matrix ComplexOrder

noncomputable section

variable {𝕜 I V W : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module.Finite 𝕜 V]
variable [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [Module.Finite 𝕜 W]

abbrev RelativeLabels {I : Type*} (b : I) := {i : I // i ≠ b}

def relativeGramOf (t : I → V) (b : I) : Matrix (RelativeLabels b) (RelativeLabels b) 𝕜 :=
  gramOf (fun i : RelativeLabels b => t i.val - t b)

def padRelativeFamily (b : I) (v : RelativeLabels b → V) (i : I) : V :=
  if hi : i ≠ b then v ⟨i, hi⟩ else 0

def padRelativeGram (b : I) (T : Matrix (RelativeLabels b) (RelativeLabels b) 𝕜) : Matrix I I 𝕜 :=
  fun i j => if hi : i ≠ b then if hj : j ≠ b then T ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

omit [Module.Finite 𝕜 V] [Fintype I] in
theorem gramOf_padRelativeFamily (b : I) (v : RelativeLabels b → V) :
    gramOf (𝕜 := 𝕜) (padRelativeFamily b v) = padRelativeGram b (gramOf (𝕜 := 𝕜) v) := by
  ext i j
  by_cases hi : i ≠ b <;> by_cases hj : j ≠ b <;>
    simp [gramOf, padRelativeFamily, padRelativeGram, hi, hj]

omit [Module.Finite 𝕜 V] [Fintype I] in
theorem gramOf_basedFamily_eq_padded (t : I → V) (b : I) :
    gramOf (𝕜 := 𝕜) (fun i => t i - t b) = padRelativeGram b (relativeGramOf t b) := by
  have h : (fun i => t i - t b) =
      padRelativeFamily b (fun i : RelativeLabels b => t i.val - t b) := by
    funext i
    by_cases hi : i = b <;> simp [padRelativeFamily, hi]
  conv_lhs => rw [h]
  exact gramOf_padRelativeFamily b _

/-- The padded Gram records the squared distance even when one label is
the reference and has no row in the input matrix. -/
def relativeSquaredDistance (b : I)
    (T : Matrix (RelativeLabels b) (RelativeLabels b) 𝕜) (i j : I) : 𝕜 :=
  let A := padRelativeGram b T
  A i i - A i j - A j i + A j j

def relativeCoincidenceClass (b : I)
    (T : Matrix (RelativeLabels b) (RelativeLabels b) 𝕜) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter (fun j => relativeSquaredDistance b T i j = 0)

def relativeLargestCoincidence (b : I)
    (T : Matrix (RelativeLabels b) (RelativeLabels b) 𝕜) : ℕ :=
  Finset.univ.sup (fun i => (relativeCoincidenceClass b T i).card)

omit [Module.Finite 𝕜 V] [Fintype I] in
theorem relativeSquaredDistance_eq_inner (t : I → V) (b i j : I) :
    relativeSquaredDistance b (relativeGramOf (𝕜 := 𝕜) t b) i j =
      @inner 𝕜 V _ (t i - t j) (t i - t j) := by
  unfold relativeSquaredDistance
  dsimp only
  rw [← gramOf_basedFamily_eq_padded t b]
  simp only [gramOf, inner_sub_left, inner_sub_right]
  ring

omit [Module.Finite 𝕜 V] in
theorem mem_relativeCoincidenceClass_iff (t : I → V) (b i j : I) :
    j ∈ relativeCoincidenceClass b (relativeGramOf (𝕜 := 𝕜) t b) i ↔ t j = t i := by
  classical
  simp only [relativeCoincidenceClass, Finset.mem_filter, Finset.mem_univ, true_and,
    relativeSquaredDistance_eq_inner]
  constructor
  · intro h
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h)).symm
  · intro h
    rw [h, sub_self, inner_zero_right]

theorem rank_relativeGram (t : I → V) (b : I) :
    (relativeGramOf (𝕜 := 𝕜) t b).rank = Module.finrank 𝕜 (differenceSpace (𝕜 := 𝕜) t) := by
  unfold relativeGramOf
  rw [rank_gramOf, differenceSpace_eq_span_range t b]
  apply congrArg (fun S : Submodule 𝕜 V => Module.finrank 𝕜 S)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.val, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = b
    · subst i
      simp
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

omit [Module.Finite 𝕜 V] [Module.Finite 𝕜 W] [Fintype I] [DecidableEq I] in
theorem relativeGramOf_eq_of_gramOf_eq {t : I → V} {u : I → W}
    (h : gramOf (𝕜 := 𝕜) t = gramOf u) (b : I) :
    relativeGramOf (𝕜 := 𝕜) t b = relativeGramOf u b := by
  have h' : gramOf (𝕜 := 𝕜) (fun i => t i - t b) =
      gramOf (fun i => u i - u b) := by
    rw [gramOf_sub, gramOf_sub, h]
  ext i j
  exact congrArg (fun A : Matrix I I 𝕜 => A i.val j.val) h'

omit [Module.Finite 𝕜 V] in
theorem gramFootLabels_eq_relativeClass_of_zero (t : I → V) (b i : I) (hi : t i = 0) :
    gramFootLabels (gramOf (𝕜 := 𝕜) t) =
      relativeCoincidenceClass b (relativeGramOf (𝕜 := 𝕜) t b) i := by
  classical
  ext j
  rw [mem_relativeCoincidenceClass_iff, hi]
  simp only [gramFootLabels, Finset.mem_filter, Finset.mem_univ, true_and, gramOf]
  constructor
  · intro h
    have hz := h i
    rw [hi, inner_zero_right] at hz
    exact inner_self_eq_zero.mp hz.symm
  · intro h k
    simp [h]

namespace WordSystem

variable (system : WordSystem 𝕜 V I)

omit [Module.Finite 𝕜 V] in
theorem largestCoincidence_eq_relGram (b : I) :
    system.largestCoincidence =
      relativeLargestCoincidence b (relativeGramOf (𝕜 := 𝕜) system.terminal b) := by
  unfold largestCoincidence relativeLargestCoincidence
  congr 1
  funext i
  congr 1
  ext j
  exact system.mem_coincidenceClass.trans
    (mem_relativeCoincidenceClass_iff (𝕜 := 𝕜) system.terminal b i j).symm

theorem prescribedDifferences_lowerBound (b : I)
    (T : Matrix (RelativeLabels b) (RelativeLabels b) 𝕜) (hm : 3 ≤ Fintype.card I)
    (hr : 0 < T.rank) (proper : system.AgreeOnProper)
    (contrast : system.FirstContrast (2 * Fintype.card I))
    (hGram : relativeGramOf (𝕜 := 𝕜) system.terminal b = T) :
    2 ^ Fintype.card I - 2 ^ relativeLargestCoincidence b T + T.rank ≤ system.reachableDimension := by
  have hRank : T.rank = system.terminalRank := hGram ▸ rank_relativeGram (𝕜 := 𝕜) system.terminal b
  have hL := system.largestCoincidence_eq_relGram b
  rw [hGram] at hL
  rw [← hL, hRank]
  exact system.differenceLowerBound proper hm contrast.1 (hRank ▸ hr)

end WordSystem

theorem prescribedDifferences_attainment (b : I)
    (T : Matrix (RelativeLabels b) (RelativeLabels b) 𝕜)
    (hT : T.PosSemidef) (hr : 0 < T.rank) :
    ∃ (S : Finset I)
      (system : WordSystem 𝕜 (AbsoluteAttainment.Space 𝕜 S (Fin T.rank)) I),
      system.AgreeOnProper ∧ system.FirstContrast (2 * Fintype.card I) ∧
      relativeGramOf (𝕜 := 𝕜) system.terminal b = T ∧
      system.reachableDimension = 2 ^ Fintype.card I - 2 ^ relativeLargestCoincidence b T + T.rank := by
  classical
  obtain ⟨v, hGram⟩ := exists_vectors_of_posSemidef T hT
  let x := padRelativeFamily b v
  obtain ⟨base, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun i => (relativeCoincidenceClass b T i).card) ⟨b, Finset.mem_univ b⟩
  have hL : (relativeCoincidenceClass b T base).card = relativeLargestCoincidence b T := by
    apply le_antisymm
    · exact Finset.le_sup (f := fun i => (relativeCoincidenceClass b T i).card) (Finset.mem_univ _)
    · exact Finset.sup_le hmax
  let t (i : I) := x i - x base
  have hRel : relativeGramOf (𝕜 := 𝕜) t b = T := by
    rw [← hGram]
    have hDiff (i : RelativeLabels b) : t i.val - t b = v i := by
      change x i.val - x base - (x b - x base) = v i
      rw [sub_sub_sub_cancel_right]
      simp [x, padRelativeFamily, i.property]
    unfold relativeGramOf
    simp_rw [hDiff]
  have hRank : T.rank = Module.finrank 𝕜 (differenceSpace (𝕜 := 𝕜) t) := by
    rw [← hRel, rank_relativeGram]
  have hFoot := gramFootLabels_eq_relativeClass_of_zero (𝕜 := 𝕜) t b base (sub_self _)
  rw [hRel] at hFoot
  obtain ⟨S, system, hproper, hcontrast, habs, hdim⟩ :=
    exists_absolute_realization (𝕜 := 𝕜) t base (hRank ▸ hr)
  rw [hRank]
  refine ⟨S, system, hproper, hcontrast, ?_, ?_⟩
  · exact (relativeGramOf_eq_of_gramOf_eq habs b).trans hRel
  · rw [hdim, hFoot, hL, ← hRank]

universe u

/-- Manuscript Corollary 4.3 (D): a positive-rank based Gram determines the
least reachable dimension, and an absolute realization attains it. -/
theorem prescribedDifferences (b : I)
    (T : Matrix (RelativeLabels b) (RelativeLabels b) 𝕜)
    (hm : 3 ≤ Fintype.card I) (hT : T.PosSemidef) (hr : 0 < T.rank) :
    (∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Module.Finite 𝕜 V]
      (system : WordSystem 𝕜 V I),
      system.AgreeOnProper → system.FirstContrast (2 * Fintype.card I) →
      relativeGramOf (𝕜 := 𝕜) system.terminal b = T →
      2 ^ Fintype.card I - 2 ^ relativeLargestCoincidence b T + T.rank ≤
        system.reachableDimension) ∧
    (∃ (S : Finset I)
      (system : WordSystem 𝕜 (AbsoluteAttainment.Space 𝕜 S (Fin T.rank)) I),
      system.AgreeOnProper ∧ system.FirstContrast (2 * Fintype.card I) ∧
      relativeGramOf (𝕜 := 𝕜) system.terminal b = T ∧
      system.reachableDimension = 2 ^ Fintype.card I - 2 ^ relativeLargestCoincidence b T + T.rank) :=
  ⟨fun system hproper hcontrast hGram =>
    system.prescribedDifferences_lowerBound b T hm hr hproper hcontrast hGram,
    prescribedDifferences_attainment b T hT hr⟩

#print axioms rank_relativeGram
#print axioms WordSystem.prescribedDifferences_lowerBound
#print axioms prescribedDifferences_attainment
#print axioms prescribedDifferences

end
end Genesis
