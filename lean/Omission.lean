import Words
import Mathlib.LinearAlgebra.AffineSpace.Independent

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (system : WordSystem 𝕜 V I)

theorem commutator_skewAdjoint (i j : I) (x y : V) :
    @inner 𝕜 V _ (system.commutator i j x) y =
      -@inner 𝕜 V _ x (system.commutator i j y) := by
  simp only [commutator, LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left,
    inner_sub_right, system.selfAdjoint, neg_sub]

variable [Fintype I] [DecidableEq I]

def omissionSector (k : I) : Submodule 𝕜 V :=
  system.restrictedCyclic {i | i ≠ k}

def omissionDifferences (k : I) : Submodule 𝕜 V :=
  Submodule.span 𝕜 {v | ∃ i j, i ≠ k ∧ j ≠ k ∧
    system.terminal i - system.terminal j = v}

theorem terminal_sub_eq_commutator (h : system.ProperVectorsThrough (Fintype.card I))
    {i j : I} (hij : i ≠ j) :
    system.terminal i - system.terminal j =
      system.commutator i j (system.vector ((Finset.univ.erase i).erase j).toList) := by
  let exterior := ((Finset.univ.erase i).erase j).toList
  have hmem (k : I) : k ∈ exterior ↔ k ≠ i ∧ k ≠ j := by
    simp [exterior, and_comm]
  have hpass (a b : I) (hab : a ≠ b) (hm : ∀ k, k ∈ exterior ↔ k ≠ a ∧ k ≠ b) :
      system.vector (exterior ++ [b, a]) = system.terminal a := by
    change system.vector (exterior ++ ([b] ++ [a])) = _
    rw [← List.append_assoc]
    apply system.terminal_of_prefix h
    · refine List.nodup_append.mpr ⟨Finset.nodup_toList _, by simp, List.disjoint_left.mpr ?_⟩
      intro k hk hkb
      exact (hm k).mp hk |>.2 (List.mem_singleton.mp hkb)
    · intro k
      simp only [List.mem_append, List.mem_singleton, hm]
      by_cases he : k = b
      · simp [he, hab.symm]
      · simp [he]
  change system.terminal i - system.terminal j =
    system.commutator i j (system.vector exterior)
  rw [system.commutator_vector, hpass i j hij hmem,
    hpass j i hij.symm (fun k => (hmem k).trans and_comm)]

/-- The first orthogonality statement in O, before projecting the cyclic
sector onto the entire terminal difference space. -/
theorem omission_orthogonality (h : system.AgreeOnProper)
    (k : I) {x y : V} (hx : x ∈ system.omissionSector k)
    (hy : y ∈ system.omissionDifferences k) : @inner 𝕜 V _ y x = 0 := by
  change y ∈ Submodule.span 𝕜 _ at hy
  refine Submodule.span_induction (p := fun y _ => @inner 𝕜 V _ y x = 0)
    ?_ (inner_zero_left _) ?_ ?_ hy
  · rintro _ ⟨i, j, hik, hjk, rfl⟩
    by_cases hij : i = j
    · simp [hij]
    rw [system.terminal_sub_eq_commutator
      (fun _ _ hp hproper _ => system.proper_vector_eq h hp hproper) hij,
      system.commutator_skewAdjoint]
    have hz := system.commutator_kills_cyclic h (alphabet := {i | i ≠ k})
      ⟨k, by simp⟩ hik hjk hx
    simp [hz]
  · intro a b _ _ ha hb
    simp [inner_add_left, ha, hb]
  · intro c a _ ha
    simp [inner_smul_left, ha]

def RepeatedTerminal (i : I) : Prop :=
  ∃ j, j ≠ i ∧ system.terminal j = system.terminal i

def repeatedDifferences : Submodule 𝕜 V :=
  Submodule.span 𝕜 {v | ∃ i j, system.RepeatedTerminal i ∧ system.RepeatedTerminal j ∧
    system.terminal i - system.terminal j = v}

theorem repeatedDifferences_le_omission (k : I) :
    system.repeatedDifferences ≤ system.omissionDifferences k := by
  have representative (i : I) (hi : system.RepeatedTerminal i) :
      ∃ j, j ≠ k ∧ system.terminal j = system.terminal i := by
    by_cases h : i = k
    · subst i
      exact hi
    · exact ⟨i, h, rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i, j, hi, hj, rfl⟩
  obtain ⟨a, ha, ha'⟩ := representative i hi
  obtain ⟨b, hb, hb'⟩ := representative j hj
  exact Submodule.subset_span ⟨a, b, ha, hb, by rw [ha', hb']⟩

theorem repeatedDifferences_orthogonal (h : system.AgreeOnProper)
    (k : I) {x y : V} (hx : x ∈ system.omissionSector k)
    (hy : y ∈ system.repeatedDifferences) : @inner 𝕜 V _ y x = 0 :=
  system.omission_orthogonality h k hx (system.repeatedDifferences_le_omission k hy)

/-- Any two distinct omissions kill the entire terminal difference space.
For a third label b, every difference is a difference of two differences
based at b, each seen in at least one of the two omission tests. -/
theorem twoOmissions_orthogonal (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    {k l : I} (hkl : k ≠ l) {x y : V} (hk : x ∈ system.omissionSector k)
    (hl : x ∈ system.omissionSector l) (hy : y ∈ system.terminalDifferences) :
    @inner 𝕜 V _ y x = 0 := by
  have hcard : 0 < ((Finset.univ : Finset I) \ ({k, l} : Finset I)).card := by
    rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hkl]
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard
  have hbkl : b ≠ k ∧ b ≠ l := by
    simpa using (Finset.mem_sdiff.mp hb).2
  have hbase (i : I) : @inner 𝕜 V _ (system.terminal i - system.terminal b) x = 0 := by
    by_cases hi : i = k
    · exact system.omission_orthogonality h l hl
        (Submodule.subset_span ⟨i, b, hi.trans_ne hkl, hbkl.2, rfl⟩)
    · exact system.omission_orthogonality h k hk
        (Submodule.subset_span ⟨i, b, hi, hbkl.1, rfl⟩)
  change y ∈ Submodule.span 𝕜 _ at hy
  refine Submodule.span_induction (p := fun y _ => @inner 𝕜 V _ y x = 0)
    ?_ (inner_zero_left _) ?_ ?_ hy
  · rintro _ ⟨i, j, rfl⟩
    rw [← sub_sub_sub_cancel_right (system.terminal i) (system.terminal j) (system.terminal b),
      inner_sub_left, hbase i, hbase j, sub_self]
  · intro a b _ _ ha hb
    simp [inner_add_left, ha, hb]
  · intro a b _ hb
    simp [inner_smul_left, hb]

def Coloop (k : I) : Prop := system.omissionDifferences k ≠ system.terminalDifferences

theorem omissionDifferences_le (k : I) :
    system.omissionDifferences k ≤ system.terminalDifferences := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, j, _, _, rfl⟩
  exact Submodule.subset_span ⟨i, j, rfl⟩

theorem terminalDifferences_eq_sup_omission {k b : I} (hb : b ≠ k) :
    system.terminalDifferences = system.omissionDifferences k ⊔
      Submodule.span 𝕜 {system.terminal k - system.terminal b} := by
  apply le_antisymm
  · have hbase (i : I) : system.terminal i - system.terminal b ∈
        system.omissionDifferences k ⊔ Submodule.span 𝕜 {system.terminal k - system.terminal b} := by
      by_cases hi : i = k
      · subst i
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, b, hi, hb, rfl⟩)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, j, rfl⟩
    rw [← sub_sub_sub_cancel_right (system.terminal i) (system.terminal j) (system.terminal b)]
    exact Submodule.sub_mem _ (hbase i) (hbase j)
  · apply sup_le (system.omissionDifferences_le k)
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨k, b, rfl⟩)

theorem coloop_base_not_mem {k b : I} (hk : system.Coloop k) (hb : b ≠ k) :
    system.terminal k - system.terminal b ∉ system.omissionDifferences k := by
  intro h
  apply hk
  rw [system.terminalDifferences_eq_sup_omission hb]
  exact (sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)).symm

theorem coloop_value_singleton {k j : I} (hk : system.Coloop k)
    (h : system.terminal k = system.terminal j) : j = k := by
  by_contra hj
  exact system.coloop_base_not_mem hk hj (by rw [h, sub_self]; exact Submodule.zero_mem _)

theorem affineIndependent_of_all_coloops (reference : I) (h : ∀ i, system.Coloop i) :
    AffineIndependent 𝕜 system.terminal := by
  rw [affineIndependent_iff_linearIndependent_vsub 𝕜 system.terminal reference]
  rw [Fintype.linearIndependent_iff]
  intro coefficient hsum i
  by_contra hi
  let d (j : {j : I // j ≠ reference}) := system.terminal j - system.terminal reference
  let others := Finset.univ.erase i
  have hothers : (∑ j ∈ others, coefficient j • d j) ∈ system.omissionDifferences i := by
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have hji : j.val ≠ i.val := fun he => (Finset.mem_erase.mp hj).1 (Subtype.ext he)
    exact Submodule.subset_span ⟨j, reference, hji, i.property.symm, rfl⟩
  have hs := Finset.sum_erase_add (Finset.univ : Finset {j : I // j ≠ reference})
    (fun j => coefficient j • d j) (Finset.mem_univ i)
  change (∑ j ∈ others, coefficient j • d j) + coefficient i • d i =
    ∑ j, coefficient j • d j at hs
  change (∑ j, coefficient j • d j) = 0 at hsum
  have heq : coefficient i • d i = -(∑ j ∈ others, coefficient j • d j) :=
    eq_neg_of_add_eq_zero_right (hs.trans hsum)
  have hpart : coefficient i • d i ∈ system.omissionDifferences i := by
    rw [heq]
    exact Submodule.neg_mem _ hothers
  have hmem := Submodule.smul_mem (system.omissionDifferences i) (coefficient i)⁻¹ hpart
  rw [smul_smul, inv_mul_cancel₀ hi, one_smul] at hmem
  exact system.coloop_base_not_mem (h i) i.property.symm hmem

#print axioms omission_orthogonality
#print axioms repeatedDifferences_orthogonal
#print axioms twoOmissions_orthogonal
#print axioms coloop_value_singleton
#print axioms affineIndependent_of_all_coloops

end
end Genesis.WordSystem
