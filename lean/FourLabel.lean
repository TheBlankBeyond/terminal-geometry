import Grades
import FinitePenultimate
import FiniteGrade
import TriangularCertificates
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.AffineSpace.Independent

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (system : WordSystem 𝕜 V (Fin 4))

open scoped BigOperators

/-- Strict positivity of the Hermitian quadratic form of the based Gram. -/
def PositiveDifferenceGram (reference : Fin 4) : Prop :=
  ∀ coefficients : {i : Fin 4 // i ≠ reference} → 𝕜, coefficients ≠ 0 →
    0 < RCLike.re
      (∑ i : {i : Fin 4 // i ≠ reference}, ∑ j : {j : Fin 4 // j ≠ reference},
        star (coefficients i) * (system.differenceGram reference i j * coefficients j))

theorem linearIndependent_of_positiveDifferenceGram {reference : Fin 4}
    (h : system.PositiveDifferenceGram reference) :
    LinearIndependent 𝕜 (fun i : {i : Fin 4 // i ≠ reference} =>
      system.terminal i - system.terminal reference) := by
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum i
  by_contra hi
  have hcoeff : coeff ≠ 0 := fun hz => hi (congrFun hz i)
  have hpos := h coeff hcoeff
  let diff (j : {j : Fin 4 // j ≠ reference}) :=
    system.terminal j - system.terminal reference
  have hform : @inner 𝕜 V _ (∑ i, coeff i • diff i) (∑ i, coeff i • diff i) =
      ∑ i : {i : Fin 4 // i ≠ reference}, ∑ j : {j : Fin 4 // j ≠ reference},
        star (coeff i) * (system.differenceGram reference i j * coeff j) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, mul_comm (coeff j)]
    rfl
  have hzero : ∑ i, coeff i • diff i = 0 := hsum
  rw [hzero, inner_zero_left] at hform
  rw [← hform] at hpos
  exact (lt_irrefl (0 : ℝ)) (by simpa only [map_zero] using hpos)

theorem injective_terminal_of_positiveDifferenceGram {reference : Fin 4}
    (h : system.PositiveDifferenceGram reference) : Function.Injective system.terminal :=
  ((affineIndependent_iff_linearIndependent_vsub 𝕜 system.terminal reference).mpr
    (system.linearIndependent_of_positiveDifferenceGram h)).injective

/-- The finite observation hypotheses of F suffice for all proper vector
permutations used by the four-label grade tests. -/
theorem fourLabelProperVectors
    (h7 : system.AgreeThrough 7)
    (h8 : ∀ a b, SameInventory a b → Proper a → a.length = 8 →
      system.observation a = system.observation b) : system.ProperVectorsThrough 4 := by
  intro a b hab ha hlen
  apply system.proper_vector_eq_through 4 _ hab ha hlen
  intro a b hab ha hlen
  by_cases hshort : a.length ≤ 7
  · exact h7 a b hab hshort
  · exact h8 a b hab ha (by omega)

/-- All six pair rows and all four singleton rows are obtained from the same
exterior commutator test. The empty inventory also has a separating test. -/
theorem fourLabelGradeTests
    (h7 : system.AgreeThrough 7)
    (h8 : ∀ a b, SameInventory a b → Proper a → a.length = 8 →
      system.observation a = system.observation b)
    (hterminal : Function.Injective system.terminal)
    (target : Finset (Fin 4)) (hsmall : target.card ≤ 2) :
    ∃ test : V →ₗ[𝕜] 𝕜, test (system.vector target.toList) ≠ 0 ∧
      ∀ word, word.length ≤ target.card → ¬ SameInventory target.toList word →
        test (system.vector word) = 0 := by
  have hcard : 1 < (Finset.univ \ target).card := by
    rw [Finset.card_sdiff (Finset.subset_univ target)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  exact system.terminal_exterior_separation
    (by simpa using system.fourLabelProperVectors h7 h8)
    hij (fun he => hij (hterminal he)) target
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).2

private def fourLabelEarlyInventories (degree : ℕ) : Finset (Finset (Fin 4)) :=
  Finset.univ.powerset.filter (fun target => target.card ≤ degree)

/-- A full-field linear relation among the early squarefree words has no
nonzero coefficient: a row of maximal degree in its support isolates it. -/
private theorem fourLabelEarlyFinrank_at [Module.Finite 𝕜 V] (degree : ℕ) (hdegree : degree ≤ 2)
    (h7 : system.AgreeThrough 7)
    (h8 : ∀ a b, SameInventory a b → Proper a → a.length = 8 →
      system.observation a = system.observation b)
    (hterminal : Function.Injective system.terminal) :
    Fintype.card (fourLabelEarlyInventories degree) ≤
      Module.finrank 𝕜 (system.filtration degree) := by
  classical
  let words : fourLabelEarlyInventories degree → system.filtration degree := fun target =>
    ⟨system.vector target.val.toList, Submodule.subset_span
      ⟨target.val.toList, by simpa using (Finset.mem_filter.mp target.property).2, rfl⟩⟩
  have hli : LinearIndependent 𝕜 words := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum i
    by_contra hi
    let support := Finset.univ.filter (fun j => coeff j ≠ 0)
    have hnonempty : support.Nonempty := ⟨i, by simp [support, hi]⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image support
      (fun j : fourLabelEarlyInventories degree => j.val.card) hnonempty
    have hsmall := (Finset.mem_filter.mp k.property).2
    obtain ⟨test, hdiag, hkill⟩ :=
      system.fourLabelGradeTests h7 h8 hterminal k.val (hsmall.trans hdegree)
    let row := test.comp (system.filtration degree).subtype
    have heval := congrArg row hsum
    simp only [map_sum, map_smul, map_zero] at heval
    have hsingle : (∑ j, coeff j • row (words j)) = coeff k • row (words k) := by
      apply Finset.sum_eq_single k
      · intro j _ hj
        by_cases hzero : coeff j = 0
        · simp [hzero]
        · have hdeg := hmax j (by simp [support, hzero])
          have hnotperm : ¬ SameInventory k.val.toList j.val.toList := by
            intro hp
            apply hj
            apply Subtype.ext
            ext x
            simpa using (hp.mem_iff (a := x)).symm
          have hv := hkill j.val.toList (by simpa using hdeg) hnotperm
          change coeff j • test (system.vector j.val.toList) = 0
          rw [hv, smul_zero]
      · simp
    have hkne : coeff k ≠ 0 := (Finset.mem_filter.mp hk).2
    exact ((smul_eq_zero.mp (hsingle.symm.trans heval)).resolve_left hkne) |> hdiag
  exact hli.fintype_card_le_finrank

theorem fourLabelEarlyFinrank [Module.Finite 𝕜 V]
    (h7 : system.AgreeThrough 7)
    (h8 : ∀ a b, SameInventory a b → Proper a → a.length = 8 →
      system.observation a = system.observation b)
    (hterminal : Function.Injective system.terminal) :
    11 ≤ Module.finrank 𝕜 (system.filtration 2) :=
  system.fourLabelEarlyFinrank_at 2 (by decide) h7 h8 hterminal

theorem fourLabelFirstFinrank [Module.Finite 𝕜 V]
    (h7 : system.AgreeThrough 7)
    (h8 : ∀ a b, SameInventory a b → Proper a → a.length = 8 →
      system.observation a = system.observation b)
    (hterminal : Function.Injective system.terminal) :
    5 ≤ Module.finrank 𝕜 (system.filtration 1) :=
  system.fourLabelEarlyFinrank_at 1 (by decide) h7 h8 hterminal

private def facetWord (i : Fin 4) : List (Fin 4) := (Finset.univ.erase i).toList

private theorem facetWord_length (i : Fin 4) : (facetWord i).length = 3 := by
  have h := length_terminalWord i
  change (facetWord i ++ [i]).length = Fintype.card (Fin 4) at h
  simp only [List.length_append, List.length_cons, List.length_nil, Fintype.card_fin] at h
  omega

def facetClass (i : Fin 4) : system.Grade 2 :=
  system.gradeVector 2 (facetWord i) (by simp [facetWord_length])

def terminalClass (i : Fin 4) : system.Grade 3 :=
  system.gradeVector 3 (terminalWord i) (by simp [length_terminalWord])

theorem gradedOperator_facetClass_self (i : Fin 4) :
    system.gradedOperator i 2 (system.facetClass i) = system.terminalClass i := by
  exact system.gradedOperator_gradeVector i 2 (facetWord i) _

/-- A proper repeated fourth letter can be moved before a third label, so its
grade-four class is in the image of that third label's graded operator. -/
theorem fourLabelGrade_cross (h : system.ProperVectorsThrough 4)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) :
    system.gradedOperator j 2 (system.facetClass i) ∈
      LinearMap.range (system.gradedOperator k 2) := by
  have hkmem : k ∈ facetWord i := by simp [facetWord, hik.symm]
  let stem := (facetWord i).erase k ++ [j]
  have hperm : (facetWord i ++ [j]).Perm (stem ++ [k]) := by
    exact ((List.perm_cons_erase hkmem).append_right [j]).trans
      (List.perm_append_singleton k stem).symm
  have hlen : (facetWord i ++ [j]).length = 4 := by simp [facetWord_length]
  have hstem : stem.length ≤ 3 := by
    have hp := hperm.length_eq
    simp [hlen] at hp
    omega
  have hproper : Proper (facetWord i ++ [j]) := ⟨i, by simp [facetWord, hij]⟩
  have hword := h _ _ hperm hproper hlen.le
  refine ⟨system.gradeVector 2 stem hstem, ?_⟩
  rw [facetClass, system.gradedOperator_gradeVector, system.gradedOperator_gradeVector]
  apply congrArg (system.earlierLayer 3).mkQ
  exact Subtype.ext hword.symm

/-- Terminal differences retain their independence on quotienting by the
previous word layer, by orthogonality of that layer to every difference. -/
theorem fourLabelTerminalClassIndependent (h7 : system.AgreeThrough 7)
    (hgram : system.PositiveDifferenceGram 3) :
    LinearIndependent 𝕜 (fun i : {i : Fin 4 // i ≠ 3} =>
      system.terminalClass i - system.terminalClass 3) := by
  classical
  let terminalRep (i : Fin 4) : system.filtration 4 :=
    ⟨system.terminal i, system.vector_mem_filtration (by simp [length_terminalWord])⟩
  let differences (i : {i : Fin 4 // i ≠ 3}) : system.filtration 4 :=
    terminalRep i - terminalRep 3
  have hli : LinearIndependent 𝕜 differences := by
    apply LinearIndependent.of_comp (system.filtration 4).subtype
    exact system.linearIndependent_of_positiveDifferenceGram hgram
  have hdisj : Disjoint (Submodule.span 𝕜 (Set.range differences))
      (LinearMap.ker (system.earlierLayer 3).mkQ) := by
    rw [Submodule.disjoint_def]
    intro x hx hk
    have hxE : (x : V) ∈ system.terminalDifferences := by
      have hle : Submodule.span 𝕜 (Set.range differences) ≤
          system.terminalDifferences.comap (system.filtration 4).subtype := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, 3, rfl⟩
      exact hle hx
    have hxH : (x : V) ∈ system.filtration 3 :=
      (Submodule.Quotient.mk_eq_zero (system.earlierLayer 3)).mp hk
    have hx0 : @inner 𝕜 V _ x x = 0 :=
      system.terminalDifferences_orthogonal (by simpa using h7) (by simp) hxH hxE
    exact Subtype.ext (inner_self_eq_zero.mp hx0)
  have hquot : LinearIndependent 𝕜
      (fun i => (system.earlierLayer 3).mkQ (differences i)) :=
    hli.map hdisj
  simpa only [differences, map_sub] using hquot

theorem fourLabelTopFinrank [Module.Finite 𝕜 V] (h7 : system.AgreeThrough 7)
    (hgram : system.PositiveDifferenceGram 3) :
    3 ≤ Module.finrank 𝕜 (system.Grade 3) := by
  have hcard : Fintype.card {i : Fin 4 // i ≠ 3} = 3 := by decide
  simpa only [hcard] using
    (system.fourLabelTerminalClassIndependent h7 hgram).fintype_card_le_finrank

theorem fourLabelPenultimateFinrank [Module.Finite 𝕜 V]
    (h7 : system.AgreeThrough 7)
    (h8 : ∀ a b, SameInventory a b → Proper a → a.length = 8 →
      system.observation a = system.observation b)
    (hgram : system.PositiveDifferenceGram 3) :
    2 ≤ Module.finrank 𝕜 (system.Grade 2) := by
  apply Genesis.finiteWitness_penultimate_finrank
    (fun i => system.gradedOperator i 2) system.facetClass
  · let embed : Fin 3 → {i : Fin 4 // i ≠ 3} :=
      fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
    have hinjective : Function.Injective embed :=
      fun _ _ he => Fin.castSucc_injective _ (congrArg Subtype.val he)
    simpa only [Function.comp_def, system.gradedOperator_facetClass_self] using
      (system.fourLabelTerminalClassIndependent h7 hgram).comp embed hinjective
  · intro i j k hij hik _
    exact system.fourLabelGrade_cross (system.fourLabelProperVectors h7 h8) hij hik

private def pairInventories : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 2

private theorem pairInventories_degree (pair : pairInventories) : pair.val.card = 2 :=
  (Finset.mem_powersetCard.mp pair.property).2

private theorem test_kills_filtration
    {test : V →ₗ[𝕜] 𝕜} {target : Finset (Fin 4)} {degree : ℕ}
    (hdegree : degree < target.card)
    (hkill : ∀ word, word.length ≤ target.card → ¬ SameInventory target.toList word →
      test (system.vector word) = 0) :
    system.filtration degree ≤ LinearMap.ker test := by
  apply Submodule.span_le.mpr
  rintro _ ⟨word, hlen, rfl⟩
  apply LinearMap.mem_ker.mpr
  apply hkill _ (by omega)
  intro hperm
  have heq := hperm.length_eq
  rw [Finset.length_toList] at heq
  omega

/-- At saturation the six complementary-pair rows detect the entire quotient,
so every repeated square belongs to the degree-one span. -/
theorem fourLabelSquares_mem_filtration [Module.Finite 𝕜 V]
    (h7 : system.AgreeThrough 7)
    (h8 : ∀ a b, SameInventory a b → Proper a → a.length = 8 →
      system.observation a = system.observation b)
    (hterminal : Function.Injective system.terminal)
    (hdim : Module.finrank 𝕜 (system.Grade 1) ≤ 6) (j : Fin 4) :
    system.vector [j, j] ∈ system.filtration 1 := by
  classical
  choose test hdiag hkill using (fun p : pairInventories =>
    system.fourLabelGradeTests h7 h8 hterminal p.val (pairInventories_degree p).le)
  let row (p : pairInventories) : system.Grade 1 →ₗ[𝕜] 𝕜 :=
    (system.earlierLayer 1).liftQ ((test p).comp (system.filtration 2).subtype) (by
      intro x hx
      exact system.test_kills_filtration (by simp [pairInventories_degree]) (hkill p) hx)
  let col (p : pairInventories) : system.Grade 1 :=
    system.gradeVector 1 p.val.toList (by simp [Finset.length_toList, pairInventories_degree])
  have hdiag' (p : pairInventories) : row p (col p) ≠ 0 := hdiag p
  have hoff (p q : pairInventories) (hpq : p ≠ q) : row p (col q) = 0 := by
    change test p (system.vector q.val.toList) = 0
    apply hkill p _ (by simp [Finset.length_toList, pairInventories_degree])
    intro hperm
    apply hpq
    apply Subtype.ext
    ext k
    simpa using hperm.mem_iff (a := k)
  have hli := Genesis.triangularWordIndependence col row (fun _ => false) hdiag'
    (fun p q hpq _ => hoff p q hpq)
  have hcard : Fintype.card pairInventories = 6 := by decide
  have htop : Submodule.span 𝕜 (Set.range col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli]
    have hle := hli.fintype_card_le_finrank
    omega
  apply (system.gradeVector_eq_zero_iff 1 [j, j] (by simp)).mp
  suffices complete : ∀ v : system.Grade 1, (∀ p, row p v = 0) → v = 0 by
    apply complete
    intro p
    change test p (system.vector [j, j]) = 0
    apply hkill p _ (by simp [pairInventories_degree])
    intro hperm
    have hn := hperm.nodup_iff.mp (Finset.nodup_toList p.val)
    simp at hn
  intro v hrow
  have hspan : v ∈ Submodule.span 𝕜 (Set.range col) := by rw [htop]; trivial
  have hcombo : ∃ coeff : pairInventories → 𝕜, (∑ p, coeff p • col p) = v :=
    (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hspan
  obtain ⟨coeff, rfl⟩ := hcombo
  have hcoeff (p : pairInventories) : coeff p = 0 := by
    have heq := hrow p
    rw [map_sum, Finset.sum_eq_single p] at heq
    · exact (smul_eq_zero.mp (by simpa only [map_smul] using heq)).resolve_right (hdiag' p)
    · intro q _ hq
      rw [map_smul, hoff p q hq.symm, smul_zero]
    · simp
  simp [hcoeff]

/-- Saturation of the degree-two layer moves every repeated proper word into H₃. -/
theorem fourLabelOffDiagonal_of_squares (h : system.ProperVectorsThrough 4)
    (hsquare : ∀ j : Fin 4, system.vector [j, j] ∈ system.filtration 1)
    {i j : Fin 4} (hij : i ≠ j) :
    system.gradedOperator j 2 (system.facetClass i) = 0 := by
  have hjmem : j ∈ facetWord i := by simp [facetWord, hij.symm]
  let tailWord := (facetWord i).erase j
  have hrotate : (facetWord i ++ [j]).Perm ([j, j] ++ tailWord) := by
    exact ((List.perm_cons_erase hjmem).append_right [j]).trans
      ((List.perm_append_singleton j tailWord).cons j)
  have hlen : (facetWord i ++ [j]).length = 4 := by simp [facetWord_length]
  have htail : tailWord.length = 2 := by
    have hp := hrotate.length_eq
    simp [hlen] at hp
    omega
  have hproper : Proper (facetWord i ++ [j]) := ⟨i, by simp [facetWord, hij]⟩
  have hword := h _ _ hrotate hproper hlen.le
  rw [facetClass, system.gradedOperator_gradeVector, system.gradeVector_eq_zero_iff, hword,
    system.vector_append]
  simpa only [htail] using system.action_mem_add_filtration tailWord (hsquare j)

/-- The sharp lower bound in F, using only the finite scalar comparisons
stated there and strict positivity of the three-column difference Gram. -/
theorem finiteFourLabelLowerBound [Module.Finite 𝕜 V]
    (h7 : system.AgreeThrough 7)
    (h8 : ∀ a b, SameInventory a b → Proper a → a.length = 8 →
      system.observation a = system.observation b)
    (hgram : system.PositiveDifferenceGram 3) :
    17 ≤ system.reachableDimension := by
  classical
  have hterminal := system.injective_terminal_of_positiveDifferenceGram hgram
  have hearly := system.fourLabelEarlyFinrank h7 h8 hterminal
  have hpenultimate := system.fourLabelPenultimateFinrank h7 h8 hgram
  have htop := system.fourLabelTopFinrank h7 hgram
  have hsum : Module.finrank 𝕜 (system.filtration 2) +
      Module.finrank 𝕜 (system.Grade 2) + Module.finrank 𝕜 (system.Grade 3) ≤
      system.reachableDimension := by
    have hgrade2 := system.grade_finrank_add 2
    have hgrade3 := system.grade_finrank_add 3
    have hH4 := Submodule.finrank_mono (system.filtration_le_reachable 4)
    change _ + _ = Module.finrank 𝕜 (system.filtration 3) at hgrade2
    change _ + Module.finrank 𝕜 (system.filtration 3) =
      Module.finrank 𝕜 (system.filtration 4) at hgrade3
    change Module.finrank 𝕜 (system.filtration 4) ≤ system.reachableDimension at hH4
    omega
  by_contra! hlt
  obtain ⟨hH2, hK2, _, _⟩ := Genesis.sixteenForcesTight _ _ _ _ hearly hpenultimate
    htop hsum (by omega)
  have hH1 := system.fourLabelFirstFinrank h7 h8 hterminal
  have hdeg1 := system.grade_finrank_add 1
  change _ + _ = Module.finrank 𝕜 (system.filtration 2) at hdeg1
  have hdim : Module.finrank 𝕜 (system.Grade 1) ≤ 6 := by omega
  have hsquare := system.fourLabelSquares_mem_filtration h7 h8 hterminal hdim
  have hprojected : Function.Injective system.terminalClass :=
    ((affineIndependent_iff_linearIndependent_vsub 𝕜 system.terminalClass 3).mpr
      (system.fourLabelTerminalClassIndependent h7 hgram)).injective
  have hpick : ∃ pick : Fin 3 → Fin 4, Function.Injective pick ∧
      ∀ i, system.terminalClass (pick i) ≠ 0 := by
    by_cases hz : ∃ q, system.terminalClass q = 0
    · obtain ⟨q, hq⟩ := hz
      exact ⟨q.succAbove, Fin.succAbove_right_injective, fun i hi =>
        Fin.succAbove_ne _ _ (hprojected (hi.trans hq.symm))⟩
    · exact ⟨Fin.castSucc, Fin.castSucc_injective _, fun i hi => hz ⟨i.castSucc, hi⟩⟩
  obtain ⟨pick, hp, hn⟩ := hpick
  have hthree := Genesis.threeTerminalFinrank
    (fun i => system.facetClass (pick i)) (fun i => system.gradedOperator (pick i) 2)
    (fun i => by simpa only [system.gradedOperator_facetClass_self] using hn i)
    (fun i j hij => system.fourLabelOffDiagonal_of_squares
      (system.fourLabelProperVectors h7 h8) hsquare
      (fun he => hij ((hp he).symm)))
  omega

#print axioms linearIndependent_of_positiveDifferenceGram
#print axioms fourLabelGradeTests
#print axioms fourLabelEarlyFinrank
#print axioms fourLabelTopFinrank
#print axioms fourLabelPenultimateFinrank
#print axioms finiteFourLabelLowerBound

end
end Genesis.WordSystem
