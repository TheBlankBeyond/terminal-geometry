import PenultimateCoordinates
import ZeroRankMiddle

namespace Genesis.WordSystem

open MvPolynomial

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

theorem coeff_pderiv_alphaPolynomial (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) (i j : I) (z : Fin system.terminalRank) (b : I →₀ ℕ) :
    coeff b (pderiv j (system.alphaPolynomial i z)) =
      if b.degree = Fintype.card I - 2 then
        (exponentialWeight b)⁻¹ * (Module.finBasis 𝕜 system.terminalDifferences).coord z
          (system.terminalDifferences.orthogonalProjection
            (system.operator i (system.vector (inventoryWord b ++ [j]))))
      else 0 := by
  rw [coeff_pderiv_shift, alphaPolynomial, coeff_polynomialFromDegree]
  by_cases hb : b.degree = Fintype.card I - 2
  · have hdegree : (b + Finsupp.single j 1).degree = Fintype.card I - 1 := by
      rw [Finsupp.degree_add, Finsupp.degree_single, hb]
      omega
    have hlen : (inventoryWord (b + Finsupp.single j 1)).length < Fintype.card I := by
      rw [length_inventoryWord, hdegree]
      omega
    have hv := system.proper_vector_eq h (perm_inventoryWord_append b j) (proper_of_length_lt_card hlen)
    rw [if_pos hdegree, if_pos hb, ← mul_assoc, inverse_exponentialWeight_shift, hv]
  · have hn : (b + Finsupp.single j 1).degree ≠ Fintype.card I - 1 := by
      rw [Finsupp.degree_add, Finsupp.degree_single]
      omega
    rw [if_neg hn, if_neg hb, mul_zero]

theorem inventoryWord_squarefree_perm (s : Finset I) :
    (inventoryWord (squarefreeExponent s)).Perm s.toList := by
  apply List.perm_iff_count.mpr
  intro k
  rw [count_inventoryWord, squarefreeExponent_apply, List.count_eq_of_nodup (Finset.nodup_toList s)]
  simp

private theorem exponent_eq_squarefree_of_not_proper {i j : I} (hij : i ≠ j)
    {b : I →₀ ℕ} (hb : b.degree = Fintype.card I - 2)
    (hn : ¬ Proper (inventoryWord b ++ [j, i])) :
    b = squarefreeExponent (exteriorLabels i j) := by
  have hle : squarefreeExponent (exteriorLabels i j) ≤ b := by
    intro k
    rw [squarefreeExponent_apply]
    by_cases hk : k ∈ exteriorLabels i j
    · have hne : k ≠ i ∧ k ≠ j := by simpa [exteriorLabels, and_comm] using hk
      have hmem : k ∈ inventoryWord b ++ [j, i] :=
        Classical.byContradiction (fun h => hn ⟨k, h⟩)
      have hword : k ∈ inventoryWord b := by simpa [List.mem_append, hne.1, hne.2] using hmem
      have hcount := List.count_pos_iff.mpr hword
      rw [count_inventoryWord] at hcount
      exact if_pos hk ▸ hcount
    · simp [hk]
  have hd := Finsupp.degree_add (b - squarefreeExponent (exteriorLabels i j))
    (squarefreeExponent (exteriorLabels i j))
  rw [tsub_add_cancel_of_le hle, hb, degree_squarefreeExponent, exteriorLabels_card hij] at hd
  have hzero : (b - squarefreeExponent (exteriorLabels i j)).degree = 0 := by omega
  exact le_antisymm (tsub_eq_zero_iff_le.mp ((Finsupp.degree_eq_zero_iff _).mp hzero)) hle

theorem operator_curvature (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) (z : Fin system.terminalRank) :
    pderiv j (system.alphaPolynomial i z) - pderiv i (system.alphaPolynomial j z) =
      C (system.terminalCoord i z - system.terminalCoord j z) *
        ∏ k ∈ exteriorLabels i j, X k := by
  ext b
  rw [coeff_sub, system.coeff_pderiv_alphaPolynomial h hm i j,
    system.coeff_pderiv_alphaPolynomial h hm j i, prod_X_eq_squarefree_monomial,
    coeff_C_mul, coeff_monomial]
  by_cases hb : b.degree = Fintype.card I - 2
  · rw [if_pos hb, if_pos hb]
    by_cases he : b = squarefreeExponent (exteriorLabels i j)
    · subst b
      rw [exponentialWeight_squarefree, inv_one, one_mul, one_mul, if_pos rfl, mul_one]
      have hv := system.proper_vector_eq h (inventoryWord_squarefree_perm (exteriorLabels i j))
        (proper_of_length_lt_card (by
          rw [length_inventoryWord, degree_squarefreeExponent, exteriorLabels_card hij]
          omega))
      rw [system.vector_append _ [j], system.vector_append _ [i], hv]
      change (Module.finBasis 𝕜 system.terminalDifferences).coord z
        (system.terminalDifferences.orthogonalProjection
          (system.operator i (system.operator j (system.exteriorVector i j)))) -
        (Module.finBasis 𝕜 system.terminalDifferences).coord z
          (system.terminalDifferences.orthogonalProjection
            (system.operator j (system.operator i (system.exteriorVector i j)))) = _
      rw [← system.terminal_eq_exterior_product h hij, system.exteriorVector_comm i j,
        ← system.terminal_eq_exterior_product h hij.symm]
      rfl
    · have hproper : Proper (inventoryWord b ++ [j, i]) := Classical.byContradiction
        (fun hp => he (exponent_eq_squarefree_of_not_proper hij hb hp))
      have hv := system.proper_vector_eq h
        (List.Perm.append_left (inventoryWord b) (List.Perm.swap i j [])) hproper
      have hv' :
          system.operator i (system.vector (inventoryWord b ++ [j])) =
            system.operator j (system.vector (inventoryWord b ++ [i])) := by
        rw [← show system.action [i] (system.vector (inventoryWord b ++ [j])) =
            system.operator i (system.vector (inventoryWord b ++ [j])) from rfl,
          ← show system.action [j] (system.vector (inventoryWord b ++ [i])) =
            system.operator j (system.vector (inventoryWord b ++ [i])) from rfl,
          ← system.vector_append, ← system.vector_append]
        simpa only [List.append_assoc, List.singleton_append] using hv
      rw [hv', sub_self]
      simp [he, Ne.symm he]
  · have he : b ≠ squarefreeExponent (exteriorLabels i j) := by
      intro heq
      exact hb (by rw [heq, degree_squarefreeExponent, exteriorLabels_card hij])
    simp [hb, he, Ne.symm he]

#print axioms operator_curvature

end

end Genesis.WordSystem

namespace Genesis.WordSystem

open MvPolynomial

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

def betaPolynomial (i : I) (z : Fin system.terminalRank) : MvPolynomial I 𝕜 :=
  C (system.terminalCoord i z) * pderiv i (∏ j : I, X j)

def omegaPolynomial (i : I) (z : Fin system.terminalRank) : MvPolynomial I 𝕜 :=
  system.alphaPolynomial i z - system.betaPolynomial i z

def penultimatePrimitive (z : Fin system.terminalRank) : MvPolynomial I 𝕜 :=
  C ((Fintype.card I : 𝕜)⁻¹) * ∑ i : I, X i * system.omegaPolynomial i z

theorem pderiv_betaPolynomial {i j : I} (hij : i ≠ j) (z : Fin system.terminalRank) :
    pderiv j (system.betaPolynomial i z) =
      C (system.terminalCoord i z) * ∏ k ∈ exteriorLabels i j, X k := by
  unfold betaPolynomial exteriorLabels
  rw [pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_prod_X_erase (Finset.mem_univ i),
    pderiv_prod_X_erase (show j ∈ (Finset.univ : Finset I).erase i by simp [hij.symm])]

theorem omegaPolynomial_closed (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (i j : I) (z : Fin system.terminalRank) :
    pderiv j (system.omegaPolynomial i z) = pderiv i (system.omegaPolynomial j z) := by
  by_cases hij : i = j
  · simp [hij]
  have hα := system.operator_curvature h hm hij z
  have hβ : pderiv j (system.betaPolynomial i z) - pderiv i (system.betaPolynomial j z) =
      C (system.terminalCoord i z - system.terminalCoord j z) *
        ∏ k ∈ exteriorLabels i j, X k := by
    rw [system.pderiv_betaPolynomial hij, system.pderiv_betaPolynomial (Ne.symm hij),
      exteriorLabels_comm j i, map_sub, sub_mul]
  simp only [omegaPolynomial, map_sub]
  linear_combination hα - hβ

theorem omegaPolynomial_homogeneous (i : I) (z : Fin system.terminalRank) :
    (system.omegaPolynomial i z).IsHomogeneous (Fintype.card I - 1) := by
  have ha : (system.alphaPolynomial i z).IsHomogeneous (Fintype.card I - 1) :=
    polynomialFromDegree_homogeneous _ _
  have hb : (system.betaPolynomial i z).IsHomogeneous (Fintype.card I - 1) := by
    unfold betaPolynomial
    rw [pderiv_prod_X_erase (Finset.mem_univ i)]
    have he := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ] at he
    have heq : ((Finset.univ : Finset I).erase i).card = Fintype.card I - 1 := by omega
    rw [← heq]
    have hc : (C (system.terminalCoord i z) : MvPolynomial I 𝕜).IsHomogeneous 0 :=
      isHomogeneous_C I (system.terminalCoord i z)
    simpa only [zero_add] using hc.mul (prod_X_homogeneous ((Finset.univ : Finset I).erase i))
  exact ha.sub hb

/-- Euler contraction gives a polynomial primitive of the closed form. -/
theorem pderiv_penultimatePrimitive (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I)
    (hearly : system.AgreeThrough (2 * Fintype.card I - 1))
    (i : I) (z : Fin system.terminalRank) :
    pderiv i (system.penultimatePrimitive z) =
      (∑ k : Fin system.penultimateDimension,
        C (system.penultimateMatrix hm hearly i z k) * system.penultimatePolynomial k) -
        C (system.terminalCoord i z) * pderiv i (∏ j : I, X j) := by
  rw [← system.alphaPolynomial_eq_sum hm hearly i z]
  change pderiv i (system.penultimatePrimitive z) = system.omegaPolynomial i z
  unfold penultimatePrimitive
  rw [pderiv_mul, pderiv_C, zero_mul, zero_add, map_sum]
  simp only [pderiv_mul, Finset.sum_add_distrib]
  have hselect : (∑ j : I, pderiv i (X j : MvPolynomial I 𝕜) * system.omegaPolynomial j z) =
      system.omegaPolynomial i z := by
    rw [Finset.sum_eq_single i]
    · rw [pderiv_X_self, one_mul]
    · intro j _ hj
      rw [pderiv_X_of_ne hj, zero_mul]
    · simp
  have hEuler : (∑ j : I, X j * pderiv i (system.omegaPolynomial j z)) =
      (Fintype.card I - 1) • system.omegaPolynomial i z := by
    calc
      _ = ∑ j : I, X j * pderiv j (system.omegaPolynomial i z) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [system.omegaPolynomial_closed h hm j i z]
      _ = _ := (system.omegaPolynomial_homogeneous i z).sum_X_mul_pderiv
  rw [hselect, hEuler, nsmul_eq_mul]
  let w := system.omegaPolynomial i z
  have hmcast : ((Fintype.card I - 1 : ℕ) : MvPolynomial I 𝕜) + 1 =
      (Fintype.card I : MvPolynomial I 𝕜) := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card I)]
  have hmC : (Fintype.card I : MvPolynomial I 𝕜) = C (Fintype.card I : 𝕜) := by simp
  have hmn : (Fintype.card I : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    _ = C ((Fintype.card I : 𝕜)⁻¹) * ((Fintype.card I : MvPolynomial I 𝕜) * w) := by
      rw [← hmcast]
      ring
    _ = _ := by rw [hmC, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hmn, map_one, one_mul]

#print axioms pderiv_penultimatePrimitive

end

end Genesis.WordSystem
