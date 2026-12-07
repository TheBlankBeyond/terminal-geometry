import Words
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Vector
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

namespace Genesis

open MvPolynomial Finsupp

/-- The coefficient of a partial derivative is obtained by shifting its exponent up once. -/
theorem coeff_pderiv_shift {I R : Type*} [CommSemiring R]
    (j : I) (b : I →₀ ℕ) (p : MvPolynomial I R) :
    coeff b (pderiv j p) = ((b j + 1 : ℕ) : R) * coeff (b + single j 1) p := by
  classical
  have hnext : b + single j 1 ≠ 0 := by
    intro hz
    have hj := DFunLike.congr_fun hz j
    simp at hj
  have hmono (a : I →₀ ℕ) (r : R) :
      coeff b (pderiv j (monomial a r)) =
        ((b j + 1 : ℕ) : R) * coeff (b + single j 1) (monomial a r) := by
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases ha : a = b + single j 1
    · subst a
      simp [add_tsub_cancel_right, mul_comm]
    · have hab (he : a - single j 1 = b) : a j = 0 := by
        by_contra hj
        apply ha
        rw [← he, Finsupp.sub_add_single_one_cancel hj]
      by_cases hz : a - single j 1 = b
      · simp [ha, hz, hab hz]
      · simp [ha, hz]
  induction p using MvPolynomial.monomial_add_induction_on with
  | C r => simp [pderiv_C, coeff_C, Ne.symm hnext]
  | monomial_add a r f _ _ ih =>
    rw [map_add, coeff_add, coeff_add, hmono, ih, mul_add]

#print axioms coeff_pderiv_shift

end Genesis

namespace Genesis

open MvPolynomial

noncomputable section

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [Field 𝕜] [CharZero 𝕜]

def inventoryWord (a : I →₀ ℕ) : List I := (Finsupp.toMultiset a).toList

omit [Fintype I] [DecidableEq I] in
theorem length_inventoryWord (a : I →₀ ℕ) :
    (inventoryWord a).length = a.degree := by
  rw [inventoryWord, Multiset.length_toList, Finsupp.card_toMultiset]
  rfl

omit [Fintype I] in
theorem count_inventoryWord (a : I →₀ ℕ) (i : I) :
    (inventoryWord a).count i = a i := by
  rw [inventoryWord, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]

omit [Fintype I] in
theorem perm_inventoryWord_append (a : I →₀ ℕ) (i : I) :
    (inventoryWord (a + Finsupp.single i 1)).Perm (inventoryWord a ++ [i]) := by
  apply List.perm_iff_count.mpr
  intro k
  rw [count_inventoryWord, List.count_append, count_inventoryWord]
  by_cases he : k = i
  · subst k
    simp
  · simp [Finsupp.single_eq_of_ne, he, Ne.symm he]

def exponentialWeight (a : I →₀ ℕ) : 𝕜 := ∏ i : I, (Nat.factorial (a i) : 𝕜)

omit [DecidableEq I] in
theorem exponentialWeight_ne_zero (a : I →₀ ℕ) : (exponentialWeight a : 𝕜) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

omit [CharZero 𝕜] in
theorem exponentialWeight_shift (a : I →₀ ℕ) (i : I) :
    (exponentialWeight (a + Finsupp.single i 1) : 𝕜) =
      ((a i + 1 : ℕ) : 𝕜) * exponentialWeight a := by
  let f (k : I) : 𝕜 := (Nat.factorial (a k) : 𝕜)
  let a' : I →₀ ℕ := a + Finsupp.single i 1
  let g (k : I) : 𝕜 := (Nat.factorial (a' k) : 𝕜)
  have hprod : (∏ k ∈ (Finset.univ : Finset I).erase i, g k) =
      ∏ k ∈ (Finset.univ : Finset I).erase i, f k := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [f, g, a', Finsupp.single_eq_of_ne (Ne.symm (Finset.mem_erase.mp hk).1)]
  change (∏ k, g k) = ((a i + 1 : ℕ) : 𝕜) * ∏ k, f k
  calc
    _ = g i * ∏ k ∈ (Finset.univ : Finset I).erase i, g k :=
      (Finset.mul_prod_erase _ g (Finset.mem_univ i)).symm
    _ = ((a i + 1 : ℕ) : 𝕜) * (f i * ∏ k ∈ (Finset.univ : Finset I).erase i, f k) := by
      rw [hprod]
      simp [g, f, a', Nat.factorial_succ, mul_assoc]
    _ = _ := by rw [Finset.mul_prod_erase _ f (Finset.mem_univ i)]

theorem inverse_exponentialWeight_shift (a : I →₀ ℕ) (i : I) :
    ((a i + 1 : ℕ) : 𝕜) * (exponentialWeight (a + Finsupp.single i 1) : 𝕜)⁻¹ =
      (exponentialWeight a : 𝕜)⁻¹ := by
  rw [exponentialWeight_shift]
  have hn : ((a i + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw : (exponentialWeight a : 𝕜) ≠ 0 := exponentialWeight_ne_zero a
  rw [← div_eq_mul_inv]
  apply (div_eq_iff (mul_ne_zero hn hw)).mpr
  calc
    _ = ((a i + 1 : ℕ) : 𝕜) * ((exponentialWeight a)⁻¹ * exponentialWeight a) := by
      rw [inv_mul_cancel₀ hw, mul_one]
    _ = _ := by ring

def polynomialFromDegree (n : ℕ) (c : (I →₀ ℕ) → 𝕜) : MvPolynomial I 𝕜 :=
  ∑ a : Sym I n, monomial (Sym.equivNatSum I n a).val (c (Sym.equivNatSum I n a).val)

omit [CharZero 𝕜] in
theorem polynomialFromDegree_homogeneous (n : ℕ) (c : (I →₀ ℕ) → 𝕜) :
    (polynomialFromDegree n c).IsHomogeneous n := by
  unfold polynomialFromDegree
  exact IsHomogeneous.sum _ _ _ (fun a _ =>
    isHomogeneous_monomial _ (Sym.equivNatSum I n a).property)

omit [CharZero 𝕜] in
theorem coeff_polynomialFromDegree (n : ℕ) (c : (I →₀ ℕ) → 𝕜) (a : I →₀ ℕ) :
    coeff a (polynomialFromDegree n c) = if a.degree = n then c a else 0 := by
  classical
  by_cases ha : a.degree = n
  · let s := (Sym.equivNatSum I n).symm ⟨a, ha⟩
    have hs : (Sym.equivNatSum I n s).val = a := by simp [s]
    unfold polynomialFromDegree
    rw [coeff_sum, if_pos ha, Finset.sum_eq_single s]
    · simp [coeff_monomial, hs]
    · intro t _ hts
      rw [coeff_monomial, if_neg]
      intro he
      apply hts
      apply (Sym.equivNatSum I n).injective
      exact Subtype.ext (he.trans hs.symm)
    · simp
  · exact ((polynomialFromDegree_homogeneous n c).coeff_eq_zero ha).trans (if_neg ha).symm

#print axioms coeff_polynomialFromDegree

end

end Genesis

namespace Genesis

open MvPolynomial

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def squarefreeExponent (s : Finset I) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i ∈ s then 1 else 0)

theorem squarefreeExponent_apply (s : Finset I) (i : I) :
    squarefreeExponent s i = if i ∈ s then 1 else 0 := by
  simp [squarefreeExponent, Finsupp.equivFunOnFinite_symm_apply_toFun]

theorem support_squarefreeExponent (s : Finset I) :
    (squarefreeExponent s).support = s := by
  ext i
  simp [squarefreeExponent_apply, Finsupp.mem_support_iff]

theorem degree_squarefreeExponent (s : Finset I) : (squarefreeExponent s).degree = s.card := by
  unfold Finsupp.degree
  rw [support_squarefreeExponent]
  simp [squarefreeExponent_apply]

theorem squarefreeExponent_sub_single (s : Finset I) (i : I) :
    squarefreeExponent s - Finsupp.single i 1 = squarefreeExponent (s.erase i) := by
  ext k
  by_cases hki : k = i
  · subst k
    by_cases hi : i ∈ s <;> simp [squarefreeExponent_apply, Finsupp.tsub_apply, hi]
  · simp [squarefreeExponent_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hki),
      hki]

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem exponentialWeight_squarefree (s : Finset I) :
    (exponentialWeight (squarefreeExponent s) : 𝕜) = 1 := by
  unfold exponentialWeight
  apply Finset.prod_eq_one
  intro i _
  by_cases hi : i ∈ s <;> simp [squarefreeExponent_apply, hi]

omit [CharZero 𝕜] in
theorem prod_X_eq_squarefree_monomial (s : Finset I) :
    (∏ i ∈ s, X i : MvPolynomial I 𝕜) = monomial (squarefreeExponent s) 1 := by
  rw [← prod_X_pow_eq_monomial, support_squarefreeExponent]
  exact Finset.prod_congr rfl fun i hi => by simp [squarefreeExponent_apply, hi]

omit [CharZero 𝕜] in
theorem pderiv_prod_X_erase {s : Finset I} {i : I} (hi : i ∈ s) :
    pderiv i (∏ j ∈ s, X j : MvPolynomial I 𝕜) = ∏ j ∈ s.erase i, X j := by
  rw [prod_X_eq_squarefree_monomial, pderiv_monomial, squarefreeExponent_sub_single,
    prod_X_eq_squarefree_monomial]
  simp [squarefreeExponent_apply, hi]

omit [CharZero 𝕜] in
theorem prod_X_homogeneous (s : Finset I) :
    (∏ i ∈ s, X i : MvPolynomial I 𝕜).IsHomogeneous s.card := by
  rw [prod_X_eq_squarefree_monomial]
  exact isHomogeneous_monomial _ (degree_squarefreeExponent s)

#print axioms pderiv_prod_X_erase

end

end Genesis
