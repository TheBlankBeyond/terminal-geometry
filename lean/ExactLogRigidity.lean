import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Norm.Basic

namespace Genesis

open scoped nonZeroDivisors

noncomputable section

/-- Extend a base-linear derivation with fraction-field values across denominators. -/
theorem exists_fractionDerivation
    {k A L : Type*} [CommRing k] [CommRing A] [IsDomain A] [Field L]
    [Algebra k A] [Algebra A L] [Algebra k L] [IsScalarTower k A L] [IsFractionRing A L]
    (d : Derivation k A L) :
    ∃ D : Derivation k L L, ∀ a, D (algebraMap A L a) = d a := by
  let g : A →+* TrivSqZeroExt L L :=
    { toFun := fun a => (algebraMap A L a, d a)
      map_one' := by
        apply TrivSqZeroExt.ext <;> simp
      map_mul' := by
        intro a b
        apply TrivSqZeroExt.ext
        · simp [TrivSqZeroExt.fst_mul]
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk,
            Derivation.leibniz, Algebra.smul_def]
          change algebraMap A L a * d b + algebraMap A L b * d a =
            algebraMap A L a * d b + d a * algebraMap A L b
          rw [mul_comm (d a)]
      map_zero' := by apply TrivSqZeroExt.ext <;> simp
      map_add' := by intro a b; apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_add,
        TrivSqZeroExt.snd_add] }
  have hg (s : A⁰) : IsUnit (g s) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    apply isUnit_iff_ne_zero.mpr
    exact fun hz => (mem_nonZeroDivisors_iff_ne_zero.mp s.prop)
      ((IsFractionRing.injective A L) (hz.trans (map_zero _).symm))
  let lift : L →+* TrivSqZeroExt L L := IsLocalization.lift (S := L) hg
  have hLift (a : A) : lift (algebraMap A L a) = g a := IsLocalization.lift_eq _ _
  have fstLift (x : L) : (lift x).fst = x := by
    let fst : TrivSqZeroExt L L →+* L := (TrivSqZeroExt.fstHom L L L).toRingHom
    have he : IsLocalization.lift (S := L) (IsLocalization.map_units L : ∀ a : A⁰, IsUnit _) =
        fst.comp lift := by
      apply IsLocalization.lift_unique
      intro a
      change (lift (algebraMap A L a)).fst = algebraMap A L a
      rw [hLift a]
      rfl
    have hx := DFunLike.congr_fun he x
    rw [IsLocalization.lift_id] at hx
    exact hx.symm
  let D : Derivation k L L :=
    { toFun := fun x => (lift x).snd
      map_add' := by
        intro a b
        change (lift (a + b)).snd = (lift a).snd + (lift b).snd
        rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := by
        intro c x
        change (lift (c • x)).snd = c • (lift x).snd
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply k A L c, hLift,
          TrivSqZeroExt.snd_mul]
        change algebraMap A L (algebraMap k A c) • (lift x).snd +
          (MulOpposite.op (lift x).fst) • d (algebraMap k A c) = c • (lift x).snd
        rw [d.map_algebraMap, smul_zero, add_zero, ← IsScalarTower.algebraMap_apply k A L]
        exact (Algebra.smul_def c _).symm
      map_one_eq_zero' := by
        change (lift 1).snd = 0
        rw [map_one, TrivSqZeroExt.snd_one]
      leibniz' := by
        intro a b
        change (lift (a * b)).snd = a * (lift b).snd + b * (lift a).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, fstLift, fstLift]
        change a * (lift b).snd + (lift a).snd * b = _
        rw [mul_comm (lift a).snd] }
  exact ⟨D, fun a => congrArg TrivSqZeroExt.snd (hLift a)⟩


open scoped Polynomial

/-- Ordinary polynomial differentiation extends to a differential on rational functions. -/
theorem exists_ratFunc_standardDifferential (K : Type*) [Field K] :
    ∃ D : Differential (RatFunc K), ∀ p : K[X],
      @Differential.deriv (RatFunc K) _ D (algebraMap K[X] (RatFunc K) p) =
        algebraMap K[X] (RatFunc K) p.derivative := by
  obtain ⟨D, hD⟩ := exists_fractionDerivation (Polynomial.mkDerivation K (1 : RatFunc K))
  letI : Algebra ℤ (RatFunc K) := Ring.toIntAlgebra (RatFunc K)
  refine ⟨⟨{ toFun := D
             map_add' := D.map_add
             map_smul' := fun c x => map_zsmul D.toLinearMap c x
             map_one_eq_zero' := D.map_one_eq_zero
             leibniz' := D.leibniz }⟩, fun p => ?_⟩
  change D (algebraMap K[X] (RatFunc K) p) = _
  rw [hD, Polynomial.mkDerivation_apply, Algebra.smul_def, mul_one]



end

end Genesis

open scoped BigOperators Polynomial

namespace Genesis

noncomputable section

variable {K : Type*} [Field K]

private def StrictlyProper (u : RatFunc K) : Prop :=
  u = 0 ∨ u.intDegree < 0

private theorem strictlyProper_add (a b : RatFunc K)
    (ha : StrictlyProper a) (hb : StrictlyProper b) : StrictlyProper (a + b) := by
  unfold StrictlyProper at ha hb ⊢
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · exact Or.inr (by simpa using ha)
  by_cases h : a + b = 0
  · exact Or.inl h
  have hnb : b ≠ 0 := by
    intro hzero
    simp [hzero] at hb
  exact Or.inr ((RatFunc.intDegree_add_le hnb h).trans_lt (max_lt ha hb))

private theorem strictlyProper_neg (a : RatFunc K) (ha : StrictlyProper a) :
    StrictlyProper (-a) := by
  unfold StrictlyProper at ha ⊢
  rcases ha with rfl | ha
  · exact Or.inl (neg_zero)
  exact Or.inr (by simpa using ha)

private theorem strictlyProper_const_mul (c : K) (a : RatFunc K) (ha : StrictlyProper a) :
    StrictlyProper (RatFunc.C c * a) := by
  unfold StrictlyProper at ha ⊢
  rcases ha with rfl | ha
  · exact Or.inl (mul_zero _)
  by_cases hc : RatFunc.C c = 0
  · exact Or.inl (by simp [hc])
  have hna : a ≠ 0 := by
    intro h
    simp [h] at ha
  exact Or.inr (by simpa [RatFunc.intDegree_mul hc hna] using ha)

private theorem strictlyProper_polynomial_logDeriv (p : K[X]) (hp : p ≠ 0) :
    StrictlyProper
      (algebraMap K[X] (RatFunc K) p.derivative / algebraMap K[X] (RatFunc K) p) := by
  by_cases hd : p.derivative = 0
  · exact Or.inl (by simp [hd])
  have hp' := RatFunc.algebraMap_ne_zero (K := K) hp
  have hd' := RatFunc.algebraMap_ne_zero (K := K) hd
  have he := RatFunc.intDegree_mul (div_ne_zero hd' hp') hp'
  rw [div_mul_cancel₀ _ hp'] at he
  simp only [RatFunc.intDegree_polynomial] at he
  have hlt := Polynomial.natDegree_derivative_lt
    (fun h : p.natDegree = 0 => hd (Polynomial.derivative_of_natDegree_zero h))
  have hc : (p.derivative.natDegree : ℤ) < (p.natDegree : ℤ) := Int.ofNat_lt.mpr hlt
  have hsum :
      (algebraMap K[X] (RatFunc K) p.derivative / algebraMap K[X] (RatFunc K) p).intDegree +
        (p.natDegree : ℤ) < 0 + (p.natDegree : ℤ) := by
    simpa only [← he, zero_add] using hc
  exact Or.inr (Int.lt_of_add_lt_add_right hsum)

private theorem strictlyProper_ratFunc_logDeriv [Differential (RatFunc K)]
    (hD : ∀ p : K[X],
      Differential.deriv (algebraMap K[X] (RatFunc K) p) =
        algebraMap K[X] (RatFunc K) p.derivative)
    (u : RatFunc K) (hu : u ≠ 0) :
    StrictlyProper (Differential.logDeriv u) := by
  rw [← RatFunc.num_div_denom u,
    Differential.logDeriv_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hu))
      (RatFunc.algebraMap_ne_zero u.denom_ne_zero), sub_eq_add_neg]
  apply strictlyProper_add
  · simpa only [Differential.logDeriv, hD] using
      strictlyProper_polynomial_logDeriv u.num (RatFunc.num_ne_zero hu)
  · apply strictlyProper_neg
    simpa only [Differential.logDeriv, hD] using
      strictlyProper_polynomial_logDeriv u.denom u.denom_ne_zero

theorem ratFunc_const_eq_zero_of_eq_sum_logDeriv [Differential (RatFunc K)]
    (hD : ∀ p : K[X],
      Differential.deriv (algebraMap K[X] (RatFunc K) p) =
        algebraMap K[X] (RatFunc K) p.derivative)
    {ι : Type*} [Fintype ι] (c : K) (a : ι → K) (u : ι → RatFunc K)
    (hu : ∀ i, u i ≠ 0)
    (h : RatFunc.C c = ∑ i, RatFunc.C (a i) * Differential.logDeriv (u i)) :
    c = 0 := by
  classical
  have hsum (s : Finset ι) :
      StrictlyProper (∑ i ∈ s, RatFunc.C (a i) * Differential.logDeriv (u i)) := by
    induction s using Finset.induction_on with
    | empty => exact Or.inl (by simp)
    | @insert i s his ih =>
      rw [Finset.sum_insert his]
      exact strictlyProper_add _ _
        (strictlyProper_const_mul _ _ (strictlyProper_ratFunc_logDeriv hD (u i) (hu i))) ih
  have hproper : StrictlyProper (RatFunc.C c) := by
    rw [h]
    exact hsum Finset.univ
  unfold StrictlyProper at hproper
  rcases hproper with hzero | hdegree
  · apply (RatFunc.C : K →+* RatFunc K).injective
    simpa only [map_zero] using hzero
  · simp at hdegree

end


end Genesis

open scoped BigOperators Differential
open IntermediateField

namespace Genesis

noncomputable section

/-- A linear combination of logarithmic derivatives in a finite Galois extension
descends to logarithmic derivatives of norms after multiplication by the group order. -/
theorem sum_logDeriv_norm_of_galois
    {M G ι : Type*} [Field M] [Field G] [Fintype ι]
    [Algebra M G] [FiniteDimensional M G] [IsGalois M G]
    [Differential M] [Differential G] [DifferentialAlgebra M G]
    (c : ι → M) (u : ι → G) (hu : ∀ i, u i ≠ 0)
    (h : (1 : G) = ∑ i, algebraMap M G (c i) * Differential.logDeriv (u i)) :
    (Fintype.card (G ≃ₐ[M] G) : M) =
      ∑ i, c i * Differential.logDeriv (Algebra.norm M (u i)) := by
  classical
  have hnorm (i : ι) :
      algebraMap M G (Differential.logDeriv (Algebra.norm M (u i))) =
        ∑ σ : G ≃ₐ[M] G, Differential.logDeriv (σ (u i)) := by
    rw [← Differential.logDeriv_algebraMap, Algebra.norm_eq_prod_automorphisms,
      Differential.logDeriv_prod]
    intro σ _
    exact fun hz => hu i (σ.injective (hz.trans σ.map_zero.symm))
  have hconj (σ : G ≃ₐ[M] G) :
      (1 : G) = ∑ i, algebraMap M G (c i) * Differential.logDeriv (σ (u i)) := by
    simpa only [map_one, map_sum, map_mul, AlgEquiv.commutes, Differential.logDeriv,
      map_div₀, Differential.algEquiv_deriv'] using congrArg σ h
  apply (algebraMap M G).injective
  simp only [map_natCast, map_sum, map_mul, hnorm, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : G ≃ₐ[M] G, (1 : G) := by simp
    _ = _ := Finset.sum_congr rfl fun σ _ => hconj σ

/-- Descend a logarithmic-derivative identity along a finite extension of a
characteristic-zero differential field, using a finite Galois closure. -/
theorem exists_nonzero_natCast_eq_sum_logDeriv
    {M L ι : Type*} [Field M] [CharZero M] [Field L] [Fintype ι]
    [Algebra M L] [FiniteDimensional M L]
    [Differential M] [Differential L] [DifferentialAlgebra M L]
    (c : ι → M) (u : ι → L) (hu : ∀ i, u i ≠ 0)
    (h : (1 : L) = ∑ i, algebraMap M L (c i) * Differential.logDeriv (u i)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ v : ι → M, (∀ i, v i ≠ 0) ∧
      (n : M) = ∑ i, c i * Differential.logDeriv (v i) := by
  classical
  let emb := IsAlgClosed.lift (M := AlgebraicClosure M) (R := M) (S := L)
  let L' := emb.fieldRange
  letI : FiniteDimensional M L' := LinearMap.finiteDimensional_range emb.toLinearMap
  let G := normalClosure M L' (AlgebraicClosure M)
  let e : L ≃ₐ[M] L' := AlgEquiv.ofInjectiveField emb
  let inc : L →ₐ[M] G :=
    (IntermediateField.inclusion (IntermediateField.le_normalClosure ..)).comp e.toAlgHom
  letI : Differential G := Differential.differentialFiniteDimensional M G
  letI : DifferentialAlgebra M G := Differential.differentialAlgebraFiniteDimensional
  have hu' (i : ι) : inc (u i) ≠ 0 := fun hz =>
    hu i (inc.injective (hz.trans inc.map_zero.symm))
  have h' : (1 : G) = ∑ i, algebraMap M G (c i) *
      Differential.logDeriv (inc (u i)) := by
    simpa only [map_one, map_sum, map_mul, AlgHom.commutes, Differential.logDeriv,
      map_div₀, Differential.algHom_deriv' inc inc.injective] using congrArg inc h
  refine ⟨Fintype.card (G ≃ₐ[M] G), Fintype.card_ne_zero, fun i => Algebra.norm M (inc (u i)),
    fun i => Algebra.norm_ne_zero_iff.mpr (hu' i), ?_⟩
  exact sum_logDeriv_norm_of_galois c (inc ∘ u) hu' h'



end

end Genesis
namespace Genesis

open scoped Polynomial BigOperators Differential

/-- A rational coordinate cannot have its exact derivative given by a linear
combination of logarithmic derivatives in a finite field extension. -/
theorem not_exactLog_of_rationalCoordinate
    {K M L ι : Type*} [Field K] [Field M] [Field L] [CharZero M] [Fintype ι]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [FiniteDimensional M L]
    (e : RatFunc K ≃ₐ[K] M) (c : ι → K) (u : ι → L) (hu : ∀ i, u i ≠ 0)
    (h : ∀ D : Differential L,
      (∀ k : K, @Differential.deriv L _ D (algebraMap K L k) = 0) →
      @Differential.deriv L _ D (algebraMap M L (e (algebraMap K[X] (RatFunc K) Polynomial.X))) =
        ∑ i, algebraMap K L (c i) * @Differential.logDeriv L _ D (u i)) :
    False := by
  obtain ⟨DR, hDR⟩ := exists_ratFunc_standardDifferential K
  letI : Differential (RatFunc K) := DR
  letI : Differential M := Differential.equiv e.symm.toRingEquiv
  letI : Differential L := Differential.differentialFiniteDimensional M L
  letI : DifferentialAlgebra M L := Differential.differentialAlgebraFiniteDimensional
  have hcompat (x : M) : e.symm x′ = (e.symm x)′ := by
    change e.symm (e ((e.symm x)′)) = (e.symm x)′
    exact e.symm_apply_apply _
  have hc (k : K) : (algebraMap K L k)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply K M L, deriv_algebraMap]
    apply (map_eq_zero_iff _ (algebraMap M L).injective).mpr
    apply e.symm.injective
    rw [hcompat, e.symm.commutes, map_zero, IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
    change (algebraMap K[X] (RatFunc K) (Polynomial.C k))′ = 0
    rw [hDR, Polynomial.derivative_C, map_zero]
  have hx : (algebraMap M L (e (algebraMap K[X] (RatFunc K) Polynomial.X)))′ = 1 := by
    rw [deriv_algebraMap, ← map_one (algebraMap M L)]
    congr 1
    apply e.symm.injective
    rw [hcompat, e.symm_apply_apply, map_one, hDR, Polynomial.derivative_X, map_one]
  have hl : (1 : L) = ∑ i, algebraMap M L (algebraMap K M (c i)) *
      Differential.logDeriv (u i) := by
    simpa only [hx, ← IsScalarTower.algebraMap_apply K M L] using h inferInstance hc
  obtain ⟨n, hn, v, hv, hn'⟩ :=
    exists_nonzero_natCast_eq_sum_logDeriv (fun i => algebraMap K M (c i)) u hu hl
  have hnf : RatFunc.C (n : K) =
      ∑ i, RatFunc.C (c i) * Differential.logDeriv (e.symm (v i)) := by
    have he := congrArg e.symm hn'
    simpa only [map_natCast, map_sum, map_mul, e.symm.commutes, Differential.logDeriv,
      map_div₀, hcompat, map_natCast, RatFunc.algebraMap_eq_C] using he
  have h0 := ratFunc_const_eq_zero_of_eq_sum_logDeriv hDR (n : K) c (e.symm ∘ v)
    (fun i h0 => hv i (e.symm.injective (h0.trans e.symm.map_zero.symm))) hnf
  apply hn
  exact Nat.cast_eq_zero.mp (show (n : M) = 0 by
    rw [← map_natCast (algebraMap K M), h0, map_zero])

#print axioms not_exactLog_of_rationalCoordinate

end Genesis

namespace Genesis

open IntermediateField
open scoped Polynomial BigOperators Differential

private def baseDerivationOfDifferential
    {F L : Type*} [Field F] [Field L] [Algebra F L] [Differential L]
    (h : ∀ a : F, (algebraMap F L a)′ = 0) : Derivation F L L where
  toFun := Differential.deriv
  map_add' := Differential.deriv.map_add
  map_smul' a x := by
    change (a • x)′ = a • x′
    rw [Algebra.smul_def, Differential.deriv.leibniz, h, smul_zero, add_zero]
    exact (Algebra.smul_def a _).symm
  map_one_eq_zero' := Differential.deriv.map_one_eq_zero
  leibniz' := Differential.deriv.leibniz

/-- Over a finitely generated extension in characteristic zero, the primitive in
an exact logarithmic differential equation is algebraic over the coefficient field. -/
theorem isAlgebraic_of_exactLog
    {F L ι : Type*} [Field F] [CharZero F] [Field L] [Algebra F L] [Fintype ι]
    (s : Finset L) (hs : adjoin F (s : Set L) = ⊤)
    (g : L) (c : ι → F) (u : ι → L) (hu : ∀ i, u i ≠ 0)
    (h : ∀ D : Derivation F L L, D g = ∑ i, algebraMap F L (c i) * (D (u i) / u i)) :
    IsAlgebraic F g := by
  classical
  by_contra hg
  have hsingleton : AlgebraicIndepOn F id ({g} : Set L) := by
    apply (algebraicIndependent_singleton_iff (⟨g, by simp⟩ : ({g} : Set L))).mpr
    exact hg
  obtain ⟨t, hgt, ht⟩ := exists_isTranscendenceBasis_superset hsingleton
  have hgin : g ∈ t := hgt (by simp)
  let t' : Set t := {x | (x : L) ≠ g}
  let T : Set L := Subtype.val '' t'
  let K : IntermediateField F L := adjoin F T
  have htrans : Transcendental K g := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    exact ht.1.transcendental_adjoin (s := t') (i := ⟨g, hgin⟩) (by simp [t'])
  let M : IntermediateField K L := adjoin K {g}
  have hT : T ∪ {g} = t := by
    ext x
    constructor
    · rintro (⟨y, _, rfl⟩ | hx)
      · exact y.property
      · exact (Set.mem_singleton_iff.mp hx) ▸ hgin
    · intro hx
      by_cases e : x = g
      · exact Or.inr (Set.mem_singleton_iff.mpr e)
      · exact Or.inl ⟨⟨x, hx⟩, e, rfl⟩
  have hM : M.restrictScalars F = adjoin F t := by
    change (adjoin (adjoin F T) ({g} : Set L)).restrictScalars F = _
    rw [adjoin_adjoin_left, hT]
  have halg : Algebra.IsAlgebraic M L := by
    have hTalg : Algebra.IsAlgebraic (adjoin F t) L := by
      have ht' := ht.isAlgebraic_field
      have hrange : Set.range (fun x : t => (x : L)) = t := Subtype.range_val
      rw [hrange] at ht'
      exact ht' 
    change Algebra.IsAlgebraic (M.restrictScalars F) L
    rw [hM]
    exact hTalg
  have hgen : adjoin M (s : Set L) = ⊤ := by
    apply top_unique
    intro x _
    have hsub : (adjoin F (s : Set L) : Set L) ⊆ adjoin M (s : Set L) :=
      (adjoin_subset_adjoin_iff F).mpr ⟨by
        rintro _ ⟨a, rfl⟩
        rw [IsScalarTower.algebraMap_apply F K L, IsScalarTower.algebraMap_apply K M L]
        exact (adjoin M (s : Set L)).algebraMap_mem _, subset_adjoin _ _⟩
    apply hsub
    rw [hs]
    trivial
  letI : FiniteDimensional M L := by
    letI : Algebra.IsAlgebraic M L := halg
    have hn : FiniteDimensional M (adjoin M (s : Set L)) :=
      finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
    rw [hgen] at hn
    exact (topEquiv : (⊤ : IntermediateField M L) ≃ₐ[M] L).toLinearEquiv.finiteDimensional
  have hi : Function.Injective (Polynomial.aeval g : K[X] →ₐ[K] L) :=
    transcendental_iff_injective.mp htrans
  let f : RatFunc K →ₐ[K] L := IsFractionRing.liftAlgHom hi
  have hf : f.fieldRange = M := by
    apply IsFractionRing.liftAlgHom_fieldRange_eq_of_range_eq hi
    exact (Algebra.adjoin_singleton_eq_range_aeval K g).symm
  let e : RatFunc K ≃ₐ[K] M := (AlgEquiv.ofInjectiveField f).trans (equivOfEq hf)
  have he : algebraMap M L (e (algebraMap K[X] (RatFunc K) Polynomial.X)) = g := by
    change f (algebraMap K[X] (RatFunc K) Polynomial.X) = g
    rw [show f = IsFractionRing.liftAlgHom hi from rfl, IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    exact Polynomial.aeval_X g
  letI : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  apply not_exactLog_of_rationalCoordinate e (fun i => algebraMap F K (c i)) u hu
  intro D hD
  letI : Differential L := D
  have hb (a : F) : (algebraMap F L a)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply F K L]
    exact hD _
  have hh := h (baseDerivationOfDifferential hb)
  rw [he]
  simpa only [← IsScalarTower.algebraMap_apply F K L] using hh

/-- Separability forces every base-linear derivation to kill an algebraic element. -/
theorem derivation_eq_zero_of_isAlgebraic
    {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L]
    {g : L} (hg : IsAlgebraic F g) (D : Derivation F L L) : D g = 0 := by
  have hsep : (minpoly F g).Separable := (minpoly.irreducible hg.isIntegral).separable
  have hn := hsep.aeval_derivative_ne_zero (minpoly.aeval F g)
  have h := D.comp_aeval_eq g (minpoly F g)
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hn

#print axioms isAlgebraic_of_exactLog
#print axioms derivation_eq_zero_of_isAlgebraic

end Genesis
