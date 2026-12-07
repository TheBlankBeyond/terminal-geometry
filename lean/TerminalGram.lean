import DifferenceTests
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace Genesis

noncomputable section
open scoped ComplexConjugate ComplexOrder Matrix

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I]

def gramOf (t : I → V) : Matrix I I 𝕜 := fun i j => @inner 𝕜 V _ (t i) (t j)

def basedGram (T : Matrix I I 𝕜) (b : I) : Matrix I I 𝕜 :=
  fun i j => T i j - T i b - T b j + T b b

def differenceSpace (t : I → V) : Submodule 𝕜 V :=
  Submodule.span 𝕜 {v | ∃ i j, t i - t j = v}

omit [Fintype I] [DecidableEq I] in
theorem gramOf_sub (t : I → V) (b : I) :
    gramOf (𝕜 := 𝕜) (fun i => t i - t b) = basedGram (gramOf t) b := by
  ext i j
  simp only [gramOf, basedGram, inner_sub_left, inner_sub_right]
  ring

omit [Fintype I] [DecidableEq I] in
theorem differenceSpace_eq_span_range (t : I → V) (b : I) :
    differenceSpace (𝕜 := 𝕜) t = Submodule.span 𝕜 (Set.range (fun i => t i - t b)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, j, rfl⟩
    have h := (Submodule.span 𝕜 (Set.range (fun i => t i - t b))).sub_mem
      (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
    rw [sub_sub_sub_cancel_right] at h
    exact h
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, b, rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem gramOf_euclidean {J : Type*} [Fintype J] (t : I → EuclideanSpace 𝕜 J) :
    gramOf (𝕜 := 𝕜) t = Matrix.of (fun (j : J) (i : I) => t i j)ᴴ * Matrix.of (fun (j : J) (i : I) => t i j) := by
  ext i j
  rw [gramOf, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

variable [Module.Finite 𝕜 V]

omit [DecidableEq I] in
theorem rank_gramOf (t : I → V) :
    (gramOf (𝕜 := 𝕜) t).rank = Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range t)) := by
  classical
  let b := stdOrthonormalBasis 𝕜 V
  let e := b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 𝕜 _)
  let C : Matrix (Fin (Module.finrank 𝕜 V)) I 𝕜 := Matrix.of (fun j i => b.repr (t i) j)
  have hgram : gramOf (𝕜 := 𝕜) t = Cᴴ * C := by
    refine Eq.trans ?_ (gramOf_euclidean (fun i => b.repr (t i)))
    ext i j
    exact (b.repr.inner_map_map _ _).symm
  rw [hgram, Matrix.rank_conjTranspose_mul_self, Matrix.rank_eq_finrank_span_cols]
  have hcol : Set.range C.col = e '' Set.range t := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨t i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  rw [hcol, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm

omit [DecidableEq I] in
theorem rank_basedGram (t : I → V) (b : I) :
    (basedGram (gramOf (𝕜 := 𝕜) t) b).rank = Module.finrank 𝕜 (differenceSpace (𝕜 := 𝕜) t) := by
  rw [← gramOf_sub, rank_gramOf, differenceSpace_eq_span_range t b]

omit [DecidableEq I] in
theorem exists_vectors_of_posSemidef (T : Matrix I I 𝕜) (hT : T.PosSemidef) :
    ∃ t : I → EuclideanSpace 𝕜 I, gramOf (𝕜 := 𝕜) t = T := by
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hT
  let t : I → EuclideanSpace 𝕜 I := fun i => (WithLp.equiv 2 _).symm (B.col i)
  exact ⟨t, gramOf_euclidean t⟩

local instance completeDifferenceSpace (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

def projectedTerminals (t : I → V) (i : I) : differenceSpace (𝕜 := 𝕜) t :=
  (differenceSpace (𝕜 := 𝕜) t).orthogonalProjection (t i)

omit [Fintype I] [DecidableEq I] in
theorem projectedTerminals_sub (t : I → V) (i j : I) :
    ((projectedTerminals (𝕜 := 𝕜) t i - projectedTerminals (𝕜 := 𝕜) t j : differenceSpace (𝕜 := 𝕜) t) : V) = t i - t j := by
  let E := differenceSpace (𝕜 := 𝕜) t
  let d : E := ⟨t i - t j, Submodule.subset_span ⟨i, j, rfl⟩⟩
  have hp : E.orthogonalProjection (d : V) = d :=
    Submodule.orthogonalProjection_mem_subspace_eq_self d
  change E.orthogonalProjection (t i - t j) = d at hp
  rw [map_sub] at hp
  exact congrArg Subtype.val hp

omit [Fintype I] [DecidableEq I] in
theorem projectedTerminals_differenceSpace (t : I → V) :
    differenceSpace (𝕜 := 𝕜) (projectedTerminals (𝕜 := 𝕜) t) = ⊤ := by
  let E := differenceSpace (𝕜 := 𝕜) t
  let P := differenceSpace (𝕜 := 𝕜) (projectedTerminals (𝕜 := 𝕜) t)
  have hmap : P.map E.subtype = E := by
    unfold P differenceSpace
    rw [Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨_, ⟨i, j, rfl⟩, rfl⟩
      exact ⟨i, j, (projectedTerminals_sub t i j).symm⟩
    · rintro ⟨i, j, rfl⟩
      exact ⟨_, ⟨i, j, rfl⟩, projectedTerminals_sub t i j⟩
  apply top_unique
  intro v _
  have hv : (v : V) ∈ P.map E.subtype := by rw [hmap]; exact v.property
  obtain ⟨u, hu, he⟩ := hv
  exact E.subtype_injective he ▸ hu

omit [Fintype I] [DecidableEq I] in
theorem gramOf_projection (t : I → V) (b i j : I) :
    gramOf (𝕜 := 𝕜) t i j =
      RCLike.ofReal (‖t b - (projectedTerminals (𝕜 := 𝕜) t b : V)‖ ^ 2) +
        gramOf (𝕜 := 𝕜) (projectedTerminals (𝕜 := 𝕜) t) i j := by
  let h := t b - (projectedTerminals (𝕜 := 𝕜) t b : V)
  let E := differenceSpace (𝕜 := 𝕜) t
  have hh : h ∈ Eᗮ := E.sub_orthogonalProjection_mem_orthogonal _
  have hd (k : I) : t k = h + (projectedTerminals (𝕜 := 𝕜) t k : V) := by
    have he := projectedTerminals_sub (𝕜 := 𝕜) t k b
    change (projectedTerminals (𝕜 := 𝕜) t k : V) - (projectedTerminals (𝕜 := 𝕜) t b : V) =
      t k - t b at he
    calc
      t k = (t k - t b) + t b := (sub_add_cancel _ _).symm
      _ = _ := by rw [← he]; dsimp [h]; abel
  have hp (k : I) : @inner 𝕜 V _ (projectedTerminals (𝕜 := 𝕜) t k : V) h = 0 :=
    (E.mem_orthogonal _).mp hh _ (projectedTerminals (𝕜 := 𝕜) t k).property
  change @inner 𝕜 V _ (t i) (t j) = RCLike.ofReal (‖h‖ ^ 2) + _
  conv_lhs => rw [hd i, hd j]
  rw [inner_add_left, inner_add_right, inner_add_right, hp i,
    inner_eq_zero_symm.mp (hp j), add_zero, zero_add, inner_self_eq_norm_sq_to_K]
  rw [← RCLike.ofReal_pow]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem projectedTerminals_eq_zero_iff (t : I → V) (i : I) :
    projectedTerminals (𝕜 := 𝕜) t i = 0 ↔ ∀ j, gramOf (𝕜 := 𝕜) t i j = gramOf t i i := by
  change t i ∈ LinearMap.ker (differenceSpace (𝕜 := 𝕜) t).orthogonalProjection ↔ _
  rw [Submodule.ker_orthogonalProjection, Submodule.mem_orthogonal]
  constructor
  · intro h j
    have hmem : t j - t i ∈ differenceSpace (𝕜 := 𝕜) t := Submodule.subset_span ⟨j, i, rfl⟩
    have hzero := inner_eq_zero_symm.mp (h _ hmem)
    rw [inner_sub_right, sub_eq_zero] at hzero
    exact hzero
  · intro h x hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, k, rfl⟩ := hz
      apply inner_eq_zero_symm.mp
      rw [inner_sub_right, sub_eq_zero]
      exact (h j).trans (h k).symm
    | zero => exact inner_zero_left _
    | add x y hx hy hx' hy' => simp [inner_add_left, hx', hy']
    | smul a x hx hx' => simp [inner_smul_left, hx']


namespace WordSystem

theorem terminalProjection_eq_zero_iff_constant_gram (system : WordSystem 𝕜 V I) (i : I) :
    system.terminalProjection i = 0 ↔ ∀ j, system.absoluteGram i j = system.absoluteGram i i :=
  projectedTerminals_eq_zero_iff system.terminal i

end WordSystem

#print axioms rank_gramOf
#print axioms rank_basedGram
#print axioms exists_vectors_of_posSemidef
#print axioms gramOf_projection

end
end Genesis
