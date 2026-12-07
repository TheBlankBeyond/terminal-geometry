import Words
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.NormNum

namespace Genesis.FiniteAttainment

open scoped BigOperators

abbrev Label := Fin 4
abbrev Active := {i : Label // i ≠ 3}
abbrev Cube := Label → Bool

/-- The sign cube with the two sites positive on all active labels removed. -/
abbrev Site := {x : Cube // x 0 = false ∨ x 1 = false ∨ x 2 = false}

theorem site_iff_exists_active_negative (x : Cube) :
    (x 0 = false ∨ x 1 = false ∨ x 2 = false) ↔
      ∃ j : Active, x j.val = false := by
  constructor
  · rintro (h | h | h)
    · exact ⟨⟨0, by decide⟩, h⟩
    · exact ⟨⟨1, by decide⟩, h⟩
    · exact ⟨⟨2, by decide⟩, h⟩
  · rintro ⟨j, hj⟩
    have classify : ∀ k : Label, k ≠ 3 → k = 0 ∨ k = 1 ∨ k = 2 := by decide
    have hcases := classify j.val j.property
    rcases hcases with h | h | h
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (Or.inl (h ▸ hj))
    · exact Or.inr (Or.inr (h ▸ hj))

theorem site_of_active_negative {x : Cube} (j : Active) (h : x j.val = false) :
    x 0 = false ∨ x 1 = false ∨ x 2 = false :=
  (site_iff_exists_active_negative x).mpr ⟨j, h⟩

abbrev Coord := Site ⊕ Active
abbrev Space (𝕜 : Type*) [RCLike 𝕜] := EuclideanSpace 𝕜 Coord

theorem card_site : Fintype.card Site = 14 := by decide

theorem card_active : Fintype.card Active = 3 := by decide

theorem card_slice (j : Active) : Fintype.card {x : Site // x.val j.val = false} = 8 := by
  exact (show ∀ a : Active, Fintype.card {x : Site // x.val a.val = false} = 8 by decide) j

noncomputable section

variable (𝕜 : Type*) [RCLike 𝕜]

theorem finrank_space : Module.finrank 𝕜 (Space 𝕜) = 17 := by
  rw [finrank_euclideanSpace, Fintype.card_sum, card_site, card_active]

def sign (x : Cube) (i : Label) : 𝕜 := if x i then 1 else -1

@[simp] theorem star_sign (x : Cube) (i : Label) : star (sign 𝕜 x i) = sign 𝕜 x i := by
  by_cases h : x i = true <;> simp [sign, h]

@[simp] theorem sign_mul_self (x : Cube) (i : Label) : sign 𝕜 x i * sign 𝕜 x i = 1 := by
  by_cases h : x i = true <;> simp [sign, h]

def character (x : Cube) (S : Finset Label) : 𝕜 := ∏ i ∈ S, sign 𝕜 x i

@[simp] theorem star_character (x : Cube) (S : Finset Label) :
    star (character 𝕜 x S) = character 𝕜 x S := by
  simp [character, star_prod]

@[simp] theorem character_mul_self (x : Cube) (S : Finset Label) :
    character 𝕜 x S * character 𝕜 x S = 1 := by
  simp [character, ← Finset.prod_mul_distrib]

def coupling (i : Label) (x : Site) (j : Active) : 𝕜 :=
  if j.val = i ∧ x.val i = false then character 𝕜 x.val (Finset.univ.erase i) else 0

@[simp] theorem star_coupling (i : Label) (x : Site) (j : Active) :
    star (coupling 𝕜 i x j) = coupling 𝕜 i x j := by
  unfold coupling
  split <;> simp

def scale : 𝕜 := RCLike.ofReal ((Real.sqrt 14)⁻¹)

@[simp] theorem scale_ne_zero : scale 𝕜 ≠ 0 := by
  have hs : Real.sqrt 14 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  exact RCLike.ofReal_ne_zero.mpr (inv_ne_zero hs)

@[simp] theorem star_scale : star (scale 𝕜) = scale 𝕜 :=
  RCLike.conj_ofReal _

def probe : Space 𝕜 :=
  (WithLp.equiv 2 (Coord → 𝕜)).symm (Sum.elim (fun _ => scale 𝕜) (fun _ => 0))

@[simp] theorem probe_core (x : Site) : probe 𝕜 (.inl x) = scale 𝕜 := rfl

@[simp] theorem probe_ancillary (j : Active) : probe 𝕜 (.inr j) = 0 := rfl

theorem probe_unit : ‖probe 𝕜‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_sum_type]
  simp only [probe_core, probe_ancillary, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, card_site,
    nsmul_eq_mul, Nat.cast_ofNat, scale, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num)]
  norm_num

def operatorMatrix (i : Label) : Matrix Coord Coord 𝕜
  | .inl x, .inl y => if x = y then sign 𝕜 x.val i else 0
  | .inl x, .inr j => coupling 𝕜 i x j
  | .inr j, .inl x => coupling 𝕜 i x j
  | .inr _, .inr _ => 0

theorem operatorMatrix_conjTranspose (i : Label) :
    (operatorMatrix 𝕜 i).conjTranspose = operatorMatrix 𝕜 i := by
  ext a b
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      by_cases h : x = y
      · subst y
        simp [operatorMatrix, Matrix.conjTranspose_apply]
      · simp [operatorMatrix, Matrix.conjTranspose_apply, h, Ne.symm h]
    | inr j => simp [operatorMatrix, Matrix.conjTranspose_apply]
  | inr j => cases b <;> simp [operatorMatrix, Matrix.conjTranspose_apply]

def operator (i : Label) : Space 𝕜 →ₗ[𝕜] Space 𝕜 :=
  Matrix.toEuclideanLin (operatorMatrix 𝕜 i)

theorem operator_selfAdjoint (i : Label) (x y : Space 𝕜) :
    @inner 𝕜 _ _ (operator 𝕜 i x) y = @inner 𝕜 _ _ x (operator 𝕜 i y) := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (operatorMatrix 𝕜 i)
  rw [operatorMatrix_conjTranspose] at h
  change Matrix.toEuclideanLin (operatorMatrix 𝕜 i) =
    LinearMap.adjoint (Matrix.toEuclideanLin (operatorMatrix 𝕜 i)) at h
  exact (LinearMap.adjoint_inner_right (operator 𝕜 i) x y).symm.trans
    (congrArg (fun A : Space 𝕜 →ₗ[𝕜] Space 𝕜 => @inner 𝕜 _ _ x (A y)) h.symm)

private theorem operator_apply (i : Label) (v : Space 𝕜) (a : Coord) :
    operator 𝕜 i v a = ∑ b : Coord, operatorMatrix 𝕜 i a b * v b := by
  rw [operator, Matrix.toEuclideanLin_apply]
  rfl

theorem operator_core (i : Label) (v : Space 𝕜) (x : Site) :
    operator 𝕜 i v (.inl x) = sign 𝕜 x.val i * v (.inl x) +
      ∑ j : Active, coupling 𝕜 i x j * v (.inr j) := by
  rw [operator_apply, Fintype.sum_sum_type]
  simp [operatorMatrix, ite_mul]

theorem operator_ancillary (i : Label) (v : Space 𝕜) (j : Active) :
    operator 𝕜 i v (.inr j) = ∑ x : Site, coupling 𝕜 i x j * v (.inl x) := by
  rw [operator_apply, Fintype.sum_sum_type]
  simp [operatorMatrix]

def system : WordSystem 𝕜 (Space 𝕜) Label where
  operator := operator 𝕜
  probe := probe 𝕜
  probe_unit := probe_unit 𝕜
  selfAdjoint := operator_selfAdjoint 𝕜

#print axioms finrank_space
#print axioms system
#print axioms operator_core
#print axioms operator_ancillary

end
end Genesis.FiniteAttainment
