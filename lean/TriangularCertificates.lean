import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace Genesis

variable {F V E I : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup E] [Module F E] [Fintype I]

/-- Two triangular diagonal blocks of projected word tests force independence.
    The diagonal targets can live in an arbitrary vector space. -/
theorem triangularWordIndependence
    (v : I → V) (test : I → V →ₗ[F] E) (side : I → Bool)
    (diag : ∀ i, test i (v i) ≠ 0)
    (off : ∀ i j, i ≠ j → (side i = false ∨ side j = true) → test i (v j) = 0) :
    LinearIndependent F v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro x rel
  have sumZero (i : I) : (∑ j, x j • test i (v j)) = 0 := by
    have h := congrArg (test i) rel
    simpa only [map_sum, map_smul, map_zero] using h
  have eliminate (i : I)
      (kill : ∀ j, j ≠ i → x j • test i (v j) = 0) : x i = 0 := by
    have hsplit : (∑ j, x j • test i (v j)) = x i • test i (v i) := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        exact kill j hj
      · simp
    have hsmul : x i • test i (v i) = 0 := hsplit.symm.trans (sumZero i)
    exact (smul_eq_zero.mp hsmul).resolve_right (diag i)
  have first (i : I) (hi : side i = false) : x i = 0 :=
    eliminate i (fun j hj => by rw [off i j (Ne.symm hj) (Or.inl hi), smul_zero])
  intro i
  by_cases hi : side i = false
  · exact first i hi
  · apply eliminate i
    intro j hj
    by_cases hj' : side j = false
    · rw [first j hj', zero_smul]
    · have hj'' : side j = true := Bool.eq_true_of_not_eq_false hj'
      rw [off i j (Ne.symm hj) (Or.inr hj''), smul_zero]

/-- The lower bound for a grade given the exact evaluation pattern.
    Applied to each grade, this handles the one-nuisance-coloop triangular
    proof and the two-coloop branch after one omission is excluded. -/
theorem triangularWordFinrank [Module.Finite F V]
    (v : I → V) (test : I → V →ₗ[F] E) (side : I → Bool)
    (diag : ∀ i, test i (v i) ≠ 0)
    (off : ∀ i j, i ≠ j → (side i = false ∨ side j = true) → test i (v j) = 0) :
    Fintype.card I ≤ Module.finrank F V :=
  (triangularWordIndependence v test side diag off).fintype_card_le_finrank

/-- Diagonal projected terminal maps force three directions in the
    penultimate grade. This is the linear-algebra step of finite E1. -/
theorem threeTerminalFinrank [Module.Finite F V]
    (v : Fin 3 → V) (test : Fin 3 → V →ₗ[F] E)
    (diag : ∀ i, test i (v i) ≠ 0)
    (off : ∀ i j, i ≠ j → test i (v j) = 0) :
    3 ≤ Module.finrank F V := by
  simpa using triangularWordFinrank v test (fun _ => false) diag (fun i j h _ => off i j h)

#print axioms triangularWordIndependence
#print axioms triangularWordFinrank
#print axioms threeTerminalFinrank
end Genesis

