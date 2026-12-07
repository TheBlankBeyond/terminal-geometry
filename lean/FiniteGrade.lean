import Std

namespace Genesis

/-- Three nonzero diagonal evaluations and zero off-diagonal evaluations
    force independence. The equation is the image of a putative relation under
    each of the three linear tests. The generic algebraic hypotheses are
    satisfied in real and complex vector spaces. -/
theorem isolatedColumnsIndependent {S V W : Type} [Zero S] [Zero W] [Add W]
    (scale : S → W → W)
    (scale_zero : ∀ s, scale s 0 = 0)
    (cancel : ∀ s w, w ≠ 0 → scale s w = 0 → s = 0)
    (zero_add : ∀ w : W, 0 + w = w) (add_zero : ∀ w : W, w + 0 = w)
    (f : Fin 3 → V → W) (v : Fin 3 → V)
    (diagonal : ∀ i, f i (v i) ≠ 0)
    (off : ∀ i j, i ≠ j → f i (v j) = 0)
    (a b c : S)
    (relation : ∀ i, (scale a (f i (v 0)) + scale b (f i (v 1))) +
      scale c (f i (v 2)) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e01 := off 0 1 (by decide)
  have e02 := off 0 2 (by decide)
  have e10 := off 1 0 (by decide)
  have e12 := off 1 2 (by decide)
  have e20 := off 2 0 (by decide)
  have e21 := off 2 1 (by decide)
  have h0 := relation 0
  have h1 := relation 1
  have h2 := relation 2
  rw [e01, e02, scale_zero, scale_zero, add_zero, add_zero] at h0
  rw [e10, e12, scale_zero, scale_zero, zero_add, add_zero] at h1
  rw [e20, e21, scale_zero, scale_zero, zero_add, zero_add] at h2
  exact ⟨cancel a _ (diagonal 0) h0, cancel b _ (diagonal 1) h1,
         cancel c _ (diagonal 2) h2⟩

/-- A complete separating family on a grade kills every vector in the kernel
    only modulo the preceding grade. This is the saturation step of E1. -/
theorem exactGradeEliminatesRepeat {V I W : Type} [Zero W]
    (earlier : V → Prop) (test : I → V → W) (v : V)
    (complete : ∀ x, (∀ i, test i x = 0) → earlier x)
    (repeatKilled : ∀ i, test i v = 0) : earlier v :=
  complete v repeatKilled

/-- Equality of dimensions in the crucial finite-measurement hypothetical. -/
theorem sixteenForcesTight (h₂ d e N : Nat)
    (hl : 11 ≤ h₂) (dl : 2 ≤ d) (el : 3 ≤ e)
    (disjoint : h₂ + d + e ≤ N) (small : N ≤ 16) :
    h₂ = 11 ∧ d = 2 ∧ e = 3 ∧ N = 16 := by
  omega

theorem seventeenFromThreeTopDirections (h₂ d e N : Nat)
    (hl : 11 ≤ h₂) (dl : 3 ≤ d) (el : 3 ≤ e)
    (disjoint : h₂ + d + e ≤ N) : 17 ≤ N := by
  omega

/-- Numerical charging step in E2: an exact intermediate grade pays via the
    top grade. If every intermediate grade has an excess, those expenses and
    the two-dimensional top grade pay the same amount. -/
theorem positiveRankExpense (m r q d : Nat) (hm : 3 ≤ m) (hr : r < m)
    (hd : 2 ≤ d) (cases : r ≤ d ∨ m - 3 ≤ q) : r ≤ q + d := by
  omega

/-- Exactly-two-coloop branch: either the weak row yields a complete count
    directly or its repeated square pays the remaining single direction. -/
theorem twoColoopExpense (a q d : Nat) (h : a ≤ d + 1)
    (split : a ≤ d ∨ 1 ≤ q) : a ≤ q + d := by
  omega

#print axioms isolatedColumnsIndependent
#print axioms exactGradeEliminatesRepeat
#print axioms sixteenForcesTight
#print axioms seventeenFromThreeTopDirections
#print axioms positiveRankExpense
#print axioms twoColoopExpense

end Genesis

