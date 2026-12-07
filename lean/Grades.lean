import Words
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Quotient.Basic

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable (system : WordSystem 𝕜 V I)

def earlierLayer (degree : ℕ) : Submodule 𝕜 (system.filtration (degree + 1)) :=
  (system.filtration degree).comap (system.filtration (degree + 1)).subtype

/-- Grade indexed by its preceding filtration degree. -/
abbrev Grade (degree : ℕ) := system.filtration (degree + 1) ⧸ system.earlierLayer degree

def operatorToNext (i : I) (degree : ℕ) :
    system.filtration degree →ₗ[𝕜] system.filtration (degree + 1) :=
  LinearMap.codRestrict _ ((system.operator i).domRestrict _) fun x =>
    system.operator_mem_next_filtration i x.property

def gradedOperator (i : I) (degree : ℕ) :
    system.Grade degree →ₗ[𝕜] system.Grade (degree + 1) :=
  (system.earlierLayer degree).mapQ (system.earlierLayer (degree + 1))
    (system.operatorToNext i (degree + 1)) fun _ hx =>
      system.operator_mem_next_filtration i hx

def gradeVector (degree : ℕ) (word : List I) (hword : word.length ≤ degree + 1) :
    system.Grade degree :=
  (system.earlierLayer degree).mkQ ⟨system.vector word, system.vector_mem_filtration hword⟩

theorem gradeVector_eq_zero_iff (degree : ℕ) (word : List I) (hword : word.length ≤ degree + 1) :
    system.gradeVector degree word hword = 0 ↔ system.vector word ∈ system.filtration degree :=
  Submodule.Quotient.mk_eq_zero _

theorem gradedOperator_gradeVector (i : I) (degree : ℕ) (word : List I)
    (hword : word.length ≤ degree + 1) :
    system.gradedOperator i degree (system.gradeVector degree word hword) =
      system.gradeVector (degree + 1) (word ++ [i]) (by simp; omega) := by
  change (system.earlierLayer (degree + 1)).mkQ
    (system.operatorToNext i (degree + 1) ⟨_, _⟩) = _
  congr 1
  apply Subtype.ext
  exact (system.vector_append word [i]).symm

theorem grade_finrank_add [Module.Finite 𝕜 V] (degree : ℕ) :
    Module.finrank 𝕜 (system.Grade degree) + Module.finrank 𝕜 (system.filtration degree) =
      Module.finrank 𝕜 (system.filtration (degree + 1)) := by
  rw [← (system.earlierLayer degree).finrank_quotient_add_finrank]
  congr 1
  let earlierEquiv : system.filtration degree ≃ₗ[𝕜] system.earlierLayer degree :=
    { toFun := fun x => ⟨⟨x, system.filtration_mono (Nat.le_succ _) x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact earlierEquiv.finrank_eq

end
end Genesis.WordSystem
