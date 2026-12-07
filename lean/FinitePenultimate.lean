import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.ByContra

namespace Genesis

open Submodule

/-- In a one-dimensional domain, a nonzero value generates the image. -/
private theorem range_eq_span_image_of_finrank_one
    {𝕜 K Q : Type*} [Field 𝕜] [AddCommGroup K] [Module 𝕜 K]
    [AddCommGroup Q] [Module 𝕜 Q]
    (hK : ∀ x : K, x ≠ 0 → ∀ y : K, ∃ c : 𝕜, c • x = y) (G : K →ₗ[𝕜] Q)
    {x : K} (hx : G x ≠ 0) :
    LinearMap.range G = Submodule.span 𝕜 {G x} := by
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx G.map_zero
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := hK x hx' y
    exact mem_span_singleton.mpr ⟨c, (G.map_smul c x).symm⟩
  · exact (span_singleton_le_iff_mem _ _).mpr ⟨x, rfl⟩

/-- The degree-four proper permutations exclude a one-dimensional penultimate
quotient when the four projected terminals have three independent based differences.
Here the intended spaces are the quotients (H_3/H_2) and (H_4/H_3). -/
theorem finiteWitness_penultimate_line_core
    {𝕜 K Q : Type*} [Field 𝕜] [AddCommGroup K] [Module 𝕜 K]
    [AddCommGroup Q] [Module 𝕜 Q]
    (G : Fin 4 → K →ₗ[𝕜] Q) (α : Fin 4 → K)
    (hNonzero : ∃ i, G i (α i) ≠ 0)
    (hK : ∀ x : K, x ≠ 0 → ∀ y : K, ∃ c : 𝕜, c • x = y)
    (hPerm : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      G j (α i) ∈ LinearMap.range (G k)) :
    ∃ x : Q, x ≠ 0 ∧ ∀ i, G i (α i) ∈ Submodule.span 𝕜 {x} := by
  classical
  let f : Fin 4 → Q := fun i => G i (α i)
  obtain ⟨i, hi⟩ := hNonzero
  have hαi : α i ≠ 0 := by
    intro h
    exact hi (by simp [f, h])
  let L : Submodule 𝕜 Q := Submodule.span 𝕜 {f i}
  have hInLine (j : Fin 4) : f j ∈ L := by
    by_cases hij : i = j
    · subst j
      exact mem_span_singleton_self _
    by_cases hj : f j = 0
    · rw [hj]
      exact L.zero_mem
    have hαj : α j ≠ 0 := by
      intro h
      exact hj (by simp [f, h])
    obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 4, i ≠ k ∧ j ≠ k := by
      by_cases h0 : i ≠ 0 ∧ j ≠ 0
      · exact ⟨0, h0⟩
      by_cases h1 : i ≠ 1 ∧ j ≠ 1
      · exact ⟨1, h1⟩
      refine ⟨2, ?_⟩
      omega
    have hiCross : G i (α j) ≠ 0 := by
      intro hz
      obtain ⟨c, hc⟩ := hK (α j) hαj (α i)
      exact hi (by simp [f, ← hc, hz])
    have hjCross : G j (α i) ≠ 0 := by
      intro hz
      obtain ⟨c, hc⟩ := hK (α i) hαi (α j)
      exact hj (by simp [f, ← hc, hz])
    have hiIn : LinearMap.range (G i) ≤ LinearMap.range (G k) := by
      rw [range_eq_span_image_of_finrank_one hK (G i) hiCross,
        span_singleton_le_iff_mem]
      exact hPerm j i k (Ne.symm hij) hjk hik
    have hjIn : LinearMap.range (G j) ≤ LinearMap.range (G k) := by
      rw [range_eq_span_image_of_finrank_one hK (G j) hjCross,
        span_singleton_le_iff_mem]
      exact hPerm i j k hij hik hjk
    obtain ⟨x, hx⟩ := hiIn (show f i ∈ LinearMap.range (G i) from ⟨α i, rfl⟩)
    have hx' : G k x ≠ 0 := by rwa [hx]
    have hkRange : LinearMap.range (G k) = L := by
      rw [range_eq_span_image_of_finrank_one hK (G k) hx', hx]
    rw [← hkRange]
    exact hjIn ⟨α j, rfl⟩
  exact ⟨f i, hi, hInLine⟩

/-- The degree-four proper permutations exclude a one-dimensional penultimate
quotient when the four projected terminals have three independent based differences.
Here the intended spaces are the quotients (H_3/H_2) and (H_4/H_3). -/
theorem finiteWitness_penultimate_finrank
    {𝕜 K Q : Type*} [Field 𝕜] [AddCommGroup K] [Module 𝕜 K]
    [FiniteDimensional 𝕜 K] [AddCommGroup Q] [Module 𝕜 Q]
    (G : Fin 4 → K →ₗ[𝕜] Q) (α : Fin 4 → K)
    (hDiff : LinearIndependent 𝕜
      (fun i : Fin 3 => G i.castSucc (α i.castSucc) - G 3 (α 3)))
    (hPerm : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      G j (α i) ∈ LinearMap.range (G k)) :
    2 ≤ Module.finrank 𝕜 K := by
  classical
  let f : Fin 4 → Q := fun i => G i (α i)
  have hDiff' : LinearIndependent 𝕜 (fun i : Fin 3 => f i.castSucc - f 3) := hDiff
  have hNonzero : ∃ i, f i ≠ 0 := by
    by_contra! h
    exact (hDiff'.ne_zero (0 : Fin 3)) (by simp only [h, sub_zero])
  obtain ⟨i, hi⟩ := hNonzero
  have hαi : α i ≠ 0 := by
    intro h
    exact hi (by simp [f, h])
  by_contra! hSmall
  have hKpos : 0 < Module.finrank 𝕜 K :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨α i, hαi⟩
  have hK : Module.finrank 𝕜 K = 1 := by omega

  obtain ⟨x, hx, hInLine⟩ := finiteWitness_penultimate_line_core G α
    ⟨i, hi⟩ (fun _ hnz => exists_smul_eq_of_finrank_eq_one hK hnz) hPerm
  let L : Submodule 𝕜 Q := Submodule.span 𝕜 {x}
  let d : Fin 3 → L := fun i => ⟨f i.castSucc - f 3, L.sub_mem (hInLine _) (hInLine _)⟩
  have hd : LinearIndependent 𝕜 d := LinearIndependent.of_comp L.subtype hDiff'
  have hThree : 3 ≤ Module.finrank 𝕜 L := by
    simpa only [Fintype.card_fin] using hd.fintype_card_le_finrank
  have hOne : Module.finrank 𝕜 L = 1 := finrank_span_singleton hx
  omega

#print axioms finiteWitness_penultimate_line_core
#print axioms finiteWitness_penultimate_finrank

end Genesis
