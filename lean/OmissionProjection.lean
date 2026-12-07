import Omission
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Genesis.WordSystem

noncomputable section

variable {𝕜 V I : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable [Fintype I] [DecidableEq I] [Module.Finite 𝕜 V]
variable (system : WordSystem 𝕜 V I)

local instance completeSubmodule (p : Submodule 𝕜 V) : CompleteSpace p :=
  FiniteDimensional.complete 𝕜 p

def omissionLine (k : I) : Submodule 𝕜 V :=
  system.terminalDifferences ⊓ (system.omissionDifferences k).orthogonal

theorem terminalProjection_mem_omissionLine (h : system.AgreeOnProper) (k : I) {x : V}
    (hx : x ∈ system.omissionSector k) :
    (system.terminalDifferences.orthogonalProjection x : V) ∈ system.omissionLine k := by
  refine ⟨(system.terminalDifferences.orthogonalProjection x).property, ?_⟩
  apply ((system.omissionDifferences k).mem_orthogonal _).mpr
  intro y hy
  let yE : system.terminalDifferences := ⟨y, system.omissionDifferences_le k hy⟩
  change @inner 𝕜 V _ (yE : V) (system.terminalDifferences.orthogonalProjection x : V) = 0
  rw [← Submodule.coe_inner, Submodule.inner_orthogonalProjection_eq_of_mem_left]
  exact system.omission_orthogonality h k hx hy

theorem terminalProjection_eq_zero_of_twoOmissions (h : system.AgreeOnProper)
    (hm : 3 ≤ Fintype.card I) {k l : I} (hkl : k ≠ l) {x : V}
    (hk : x ∈ system.omissionSector k) (hl : x ∈ system.omissionSector l) :
    system.terminalDifferences.orthogonalProjection x = 0 := by
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_orthogonalProjection]
  exact (system.terminalDifferences.mem_orthogonal _).mpr fun _ hy =>
    system.twoOmissions_orthogonal h hm hkl hk hl hy

def coloopDirection (k b : I) : V :=
  let d := system.terminal k - system.terminal b
  d - (system.omissionDifferences k).orthogonalProjection d

theorem coloopDirection_mem (k b : I) :
    system.coloopDirection k b ∈ system.omissionLine k := by
  let d := system.terminal k - system.terminal b
  let p := system.omissionDifferences k
  refine ⟨?_, p.sub_orthogonalProjection_mem_orthogonal d⟩
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨k, b, rfl⟩)
    (system.omissionDifferences_le k (p.orthogonalProjection d).property)

theorem coloopDirection_ne_zero {k b : I} (hk : system.Coloop k) (hb : b ≠ k) :
    system.coloopDirection k b ≠ 0 := by
  intro hz
  let d := system.terminal k - system.terminal b
  let q := (system.omissionDifferences k).orthogonalProjection d
  change d - (q : V) = 0 at hz
  apply system.coloop_base_not_mem hk hb
  change d ∈ system.omissionDifferences k
  rw [sub_eq_zero.mp hz]
  exact q.property

theorem omissionLine_eq_span {k b : I} (hb : b ≠ k) :
    system.omissionLine k = Submodule.span 𝕜 {system.coloopDirection k b} := by
  let d := system.terminal k - system.terminal b
  let p := system.omissionDifferences k
  let m := system.coloopDirection k b
  let q := p.orthogonalProjection d
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (system.coloopDirection_mem k b))
  intro x hx
  have hxE := hx.1
  rw [system.terminalDifferences_eq_sup_omission hb] at hxE
  obtain ⟨a, ha, z, hz, hadd⟩ := Submodule.mem_sup.mp hxE
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
  have hx' : x - c • m ∈ p := by
    have hxEq : x = a + c • d := by
      rw [show c • d = z from hc]
      exact hadd.symm
    have hcancel : x - c • m = a + c • (q : V) := by
      rw [hxEq]
      change a + c • d - c • (d - (q : V)) = a + c • (q : V)
      rw [smul_sub c d (q : V), sub_sub_eq_add_sub,
        add_right_comm a (c • d) (c • (q : V)), add_sub_cancel_right]
    rw [hcancel]
    exact p.add_mem ha (p.smul_mem c q.property)
  have hxorth : x - c • m ∈ p.orthogonal :=
    p.orthogonal.sub_mem hx.2 (p.orthogonal.smul_mem c (system.coloopDirection_mem k b).2)
  have hx0 : x - c • m = 0 := inner_self_eq_zero.mp
    ((p.mem_orthogonal _).mp hxorth _ hx')
  exact Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp hx0).symm⟩

theorem coloop_omissionLine_finrank {k b : I} (hk : system.Coloop k) (hb : b ≠ k) :
    Module.finrank 𝕜 (system.omissionLine k) = 1 := by
  rw [system.omissionLine_eq_span hb]
  exact finrank_span_singleton (system.coloopDirection_ne_zero hk hb)

private theorem coloopDirection_pairing_self (k b : I) :
    @inner 𝕜 V _ (system.terminal k - system.terminal b) (system.coloopDirection k b) =
      @inner 𝕜 V _ (system.coloopDirection k b) (system.coloopDirection k b) := by
  let d := system.terminal k - system.terminal b
  let p := system.omissionDifferences k
  let q := p.orthogonalProjection d
  have hz : @inner 𝕜 V _ (q : V) (system.coloopDirection k b) = 0 :=
    (p.mem_orthogonal _).mp (system.coloopDirection_mem k b).2 _ q.property
  symm
  calc
    _ = @inner 𝕜 V _ d (system.coloopDirection k b) -
        @inner 𝕜 V _ (q : V) (system.coloopDirection k b) :=
      inner_sub_left _ _ _
    _ = _ := by rw [hz, sub_zero]

theorem coloopDirections_independent (b : I) (hb : ¬ system.Coloop b) :
    LinearIndependent 𝕜 (fun k : {k : I // system.Coloop k} =>
      system.coloopDirection k.val b) := by
  classical
  letI : Fintype {k : I // system.Coloop k} := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum i
  let d := system.terminal i.val - system.terminal b
  have hbne (k : {k : I // system.Coloop k}) : b ≠ k.val :=
    fun he => hb (he.symm ▸ k.property)
  have hoff (j : {k : I // system.Coloop k}) (hij : j ≠ i) :
      @inner 𝕜 V _ d (system.coloopDirection j.val b) = 0 := by
    have hine : i.val ≠ j.val := fun he => hij (Subtype.ext he.symm)
    exact ((system.omissionDifferences j.val).mem_orthogonal _).mp
      (system.coloopDirection_mem j.val b).2 d
      (Submodule.subset_span ⟨i.val, b, hine, hbne j, rfl⟩)
  have hdiag : @inner 𝕜 V _ d (system.coloopDirection i.val b) ≠ 0 := by
    change @inner 𝕜 V _ (system.terminal i.val - system.terminal b)
      (system.coloopDirection i.val b) ≠ 0
    rw [system.coloopDirection_pairing_self]
    exact fun hz => system.coloopDirection_ne_zero i.property (hbne i)
      (inner_self_eq_zero.mp hz)
  have hs := congrArg (fun z : V => @inner 𝕜 V _ d z) hsum
  simp only [inner_sum, inner_smul_right, inner_zero_right] at hs
  rw [Finset.sum_eq_single i] at hs
  · exact (mul_eq_zero.mp hs).resolve_right hdiag
  · intro j _ hj
    rw [hoff j hj, mul_zero]
  · simp

theorem coloop_count_le_terminalRank (b : I) (hb : ¬ system.Coloop b) :
    Nat.card {k : I // system.Coloop k} ≤ system.terminalRank := by
  classical
  letI : Fintype {k : I // system.Coloop k} := Fintype.ofFinite _
  let col (k : {k : I // system.Coloop k}) : system.terminalDifferences :=
    ⟨system.coloopDirection k.val b, (system.coloopDirection_mem k.val b).1⟩
  have hli : LinearIndependent 𝕜 col :=
    LinearIndependent.of_comp system.terminalDifferences.subtype
      (system.coloopDirections_independent b hb)
  rw [Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

/-- Manuscript Lemma 2.2 (O), including projection, coloop geometry, and both
omission statements. If a noncoloop exists, the independent spanning
directions certify independence of the coloop lines. -/
theorem omissionAndRepeatedValues (h : system.AgreeOnProper) (hm : 3 ≤ Fintype.card I) :
    (∀ k x, x ∈ system.omissionSector k →
      (system.terminalDifferences.orthogonalProjection x : V) ∈ system.omissionLine k) ∧
    (∀ k, system.Coloop k →
      (∀ j, system.terminal k = system.terminal j → j = k) ∧
      Module.finrank 𝕜 (system.omissionLine k) = 1) ∧
    (∀ b, ¬ system.Coloop b →
      (∀ k : {k : I // system.Coloop k}, system.omissionLine k.val =
        Submodule.span 𝕜 {system.coloopDirection k.val b}) ∧
      LinearIndependent 𝕜 (fun k : {k : I // system.Coloop k} =>
        system.coloopDirection k.val b) ∧
      Nat.card {k : I // system.Coloop k} ≤ system.terminalRank) ∧
    ((∀ k, system.Coloop k) → AffineIndependent 𝕜 system.terminal) ∧
    (∀ k l, k ≠ l → ∀ x, x ∈ system.omissionSector k → x ∈ system.omissionSector l →
      system.terminalDifferences.orthogonalProjection x = 0) ∧
    (∀ k x y, x ∈ system.omissionSector k → y ∈ system.repeatedDifferences →
      @inner 𝕜 V _ y x = 0) := by
  have hex : ∀ k : I, ∃ b, b ≠ k := by
    intro k
    have hk : 0 < (Finset.univ.erase k).card := by
      have hc := Finset.card_erase_add_one (Finset.mem_univ k)
      rw [Finset.card_univ] at hc
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hk
    exact ⟨b, (Finset.mem_erase.mp hb).1⟩
  refine ⟨fun k _ hx => system.terminalProjection_mem_omissionLine h k hx,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨b, hb⟩ := hex k
    exact ⟨fun _ => system.coloop_value_singleton hk, system.coloop_omissionLine_finrank hk hb⟩
  · intro b hb
    refine ⟨?_, system.coloopDirections_independent b hb, system.coloop_count_le_terminalRank b hb⟩
    intro k
    exact system.omissionLine_eq_span (fun he => hb (he.symm ▸ k.property))
  · intro hall
    obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    exact system.affineIndependent_of_all_coloops r hall
  · intro k l hkl x hx hy
    exact system.terminalProjection_eq_zero_of_twoOmissions h hm hkl hx hy
  · intro k x y hx hy
    exact system.repeatedDifferences_orthogonal h k hx hy

#print axioms terminalProjection_mem_omissionLine
#print axioms terminalProjection_eq_zero_of_twoOmissions
#print axioms coloop_omissionLine_finrank
#print axioms omissionAndRepeatedValues

end

end Genesis.WordSystem
