/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.Lattice.OrderedLift

/-!
# Continuous representatives on the p-adic completion

An ordered section of the extension attached to an abstract cocycle yields
a cohomologous cocycle that extends continuously in both arguments. The
cocycle identity on the completion follows by density.
-/

public noncomputable section

namespace TauCeti.ContCohomology

section Dense

variable {D G M : Type*} [Group D] [TopologicalSpace D] [Group G]
  [TopologicalSpace G] [ContinuousMul G] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [T2Space M] [DistribMulAction D M]
  [DistribMulAction G M] [ContinuousSMul G M]

theorem mem_Z2_of_dense (f : D →* G) (hf : DenseRange f)
    (ha : ∀ (x : D) (m : M), f x • m = x • m) {F : G × G → M} (hF : Continuous F)
    (h : (fun q : D × D ↦ F (f q.1, f q.2)) ∈ Z2 D M) : F ∈ Z2 G M := by
  refine mem_Z2_iff.mpr ⟨hF, fun x y z ↦ ?_⟩
  let L : G × G × G → M := fun q ↦ F (q.1 * q.2.1, q.2.2) + F (q.1, q.2.1)
  let R : G × G × G → M := fun q ↦ q.1 • F (q.2.1, q.2.2) + F (q.1, q.2.1 * q.2.2)
  have e : L = R := by
    refine (hf.prodMap (hf.prodMap hf)).equalizer (by unfold L; fun_prop)
      (by unfold R; fun_prop) ?_
    funext ⟨a, b, c⟩
    simpa only [L, R, Function.comp_apply, Prod.map_apply, map_mul, ha] using
      (mem_Z2_iff.mp h).2 a b c
  exact congrFun e (x, y, z)

end Dense

section Coordinates

variable {D M : Type*} [CommGroup D] [TopologicalSpace D]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction D M] (z : Z2 D M)

/-- Fibre coordinates on the extension of an arbitrary continuous two-cocycle. -/
def twistedCoordinates :
    letI := twistedExtensionGroup z
    FibreCoordinates (twistedProjection z).toMonoidHom M :=
  letI := twistedExtensionGroup z
  { coord := Prod.fst
    sub_mul := by
      intro a b c d hab hcd
      have hπ (x : M × D) : (twistedProjection z).toMonoidHom x = x.2 :=
        twistedProjection_apply z x
      simp only [hπ] at hab hcd ⊢
      rw [twistedExtension_mul, twistedExtension_mul]
      change a.1 + a.2 • c.1 + z.val (a.2, c.2) - (b.1 + b.2 • d.1 + z.val (b.2, d.2)) =
        a.1 - b.1 + a.2 • (c.1 - d.1)
      rw [hab, hcd, smul_sub]
      abel }

theorem twistedCoordinates_defect (s : D → M × D) (hs : ∀ x, (s x).2 = x) (x y : D) :
    letI := twistedExtensionGroup z
    (twistedCoordinates z).defect s x y =
      z.val (x, y) + d1 D M (fun g ↦ (s g).1) (x, y) := by
  let := twistedExtensionGroup z
  rw [FibreCoordinates.defect_apply, twistedExtension_mul, d1_apply]
  change (s x).1 + (s x).2 • (s y).1 + z.val ((s x).2, (s y).2) - (s (x * y)).1 =
    z.val (x, y) + (x • (s y).1 - (s (x * y)).1 + (s x).1)
  rw [hs, hs]
  abel

end Coordinates

variable {p : ℕ} [Fact p.Prime] {ι M : Type*} [Finite ι]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [TotallyDisconnectedSpace M] [T2Space M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  [DistribMulAction (Multiplicative (ι → ℤ)) M]
  [ContinuousSMul (Multiplicative (ι → ℤ)) M]
  (hM : HasCompactProPCover p (Multiplicative (ι → ℤ_[p])) M)
  (ha : ∀ (x : Multiplicative (ι → ℤ)) (m : M), padicLatticeCast p ι x • m = x • m)

local notation "D" => Multiplicative (ι → ℤ)
local notation "Γ" => Multiplicative (ι → ℤ_[p])
local notation "f" => padicLatticeCast p ι

include hM ha in
theorem exists_continuous_representative_of_cover (z : Z2 D M) :
    ∃ w : Z2 Γ M, ∃ b : D → M, ∀ x y, w.val (f x, f y) =
      z.val (x, y) + (x • b y - b (x * y) + b x) := by
  let := twistedExtensionGroup z
  have hπ : Function.Surjective (twistedProjection z).toMonoidHom :=
    fun g ↦ ⟨(0, g), twistedProjection_apply z _⟩
  obtain ⟨s, hs, F, hF, eF⟩ := (twistedCoordinates z).exists_continuous_defect hM ha hπ
  have es (x) : (s x).2 = x := (twistedProjection_apply z (s x)).symm.trans (hs x)
  let b : D → M := fun x ↦ (s x).1
  have e : (fun q : D × D ↦ F (f q.1, f q.2)) = z.val + d1 D M b := by
    funext ⟨x, y⟩
    exact (eF x y).trans (twistedCoordinates_defect z s es x y)
  have h : F ∈ Z2 Γ M := by
    apply mem_Z2_of_dense f (denseRange_padicLatticeCast p ι) ha hF
    rw [e]
    exact (Z2 D M).add_mem z.property (B2_le_Z2 D M
      (mem_B2_iff.mpr ⟨b, continuous_of_discreteTopology, rfl⟩))
  refine ⟨⟨F, h⟩, b, fun x y ↦ ?_⟩
  simpa only [Pi.add_apply, d1_apply] using congrFun e (x, y)

theorem exists_continuous_representative [CompactSpace M] (hp : IsProP p (Multiplicative M))
    (ha : ∀ (x : D) (m : M), f x • m = x • m)
    (z : Z2 D M) :
    ∃ w : Z2 Γ M, ∃ b : D → M, ∀ x y, w.val (f x, f y) =
      z.val (x, y) + (x • b y - b (x * y) + b x) :=
  exists_continuous_representative_of_cover (hasCompactProPCover_of_isProP Γ hp) ha z

end TauCeti.ContCohomology
