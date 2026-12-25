/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.PerfAlg
public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective

import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.RingTheory.RingHom.VCover.PerfectRefinement
import TauCeti.RingTheory.RingHom.VCover.Pi

/-!
# Points of v-surjective families over perfect rings

Let `g i : X i ⟶ Y` be a finite v-surjective family of quasi-compact morphisms of schemes, for
instance a proper surjection, and let `x : Spec A ⟶ Y` be a point over a perfect ring `A` in which
`p = 0`. In general `x` does not lift to a point of some `X i` over `A`. This file shows that it
lifts locally for the v-topology: there is a finite family of maps `A ⟶ B k` of perfect rings, which
is jointly a v-cover, such that over each `B k` the point `x` lifts to some `X i`
(`AlgebraicGeometry.IsVSurjective.exists_isVCover_comp_eq`). So the map from the disjoint union of
the functors of points of the `X i` on perfect rings to that of `Y` is surjective for the
v-topology.

## Main results

* `AlgebraicGeometry.isVSurjective_specMap_iff_isVCover_pi`: a finite family of morphisms of
  spectra `Spec (B k) ⟶ Spec A` is v-surjective if and only if `A → ∏ k, B k` is a v-cover.
* `AlgebraicGeometry.IsVSurjective.hom_ext_of_isReduced`: morphisms from a reduced scheme are
  determined on a v-surjective family.
* `AlgebraicGeometry.IsVSurjective.exists_isVCover_comp_eq`: lifting of points over perfect rings
  along a v-surjective family, locally for the v-topology.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 2.
-/

public section

universe u

open CategoryTheory Limits TauCeti

namespace AlgebraicGeometry

/-- A finite family of morphisms of spectra `Spec (B k) ⟶ Spec A` is v-surjective if and only if
the ring map `A → ∏ k, B k` is a v-cover. -/
theorem isVSurjective_specMap_iff_isVCover_pi {κ : Type} [Finite κ] {A : CommRingCat.{u}}
    {B : κ → CommRingCat.{u}} (f : ∀ k, A ⟶ B k) :
    IsVSurjective (fun k ↦ Spec.map (f k)) ↔ (RingHom.pi fun k ↦ (f k).hom).IsVCover := by
  rw [isVSurjective_iff, RingHom.isVCover_iff_forall_hasValuativeLift]
  refine forall₄_congr fun V _ _ _ ↦ ⟨fun H φ ↦ ?_, fun H g ↦ ?_⟩
  · obtain ⟨k, W, i₁, i₂, i₃, e, h, he, he', hh⟩ := H (Spec.map (CommRingCat.ofHom φ))
    refine RingHom.hasValuativeLift_pi_iff.mpr ⟨k, (RingHom.hasValuativeLift_iff _ _).mpr
      ⟨W, i₁, i₂, i₃, e, (Spec.preimage h).hom, he, he', ?_⟩⟩
    have : f k ≫ Spec.preimage h = CommRingCat.ofHom φ ≫ CommRingCat.ofHom e :=
      Spec.map_injective (by rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hh])
    exact congrArg CommRingCat.Hom.hom this
  · obtain ⟨k, hk⟩ := RingHom.hasValuativeLift_pi_iff.mp (H (Spec.preimage g).hom)
    obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := (RingHom.hasValuativeLift_iff _ _).mp hk
    refine ⟨k, W, i₁, i₂, i₃, e, Spec.map (CommRingCat.ofHom ψ), he, he', ?_⟩
    have : f k ≫ CommRingCat.ofHom ψ = Spec.preimage g ≫ CommRingCat.ofHom e :=
      CommRingCat.hom_ext hψ
    rw [← Spec.map_comp, this, Spec.map_comp, Spec.map_preimage]

namespace IsVSurjective

variable {ι : Type*} [Finite ι] {Y : Scheme.{u}} {X : ι → Scheme.{u}} {g : ∀ i, X i ⟶ Y}
  [∀ i, QuasiCompact (g i)]

omit [Finite ι] [∀ i, QuasiCompact (g i)] in
/-- Two morphisms from a reduced scheme which agree on the members of a v-surjective family are
equal. The target need not be separated. -/
theorem hom_ext_of_isReduced [IsReduced Y] (hg : IsVSurjective g) {Z : Scheme.{u}} {a b : Y ⟶ Z}
    (h : ∀ i, g i ≫ a = g i ≫ b) : a = b := by
  -- The equalizer is an immersion, and it is surjective.
  have hr : Set.range (𝟙 Y : Y ⟶ Y) ⊆ Set.range (equalizer.ι a b) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨i, z, rfl⟩ := hg.exists_mem_range y
    refine ⟨equalizer.lift (g i) (h i) z, ?_⟩
    rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, Scheme.Hom.id_base, TopCat.id_app]
  obtain ⟨k, hk⟩ := Scheme.Hom.exists_comp_eq_of_isImmersion_of_range_subset _ _ hr
  rw [← Category.id_comp a, ← Category.id_comp b, ← hk, Category.assoc, Category.assoc,
    equalizer.condition]

/-- **Lifting of points along a v-surjective family, over rings.** A morphism `Spec A ⟶ Y` lifts to
the members of a finite v-surjective family of quasi-compact morphisms after a finite family of
ring maps `A ⟶ B k` which is jointly a v-cover. -/
private theorem exists_commRingCat_isVCover_comp_eq (hg : IsVSurjective g) {A : CommRingCat.{u}}
    (x : Spec A ⟶ Y) :
    ∃ (κ : Type) (_ : Finite κ) (B : κ → CommRingCat.{u}) (f : ∀ k, A ⟶ B k),
      (RingHom.pi fun k ↦ (f k).hom).IsVCover ∧
        ∀ k, ∃ (i : ι) (y : Spec (B k) ⟶ X i), y ≫ g i = Spec.map (f k) ≫ x := by
  -- Cover the quasi-compact base changes of the `X i` to `Spec A` by finitely many affine opens.
  have (i : ι) : CompactSpace ↥(pullback (g i) x) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (g i) x)
  let 𝒰 (i : ι) := (pullback (g i) x).affineCover.finiteSubcover
  let q (j : Σ i, (𝒰 i).I₀) := (𝒰 j.1).f j.2 ≫ pullback.snd (g j.1) x
  have hq : IsVSurjective q := (hg.pullback_snd x).comp fun i ↦
    .of_flat (fun _ ↦ inferInstance) fun z ↦ (𝒰 i).exists_eq z
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, (𝒰 i).I₀)
  refine ⟨Fin n, inferInstance, fun k ↦ Γ((𝒰 (e.symm k).1).X (e.symm k).2, ⊤), fun k ↦
    Spec.preimage (((𝒰 (e.symm k).1).X (e.symm k).2).isoSpec.inv ≫ q (e.symm k)), ?_, fun k ↦ ?_⟩
  · refine (isVSurjective_specMap_iff_isVCover_pi _).mp
      ((hq.reindex e.symm.surjective).of_refinement fun k ↦ ⟨k, Scheme.isoSpec _ |>.hom, ?_⟩)
    rw [Spec.map_preimage, Iso.hom_inv_id_assoc]
  · refine ⟨(e.symm k).1, ((𝒰 (e.symm k).1).X (e.symm k).2).isoSpec.inv ≫
      (𝒰 (e.symm k).1).f (e.symm k).2 ≫ pullback.fst _ _, ?_⟩
    simp only [Spec.map_preimage, Category.assoc, pullback.condition, q]

/-- **Lifting of points over perfect rings along a v-surjective family.** Let `g i : X i ⟶ Y` be a
finite v-surjective family of quasi-compact morphisms and `x : Spec A ⟶ Y` a point over a perfect
ring in which `p = 0`. There is a finite family of maps `f k : A ⟶ B k` of perfect rings, which is
jointly a v-cover, such that over each `B k` the point `x` lifts to some `X i`. -/
theorem exists_isVCover_comp_eq {p : ℕ} [Fact p.Prime] (hg : IsVSurjective g) {A : PerfAlg.{u} p}
    (x : Spec A.obj ⟶ Y) :
    ∃ (κ : Type) (_ : Finite κ) (B : κ → PerfAlg.{u} p) (f : ∀ k, A ⟶ B k),
      (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
        ∀ k, ∃ (i : ι) (y : Spec (B k).obj ⟶ X i), y ≫ g i = Spec.map (f k).hom ≫ x := by
  obtain ⟨κ, _, B, f, hf, hB⟩ := hg.exists_commRingCat_isVCover_comp_eq x
  have hB₀ (k : κ) : (p : B k) = 0 := by
    rw [← map_natCast (f k).hom, A.natCast_eq_zero, map_zero]
  obtain ⟨C, _, _, j, -, hC⟩ := hf.exists_perfectRing_isPRadical p hB₀
  refine ⟨κ, ‹_›, fun k ↦ ⟨.of (C k), isPerfectFpAlgebra_iff.mpr ⟨‹∀ k, PerfectRing (C k) p› k, by
    rw [← map_natCast (j k), hB₀, map_zero]⟩⟩,
    fun k ↦ ObjectProperty.homMk (f k ≫ CommRingCat.ofHom (j k)), hC, fun k ↦ ?_⟩
  obtain ⟨i, y, hy⟩ := hB k
  refine ⟨i, Spec.map (CommRingCat.ofHom (j k)) ≫ y, ?_⟩
  rw [Category.assoc, hy, ObjectProperty.homMk_hom, Spec.map_comp, Category.assoc]

end IsVSurjective

end AlgebraicGeometry
