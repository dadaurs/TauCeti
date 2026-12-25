/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective

import TauCeti.RingTheory.RingHom.VCover.Pi
import TauCeti.RingTheory.RingHom.VCover.ValuativeLift

/-!
# Finite v-surjective families of affine schemes

A finite family of morphisms of affine schemes `Spec (B k) ⟶ Spec A` is v-surjective if and only if
the ring homomorphism `A → ∏ k, B k` is a v-cover
(`AlgebraicGeometry.isVSurjective_specMap_iff_isVCover_pi`). For a family with a single member this
is `AlgebraicGeometry.isVSurjective_specMap_iff`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A finite family of morphisms `Spec (B k) ⟶ Spec A` is v-surjective if and only if the family
`A → B k` is jointly a v-cover. -/
theorem isVSurjective_specMap_iff_isVCover_pi {κ : Type} [Finite κ] {A : CommRingCat.{u}}
    {B : κ → CommRingCat.{u}} (f : ∀ k, A ⟶ B k) :
    IsVSurjective (fun k ↦ Spec.map (f k)) ↔ (RingHom.pi fun k ↦ (f k).hom).IsVCover := by
  refine ⟨fun H ↦ (RingHom.isVCover_iff_forall_hasValuativeLift _).mpr fun V _ _ _ ψ ↦ ?_,
    fun H ↦ (isVSurjective_iff _).mpr fun V _ _ _ g ↦ ?_⟩
  · obtain ⟨k, W, i₁, i₂, i₃, e, h, he, he', hh⟩ :=
      (isVSurjective_iff _).mp H V (Spec.map (CommRingCat.ofHom ψ))
    refine RingHom.hasValuativeLift_pi_iff.mpr ⟨k, (RingHom.hasValuativeLift_iff _ _).mpr
      ⟨W, i₁, i₂, i₃, e, (Spec.preimage h).hom, he, he', ?_⟩⟩
    have : Spec.map (f k ≫ Spec.preimage h) =
        Spec.map (CommRingCat.ofHom ψ ≫ CommRingCat.ofHom e) := by
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hh]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  · obtain ⟨k, hk⟩ := RingHom.hasValuativeLift_pi_iff.mp
      ((RingHom.isVCover_iff_forall_hasValuativeLift _).mp H V (Spec.preimage g).hom)
    obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := (RingHom.hasValuativeLift_iff _ _).mp hk
    refine ⟨k, W, i₁, i₂, i₃, e, Spec.map (CommRingCat.ofHom ψ), he, he', ?_⟩
    have : f k ≫ CommRingCat.ofHom ψ = Spec.preimage g ≫ CommRingCat.ofHom e :=
      CommRingCat.hom_ext hψ
    rw [← Spec.map_comp, this, Spec.map_comp, Spec.map_preimage]

end AlgebraicGeometry
