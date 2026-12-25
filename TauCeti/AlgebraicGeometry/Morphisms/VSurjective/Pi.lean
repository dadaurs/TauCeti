/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
import TauCeti.RingTheory.RingHom.VCover.Pi

/-!
# Finite v-surjective families of affine schemes

A finite family of morphisms of affine schemes `Spec (B k) ⟶ Spec A` is v-surjective if and only if
the ring homomorphism `A → ∏ B k` is a v-cover. The case of one morphism is
`AlgebraicGeometry.isVSurjective_specMap_iff`.

## Main statements

* `AlgebraicGeometry.isVSurjective_specMap_iff_isVCover_pi`

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A finite family of morphisms `Spec (B k) ⟶ Spec A` is v-surjective if and only if `A → ∏ B k` is
a v-cover of rings. -/
theorem isVSurjective_specMap_iff_isVCover_pi {κ : Type} [Finite κ] {A : CommRingCat.{u}}
    {B : κ → CommRingCat.{u}} (f : ∀ k, A ⟶ B k) :
    IsVSurjective (fun k ↦ Spec.map (f k)) ↔ (RingHom.pi fun k ↦ (f k).hom).IsVCover := by
  simp only [isVSurjective_iff, RingHom.isVCover_iff_forall_hasValuativeLift,
    RingHom.hasValuativeLift_pi_iff]
  simp only [RingHom.hasValuativeLift_iff]
  refine ⟨fun H V _ _ _ φ ↦ ?_, fun H V _ _ _ g ↦ ?_⟩
  · obtain ⟨k, W, i₁, i₂, i₃, e, h, he, he', hh⟩ := H V (Spec.map (CommRingCat.ofHom φ))
    refine ⟨k, W, i₁, i₂, i₃, e, (Spec.preimage h).hom, he, he', ?_⟩
    have : Spec.map (f k ≫ Spec.preimage h) =
        Spec.map (CommRingCat.ofHom φ ≫ CommRingCat.ofHom e) := by
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hh]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  · obtain ⟨k, W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := H V (Spec.preimage g).hom
    refine ⟨k, W, i₁, i₂, i₃, e, Spec.map (CommRingCat.ofHom ψ), he, he', ?_⟩
    have : f k ≫ CommRingCat.ofHom ψ = Spec.preimage g ≫ CommRingCat.ofHom e :=
      CommRingCat.hom_ext hψ
    rw [← Spec.map_comp, this, Spec.map_comp, Spec.map_preimage]

end AlgebraicGeometry
