/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Characteristic

/-!
# The perfection of an affine scheme

Let `p` be a prime and `A` a ring in which `p = 0`. The perfection of `Spec A`
(`AlgebraicGeometry.Scheme.perfection`) is the spectrum of the colimit perfection
`A_perf = colim (A → A → ⋯)` of `A` along Frobenius (`TauCeti.ColimitPerfection`):
`AlgebraicGeometry.Scheme.specColimitPerfectionIsoPerfection` is an isomorphism
`Spec A_perf ≅ (Spec A)^perf` of schemes over `Spec A`. It is natural in `A`: it identifies the
perfection of `Spec φ`, for a ring homomorphism `φ : A ⟶ B`, with the spectrum of the map
`A_perf ⟶ B_perf` induced by `φ`
(`AlgebraicGeometry.Scheme.specColimitPerfectionIsoPerfection_hom_naturality`). This translates
statements about the perfection of a morphism of affine schemes into statements about the map of
colimit perfections, for instance its flatness or its being a v-cover.

Both schemes are perfect, and both structure morphisms to `Spec A` are universal among morphisms
from perfect schemes: for `(Spec A)^perf` this is the universal property of the perfection
(`AlgebraicGeometry.Scheme.homPerfectionEquiv`), and for `Spec A_perf` it holds because
`A ⟶ A_perf` is `p`-radical (`AlgebraicGeometry.Scheme.IsPerfect.homSpecEquiv`). The isomorphism
and its inverse are the two lifts of the structure morphisms.

## Main declarations

* `AlgebraicGeometry.Scheme.specColimitPerfectionIsoPerfection`: the isomorphism
  `Spec A_perf ≅ (Spec A)^perf` over `Spec A`.
* `AlgebraicGeometry.Scheme.specColimitPerfectionIsoPerfection_hom_naturality`: its naturality in
  the ring.
-/

public section

universe u

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime]

/-- **The perfection of an affine scheme.** For a ring `A` in which `p = 0`, the perfection of
`Spec A` is the spectrum of the colimit perfection of `A`. The isomorphism is the lift to the
perfection of the morphism `Spec A_perf ⟶ Spec A`
(`specColimitPerfectionIsoPerfection_hom_fromPerfection`). -/
noncomputable def specColimitPerfectionIsoPerfection (A : CommRingCat.{u}) (hA : (p : A) = 0) :
    Spec (.of (ColimitPerfection A p hA)) ≅
      (Spec A).perfection p (((SchemeCharP.spec_iff_natCast_eq_zero A).2 hA).natCast_eq_zero ⊤) :=
  haveI : IsPRadical (CommRingCat.ofHom (ColimitPerfection.of A p hA)).hom p :=
    ColimitPerfection.isPRadical A p hA
  { hom := ((Spec A).homPerfectionEquiv p _ _).symm
      (Spec.map (CommRingCat.ofHom (ColimitPerfection.of A p hA)))
    inv := (IsPerfect.homSpecEquiv (CommRingCat.ofHom (ColimitPerfection.of A p hA))
      ((Spec A).perfection p _) hA).symm ((Spec A).fromPerfection p _)
    hom_inv_id := (IsPerfect.bijective_comp_SpecMap
      (CommRingCat.ofHom (ColimitPerfection.of A p hA)) _ hA).1 ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsPerfect.homSpecEquiv_symm_comp _ _ hA _)).trans
          ((homPerfectionEquiv_symm_comp _).trans (Category.id_comp _).symm)))
    inv_hom_id := perfection_hom_ext ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (homPerfectionEquiv_symm_comp _)).trans
        ((IsPerfect.homSpecEquiv_symm_comp _ _ hA _).trans (Category.id_comp _).symm))) }

/-- The isomorphism `Spec A_perf ≅ (Spec A)^perf` lies over `Spec A`. -/
@[reassoc (attr := simp)]
theorem specColimitPerfectionIsoPerfection_hom_fromPerfection (A : CommRingCat.{u})
    (hA : (p : A) = 0) :
    (specColimitPerfectionIsoPerfection A hA).hom ≫ (Spec A).fromPerfection p _ =
      Spec.map (CommRingCat.ofHom (ColimitPerfection.of A p hA)) :=
  homPerfectionEquiv_symm_comp _

/-- The inverse of the isomorphism `Spec A_perf ≅ (Spec A)^perf` lies over `Spec A`. -/
@[reassoc (attr := simp)]
theorem specColimitPerfectionIsoPerfection_inv_specMap (A : CommRingCat.{u}) (hA : (p : A) = 0) :
    (specColimitPerfectionIsoPerfection A hA).inv ≫
        Spec.map (CommRingCat.ofHom (ColimitPerfection.of A p hA)) =
      (Spec A).fromPerfection p _ := by
  rw [Iso.inv_comp_eq, specColimitPerfectionIsoPerfection_hom_fromPerfection]

/-- **Naturality of the perfection of an affine scheme.** Under the isomorphisms
`Spec A_perf ≅ (Spec A)^perf`, the perfection of `Spec φ` is the spectrum of the map of colimit
perfections induced by `φ`. -/
@[reassoc]
theorem specColimitPerfectionIsoPerfection_hom_naturality {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hA : (p : A) = 0) (hB : (p : B) = 0) :
    Spec.map (CommRingCat.ofHom (ColimitPerfection.map hA hB φ.hom)) ≫
        (specColimitPerfectionIsoPerfection A hA).hom =
      (specColimitPerfectionIsoPerfection B hB).hom ≫ (Spec.map φ).perfection p _ _ := by
  refine perfection_hom_ext ?_
  rw [Category.assoc, Category.assoc, Hom.perfection_fromPerfection,
    specColimitPerfectionIsoPerfection_hom_fromPerfection_assoc,
    specColimitPerfectionIsoPerfection_hom_fromPerfection, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact ColimitPerfection.map_of hB φ.hom x

end AlgebraicGeometry.Scheme
