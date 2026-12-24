/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.RingTheory.Flat.Amitsur.Units

/-!
# Automorphisms of invertible sheaves under pullback and on affine schemes

The automorphism group of an invertible sheaf `M` on a scheme `X` is the unit group `Γ(X, 𝒪_X)ˣ`,
acting by multiplication (`AlgebraicGeometry.Scheme.Modules.unitsGlobalSectionsMulEquivAut`). This
file shows that pullback of automorphisms along `f` corresponds to pullback of units along `f`. On
an affine scheme it states the identification for the coordinate ring: the automorphism group of an
invertible sheaf on `Spec R`, for instance of the structure sheaf, is `Rˣ`, and pullback along
`Spec φ` is the map which `φ` induces on units.

Automorphisms of invertible sheaves therefore descend along `Spec B ⟶ Spec A` as soon as `A →+* B`
is injective and `A` is the equalizer of the two coprojections `B ⇉ B ⊗[A] B`, for instance when `B`
is faithfully flat over `A`: the automorphisms which descend are those given by the units `u` of `B`
with `u ⊗ 1 = 1 ⊗ u`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.mapAut_pullback_unitsGlobalSectionsMulEquivAut`: pullback of
  the automorphism given by a global unit.
* `AlgebraicGeometry.Scheme.Modules.unitsMulEquivAut`: the group isomorphism `Rˣ ≃* Aut M` for an
  invertible sheaf `M` on `Spec R`.
* `AlgebraicGeometry.Scheme.Modules.mapAut_pullback_unitsMulEquivAut`: its compatibility with
  pullback along `Spec φ`.
* `Algebra.IsEffective.existsUnique_mapAut_pullback_eq_iff`: descent of automorphisms of invertible
  sheaves along `Spec B ⟶ Spec A`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 5 and Exercise II.5.1(d).
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

/-- The pullback along `f` of the automorphism of an invertible sheaf `M` given by a global unit `u`
is the automorphism of `f^* M` given by the pullback of `u`. -/
@[simp]
theorem mapAut_pullback_unitsGlobalSectionsMulEquivAut {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) [SheafOfModules.isInvertible Y M] (u : Γ(Y, ⊤)ˣ) :
    (pullback f).mapAut M (unitsGlobalSectionsMulEquivAut M u) =
      unitsGlobalSectionsMulEquivAut ((pullback f).obj M) (Units.map f.appTop.hom u) := by
  apply Aut.ext
  ext : 1
  rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom, unitsGlobalSectionsMulEquivAut_apply_hom,
    unitsGlobalSectionsMulEquivAut_apply_hom, pullback_map_globalSectionsSmul,
    Units.coe_map, MonoidHom.coe_ofClass]

variable {R S : CommRingCat.{u}} (M : (Spec R).Modules) [SheafOfModules.isInvertible (Spec R) M]

/-- For an invertible sheaf `M` on `Spec R`, for instance the structure sheaf, multiplication by
units of `R` is a group isomorphism `Rˣ ≃* Aut M`. -/
def unitsMulEquivAut : Rˣ ≃* Aut M :=
  (Units.mapEquiv (ΓSpecIso R).symm.commRingCatIsoToRingEquiv.toMulEquiv).trans
    (unitsGlobalSectionsMulEquivAut M)

/-- The automorphism given by a unit `u` of `R` is the one given by `u` as a global unit. -/
theorem unitsMulEquivAut_apply (u : Rˣ) : unitsMulEquivAut M u =
    unitsGlobalSectionsMulEquivAut M (Units.map (ΓSpecIso R).inv.hom u) := (rfl)

/-- The automorphism given by a unit `u` of `R` is multiplication by `u`. -/
@[simp]
theorem unitsMulEquivAut_apply_hom (u : Rˣ) :
    (unitsMulEquivAut M u).asIso.hom = M.globalSectionsSmul ((ΓSpecIso R).inv u) := by
  rw [unitsMulEquivAut_apply, unitsGlobalSectionsMulEquivAut_apply_hom,
    Units.coe_map, MonoidHom.coe_ofClass]

/-- An automorphism of an invertible sheaf on `Spec R` is multiplication by the unit of `R`
corresponding to it. -/
@[simp]
theorem globalSectionsSmul_unitsMulEquivAut_symm (a : Aut M) :
    M.globalSectionsSmul ((ΓSpecIso R).inv ((unitsMulEquivAut M).symm a : R)) = a.asIso.hom := by
  rw [← unitsMulEquivAut_apply_hom, MulEquiv.apply_symm_apply]

/-- The pullback along `Spec φ` of the automorphism of an invertible sheaf `M` on `Spec R` given by
a unit `u` of `R` is the automorphism given by the unit `φ u`. -/
@[simp]
theorem mapAut_pullback_unitsMulEquivAut (φ : R ⟶ S) (u : Rˣ) :
    (pullback (Spec.map φ)).mapAut M (unitsMulEquivAut M u) =
      unitsMulEquivAut ((pullback (Spec.map φ)).obj M) (Units.map φ.hom u) := by
  rw [unitsMulEquivAut_apply, unitsMulEquivAut_apply,
    mapAut_pullback_unitsGlobalSectionsMulEquivAut]
  congr 1
  ext
  exact congr($(ΓSpecIso_inv_naturality φ).hom u).symm

end

end AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry Scheme.Modules TensorProduct in
/-- **Descent of automorphisms of invertible sheaves on affine schemes.** Let `A →+* B` be an
injective homomorphism of commutative rings such that `A` is the equalizer of the two coprojections
`B ⇉ B ⊗[A] B`, for instance a faithfully flat one, and let `M` be an invertible sheaf on `Spec A`.
The automorphism of the pullback of `M` to `Spec B` given by a unit `u` of `B` is the pullback of an
automorphism of `M`, which is then unique, if and only if `u ⊗ 1 = 1 ⊗ u` in `B ⊗[A] B`. -/
theorem Algebra.IsEffective.existsUnique_mapAut_pullback_eq_iff {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] (h : Algebra.IsEffective A B)
    (hinj : Function.Injective (algebraMap A B)) (M : (Spec (.of A)).Modules)
    [SheafOfModules.isInvertible (Spec (.of A)) M] (u : Bˣ) :
    (∃! a : Aut M,
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapAut M a =
        unitsMulEquivAut (R := .of B) _ u) ↔ (u : B) ⊗ₜ[A] (1 : B) = 1 ⊗ₜ (u : B) := by
  rw [← h.existsUnique_unitsMap_algebraMap_eq_iff hinj,
    (unitsMulEquivAut (R := .of A) M).bijective.existsUnique_iff]
  refine existsUnique_congr fun a ↦ ?_
  rw [mapAut_pullback_unitsMulEquivAut, EmbeddingLike.apply_eq_iff_eq, CommRingCat.hom_ofHom]
