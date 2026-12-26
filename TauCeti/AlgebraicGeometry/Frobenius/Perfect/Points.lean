/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.PerfAlg
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect

import Mathlib.AlgebraicGeometry.Cover.Directed
import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# The functor of points of a perfect scheme on perfect rings

The functor of points of a scheme `Y` on perfect rings in which `p = 0` is
`TauCeti.perfectPoints p Y : A ↦ Hom(Spec A, Y)`. If `Y` is perfect, then so are the rings of
sections of its affine opens, so `Y` is determined by this functor: morphisms `Y ⟶ Z` to any scheme
are the natural transformations of the functors of points
(`TauCeti.bijective_perfectPointsMap`). For perfect schemes this is the full faithfulness of the
embedding of perfect schemes into functors on perfect rings, which Bhatt and Scholze use throughout.

The proof, and similar proofs for modules, reduce statements about all points `Spec A ⟶ Y` to the
points `Spec Γ(Y, V) ⟶ Y` of the affine opens `V` of `Y`. For this the file provides the objects
`TauCeti.perfectSections p Y V` of `TauCeti.PerfAlg p`, the factorization of a point landing in `V`
(`AlgebraicGeometry.IsAffineOpen.exists_specMap_comp_fromSpec_eq`) and the maps of perfect rings
given by the affine opens of `Spec A` (`AlgebraicGeometry.IsAffineOpen.exists_specMap_eq_fromSpec`).

## Main declarations

* `TauCeti.perfectPoints p Y`: the functor of points of `Y` on perfect rings with `p = 0`.
* `TauCeti.perfectPointsMap p g`: the map of functors of points given by a morphism `g`.
* `TauCeti.perfectSections p Y V`: the ring `Γ(Y, V)` for a perfect scheme `Y`, as an object of
  `TauCeti.PerfAlg p`, with the restriction maps `TauCeti.perfectSectionsMap p h`.
* `TauCeti.bijective_perfectPointsMap`: morphisms from a perfect scheme to a scheme are the maps of
  their functors of points.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 3 and Definition 8.1.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti

variable {p : ℕ}

/-- The functor of points `A ↦ Hom(Spec A, Y)` of a scheme `Y` on perfect rings in which
`p = 0`. -/
noncomputable abbrev perfectPoints (p : ℕ) (Y : Scheme.{u}) : PerfAlg.{u} p ⥤ Type u :=
  ObjectProperty.ι _ ⋙ Scheme.Spec.rightOp ⋙ yoneda.obj Y

/-- The map of functors of points induced by a morphism of schemes `g`: it sends `x` to
`x ≫ g`. -/
noncomputable abbrev perfectPointsMap (p : ℕ) {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    perfectPoints p Y ⟶ perfectPoints p Z :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ (yoneda.map g))

/-- The maps of functors of points on perfect rings are compatible with composition. -/
theorem perfectPointsMap_comp (p : ℕ) {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) :
    perfectPointsMap p (g ≫ h) = perfectPointsMap p g ≫ perfectPointsMap p h := by
  rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, ← Functor.map_comp]

variable [Fact p.Prime]

/-- The spectrum of an object of `TauCeti.PerfAlg p` is a perfect scheme. -/
instance PerfAlg.isPerfect_Spec (A : PerfAlg.{u} p) : (Spec A.obj).IsPerfect p :=
  (Scheme.isPerfect_Spec_iff A.obj).mpr ⟨A.natCast_eq_zero, inferInstance⟩

/-- The ring of sections of a perfect scheme over an open, as a perfect ring in which `p = 0`. -/
abbrev perfectSections (p : ℕ) [Fact p.Prime] (Y : Scheme.{u}) [Y.IsPerfect p] (U : Y.Opens) :
    PerfAlg.{u} p :=
  ⟨Γ(Y, U), isPerfectFpAlgebra_iff.mpr ⟨inferInstance,
    Scheme.natCast_app_eq_zero Scheme.IsPerfect.natCast_eq_zero U⟩⟩

/-- The restriction of sections of a perfect scheme from an open to a smaller one, as a map of
perfect rings. -/
noncomputable abbrev perfectSectionsMap (p : ℕ) [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p]
    {U V : Y.Opens} (h : V ≤ U) : perfectSections p Y U ⟶ perfectSections p Y V :=
  ObjectProperty.homMk (Y.presheaf.map (homOfLE h).op)

/-- For affine opens `W ≤ V`, the point `Spec Γ(Y, W) ⟶ Y` is the pullback of the point
`Spec Γ(Y, V) ⟶ Y` along the restriction of sections. -/
theorem map_perfectSectionsMap_fromSpec {Y : Scheme.{u}} [Y.IsPerfect p] {V W : Y.affineOpens}
    (h : W ≤ V) :
    (perfectPoints p Y).map (perfectSectionsMap p h) V.property.fromSpec = W.property.fromSpec :=
  V.property.map_fromSpec W.property (homOfLE h).op

variable {Y Z : Scheme.{u}} {A : PerfAlg.{u} p}

/-- A point `Spec A ⟶ Y` of a perfect scheme landing in an affine open `V` factors through the point
`Spec Γ(Y, V) ⟶ Y`, by a map of perfect rings. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.exists_specMap_comp_fromSpec_eq [Y.IsPerfect p]
    {V : Y.Opens} (hV : IsAffineOpen V) (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ V) :
    ∃ f : perfectSections p Y V ⟶ A, Spec.map f.hom ≫ hV.fromSpec = x := by
  have h : Set.range x ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact hx (Set.mem_univ y)
  refine ⟨ObjectProperty.homMk (Spec.preimage (IsOpenImmersion.lift hV.fromSpec x h)), ?_⟩
  rw [ObjectProperty.homMk_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

/-- For an affine open `W` of the spectrum of a perfect ring `A`, the morphism
`Spec Γ(Spec A, W) ⟶ Spec A` is given by a map of perfect rings. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.exists_specMap_eq_fromSpec
    {W : (Spec A.obj).Opens} (hW : IsAffineOpen W) :
    ∃ f : A ⟶ perfectSections p (Spec A.obj) W, Spec.map f.hom = hW.fromSpec :=
  ⟨ObjectProperty.homMk (Spec.preimage hW.fromSpec), Spec.map_preimage _⟩

omit [Fact p.Prime] in
/-- A map of functors of points commutes with composition with maps of spectra. -/
private theorem perfectPoints_specMap_comp_app {B : PerfAlg.{u} p}
    (η : perfectPoints p Y ⟶ perfectPoints p Z) (f : A ⟶ B) (x : Spec A.obj ⟶ Y) :
    Spec.map f.hom ≫ (η.app A x : Spec A.obj ⟶ Z) = η.app B (Spec.map f.hom ≫ x) :=
  (η.naturality_apply f x).symm

/-- A morphism `g : Y ⟶ Z` from a perfect scheme induces the natural transformation `η` of functors
of points if it does so on the points of the affine opens of `Y`. -/
private theorem comp_eq_app_of_fromSpec [Y.IsPerfect p] (η : perfectPoints p Y ⟶ perfectPoints p Z)
    {g : Y ⟶ Z} (hg : ∀ V : Y.affineOpens, V.property.fromSpec ≫ g =
      η.app (perfectSections p Y V) V.property.fromSpec) (x : Spec A.obj ⟶ Y) :
    x ≫ g = η.app A x := by
  -- It is enough to compare on the affine opens of `Spec A` mapping into an affine open of `Y`.
  refine Scheme.hom_ext_of_isOpenCover_fromSpec x.iSup_affineOpens_le_preimage_eq_top
    fun ⟨W, V, hWV⟩ ↦ ?_
  obtain ⟨f, hf⟩ := W.property.exists_specMap_eq_fromSpec
  obtain ⟨k, hk⟩ := V.property.exists_specMap_comp_fromSpec_eq
    (A := perfectSections p (Spec A.obj) W) (W.property.fromSpec ≫ x) (by
      rw [Scheme.Hom.comp_preimage, ← W.property.fromSpec_preimage_self]
      exact W.property.fromSpec.preimage_mono hWV)
  -- Both sides are the image under `η` of the point `Spec Γ(Spec A, W) ⟶ Y`.
  rw [← Category.assoc, ← hk, Category.assoc, hg, perfectPoints_specMap_comp_app, hk, ← hf,
    perfectPoints_specMap_comp_app]

/-- **Morphisms from a perfect scheme are the natural transformations of the functors of points on
perfect rings**, for an arbitrary target scheme. -/
theorem bijective_perfectPointsMap [Y.IsPerfect p] :
    Function.Bijective (perfectPointsMap p : (Y ⟶ Z) → _) := by
  refine ⟨fun g h H ↦ Scheme.hom_ext_of_fromSpec fun V ↦
    congr($(H).app (perfectSections p Y V) V.property.fromSpec), fun η ↦ ?_⟩
  -- The morphism on the affine open `V` is the image of the point `Spec Γ(Y, V) ⟶ Y`.
  let a (V : Y.affineOpens) : V.val.toScheme ⟶ Z :=
    V.property.isoSpec.hom ≫ η.app (perfectSections p Y V) V.property.fromSpec
  have ha {V W : Y.affineOpens} (h : V ≤ W) : Y.homOfLE h ≫ a W = a V := by
    obtain ⟨r, hr⟩ := W.property.exists_specMap_comp_fromSpec_eq (A := perfectSections p Y V)
      V.property.fromSpec (V.property.fromSpec_preimage_self.ge.trans
        (V.property.fromSpec.preimage_mono h))
    have e : Y.homOfLE h ≫ W.property.isoSpec.hom = V.property.isoSpec.hom ≫ Spec.map r.hom := by
      have : IsOpenImmersion W.property.fromSpec := W.property.isOpenImmersion_fromSpec
      rw [← cancel_mono W.property.fromSpec, Category.assoc, Category.assoc, hr,
        V.property.isoSpec_hom_fromSpec, W.property.isoSpec_hom_fromSpec, Y.homOfLE_ι]
    dsimp only [a]
    rw [reassoc_of% e, perfectPoints_specMap_comp_app, hr]
  let g : Y ⟶ Z := Y.directedAffineCover.glueMorphismsOfLocallyDirected a fun h ↦ ha h.le
  have hg (V : Y.affineOpens) : V.val.ι ≫ g = a V :=
    Y.directedAffineCover.map_glueMorphismsOfLocallyDirected _ _ V
  refine ⟨g, ?_⟩
  ext A x
  refine comp_eq_app_of_fromSpec η (fun V ↦ ?_) x
  rw [← V.property.isoSpec_inv_ι, Category.assoc, hg, Iso.inv_hom_id_assoc,
    V.property.isoSpec_inv_ι]

end TauCeti
