/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.VTopology

/-!
# Spectra of diagrams of rings of characteristic `p`

Let `p` be a natural number and let `C_p` be the category of quasi-compact quasi-separated
schemes in which `p` vanishes (`AlgebraicGeometry.QCQSCharPScheme`). A diagram `D` of rings in
which `p` vanishes gives the diagram `i ↦ Spec (D i)` of `C_p`, on the opposite index category,
a morphism of such diagrams gives a morphism of the diagrams of spectra, and a cocone under `D`
gives a cone over the diagram of spectra. The transition maps of the diagram of spectra are
affine, and the cone of a colimit cocone is a limit cone of `C_p`: the spectrum of a colimit of
rings is the limit of the spectra, in schemes and hence in the full subcategory `C_p`.

These constructions turn a presentation of a homomorphism of rings as a colimit of homomorphisms
into a presentation of the morphism of spectra as a limit of an inverse system of morphisms of
`C_p` with affine transition maps, which is the input of limit arguments for descent on `C_p`
such as `CategoryTheory.Pseudofunctor.isStackFor_singleton_of_conePullback`.

## Main declarations

* `AlgebraicGeometry.QCQSCharPScheme.specFunctor`: the diagram of the spectra of a diagram of
  rings in which `p` vanishes.
* `AlgebraicGeometry.QCQSCharPScheme.specNatTrans`: the morphism of diagrams of spectra induced by
  a morphism of diagrams of rings.
* `AlgebraicGeometry.QCQSCharPScheme.specCone`: the cone of spectra of a cocone of rings.
* `AlgebraicGeometry.QCQSCharPScheme.isLimitSpecCone`: the cone of spectra of a colimit cocone
  is a limit cone.
* `AlgebraicGeometry.QCQSCharPScheme.specCone_π_app_comp_specNatTrans_app`: a morphism of cocones
  of rings gives a morphism of the cones of spectra.
-/

public section

universe w' w u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.QCQSCharPScheme

variable {p : ℕ} {I : Type w} [Category.{w'} I] {D E : I ⥤ CommRingCat.{u}}
  (hD : ∀ i, (p : D.obj i) = 0) (hE : ∀ i, (p : E.obj i) = 0)

variable (D) in
/-- The spectra of a diagram of rings in which `p` vanishes, as a diagram of `C_p` on the
opposite index category. -/
@[expose]
noncomputable def specFunctor : Iᵒᵖ ⥤ QCQSCharPScheme.{u} p where
  obj i := spec (D.obj i.unop) (hD i.unop)
  map f := specMap (D.map f.unop) (hD _) (hD _)
  map_id i := by
    ext1
    simp
  map_comp f g := by
    ext1
    simp

/-- The member of `specFunctor D hD` at `i` is the spectrum of `D.obj i`. -/
@[simp]
lemma specFunctor_obj (i : Iᵒᵖ) : (specFunctor D hD).obj i = spec (D.obj i.unop) (hD i.unop) :=
  rfl

/-- The transition maps of `specFunctor D hD` are induced by those of `D`. -/
@[simp]
lemma specFunctor_map {i j : Iᵒᵖ} (f : i ⟶ j) :
    (specFunctor D hD).map f = specMap (D.map f.unop) (hD _) (hD _) := rfl

/-- The transition maps of the diagram of spectra of a diagram of rings are affine. -/
instance isAffineHom_specFunctor_map_hom {i j : Iᵒᵖ} (f : i ⟶ j) :
    IsAffineHom ((specFunctor D hD).map f).hom :=
  inferInstanceAs (IsAffineHom (Spec.map (D.map f.unop)))

/-- The morphism of the diagrams of spectra induced by a morphism of diagrams of rings in which
`p` vanishes. -/
@[expose]
noncomputable def specNatTrans (g : D ⟶ E) : specFunctor E hE ⟶ specFunctor D hD where
  app i := specMap (g.app i.unop) (hD _) (hE _)
  naturality i j f := by
    ext1
    simp [← Spec.map_comp]

/-- The component of `specNatTrans hD hE g` at `i` is induced by the component of `g`. -/
@[simp]
lemma specNatTrans_app (g : D ⟶ E) (i : Iᵒᵖ) :
    (specNatTrans hD hE g).app i = specMap (g.app i.unop) (hD _) (hE _) := rfl

variable (c : Cocone D) (hc : (p : c.pt) = 0)

/-- The cone of `C_p` over the diagram of spectra given by a cocone of rings in which `p`
vanishes. Its point is the spectrum of the point of the cocone. -/
@[expose]
noncomputable def specCone : Cone (specFunctor D hD) where
  pt := spec c.pt hc
  π.app i := specMap (c.ι.app i.unop) (hD _) hc
  π.naturality i j f := by
    ext1
    simp [← Spec.map_comp]

/-- The point of `specCone hD c hc` is the spectrum of the point of `c`. -/
@[simp]
lemma specCone_pt : (specCone hD c hc).pt = spec c.pt hc := rfl

/-- The legs of `specCone hD c hc` are induced by the legs of `c`. -/
@[simp]
lemma specCone_π_app (i : Iᵒᵖ) :
    (specCone hD c hc).π.app i = specMap (c.ι.app i.unop) (hD _) hc := rfl

variable {c} in
/-- **The spectrum of a colimit of rings in which `p` vanishes is the limit of the spectra** in
the category `C_p`: the cone of spectra of a colimit cocone is a limit cone. -/
noncomputable def isLimitSpecCone (h : IsColimit c) : IsLimit (specCone hD c hc) :=
  -- The spectra form a limit cone of schemes, and `C_p` is a full subcategory of schemes.
  let hS : IsLimit (Scheme.Spec.mapCone c.op) := isLimitOfPreserves Scheme.Spec h.op
  { lift s := ObjectProperty.homMk (hS.lift ⟨s.pt.obj,
      { app i := (s.π.app i).hom
        naturality i j f := (Category.id_comp _).trans congr(($(s.w f)).hom).symm }⟩)
    fac s i := by
      ext1
      exact hS.fac _ i
    uniq s m hm := by
      ext1
      exact hS.uniq ⟨s.pt.obj, _⟩ m.hom fun i ↦ congr(($(hm i)).hom) }

/-- A morphism of cocones of rings in which `p` vanishes, over a morphism `g` of diagrams and
given by a homomorphism `φ` between their points, induces a morphism of the cones of spectra. -/
theorem specCone_π_app_comp_specNatTrans_app (d : Cocone E) (hd : (p : d.pt) = 0) (g : D ⟶ E)
    (φ : c.pt ⟶ d.pt) (i : Iᵒᵖ) (h : c.ι.app i.unop ≫ φ = g.app i.unop ≫ d.ι.app i.unop) :
    (specCone hE d hd).π.app i ≫ (specNatTrans hD hE g).app i =
      specMap φ hc hd ≫ (specCone hD c hc).π.app i := by
  ext1
  simp [← Spec.map_comp, h]

end AlgebraicGeometry.QCQSCharPScheme
