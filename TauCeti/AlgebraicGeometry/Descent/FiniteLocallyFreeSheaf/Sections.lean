/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.DenseSubsite.ULiftHom
public import TauCeti.CategoryTheory.Sites.Over.DenseSubsite
public import TauCeti.CategoryTheory.Sites.Preadditive

import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Sites.Descent.PresheafHomComp
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# The sheaf of sections of a vector bundle on a site over schemes

Let `q : D ⥤ Scheme` be a functor, for instance the inclusion of a full subcategory of schemes, or
the perfection functor on schemes over `𝔽_p`. Let `X` be an object of `D` and `N` a module on the
scheme `q X`. This file studies the presheaf `(h : T ⟶ X) ↦ Γ(q T, (q h)^* N)` of abelian groups on
the slice category `Over X` (`TauCeti.AlgebraicGeometry.sectionsPresheafOver`), the restriction
along `q` of the presheaf `AlgebraicGeometry.Scheme.Modules.bigPresheaf` of `N` on the big site
of `q X`.

Suppose that `D` carries a topology `K` for which morphisms of finite locally free modules satisfy
descent, that is, the pseudofunctor `S ↦ Vect(q S)` on `D` is a prestack for `K`. Then the presheaf
of sections of a finite locally free module `E` on `q X` is a sheaf for the topology induced by `K`
on `Over X` (`TauCeti.AlgebraicGeometry.isSheaf_sectionsPresheafOver`), because the sections of
`(q h)^* E` are the morphisms from the structure sheaf of `q T` to `(q h)^* E`. This gives an
additive functor from finite locally free modules on `q X` to abelian sheaves on `Over X`
(`TauCeti.AlgebraicGeometry.sectionsSheafOver`).

For large sites the category of abelian sheaves in the universe of the morphisms need not be
abelian. For this reason `TauCeti.AlgebraicGeometry.uliftSectionsSheafOver` lifts the sheaf of
sections to a larger universe, on the site `ULiftHom D` with lifted morphisms. This is the
coefficient sheaf for which the cohomology of vector bundles on such a site is defined.

For all quasi-coherent modules, the identity functor of `Scheme` and the fpqc topology, the sheaf
property is `AlgebraicGeometry.Scheme.Modules.isSheaf_bigPresheaf_fpqcTopology`.

## Main declarations

* `TauCeti.AlgebraicGeometry.sectionsPresheafOver`: the presheaf of sections, as a functor on
  modules.
* `TauCeti.AlgebraicGeometry.isSheaf_sectionsPresheafOver`: it is a sheaf for finite locally free
  modules.
* `TauCeti.AlgebraicGeometry.sectionsSheafOver`, `TauCeti.AlgebraicGeometry.uliftSectionsSheafOver`:
  the sheaf of sections of a finite locally free module, in the universe of the schemes and in a
  larger universe.
-/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry Pseudofunctor
open TauCeti.AlgebraicGeometry.Descent

universe w u v u'

noncomputable section

/-- The functor `F ↦ bigPresheaf F` from modules on `S` to presheaves of modules on the big site of
`S` is additive. -/
instance AlgebraicGeometry.Scheme.additive_bigPresheafFunctor (S : Scheme.{u}) :
    (Scheme.bigPresheafFunctor S).Additive where
  map_add {_ _ φ ψ} := by
    ext T s
    exact congr($((Scheme.Modules.pullback T.unop.hom).map_add (f := φ) (g := ψ)).app ⊤ s)

namespace TauCeti.AlgebraicGeometry

variable {D : Type u'} [Category.{v} D] (q : D ⥤ Scheme.{u})

section Presheaf

variable (X : D)

/-- For a functor `q : D ⥤ Scheme` and an object `X` of `D`, the functor which sends a module `N` on
`q X` to the presheaf of abelian groups `(h : T ⟶ X) ↦ Γ(q T, (q h)^* N)` on `Over X`. -/
-- Exposed so that the sections over `T` are by definition the global sections of a pulled-back
-- module, as for `AlgebraicGeometry.Scheme.Modules.bigPresheaf`.
@[expose]
def sectionsPresheafOver : (q.obj X).Modules ⥤ (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  Scheme.bigPresheafFunctor (q.obj X) ⋙ PresheafOfModules.toPresheaf _ ⋙
    (Functor.whiskeringLeft _ _ _).obj (Over.post (X := X) q).op

/-- The functor which sends a module to its presheaf of sections on `Over X` is additive. -/
instance additive_sectionsPresheafOver : (sectionsPresheafOver q X).Additive := by
  unfold sectionsPresheafOver
  infer_instance

/-- The sections over `h : T ⟶ X` of the presheaf attached to `N` are the global sections of
`(q h)^* N`. -/
lemma sectionsPresheafOver_obj_obj (N : (q.obj X).Modules) (T : Over X) :
    ((sectionsPresheafOver q X).obj N).obj (op T) =
      Γ((Scheme.Modules.pullback (q.map T.hom)).obj N, ⊤) :=
  rfl

/-- The restriction maps of the presheaf attached to `N` pull back sections. -/
lemma sectionsPresheafOver_obj_map_apply (N : (q.obj X).Modules) {T T' : Over X} (f : T ⟶ T')
    (s : Γ((Scheme.Modules.pullback (q.map T'.hom)).obj N, ⊤)) :
    ((sectionsPresheafOver q X).obj N).map f.op s =
      Scheme.Modules.bigSectionsRestrict N ((Over.post q).map f) s :=
  rfl

/-- A morphism `φ` of modules acts on the sections of `(q h)^* N` through `(q h)^* φ`. -/
lemma sectionsPresheafOver_map_app_apply {N N' : (q.obj X).Modules} (φ : N ⟶ N') (T : Over X)
    (s : Γ((Scheme.Modules.pullback (q.map T.hom)).obj N, ⊤)) :
    ((sectionsPresheafOver q X).map φ).app (op T) s =
      ((Scheme.Modules.pullback (q.map T.hom)).map φ).app ⊤ s :=
  rfl

end Presheaf

section Sheaf

variable (K : GrothendieckTopology D)
  [(q.op.toPseudofunctor.comp vectPseudofunctor.{u}).IsPrestack K]

/-- **The sections of the pullbacks of a vector bundle form a sheaf.** Let `K` be a topology on `D`
for which morphisms of finite locally free modules on the schemes `q S` satisfy descent. For a
finite locally free module `E` on `q X`, the presheaf `(h : T ⟶ X) ↦ Γ(q T, (q h)^* E)` is a sheaf
for the topology induced by `K` on `Over X`. -/
theorem isSheaf_sectionsPresheafOver (X : D) (E : FiniteLocallyFreeSheaf (q.obj X)) :
    Presheaf.IsSheaf (K.over X) ((sectionsPresheafOver q X).obj E.obj) := by
  let F := q.op.toPseudofunctor.comp vectPseudofunctor.{u}
  let M (E : FiniteLocallyFreeSheaf (q.obj X)) : vectPseudofunctor.obj (.mk (op (q.obj X))) :=
    ⟨⟨E.obj, E.obj.isQuasicoherent_of_isFiniteLocallyFree E.property⟩, E.property⟩
  let 𝒪 := M ⟨_, ObjectProperty.prop_unit _⟩
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u}) ?_
  -- Sections are morphisms from the structure sheaf, which may be taken in the category of
  -- finite locally free modules, a full subcategory of the quasi-coherent ones.
  let e₁ := (Pseudofunctor.ObjectProperty.ι isFiniteLocallyFree.{u}).presheafHomIsoOfFullyFaithful
    (fun U ↦ (isFiniteLocallyFree.prop (.mk (op U))).fullyFaithfulι) 𝒪 (M E)
  let e₂ := (Pseudofunctor.ObjectProperty.ι isQuasicoherent.{u}).presheafHomIsoOfFullyFaithful
    (fun U ↦ (isQuasicoherent.prop (.mk (op U))).fullyFaithfulι) 𝒪.obj (M E).obj
  let e := presheafHomCompIso q vectPseudofunctor (S := X) 𝒪 (M E) ≪≫
    Functor.isoWhiskerLeft _ (e₁ ≪≫ e₂ ≪≫ (Scheme.Modules.bigPresheafCompForgetIso E.obj).symm)
  exact (Presheaf.isSheaf_of_iso_iff e).mp (IsPrestack.isSheaf (F := F) K (S := X) 𝒪 (M E))

/-- The sheaf of sections of a finite locally free module: under the hypothesis of
`isSheaf_sectionsPresheafOver`, a finite locally free module `E` on `q X` gives the abelian sheaf
`(h : T ⟶ X) ↦ Γ(q T, (q h)^* E)` on `Over X`. -/
-- Exposed so that the underlying presheaf is by definition `sectionsPresheafOver`.
@[expose]
def sectionsSheafOver (X : D) :
    FiniteLocallyFreeSheaf (q.obj X) ⥤ Sheaf (K.over X) AddCommGrpCat.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ sectionsPresheafOver q X)
    (isSheaf_sectionsPresheafOver q K X)

/-- The underlying presheaf of the sheaf of sections of `E` is the presheaf of sections of `E`. -/
@[simp]
lemma sectionsSheafOver_obj_obj (X : D) (E : FiniteLocallyFreeSheaf (q.obj X)) :
    ((sectionsSheafOver q K X).obj E).obj = (sectionsPresheafOver q X).obj E.obj :=
  rfl

/-- A morphism of finite locally free modules acts on the sheaves of sections as it acts on the
presheaves of sections. -/
@[simp]
lemma sectionsSheafOver_map_hom (X : D) {E E' : FiniteLocallyFreeSheaf (q.obj X)} (φ : E ⟶ E') :
    ((sectionsSheafOver q K X).map φ).hom = (sectionsPresheafOver q X).map φ.hom :=
  rfl

/-- The functor which sends a finite locally free module to its sheaf of sections is additive. -/
instance additive_sectionsSheafOver (X : D) : (sectionsSheafOver q K X).Additive := by
  unfold sectionsSheafOver
  infer_instance

/-- The sheaf of sections of a finite locally free module, lifted to a larger universe: a finite
locally free module `E` on `q X` gives the abelian sheaf `(h : T ⟶ X) ↦ Γ(q T, (q h)^* E)` on the
slice over `X` of the site `ULiftHom D`, in which the morphisms of `D` are lifted. -/
-- Exposed, like `sectionsSheafOver`, for the values of the underlying presheaf.
@[expose]
def uliftSectionsSheafOver (X : ULiftHom.{w} D) :
    FiniteLocallyFreeSheaf (q.obj (ULiftHom.down.obj X)) ⥤
      Sheaf (K.uliftHom.over X) AddCommGrpCat.{max u w} :=
  sectionsSheafOver q K (ULiftHom.down.obj X) ⋙ sheafCompose _ AddCommGrpCat.uliftFunctor.{w} ⋙
    (Over.post (X := X) ULiftHom.down).sheafPushforwardContinuous _ _ (K.over _)

/-- The underlying presheaf of the lifted sheaf of sections of `E` is the lift of the presheaf of
sections of `E`. -/
@[simp]
lemma uliftSectionsSheafOver_obj_obj (X : ULiftHom.{w} D)
    (E : FiniteLocallyFreeSheaf (q.obj (ULiftHom.down.obj X))) :
    ((uliftSectionsSheafOver q K X).obj E).obj = (Over.post (X := X) ULiftHom.down).op ⋙
      (sectionsPresheafOver q (ULiftHom.down.obj X)).obj E.obj ⋙ AddCommGrpCat.uliftFunctor.{w} :=
  rfl

/-- A morphism of finite locally free modules acts on the lifted sheaves of sections through its
action on the presheaves of sections. -/
@[simp]
lemma uliftSectionsSheafOver_map_hom (X : ULiftHom.{w} D)
    {E E' : FiniteLocallyFreeSheaf (q.obj (ULiftHom.down.obj X))} (φ : E ⟶ E') :
    ((uliftSectionsSheafOver q K X).map φ).hom =
      Functor.whiskerLeft (Over.post (X := X) ULiftHom.down).op (Functor.whiskerRight
        ((sectionsPresheafOver q (ULiftHom.down.obj X)).map φ.hom)
          AddCommGrpCat.uliftFunctor.{w}) :=
  rfl

/-- The functor which sends a finite locally free module to its sheaf of sections, lifted to a
larger universe, is additive. -/
instance additive_uliftSectionsSheafOver (X : ULiftHom.{w} D) :
    (uliftSectionsSheafOver q K X).Additive := by
  unfold uliftSectionsSheafOver
  infer_instance

end Sheaf

end TauCeti.AlgebraicGeometry
