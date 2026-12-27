/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory

/-!
# Simplicial categories defined by subcomplexes of mapping simplicial sets

Let `C` be a simplicial category and `F : I → C` a family of objects. Suppose given subcomplexes of
the mapping simplicial sets `Hom(F i, F j)` that contain the identities and are closed under
composition. They are the mapping simplicial sets of a simplicial category with set of objects `I`.
The family `F` does not have to be injective, and the subcomplexes may depend on the indices `i` and
`j`, so that an object of the new category may be an object of `C` with additional structure.

## Main definitions

* `CategoryTheory.SimplicialCategory.MappingSubcomplexes F`: the data above.
* `CategoryTheory.SimplicialCategory.MappingSubcomplexes.Obj`: the simplicial category it defines.
* `CategoryTheory.SimplicialCategory.MappingSubcomplexes.incl`: the simplicial functor to `C`.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SSet

universe v u u'

namespace CategoryTheory.SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {I : Type u'}

/-- Subcomplexes of the mapping simplicial sets between the objects of a family that contain the
identities and are closed under composition. -/
structure MappingSubcomplexes (F : I → C) where
  /-- The subcomplexes. -/
  sub (i j : I) : (sHom (F i) (F j)).Subcomplex
  id_mem (i : I) : homEquiv' _ _ (𝟙 (F i)) ∈ (sub i i).obj (op ⦋0⦌)
  comp_mem {i j k : I} {n : SimplexCategoryᵒᵖ} {x : (sHom (F i) (F j)).obj n}
    {y : (sHom (F j) (F k)).obj n} (hx : x ∈ (sub i j).obj n) (hy : y ∈ (sub j k).obj n) :
    (sHomComp (F i) (F j) (F k)).app n (x, y) ∈ (sub i k).obj n

namespace MappingSubcomplexes

variable {F : I → C} (S : MappingSubcomplexes F)

/-- The type of objects of the simplicial category defined by subcomplexes of mapping simplicial
sets. -/
@[nolint unusedArguments]
structure Obj (_ : MappingSubcomplexes F) where
  /-- The object with the given index. -/
  of ::
  /-- The index. -/
  idx : I

variable {S}

lemma range_eId_le (i : I) : Subcomplex.range (eId SSet (F i)) ≤ S.sub i i := by
  rintro n _ ⟨⟨⟩, rfl⟩
  have h := NatTrans.naturality_apply (eId SSet (F i)) ((SimplexCategory.const n.unop ⦋0⦌ 0).op)
    PUnit.unit
  refine (congrArg (· ∈ (S.sub i i).obj n) h).mpr ((S.sub i i).map _ ?_)
  have h' := S.id_mem i
  rwa [homEquiv', Equiv.trans_apply, eHomEquiv_id] at h'

lemma range_comp_le (i j k : I) : Subcomplex.range (((S.sub i j).ι ⊗ₘ (S.sub j k).ι) ≫
    sHomComp (F i) (F j) (F k)) ≤ S.sub i k := by
  rintro n _ ⟨x, rfl⟩
  exact S.comp_mem x.1.property x.2.property

/-- Morphisms are the morphisms of `C` which are vertices of the subcomplex. -/
@[ext]
structure Hom (X Y : S.Obj) : Type v where
  /-- The underlying morphism. -/
  hom : F X.idx ⟶ F Y.idx
  property : homEquiv' _ _ hom ∈ (S.sub X.idx Y.idx).obj (op ⦋0⦌)

@[simps]
instance : Category S.Obj where
  Hom := Hom
  id X := ⟨𝟙 _, S.id_mem X.idx⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [homEquiv'_comp]
    exact S.comp_mem f.property g.property⟩

@[ext]
lemma hom_ext {X Y : S.Obj} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

noncomputable instance : EnrichedCategory SSet.{v} S.Obj where
  Hom X Y := S.sub X.idx Y.idx
  id X := Subcomplex.lift _ (range_eId_le X.idx)
  comp X Y Z := Subcomplex.lift _ (range_comp_le X.idx Y.idx Z.idx)
  id_comp X Y := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerRight_comp_tensorHom_assoc,
      leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id, Category.id_comp]
  comp_id X Y := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerLeft_comp_tensorHom_assoc,
      rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id, Category.id_comp]
  assoc W X Y Z := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc]
    rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      ← associator_inv_naturality_assoc, e_assoc]

/-- The morphisms are the vertices of the mapping simplicial sets. -/
def vertexEquiv (X Y : S.Obj) : (X ⟶ Y) ≃ (S.sub X.idx Y.idx : SSet) _⦋0⦌ where
  toFun f := ⟨homEquiv' _ _ f.hom, f.property⟩
  invFun x := ⟨(homEquiv' _ _).symm x.val, by
    rw [Equiv.apply_symm_apply]
    exact x.property⟩
  left_inv _ := hom_ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)

private lemma vertexEquiv_ι {X Y : S.Obj} (f : X ⟶ Y) :
    (SSet.unitHomEquiv _).symm (vertexEquiv X Y f) ≫ (S.sub X.idx Y.idx).ι =
      eHomEquiv SSet f.hom := by
  apply (SSet.unitHomEquiv _).injective
  change (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm (vertexEquiv X Y f))).val =
    homEquiv' _ _ f.hom
  rw [Equiv.apply_symm_apply]
  rfl

noncomputable instance : SimplicialCategory S.Obj where
  homEquiv {X Y} := (vertexEquiv X Y).trans (SSet.unitHomEquiv _).symm
  homEquiv_id X := by
    rw [← cancel_mono (S.sub X.idx X.idx).ι, Equiv.trans_apply, vertexEquiv_ι]
    exact (eHomEquiv_id SSet (F X.idx)).trans (Subcomplex.lift_ι _ (range_eId_le X.idx)).symm
  homEquiv_comp {X Y Z} f g := by
    rw [← cancel_mono (S.sub X.idx Z.idx).ι]
    simp only [Category.assoc]
    change _ = _ ≫ _ ≫ Subcomplex.lift _ (range_comp_le X.idx Y.idx Z.idx) ≫ _
    rw [Subcomplex.lift_ι, tensorHom_comp_tensorHom_assoc]
    simp only [Equiv.trans_apply]
    rw [vertexEquiv_ι, vertexEquiv_ι, vertexEquiv_ι]
    exact eHomEquiv_comp SSet f.hom g.hom

lemma sHom_eq (X Y : S.Obj) : sHom X Y = (S.sub X.idx Y.idx : SSet) := rfl

variable (S) in
/-- The simplicial functor to `C`. -/
@[expose, simps]
noncomputable def incl : EnrichedFunctor SSet.{v} S.Obj C where
  obj X := F X.idx
  map X Y := (S.sub X.idx Y.idx).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

instance (X Y : S.Obj) : Mono (S.incl.map X Y) :=
  inferInstanceAs (Mono (S.sub X.idx Y.idx).ι)

@[reassoc (attr := simp)]
lemma eHomEquiv_incl {X Y : S.Obj} (f : X ⟶ Y) :
    eHomEquiv SSet f ≫ S.incl.map X Y = eHomEquiv SSet f.hom :=
  vertexEquiv_ι f

lemma homEquiv'_val {X Y : S.Obj} (f : X ⟶ Y) :
    (S.incl.map X Y).app _ (homEquiv' X Y f) = homEquiv' _ _ f.hom :=
  congrArg (SSet.unitHomEquiv _) (eHomEquiv_incl f)

private lemma precomp_aux {P P' Q Q' R R' : SSet.{v}} {u : 𝟙_ SSet.{v} ⟶ P} {u' : 𝟙_ SSet.{v} ⟶ P'}
    {c : P ⊗ Q ⟶ R} {c' : P' ⊗ Q' ⟶ R'} {i : P ⟶ P'} {j : Q ⟶ Q'} {k : R ⟶ R'}
    (h : c ≫ k = (i ⊗ₘ j) ≫ c') (hu : u ≫ i = u') :
    ((λ_ _).inv ≫ u ▷ Q ≫ c) ≫ k = j ≫ (λ_ _).inv ≫ u' ▷ Q' ≫ c' := by
  subst hu
  rw [Category.assoc, Category.assoc, h, whiskerRight_comp_tensorHom_assoc, tensorHom_def',
    leftUnitor_inv_naturality_assoc, Category.assoc]

/-- Precomposition with a morphism is the restriction of precomposition in `C`. -/
@[reassoc]
lemma eHomWhiskerRight_incl {X Y : S.Obj} (f : X ⟶ Y) (Z : S.Obj) :
    eHomWhiskerRight SSet f Z ≫ S.incl.map X Z =
      S.incl.map Y Z ≫ eHomWhiskerRight SSet f.hom (F Z.idx) :=
  precomp_aux (S.incl.map_comp X Y Z) (eHomEquiv_incl f)

/-- A simplicial functor to `C` with values on objects in the family `F`, whose maps of mapping
simplicial sets have values in the subcomplexes, defines a simplicial functor to the new
category. -/
@[expose, simps obj]
noncomputable def lift {D : Type*} [EnrichedCategory SSet.{v} D] (o : D → I)
    (m : ∀ d d', (d ⟶[SSet] d') ⟶ (F (o d) ⟶[SSet] F (o d')))
    (hid : ∀ d, eId SSet d ≫ m d d = eId SSet (F (o d)))
    (hcomp : ∀ d d' d'', eComp SSet d d' d'' ≫ m d d'' =
      (m d d' ⊗ₘ m d' d'') ≫ eComp SSet (F (o d)) (F (o d')) (F (o d'')))
    (h : ∀ d d', Subcomplex.range (m d d') ≤ S.sub (o d) (o d')) :
    EnrichedFunctor SSet.{v} D S.Obj where
  obj d := .of (o d)
  map d d' := Subcomplex.lift _ (h d d')
  map_id d := by
    rw [← cancel_mono (S.sub (o d) (o d)).ι]
    exact (hid d).trans (Subcomplex.lift_ι _ (range_eId_le (S := S) (o d))).symm
  map_comp d d' d'' := by
    rw [← cancel_mono (S.sub (o d) (o d'')).ι]
    refine (hcomp d d' d'').trans (.trans (.trans ?_ (congrArg (_ ≫ ·)
      (Subcomplex.lift_ι _ (range_comp_le (S := S) (o d) (o d') (o d''))).symm))
        (Category.assoc _ _ _).symm)
    rw [tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]

@[reassoc]
lemma lift_map_incl {D : Type*} [EnrichedCategory SSet.{v} D] (o : D → I)
    (m : ∀ d d', (d ⟶[SSet] d') ⟶ (F (o d) ⟶[SSet] F (o d')))
    (hid : ∀ d, eId SSet d ≫ m d d = eId SSet (F (o d)))
    (hcomp : ∀ d d' d'', eComp SSet d d' d'' ≫ m d d'' =
      (m d d' ⊗ₘ m d' d'') ≫ eComp SSet (F (o d)) (F (o d')) (F (o d'')))
    (h : ∀ d d', Subcomplex.range (m d d') ≤ S.sub (o d) (o d')) (d d' : D) :
    (lift (S := S) o m hid hcomp h).map d d' ≫ S.incl.map (.of (o d)) (.of (o d')) = m d d' :=
  Subcomplex.lift_ι _ (h d d')

end MappingSubcomplexes

end CategoryTheory.SimplicialCategory

end
