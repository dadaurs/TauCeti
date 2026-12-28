/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialCategory.DiscreteProduct
public import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialNerve.Projection
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory

/-!
# Homotopies of simplicial nerves given by natural transformations

Let `F G : D ⥤ C` be simplicial functors and `τ : F ⟶ G` a simplicial natural transformation. We
construct a map `N(D) ⊗ Δ[1] ⟶ N(C)` from `N(F)` to `N(G)`, whose value on an object `d` of `D` is
the edge given by `τ d`.

We first construct a simplicial functor `D × [1] ⥤ C`, where the category `[1]` is regarded as a
simplicial category with discrete mapping simplicial sets.

## Main definitions

* `CategoryTheory.SimplicialNerve.SimplicialTransformation F G`.
* `CategoryTheory.SimplicialNerve.SimplicialTransformation.homotopy`.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory SimplicialThickening SSet

universe v u w

namespace CategoryTheory.SimplicialNerve

/-- Postcomposition and precomposition with a morphism are adjoint for the composition pairing. -/
lemma eHomWhiskerLeft_whiskerRight_eComp {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (X : C) {Y Y' : C} (g : Y ⟶ Y') (Z : C) :
    eHomWhiskerLeft SSet X g ▷ _ ≫ eComp SSet X Y' Z =
      _ ◁ eHomWhiskerRight SSet g Z ≫ eComp SSet X Y Z := by
  dsimp [eHomWhiskerLeft, eHomWhiskerRight]
  simp

variable {D C : Type u} [Category.{v} D] [SimplicialCategory D] [Category.{v} C]
  [SimplicialCategory C]

/-- Simplicial natural transformations. -/
structure SimplicialTransformation (F G : EnrichedFunctor SSet.{v} D C) where
  /-- The components. -/
  app (d : D) : F.obj d ⟶ G.obj d
  naturality (d d' : D) : F.map d d' ≫ eHomWhiskerLeft SSet (F.obj d) (app d') =
    G.map d d' ≫ eHomWhiskerRight SSet (app d) (G.obj d')

namespace SimplicialTransformation

variable {F G : EnrichedFunctor SSet.{v} D C} (τ : SimplicialTransformation F G)

/-- The category with two objects and a morphism between them. -/
abbrev I : Type := ULiftHom.{v} (Fin 2)

lemma I.subsingleton_hom (i j : I.{v}) : Subsingleton (i ⟶ j) :=
  ⟨fun _ _ ↦ ULift.down_injective
    (Subsingleton.elim (α := (show Fin 2 from i) ⟶ (show Fin 2 from j)) _ _)⟩

lemma I.le {i j : I.{v}} (f : i ⟶ j) : (show Fin 2 from i) ≤ (show Fin 2 from j) :=
  leOfHom (ULiftHom.down.map f)

variable (F G) in
/-- The objects of the simplicial functor `D × [1] ⥤ C`. -/
@[expose]
def cylinderObj : I.{v} → D → C
  | (0 : Fin 2), d => F.obj d
  | (1 : Fin 2), d => G.obj d

/-- The simplicial functor `D × [1] ⥤ C` on mapping simplicial sets. -/
@[expose]
noncomputable def cylinderMap (d d' : D) : ∀ {e e' : I.{v}}, (e ⟶ e') →
    ((d ⟶[SSet] d') ⟶ (cylinderObj F G e d ⟶[SSet] cylinderObj F G e' d'))
  | (0 : Fin 2), (0 : Fin 2), _ => F.map d d'
  | (0 : Fin 2), (1 : Fin 2), _ => F.map d d' ≫ eHomWhiskerLeft SSet (F.obj d) (τ.app d')
  | (1 : Fin 2), (1 : Fin 2), _ => G.map d d'
  | (1 : Fin 2), (0 : Fin 2), h => absurd (I.le h) (by decide)

lemma cylinderMap_id (d : D) : ∀ e : I.{v},
    eId SSet d ≫ τ.cylinderMap d d (𝟙 e) = eId SSet (cylinderObj F G e d)
  | (0 : Fin 2) => F.map_id d
  | (1 : Fin 2) => G.map_id d

private lemma comp_map_left (d d' d'' : D) :
    eComp SSet d d' d'' ≫ F.map d d'' ≫ eHomWhiskerLeft SSet (F.obj d) (τ.app d'') =
      (F.map d d' ⊗ₘ (F.map d' d'' ≫ eHomWhiskerLeft SSet (F.obj d') (τ.app d''))) ≫
        eComp SSet (F.obj d) (F.obj d') (G.obj d'') := by
  rw [F.map_comp_assoc, eComp_eHomWhiskerLeft, tensorHom_comp_whiskerLeft_assoc]

private lemma comp_map_right (d d' d'' : D) :
    eComp SSet d d' d'' ≫ F.map d d'' ≫ eHomWhiskerLeft SSet (F.obj d) (τ.app d'') =
      ((F.map d d' ≫ eHomWhiskerLeft SSet (F.obj d) (τ.app d')) ⊗ₘ G.map d' d'') ≫
        eComp SSet (F.obj d) (G.obj d') (G.obj d'') := by
  rw [comp_map_left, τ.naturality, ← tensorHom_comp_whiskerLeft_assoc,
    ← eHomWhiskerLeft_whiskerRight_eComp, tensorHom_comp_whiskerRight_assoc]

lemma cylinderMap_comp (d d' d'' : D) : ∀ {e e' e'' : I.{v}} (h : e ⟶ e') (h' : e' ⟶ e''),
    eComp SSet d d' d'' ≫ τ.cylinderMap d d'' (h ≫ h') =
      (τ.cylinderMap d d' h ⊗ₘ τ.cylinderMap d' d'' h') ≫ eComp SSet _ _ _
  | (0 : Fin 2), (0 : Fin 2), (0 : Fin 2), _, _ => F.map_comp d d' d''
  | (0 : Fin 2), (0 : Fin 2), (1 : Fin 2), _, _ => τ.comp_map_left d d' d''
  | (0 : Fin 2), (1 : Fin 2), (1 : Fin 2), _, _ => τ.comp_map_right d d' d''
  | (1 : Fin 2), (1 : Fin 2), (1 : Fin 2), _, _ => G.map_comp d d' d''
  | (1 : Fin 2), (0 : Fin 2), (0 : Fin 2), h, _ => absurd (I.le h) (by decide)
  | (1 : Fin 2), (0 : Fin 2), (1 : Fin 2), h, _ => absurd (I.le h) (by decide)
  | (0 : Fin 2), (1 : Fin 2), (0 : Fin 2), _, h => absurd (I.le h) (by decide)
  | (1 : Fin 2), (1 : Fin 2), (0 : Fin 2), _, h => absurd (I.le h) (by decide)

/-- The simplicial functor `D × [1] ⥤ C` given by a simplicial natural transformation. -/
@[expose, simps obj]
noncomputable def cylinder : EnrichedFunctor SSet.{v} (DiscreteProduct I.{v} D) C where
  obj X := cylinderObj F G X.base X.obj
  map X Y := { app n := ↾fun x ↦ (τ.cylinderMap X.obj Y.obj x.1).app n x.2
               naturality m n f := by
                ext x
                exact NatTrans.naturality_apply (τ.cylinderMap X.obj Y.obj x.1) f x.2 }
  map_id X := by
    ext n x
    exact congrArg (fun k ↦ k.app n x) (τ.cylinderMap_id X.obj X.base)
  map_comp X Y Z := by
    ext n x
    exact congrArg (fun k ↦ k.app n (x.1.2, x.2.2))
      (τ.cylinderMap_comp X.obj Y.obj Z.obj x.1.1 x.2.1)

/-- The simplices of the simplicial nerve of `D × [1]`. -/
private noncomputable def pairSimplex {n : SimplexCategoryᵒᵖ} (H : (SimplicialNerve D).obj n)
    (t : (Δ[1] : SSet.{max u v}).obj n) : (SimplicialNerve (DiscreteProduct I.{v} D)).obj n where
  obj a := ⟨stdSimplex.asOrderHom t a.as.down, H.obj a⟩
  map a b := { app m := ↾fun p ↦ (ULiftHom.up.map (homOfLE ((stdSimplex.asOrderHom t).monotone
                (Path.le (ComposableArrows.left p) : a.as ≤ b.as))), (H.map a b).app m p)
               naturality m m' f := by
                ext p
                refine Prod.ext ((I.subsingleton_hom _ _).elim _ _) ?_
                exact NatTrans.naturality_apply (H.map a b) f p }
  map_id a := by
    ext m x
    refine Prod.ext ((I.subsingleton_hom _ _).elim _ _) ?_
    exact congrArg (fun k ↦ k.app m x) (H.map_id a)
  map_comp a b c := by
    ext m x
    refine Prod.ext ((I.subsingleton_hom _ _).elim _ _) ?_
    exact congrArg (fun k ↦ k.app m x) (H.map_comp a b c)

variable (D) in
/-- The comparison of the product of the simplicial nerve of `D` with `Δ[1]` with the simplicial
nerve of `D × [1]`. -/
private noncomputable def pair :
    SimplicialNerve D ⊗ Δ[1] ⟶ SimplicialNerve (DiscreteProduct I.{v} D) where
  app _ := ↾fun x ↦ pairSimplex x.1 x.2
  naturality _ _ _ := rfl

/-- The homotopy given by a simplicial natural transformation. -/
noncomputable def homotopy : SimplicialNerve D ⊗ Δ[1] ⟶ SimplicialNerve C :=
  pair D ≫ simplicialNerveMap τ.cylinder

lemma ι₀_homotopy : ι₀ ≫ τ.homotopy = simplicialNerveMap F := by
  ext _ H
  refine (simplicialNerveMap_app _ _ _).trans (Eq.trans ?_ (simplicialNerveMap_app _ _ _).symm)
  rfl

lemma ι₁_homotopy : ι₁ ≫ τ.homotopy = simplicialNerveMap G := by
  ext _ H
  refine (simplicialNerveMap_app _ _ _).trans (Eq.trans ?_ (simplicialNerveMap_app _ _ _).symm)
  rfl

/-- The value of the homotopy on an object is the edge given by the component. -/
lemma homotopy_edge (d : D) :
    SSet.yonedaEquiv (lift (const ((vertexEquiv D).symm d)) (𝟙 Δ[1]) ≫ τ.homotopy) =
      (edgeMk (τ.app d)).edge := by
  let H : (SimplicialNerve D) _⦋1⦌ := ofFunctor
    ((Monotone.functor (f := (ULift.down : ULift.{v} (Fin 2) → _)) fun _ _ h ↦ h) ⋙
      (nerve D).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (nerveEquiv.symm d))
  have hT : SSet.yonedaEquiv (lift (const ((vertexEquiv D).symm d)) (𝟙 Δ[1]) ≫ τ.homotopy) =
      EnrichedFunctor.comp SSet (pairSimplex H (SSet.yonedaEquiv (𝟙 Δ[1]))) τ.cylinder := by
    refine .trans (simplicialNerveMap_app _ _ _) ?_
    refine congrArg (fun H' : (SimplicialNerve D) _⦋1⦌ ↦
      EnrichedFunctor.comp SSet (pairSimplex H' (SSet.yonedaEquiv (𝟙 Δ[1]))) τ.cylinder) ?_
    refine Eq.trans ?_ (fromNerve_app_apply D _ _)
    refine Eq.trans ?_ (NatTrans.naturality_apply (fromNerve D) _ _).symm
    exact congrArg ((SimplicialNerve D).map _) (vertexEquiv_symm_apply D d)
  rw [hT]
  refine (eq_edgeMk_edge _).trans ?_
  change (edgeMk (x := F.obj d) (y := G.obj d) _).edge = _
  refine congrArg (fun f ↦ (edgeMk f).edge) ((homEquiv' _ _).injective ?_)
  refine (homEquiv'_toFunctor_map _ _).trans ?_
  have h : eId SSet d ≫ F.map d d ≫ eHomWhiskerLeft SSet (F.obj d) (τ.app d) =
      eHomEquiv SSet (τ.app d) := by
    rw [F.map_id_assoc, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange_assoc, ← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc]
    exact (congrArg (_ ≫ ·) (e_id_comp SSet _ _)).trans (Category.comp_id _)
  rw [← eHomEquiv_id] at h
  exact congrArg (SSet.unitHomEquiv _) h

variable {B : Type (max u v)} [SmallCategory B] (π : C ⥤ B) [IsLocallyConstant π]

/-- Postcomposition on vertices. -/
private lemma homEquiv'_symm_whiskerLeft {X Y Z : C} (g : Y ⟶ Z) (x : (X ⟶[SSet] Y) _⦋0⦌) :
    (homEquiv' X Z).symm ((eHomWhiskerLeft SSet X g).app _ x) = (homEquiv' X Y).symm x ≫ g := by
  rw [Equiv.symm_apply_eq, homEquiv'_comp, Equiv.apply_symm_apply]
  rfl

private lemma eqToHom_id_eqToHom {B : Type w} [SmallCategory B] {x y z : B} (h : x = y)
    (h' : y = z) :
    eqToHom h ≫ 𝟙 y ≫ eqToHom h' = eqToHom (h.trans h') := by
  simp

section

variable {b b' : B} (β : b ⟶ b') (hF₀ : ∀ d, π.obj (F.obj d) = b)
    (hG₀ : ∀ d, π.obj (G.obj d) = b')

include hF₀ hG₀ in
omit [IsLocallyConstant π] in
private lemma obj_cylinderObj (d : D) : ∀ e : I.{v},
    π.obj (cylinderObj F G e d) = (ComposableArrows.mk₁ β).obj e
  | (0 : Fin 2) => hF₀ d
  | (1 : Fin 2) => hG₀ d

variable (hF : ∀ (d d' : D) (y : (d ⟶[SSet] d') _⦋0⦌), π.map ((homEquiv' _ _).symm
      ((F.map d d').app _ y)) = eqToHom ((hF₀ d).trans (hF₀ d').symm))
    (hG : ∀ (d d' : D) (y : (d ⟶[SSet] d') _⦋0⦌), π.map ((homEquiv' _ _).symm
      ((G.map d d').app _ y)) = eqToHom ((hG₀ d).trans (hG₀ d').symm))
    (hτ : ∀ d, π.map (τ.app d) = eqToHom (hF₀ d) ≫ β ≫ eqToHom (hG₀ d).symm)

include hF hG hτ in
omit [IsLocallyConstant π] in
private lemma map_cylinderMap (d d' : D) (y : (d ⟶[SSet] d') _⦋0⦌) : ∀ {e e' : I.{v}} (h : e ⟶ e'),
    π.map ((homEquiv' _ _).symm ((τ.cylinderMap d d' h).app _ y)) =
      eqToHom (obj_cylinderObj π β hF₀ hG₀ d e) ≫
        (ComposableArrows.mk₁ β).map (homOfLE (I.le h)) ≫
          eqToHom (obj_cylinderObj π β hF₀ hG₀ d' e').symm
  | (0 : Fin 2), (0 : Fin 2), _ => (hF d d' y).trans (by
      refine .trans ?_ (congrArg (fun k ↦ _ ≫ k ≫ _)
        ((ComposableArrows.mk₁ β).map_id (0 : Fin 2))).symm
      exact (eqToHom_id_eqToHom (obj_cylinderObj π β hF₀ hG₀ d (0 : Fin 2)) _).symm)
  | (1 : Fin 2), (1 : Fin 2), _ => (hG d d' y).trans (by
      refine .trans ?_ (congrArg (fun k ↦ _ ≫ k ≫ _)
        ((ComposableArrows.mk₁ β).map_id (1 : Fin 2))).symm
      exact (eqToHom_id_eqToHom (obj_cylinderObj π β hF₀ hG₀ d (1 : Fin 2)) _).symm)
  | (0 : Fin 2), (1 : Fin 2), _ => by
      refine (congrArg π.map (homEquiv'_symm_whiskerLeft _ _)).trans ?_
      refine (π.map_comp _ _).trans ?_
      refine (congrArg₂ (· ≫ ·) (hF d d' y) (hτ d')).trans ?_
      exact eqToHom_trans_assoc _ _ _
  | (1 : Fin 2), (0 : Fin 2), h => absurd (I.le h) (by decide)

include hF hG hτ in
/-- If the functors lie over the identities of `b` and `b'` and the components lie over a
morphism `β`, then the homotopy lies over the edge given by `β`. -/
lemma homotopy_projection :
    τ.homotopy ≫ projection π = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk β).edge := by
  ext n ⟨H, t⟩
  refine (congrArg ((projection π).app n)
    (simplicialNerveMap_app τ.cylinder n (pairSimplex H t))).trans ?_
  refine Functor.ext (fun i ↦ obj_cylinderObj π β hF₀ hG₀ _ _) fun i j f ↦ ?_
  refine .trans (congrArg π.map ((Equiv.eq_symm_apply _).2 (homEquiv'_toFunctor_map _ _))) ?_
  exact map_cylinderMap τ π β hF₀ hG₀ hF hG hτ _ _ _ _

end

end SimplicialTransformation

end CategoryTheory.SimplicialNerve

end
