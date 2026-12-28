/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
import TauCeti.AlgebraicTopology.SimplicialNerve.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Slice.ConeBoundary

/-!
# Universal arrows of simplicial functors

Let `Φ : D ⟶ C` be a simplicial functor between locally Kan simplicial categories, `X` an object of
`C` and `m : X ⟶ Φ S` a morphism. If for every object `Y` of `D` the map
`Hom(S, Y) ⟶ Hom(Φ S, Φ Y) ⟶ Hom(X, Φ Y)` is a trivial fibration, then `m` is a universal arrow
from `X` to the functor `N(Φ) : N(D) ⟶ N(C)` of simplicial nerves: it gives an initial vertex of the
comma simplicial set of `N(Φ)` under `X`. This is a criterion for the existence of a left adjoint of
`N(Φ)`.

For the proof, let `M` be the simplicial copresheaf `Y ↦ Hom(X, Φ Y)` on `D`. Its elements map to
the comma simplicial set by a trivial fibration. By assumption, `m` gives a pointwise trivial
fibration from the copresheaf corepresented by `S` to `M`, and the elements of the former have an
initial vertex.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.commaCopresheaf Φ X`: the copresheaf `Y ↦ Hom(X, Φ Y)`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.rlp_toComma`.
* `CategoryTheory.SimplicialNerve.exists_isInitialVertex_comma`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.2.4.2 and Corollary 5.2.4.5.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SimplicialNerve MorphismProperty

universe v u

namespace CategoryTheory

open SSet

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (Φ : EnrichedFunctor SSet.{v} D C) (X : C)

namespace SimplicialCopresheaf

/-- The simplicial copresheaf `Y ↦ Hom(X, Φ Y)`. -/
@[expose, simps]
noncomputable def commaCopresheaf : SimplicialCopresheaf D where
  obj Y := X ⟶[SSet] Φ.obj Y
  act Y Z := _ ◁ Φ.map Y Z ≫ eComp SSet X (Φ.obj Y) (Φ.obj Z)
  act_id Y := by
    rw [← whiskerLeft_comp_assoc, Φ.map_id, e_comp_id]
  act_comp Y Z W := by
    rw [comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc,
      ← associator_inv_naturality_middle_assoc, ← associator_inv_naturality_right_assoc, e_assoc,
      ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Φ.map_comp,
      tensorHom_def, Category.assoc]

private lemma leftUnitor_hom_comp {Y : C} (K : SSet.{v}) (f : K ⟶ (X ⟶[SSet] Y)) :
    (λ_ K).hom ≫ f = (eId SSet X ⊗ₘ f) ≫ eComp SSet X X Y := by
  rw [← cancel_epi (λ_ K).inv, Iso.inv_hom_id_assoc, tensorHom_def', Category.assoc,
    ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

open Collage WithCone in
/-- The simplicial functor from the collage of `Hom(X, Φ -)` to `C` that is `Φ` on `D` and sends the
cone point to `X`. -/
noncomputable def commaDesc : EnrichedFunctor SSet.{v} (Collage (commaCopresheaf Φ X)) C where
  obj
    | cone => X
    | of Y => Φ.obj Y
  map
    | cone, cone => eId SSet X
    | cone, of Y => 𝟙 (X ⟶[SSet] Φ.obj Y)
    | of Y, cone => { app _ := ↾fun x ↦ x.elim, naturality _ _ _ := by ext x; exact x.elim }
    | of Y, of Z => Φ.map Y Z
  map_id
    | cone => Category.id_comp _
    | of Y => Φ.map_id Y
  map_comp
    | cone, cone, cone => by exact leftUnitor_hom_comp X _ _
    | cone, cone, of Y => by exact leftUnitor_hom_comp X _ _
    | cone, of _, cone => by ext n x; exact x.2.elim
    | cone, of Y, of Z => by ext n x; rfl
    | of _, cone, _ => by ext n x; exact x.1.elim
    | of _, of _, cone => by ext n x; exact x.2.elim
    | of X, of Y, of Z => Φ.map_comp X Y Z

lemma collageι_comp_commaDesc :
    (commaCopresheaf Φ X).collageι.comp SSet (commaDesc Φ X) = Φ := (rfl)

private lemma coneMap_comp_commaDesc : 𝟙 _ ≫ (commaCopresheaf Φ X).coneMap ≫
    simplicialNerveMap (commaDesc Φ X) = SSet.const ((vertexEquiv C).symm X) := by
  rw [Category.id_comp, coneMap_eq, SSet.yonedaEquiv_symm_comp,
    simplicialNerveMap_app_vertexEquiv_symm, ← SSet.yonedaEquiv_const ((vertexEquiv C).symm _),
    Equiv.symm_apply_apply]
  rfl

/-- The comparison of the elements of `Hom(X, Φ -)` with the comma simplicial set of the functor
of simplicial nerves. -/
noncomputable def toComma : (commaCopresheaf Φ X).elements ⟶
    comma (simplicialNerveMap Φ) ((vertexEquiv C).symm X) :=
  (comma.isPullback _ _).lift (commaCopresheaf Φ X).elementsπ
    ((commaCopresheaf Φ X).elementsι ≫ coslice.map (𝟙 _) _ (coneMap_comp_commaDesc Φ X)) (by
      rw [Category.assoc, coslice.map_π, (commaCopresheaf Φ X).isPullback_elements.w_assoc,
        ← simplicialNerveMap_comp, collageι_comp_commaDesc])

lemma toComma_π : toComma Φ X ≫ comma.π _ _ = (commaCopresheaf Φ X).elementsπ :=
  IsPullback.lift_fst _ _ _ _

private lemma toComma_toCoslice : toComma Φ X ≫ comma.toCoslice _ _ =
    (commaCopresheaf Φ X).elementsι ≫ coslice.map (𝟙 _) _ (coneMap_comp_commaDesc Φ X) :=
  IsPullback.lift_snd _ _ _ _

private lemma hasLiftingProperty_toComma (n : ℕ) : HasLiftingProperty ∂Δ[n].ι (toComma Φ X) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let t := b ≫ comma.π _ _
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := coslice.exists_lift_boundary_of_endpoints
    (t ≫ simplicialNerveMap (commaCopresheaf Φ X).collageι) (fun m τ β hτ h₀ h₁ ↦ by
      refine exists_lift_boundary_of_endpoints _ hτ ?_
      rw [h₀, h₁, coneMap_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        NatTrans.comp_app_apply, vertexEquiv_simplicialNerveMap_app]
      exact (monomorphisms SSet).rlp.id_mem _) (coneMap_comp_commaDesc Φ X)
      (a ≫ (commaCopresheaf Φ X).elementsι) (b ≫ comma.toCoslice _ _)
      (by rw [Category.assoc, (commaCopresheaf Φ X).isPullback_elements.w, ← toComma_π,
        Category.assoc, sq.w_assoc, Category.assoc])
      (by
        rw [Category.assoc, Category.assoc, ← simplicialNerveMap_comp, collageι_comp_commaDesc,
          ← (comma.isPullback _ _).w]
        exact (Category.assoc _ _ _).symm)
      (by rw [Category.assoc, ← toComma_toCoslice, sq.w_assoc])
  refine ⟨⟨⟨(commaCopresheaf Φ X).isPullback_elements.lift l t hl₂, ?_, ?_⟩⟩⟩
  · refine (commaCopresheaf Φ X).isPullback_elements.hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, hl₁]
    · rw [Category.assoc, IsPullback.lift_snd, ← toComma_π, sq.w_assoc]
  · refine (comma.isPullback _ _).hom_ext ?_ ?_
    · rw [Category.assoc, toComma_π, IsPullback.lift_snd]
    · rw [Category.assoc, toComma_toCoslice, IsPullback.lift_fst_assoc, hl₃]

/-- The comparison map between the elements of `Hom(X, Φ -)` and the comma simplicial set is a
trivial fibration. -/
theorem rlp_toComma : (monomorphisms SSet.{max u v}).rlp (toComma Φ X) := by
  rw [SSet.rlp_monomorphisms]
  rintro A B i ⟨n⟩
  exact hasLiftingProperty_toComma _ _ n

variable {X} {S : D}

/-- The morphism of copresheaves from `Hom(S, -)` to `Hom(X, Φ -)` given by a morphism
`m : X ⟶ Φ S`. -/
@[expose, simps]
noncomputable def commaCopresheafMap (m : X ⟶ Φ.obj S) :
    Hom (corepresentable S) (commaCopresheaf Φ X) where
  app Y := Φ.map S Y ≫ eHomWhiskerRight SSet m (Φ.obj Y)
  naturality Y Z := by
    change eComp SSet S Y Z ≫ Φ.map S Z ≫ eHomWhiskerRight SSet m (Φ.obj Z) =
      (Φ.map S Y ≫ eHomWhiskerRight SSet m (Φ.obj Y)) ▷ (Y ⟶[SSet] Z) ≫
        (X ⟶[SSet] Φ.obj Y) ◁ Φ.map Y Z ≫ eComp SSet X (Φ.obj Y) (Φ.obj Z)
    rw [Φ.map_comp_assoc, eComp_eHomWhiskerRight, tensorHom_def, comp_whiskerRight, Category.assoc,
      Category.assoc, whisker_exchange_assoc]

end SimplicialCopresheaf

open SimplicialCopresheaf

/-- **Universal arrows of simplicial functors.** Let `m : X ⟶ Φ S` be a morphism such that the maps
`Hom(S, Y) ⟶ Hom(X, Φ Y)` are trivial fibrations. Then the comma simplicial set of the functor
`N(Φ)` of simplicial nerves under `X` has an initial vertex over `S`. -/
theorem SimplicialNerve.exists_isInitialVertex_comma [∀ Y Z : D, SSet.KanComplex (Y ⟶[SSet] Z)]
    {X : C} {S : D} (m : X ⟶ Φ.obj S) (h : ∀ Y, (monomorphisms SSet).rlp
      (Φ.map S Y ≫ eHomWhiskerRight SSet m (Φ.obj Y))) :
    ∃ z : (comma (simplicialNerveMap Φ) ((vertexEquiv C).symm X)) _⦋0⦌,
      IsInitialVertex z ∧ (comma.π _ _).app _ z = (vertexEquiv D).symm S := by
  let φ := commaCopresheafMap Φ m
  have hz := isInitialVertex_elementsVertex_idHom S
  refine ⟨(toComma Φ X).app _ (φ.elementsMap.app _ (elementsVertex (Collage.idHom S))), ?_, ?_⟩
  · rw [isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_toComma Φ X),
      isInitialVertex_app_iff_of_rlp_monomorphisms (φ.rlp_elementsMap h)]
    exact hz
  · rw [← NatTrans.comp_app_apply, toComma_π, ← NatTrans.comp_app_apply, φ.elementsMap_π,
      elementsπ_app_elementsVertex]

end CategoryTheory
