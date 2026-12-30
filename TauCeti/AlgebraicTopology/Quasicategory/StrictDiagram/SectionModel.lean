/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.CoherentSections
public import TauCeti.AlgebraicTopology.SimplicialNerve.CographHomotopy
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Strict models of homotopy coherent diagrams

Let `s : N(I) ⟶ N(C)` be a homotopy coherent diagram in a locally Kan simplicial category, let `M`
be a simplicial copresheaf on `C` with values in quasicategories, and let `E : I ⥤ L` be a functor
of ordinary categories. The sections over `s` of the coherent points of `X ↦ Fun(Δ[k], M X)^≃` on
the undercategory of `l`, for varying `k`, form a simplicial set which depends strictly functorially
on `l`. If `E` is fully faithful, evaluation at the identity of `E i` is a trivial Kan fibration to
the value of `M` at the object `s i`, so that this functor is a strict model for `M ∘ s`.

The model carries a tautological natural transformation to `s`, given by coherent points of the
copresheaves `X ↦ Fun(S l, M X)^≃`, where `S` is the model.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.sectionModel M E s : L ⥤ SSet`: the strict model.
* `CategoryTheory.SimplicialCopresheaf.sectionModel.eval`: evaluation at a morphism `l ⟶ E i`.
* `CategoryTheory.SimplicialCopresheaf.cotensorDiagram M S`: the diagram of the copresheaves
  `X ↦ Fun(S l, M X)^≃`.
* `CategoryTheory.SimplicialCopresheaf.sectionModel.coneSection`: the tautological section.

## Main results

* `CategoryTheory.SimplicialCopresheaf.sectionModel.rlp_eval`: evaluation at the identity of `E i`
  is a trivial Kan fibration.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.4.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial Opposite SSet SimplicialNerve MorphismProperty

universe v u

namespace CategoryTheory.SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (M : SimplicialCopresheaf C)
  [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] {I : Type (max u v)} [SmallCategory I]
  {L : Type u} [Category.{v} L] (E : I ⥤ L) (s : nerve I ⟶ SimplicialNerve C)
  [∀ K l, Small.{v} (CoherentSections M E s K l)]

/-- The simplicial set of sections over the undercategory of `l`. -/
@[expose]
noncomputable def sectionModelObj (l : L) : SSet.{v} where
  obj k := Shrink.{v} (CoherentSections M E s (SSet.stdSimplex.obj k.unop) l)
  map θ := ↾fun a ↦ equivShrink _
    (((equivShrink _).symm a).restrict (SSet.stdSimplex.map θ.unop))
  map_id k := ConcreteCategory.hom_ext _ _ fun a ↦ by
    refine (Equiv.eq_symm_apply _).1 ((congrArg (fun f ↦
      CoherentSections.restrict f ((equivShrink _).symm a)) ?_).trans
        (CoherentSections.restrict_id _))
    exact SSet.stdSimplex.map_id k.unop
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun a ↦ by
    refine congrArg (equivShrink _) ?_
    refine .trans ?_ (congrArg (CoherentSections.restrict _) ((equivShrink _).symm_apply_apply
      (((equivShrink _).symm a).restrict (SSet.stdSimplex.map θ.unop)))).symm
    refine .trans ?_ (CoherentSections.restrict_restrict _ _ _).symm
    exact congrArg (fun f ↦ CoherentSections.restrict f ((equivShrink _).symm a))
      (SSet.stdSimplex.map_comp θ'.unop θ.unop)

/-- The strict model: the simplicial sets of sections over undercategories. -/
@[expose]
noncomputable def sectionModel : L ⥤ SSet.{v} where
  obj := sectionModelObj M E s
  map f :=
    { app k := ↾fun a ↦ equivShrink _ (((equivShrink _).symm a).map f)
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun a ↦ by
        refine congrArg (equivShrink _) ?_
        refine (congrArg (CoherentSections.map f) ((equivShrink _).symm_apply_apply _)).trans
          (.trans ?_ (congrArg (CoherentSections.restrict _)
            ((equivShrink _).symm_apply_apply _)).symm)
        exact (CoherentSections.map_restrict _ _ _).symm }
  map_id l := NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun a ↦
    (Equiv.eq_symm_apply _).1 (CoherentSections.map_id _))
  map_comp f g := NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun a ↦ by
    refine congrArg (equivShrink _) ((CoherentSections.map_comp f g _).trans ?_)
    exact (congrArg (CoherentSections.map g) ((equivShrink _).symm_apply_apply _)).symm)

omit [∀ K l, Small.{v} (CoherentSections M E s K l)] in
/-- The diagram of the copresheaves `X ↦ Fun(S l, M X)^≃`. -/
@[expose, simps]
def cotensorDiagram (S : L ⥤ SSet.{v}) : CopresheafDiagram L C where
  obj l := M.cotensor (S.obj l)
  map f := M.cotensorMap (S.map f)
  map_id l X := by rw [S.map_id, cotensorMap_id_app]
  map_comp f g X := by rw [S.map_comp, cotensorMap_comp_app]

namespace sectionModel

variable {M E s} {l l' : L}

/-- The simplices of the strict model are sections. -/
noncomputable def simplexEquiv (k : SimplexCategoryᵒᵖ) :
    ((sectionModel M E s).obj l).obj k ≃ CoherentSections M E s (SSet.stdSimplex.obj k.unop) l :=
  (equivShrink _).symm

lemma simplexEquiv_map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (a : ((sectionModel M E s).obj l).obj k) :
    simplexEquiv k' (((sectionModel M E s).obj l).map θ a) =
      (simplexEquiv k a).restrict (SSet.stdSimplex.map θ.unop) :=
  (equivShrink _).symm_apply_apply _

lemma simplexEquiv_map_app (f : l ⟶ l') {k : SimplexCategoryᵒᵖ}
    (a : ((sectionModel M E s).obj l).obj k) :
    simplexEquiv k (((sectionModel M E s).map f).app k a) = (simplexEquiv k a).map f :=
  (equivShrink _).symm_apply_apply _

/-- The map to the strict model given by a section. -/
noncomputable def ofSections {A : SSet.{v}} (a : CoherentSections M E s A l) :
    A ⟶ (sectionModel M E s).obj l where
  app k := ↾fun x ↦ (simplexEquiv k).symm (a.restrict (ofSimplex x))
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine (Equiv.symm_apply_eq _).2 ?_
    refine .trans ?_ (simplexEquiv_map θ _).symm
    refine .trans ?_ (congrArg (CoherentSections.restrict _)
      ((simplexEquiv k).apply_symm_apply _)).symm
    rw [CoherentSections.restrict_restrict]
    exact congrArg (a.restrict ·) (SSet.yonedaEquiv_symm_map θ.unop x)

@[simp]
lemma simplexEquiv_ofSections_app {A : SSet.{v}} (a : CoherentSections M E s A l)
    {k : SimplexCategoryᵒᵖ} (x : A.obj k) :
    simplexEquiv k ((ofSections a).app k x) = a.restrict (ofSimplex x) :=
  (simplexEquiv k).apply_symm_apply _

private lemma simplexEquiv_app_map {A : SSet.{v}} (g : A ⟶ (sectionModel M E s).obj l)
    {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : A.obj k) :
    (simplexEquiv k (g.app k x)).restrict (SSet.stdSimplex.map θ.unop) =
      simplexEquiv k' (g.app k' (A.map θ x)) :=
  (simplexEquiv_map θ (g.app k x)).symm.trans
    (congrArg (simplexEquiv k') (NatTrans.naturality_apply g θ x).symm)

/-- The section given by a map to the strict model. -/
noncomputable def toSections (hM : ∀ X, (M.obj X).Quasicategory) {A : SSet.{v}}
    (g : A ⟶ (sectionModel M E s).obj l) : CoherentSections M E s A l :=
  .glue hM (fun k x ↦ simplexEquiv k (g.app k x)) (simplexEquiv_app_map g)

lemma toSections_restrict (hM : ∀ X, (M.obj X).Quasicategory) {A : SSet.{v}}
    (g : A ⟶ (sectionModel M E s).obj l) {k : SimplexCategoryᵒᵖ} (x : A.obj k) :
    (toSections hM g).restrict (ofSimplex x) = simplexEquiv k (g.app k x) :=
  CoherentSections.glue_restrict hM _ (simplexEquiv_app_map g) x

@[simp]
lemma ofSections_toSections (hM : ∀ X, (M.obj X).Quasicategory) {A : SSet.{v}}
    (g : A ⟶ (sectionModel M E s).obj l) : ofSections (toSections hM g) = g :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    (Equiv.symm_apply_eq _).2 (toSections_restrict hM g x))

/-- Evaluation of the strict model at a morphism `f : l ⟶ E i`. -/
noncomputable def eval {i : I} (f : l ⟶ E.obj i) :
    (sectionModel M E s).obj l ⟶ M.obj (diagramObj s i) where
  app k := ↾fun a ↦ SSet.yonedaEquiv ((simplexEquiv k a).eval f)
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun a ↦ by
    refine (congrArg SSet.yonedaEquiv ((congrArg (CoherentSections.eval · f)
      (simplexEquiv_map θ a)).trans (CoherentSections.eval_restrict _ _ f))).trans ?_
    exact (SSet.yonedaEquiv_naturality θ.unop _).symm

lemma ofSections_comp_eval {A : SSet.{v}} (a : CoherentSections M E s A l) {i : I}
    (f : l ⟶ E.obj i) : ofSections a ≫ eval f = a.eval f :=
  NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    have h : (ofSimplex x).app k (stdSimplex.top k) = x := A.map_id_apply k x
    exact (congrArg SSet.yonedaEquiv ((congrArg (CoherentSections.eval · f)
      (simplexEquiv_ofSections_app a x)).trans (CoherentSections.eval_restrict _ _ f))).trans
        (congrArg ((a.eval f).app k) h))

lemma map_comp_eval (g : l ⟶ l') {i : I} (f : l' ⟶ E.obj i) :
    (sectionModel M E s).map g ≫ eval f = eval (g ≫ f) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦
    congrArg SSet.yonedaEquiv ((congrArg (CoherentSections.eval · f)
      (simplexEquiv_map_app g a)).trans (CoherentSections.eval_map _ _ f)))

/-- **The strict model computes the values of the diagram.** If `E` is fully faithful, evaluation at
the identity of `E i` is a trivial Kan fibration. -/
theorem rlp_eval (hM : ∀ X, (M.obj X).Quasicategory) [E.Full] [E.Faithful] (i : I) :
    (monomorphisms SSet.{v}).rlp (eval (M := M) (s := s) (𝟙 (E.obj i))) := by
  intro A B j (hj : Mono j)
  refine ⟨fun {g ψ} sq ↦ ?_⟩
  obtain ⟨b, hb, hb'⟩ := (toSections hM g).exists_extension hM j ψ (by
    rw [← ofSections_comp_eval, ofSections_toSections, sq.w])
  refine ⟨⟨⟨ofSections b, ?_, (ofSections_comp_eval b _).trans hb'⟩⟩⟩
  rw [← ofSections_toSections hM g, ← hb]
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (simplexEquiv k).symm ?_)
  exact .trans (congrArg (b.restrict ·) (SSet.yonedaEquiv_symm_comp x j).symm)
    (CoherentSections.restrict_restrict _ _ _).symm

/-- The tautological section of coherent points of `X ↦ Fun(S l, M X)^≃`, where `S` is the strict
model. -/
@[expose]
noncomputable def coneSection (hM : ∀ X, (M.obj X).Quasicategory) :
    (cotensorDiagram M (sectionModel M E s)).ConeSection E s where
  app l := (toSections hM (𝟙 ((sectionModel M E s).obj l))).hom
  app_π l := (toSections hM (𝟙 ((sectionModel M E s).obj l))).hom_π
  naturality {l l'} f := by
    refine congrArg CoherentSections.hom (?_ : (toSections hM (𝟙 _)).map f =
      (toSections hM (𝟙 _)).restrict ((sectionModel M E s).map f))
    refine CoherentSections.ext_of_restrict fun k x ↦ ?_
    rw [CoherentSections.map_restrict, toSections_restrict, CoherentSections.restrict_restrict,
      SSet.yonedaEquiv_symm_comp, toSections_restrict]
    exact (simplexEquiv_map_app f x).symm

end sectionModel

end CategoryTheory.SimplicialCopresheaf
