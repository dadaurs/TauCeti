/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.Comparison
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.SimplicialNerve.HomotopicMorphisms
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.VertexValue

/-!
# Equivalences with strict models

Let `M` be a simplicial copresheaf on `C` with values in quasicategories, and let
`s : N(I) ⟶ N(C)` be a homotopy coherent diagram. A section over `s` of the coherent points of
`X ↦ Fun(S l, M X)^≃` determines a natural transformation from the diagram `S` to the strict model
of `s`. If the values `S (E i) ⟶ M (s i)` of the section are equivalences, then the natural
transformation consists of equivalences.

We also define the restriction of such sections to subcategories of the index category, and show
that `M` sends equivalences in `N(C)` to equivalences.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.restrictSection`: the restriction of sections.

## Main results

* `CategoryTheory.SimplicialCopresheaf.isCategoricalEquivalence_toFunctor_map`
* `CategoryTheory.CopresheafDiagram.ConeSection.isCategoricalEquivalence_toSectionModel_app`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.4.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial Opposite SSet SimplicialNerve SimplicialCategory HomotopyCategory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {M : SimplicialCopresheaf C}
  [∀ X Y : C, KanComplex (X ⟶[SSet] Y)]

namespace SimplicialCopresheaf

section map

variable [∀ X, Quasicategory (M.obj X)]

omit [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] [∀ X, Quasicategory (M.obj X)] in
private lemma curry_act_app (X Y : C) (f : X ⟶ Y) :
    (MonoidalClosed.curry (M.act X Y)).app (op ⦋0⦌) (homEquiv' X Y f) =
      (ihomObj₀Equiv _ _).symm (M.toFunctor.map f) := by
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext y
  refine .trans ?_ (ihomObj₀Equiv_symm_app (M.toFunctor.map f) a y).symm
  exact congrArg (fun z ↦ (M.act X Y).app c (y, z))
    (NatTrans.naturality_apply (eHomEquiv SSet f) a PUnit.unit).symm

/-- Homotopic morphisms act by equivalent functors. -/
lemma equivalentFunctors_toFunctor_map {X Y : C} {f g : X ⟶ Y}
    (h : homMk (edgeMk f) = homMk (edgeMk g)) :
    EquivalentFunctors (M.toFunctor.map f) (M.toFunctor.map g) := by
  obtain ⟨e⟩ := homMk_edgeMk_eq_iff.1 h
  refine (EquivalentFunctors.iff_exists_edge (Y := M.obj Y)).2
    ⟨(e.map (MonoidalClosed.curry (M.act X Y))).ofEq (curry_act_app _ _ _)
      (curry_act_app _ _ _), ?_⟩
  exact (Edge.isEquivalence_ofEq_iff _ _).2 ((Edge.isEquivalence_of_kanComplex e).map _)

/-- **Equivalences act by equivalences.** -/
theorem isCategoricalEquivalence_toFunctor_map {X Y : C} {g : X ⟶ Y}
    (hg : (edgeMk g).IsEquivalence) :
    QCat.IsCategoricalEquivalence (X := ⟨M.obj X, inferInstance⟩) (Y := ⟨M.obj Y, inferInstance⟩)
      (ObjectProperty.homMk (M.toFunctor.map g)) := by
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hg
  obtain ⟨k, hk⟩ : ∃ k : Y ⟶ X, homMk (edgeMk k) = inv (homMk (edgeMk g)) := by
    obtain ⟨e, he⟩ := homMk_surjective (inv (homMk (edgeMk g)))
    obtain ⟨h, rfl⟩ := edgeMk_surjective e
    exact ⟨h, he⟩
  have h₁ : homMk (edgeMk (g ≫ k)) = homMk (edgeMk (𝟙 X)) := by
    rw [← homMk_edgeMk_comp, hk, IsIso.hom_inv_id, homMk_edgeMk_id]
  have h₂ : homMk (edgeMk (k ≫ g)) = homMk (edgeMk (𝟙 Y)) := by
    rw [← homMk_edgeMk_comp, hk, IsIso.inv_hom_id, homMk_edgeMk_id]
  have h₃ := equivalentFunctors_toFunctor_map (M := M) h₁
  have h₄ := equivalentFunctors_toFunctor_map (M := M) h₂
  rw [Functor.map_comp, Functor.map_id] at h₃ h₄
  obtain ⟨e₁, he₁⟩ := (EquivalentFunctors.iff_exists_edge (Y := M.obj X)).1 h₃
  obtain ⟨e₂, he₂⟩ := (EquivalentFunctors.iff_exists_edge (Y := M.obj Y)).1 h₄
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp
    (X := ⟨M.obj X, inferInstance⟩) (Y := ⟨M.obj Y, inferInstance⟩)
      (ObjectProperty.homMk (M.toFunctor.map k)) he₁ he₂

end map

/-- The value of a coherent point of `X ↦ Fun(A, M X)^≃` over a vertex, as a map with varying
target. -/
@[expose]
def pointValue {A : SSet.{v}} (p : (points (M.cotensor A)) _⦋0⦌) : Σ X : C, A ⟶ M.obj X :=
  ⟨p.1.obj ⟨⟨0⟩⟩, CoherentPoint.value (F := p.1) p.2⟩

/-- A map with varying target is an equivalence. -/
@[expose]
def IsEquivalenceValue {A : SSet.{v}} [Quasicategory A] [∀ X, Quasicategory (M.obj X)]
    (p : Σ X : C, A ⟶ M.obj X) : Prop :=
  QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨M.obj p.1, inferInstance⟩)
    (ObjectProperty.homMk p.2)

lemma pointValue_pointsVertex {A : SSet.{v}} (X : C) (x : ((M.cotensor A).obj X) _⦋0⦌) :
    pointValue (pointsVertex X x) = ⟨X, ihomObj₀Equiv _ _ x.val⟩ :=
  congrArg (Sigma.mk X) ((CoherentPoint.value_eq _).trans (congrArg (fun y : ((M.cotensor A).obj X)
    _⦋0⦌ ↦ ihomObj₀Equiv _ _ y.val) (CoherentPoint.vertex_ofVertex (M := M.cotensor A)
      (F := SimplicialThickening.ofFunctor ((Functor.const (ULift.{v} (Fin 1))).obj X)) x)))

/-- The values of equivalent coherent points are equivalences simultaneously. -/
theorem isEquivalenceValue_of_isEquivalence {A : SSet.{v}} [Quasicategory A]
    [∀ X, Quasicategory (M.obj X)] {p q : (points (M.cotensor A)) _⦋0⦌} {e : Edge p q}
    (he : e.IsEquivalence) (hp : IsEquivalenceValue (pointValue p)) :
    IsEquivalenceValue (pointValue q) := by
  obtain ⟨X, x, rfl⟩ : ∃ X x, pointsVertex X x = p := ⟨_, _, pointsVertex_vertex p⟩
  obtain ⟨Y, y, rfl⟩ : ∃ X x, pointsVertex X x = q := ⟨_, _, pointsVertex_vertex q⟩
  rw [pointValue_pointsVertex] at hp ⊢
  obtain ⟨g, hg, ⟨e'⟩⟩ := exists_edge_act e
  have hg' : (edgeMk g).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq ((Edge.map_edge _ _).trans hg)).1 (he.map (pointsπ _))
  obtain ⟨h, rfl⟩ : ∃ h, CoherentSections.cotensorVertex h = x :=
    ⟨ihomObj₀Equiv _ _ x.val, Subtype.ext (Equiv.symm_apply_apply _ _)⟩
  obtain ⟨k, rfl⟩ : ∃ k, CoherentSections.cotensorVertex k = y :=
    ⟨ihomObj₀Equiv _ _ y.val, Subtype.ext (Equiv.symm_apply_apply _ _)⟩
  have h' : IsEquivalenceValue (M := M) ⟨X, h⟩ :=
    (congrArg (fun k ↦ IsEquivalenceValue (M := M) ⟨X, k⟩) (Equiv.apply_symm_apply _ _)).mp hp
  refine (congrArg (fun k ↦ IsEquivalenceValue (M := M) ⟨Y, k⟩) (Equiv.apply_symm_apply _ _)).mpr ?_
  have hkh : EquivalentFunctors (h ≫ M.toFunctor.map g) k := .symm <|
    (EquivalentFunctors.iff_exists_edge (Y := M.obj Y)).2 ⟨(e'.map (core _).ι).ofEq rfl
      (congrArg Subtype.val (CoherentSections.ofElement_cotensorVertex _ _)),
        (Edge.isEquivalence_ofEq_iff _ _).2 ((core.isEquivalence e').map _)⟩
  obtain ⟨e₁, he₁⟩ := (EquivalentFunctors.iff_exists_edge (Y := M.obj Y)).1 hkh
  exact (QCat.IsCategoricalEquivalence.comp h'
    (isCategoricalEquivalence_toFunctor_map hg')).of_isEquivalence e₁ he₁

variable {I : Type (max u v)} [SmallCategory I]
  {L : Type u} [Category.{v} L] {E : I ⥤ L} {s : nerve I ⟶ SimplicialNerve C}

lemma CoherentSections.mk_eval {A : SSet.{v}} {l : L} (a : CoherentSections M E s A l) {i : I}
    (f : l ⟶ E.obj i) : (⟨diagramObj s i, a.eval f⟩ : Σ X : C, A ⟶ M.obj X) =
      pointValue (a.hom.app (op ⦋0⦌) (nerveEquiv.symm (StructuredArrow.mk f))) := by
  have h (p : (points (M.cotensor A)) _⦋0⦌) (F) (hF : (pointsπ _).app _ p = F) :
      (⟨F.obj ⟨⟨0⟩⟩, (pointOf p F hF).value⟩ : Σ X : C, A ⟶ M.obj X) = pointValue p := by
    subst hF
    rfl
  exact (congrArg (Sigma.mk (diagramObj s i)) (a.eval_eq f)).trans (h _ _ _)

end SimplicialCopresheaf

namespace CopresheafDiagram.ConeSection

open SimplicialCopresheaf

variable {I : Type (max u v)} [SmallCategory I]
  {L : Type u} [Category.{v} L] {E : I ⥤ L} {s : nerve I ⟶ SimplicialNerve C}
  {S : L ⥤ SSet.{v}}

section restrict

variable {I₀ : Type (max u v)} [SmallCategory I₀] {L₀ : Type u} [Category.{v} L₀] {E₀ : I₀ ⥤ L₀}
  {F : L₀ ⥤ L} {G : I₀ ⥤ I} (β : E₀ ⋙ F ⟶ G ⋙ E)

/-- The functor between undercategories given by a square of functors. -/
@[expose, simps!]
def underMap (l : L₀) : StructuredArrow l E₀ ⥤ StructuredArrow (F.obj l) E :=
  StructuredArrow.map₂ (𝟙 (F.obj l)) β

omit [Category.{v} L₀] [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] in
private lemma homMk_heq {l : L} {i j : I} {h h' : l ⟶ E.obj i} {k k' : l ⟶ E.obj j} (e : h = h')
    (e' : k = k') (φ : i ⟶ j) (w : h ≫ E.map φ = k) (w' : h' ≫ E.map φ = k') :
    HEq (StructuredArrow.homMk φ w : StructuredArrow.mk h ⟶ .mk k)
      (StructuredArrow.homMk φ w' : StructuredArrow.mk h' ⟶ .mk k') := by
  subst e e'
  rfl

/-- The restriction of sections along a square of functors. -/
@[expose, simps]
def restrictIndex (t : (cotensorDiagram M S).ConeSection E s) :
    (cotensorDiagram M (F ⋙ S)).ConeSection E₀ (nerveMap G ≫ s) where
  app l := nerveMap (underMap β l) ≫ t.app (F.obj l)
  app_π l := (Category.assoc _ _ _).trans (congrArg (nerveMap (underMap β l) ≫ ·) (t.app_π (F.obj l)))
  naturality {l l'} f := by
    have h := t.naturality (F.map f)
    have h' (X : StructuredArrow l' E₀) : 𝟙 _ ≫ F.map (f ≫ X.hom) ≫ β.app X.right =
        F.map f ≫ 𝟙 _ ≫ F.map X.hom ≫ β.app X.right := by simp
    refine .trans ?_ ((congrArg (nerveMap (underMap β l') ≫ ·) h).trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ t.app (F.obj l)) (congrArg nerveMap
      (CategoryTheory.Functor.hext (fun X ↦ congrArg StructuredArrow.mk (h' X))
        fun X Y g ↦ homMk_heq (E := E) (i := G.obj X.right) (j := G.obj Y.right)
          (h' X) (h' Y) (G.map g.right)
          (StructuredArrow.w ((StructuredArrow.map f ⋙ underMap β l).map g))
            (StructuredArrow.w ((underMap β l' ⋙ StructuredArrow.map (F.map f)).map g))) :
        nerveMap (StructuredArrow.map f ⋙ underMap β l) =
          nerveMap (underMap β l' ⋙ StructuredArrow.map (F.map f)))

lemma mk_eval_restrictIndex (t : (cotensorDiagram M S).ConeSection E s) {l : L₀} {i : I₀}
    (f : l ⟶ E₀.obj i) :
    (⟨_, ((t.restrictIndex β).sections l).eval f⟩ : Σ X : C, S.obj (F.obj l) ⟶ M.obj X) =
      ⟨_, (t.sections (F.obj l)).eval (F.map f ≫ β.app i)⟩ := by
  refine (CoherentSections.mk_eval _ _).trans (.trans (congrArg pointValue ?_)
    (CoherentSections.mk_eval _ _).symm)
  refine congrArg ((t.app (F.obj l)).app (op ⦋0⦌)) ?_
  refine (nerveMap_app_nerveEquiv_symm _ _).trans (congrArg nerveEquiv.symm ?_)
  exact congrArg StructuredArrow.mk (Category.id_comp (F.map f ≫ β.app i))

end restrict

variable [∀ X, Quasicategory (M.obj X)] [∀ l, Quasicategory (S.obj l)]

/-- The values of a section at the identities are equivalences. -/
@[expose]
def IsEquivalence (t : (cotensorDiagram M S).ConeSection E s) : Prop :=
  ∀ i, IsEquivalenceValue (M := M) (A := S.obj (E.obj i)) ⟨_, (t.sections (E.obj i)).eval (𝟙 _)⟩


variable [∀ A l, Small.{v} (CoherentSections M E s A l)]

omit [∀ X, Quasicategory (M.obj X)] [∀ l, Quasicategory (S.obj l)] in
lemma _root_.CategoryTheory.SimplicialCopresheaf.sectionModel.eval_sections_coneSection
    (hM : ∀ X, (M.obj X).Quasicategory) {l : L} {i : I} (f : l ⟶ E.obj i) :
    ((sectionModel.coneSection (s := s) (E := E) hM).sections l).eval f = sectionModel.eval f := by
  refine (sectionModel.ofSections_comp_eval _ _).symm.trans ?_
  exact (congrArg (· ≫ sectionModel.eval f)
    (sectionModel.ofSections_toSections hM (𝟙 _))).trans (Category.id_comp _)

variable (M E s) in
omit [∀ l, Quasicategory (S.obj l)] in
lemma _root_.CategoryTheory.SimplicialCopresheaf.sectionModel.quasicategory_obj [E.IsEquivalence]
    (l : L) : Quasicategory ((sectionModel M E s).obj l) := by
  let j := E.objObjPreimageIso l
  have := CategoricalFibration.of_rlp_monomorphisms
    (sectionModel.rlp_eval (M := M) (E := E) (s := s) inferInstance (E.objPreimage l))
  have : Quasicategory ((sectionModel M E s).obj (E.obj (E.objPreimage l))) :=
    quasicategory_of_innerFibration
      (sectionModel.eval (M := M) (s := s) (𝟙 (E.obj (E.objPreimage l))))
  exact quasicategory_of_iso ((sectionModel M E s).mapIso j.symm)

omit [∀ l, Quasicategory (S.obj l)] in
/-- The tautological section of the strict model consists of equivalences. -/
lemma isEquivalence_coneSection [E.Full] [E.Faithful]
    [∀ l, Quasicategory ((sectionModel M E s).obj l)] :
    (sectionModel.coneSection (M := M) (s := s) (E := E) inferInstance).IsEquivalence := fun i ↦
  (congrArg (fun k ↦ IsEquivalenceValue (M := M) (A := (sectionModel M E s).obj (E.obj i))
    ⟨diagramObj s i, k⟩) (sectionModel.eval_sections_coneSection _ (𝟙 (E.obj i)))).mpr
      (.of_rlp_monomorphisms (sectionModel.rlp_eval inferInstance i))

/-- **The comparison with the strict model is an equivalence** if the values of the section are
equivalences. -/
theorem isCategoricalEquivalence_toSectionModel_app [E.IsEquivalence]
    [∀ l, Quasicategory ((sectionModel M E s).obj l)] {t : (cotensorDiagram M S).ConeSection E s}
    (ht : t.IsEquivalence) (l : L) :
    QCat.IsCategoricalEquivalence (X := ⟨S.obj l, inferInstance⟩)
      (Y := ⟨(sectionModel M E s).obj l, inferInstance⟩)
        (ObjectProperty.homMk (t.toSectionModel.app l)) := by
  have key (i : I) : QCat.IsCategoricalEquivalence (X := ⟨S.obj (E.obj i), inferInstance⟩)
      (Y := ⟨(sectionModel M E s).obj (E.obj i), inferInstance⟩)
        (ObjectProperty.homMk (t.toSectionModel.app (E.obj i))) := by
    have h : QCat.IsCategoricalEquivalence
        (X := ⟨(sectionModel M E s).obj (E.obj i), inferInstance⟩)
        (Y := ⟨M.obj (diagramObj s i), inferInstance⟩)
          (ObjectProperty.homMk (sectionModel.eval (𝟙 (E.obj i)))) :=
      .of_rlp_monomorphisms (sectionModel.rlp_eval inferInstance i)
    refine h.of_comp_right ?_
    exact (congrArg (fun k ↦ IsEquivalenceValue (M := M) (A := S.obj (E.obj i))
      ⟨diagramObj s i, k⟩) (t.toSectionModel_app_comp_eval (𝟙 (E.obj i)))).mpr (ht i)
  let j := E.objObjPreimageIso l
  let iso (S : L ⥤ SSet.{v}) [∀ l, Quasicategory (S.obj l)] {l l' : L} (j : l ≅ l') :
      (⟨S.obj l, inferInstance⟩ : QCat) ≅ ⟨S.obj l', inferInstance⟩ :=
    ObjectProperty.isoMk _ (S.mapIso j)
  have h₁ : QCat.IsCategoricalEquivalence (iso S j).hom := .of_isIso _
  have h₂ : QCat.IsCategoricalEquivalence (iso (sectionModel M E s) j).hom := .of_isIso _
  refine h₁.of_comp_left ?_
  have h₃ := (key (E.objPreimage l)).comp h₂
  exact (congrArg QCat.IsCategoricalEquivalence (ObjectProperty.hom_ext _
    (t.toSectionModel.naturality j.hom))).mpr h₃

end CopresheafDiagram.ConeSection

end CategoryTheory

end
