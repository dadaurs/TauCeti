/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearSection
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearPoints
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.StrictAssociation
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory

/-!
# Strict models of diagrams of multilinear functors

Let `s` be a functor from the nerve of a category `I` to the simplicial nerve of the category of
sequences of quasicategories and multilinear functors, and let `E : I ⥤ L` be an equivalence with a
small category. The tautological copresheaf sends a sequence `Y` to the product of its members. The
strict model of its composite with `s` is a strict diagram `S` of quasicategories on `L`, whose
value at `l` is equivalent to the product of the members of `s i` for `E i ≅ l`. We prove that `S`,
with the components of these equivalences as projections, is a multilinear diagram, and that `s`
is associated with it: `s i` corepresents the functors out of `S (E i)` that are multilinear over
the projections, coherently in `i`. Thus every diagram of multilinear functors comes from a strict
one.

## Main definitions

* `SSet.MultilinearOperators.strictModel`: the strict diagram with its projections.
* `SSet.MultilinearOperators.strictModelSection`: the section of coherent points.

## Main results

* `SSet.MultilinearOperators.isMultilinear_strictModel`
* `SSet.MultilinearOperators.rlp_strictModel_proj`
* `SSet.MultilinearOperators.isAssociated_strictModel`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.4.4.
* J. Lurie, *Higher Algebra*, §2.4.2 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Simplicial SimplicialCategory SimplicialNerve TauCeti SimplicialCopresheaf

namespace SSet.MultilinearOperators

variable {ι : Type w'} {K : ι → SSet.{u}} {P : SSet.{u} → Prop}

/-- A map of finite pointed sets, as a map between finite pointed sets of the same lengths. -/
@[expose, simps]
def castHom {m n : FinPointed.{u}} {m' n' : FinPointed.{u + 1}} (hm : m.len = m'.len)
    (hn : n.len = n'.len) (φ : m' ⟶ n') : m ⟶ n where
  toFun i := Fin.cast (congrArg (· + 1) hn.symm) (φ.toFun (Fin.cast (congrArg (· + 1) hm) i))
  map_zero := Fin.ext (congrArg Fin.val φ.map_zero :)

lemma castHom_toFun_val {m n : FinPointed.{u}} {m' n' : FinPointed.{u + 1}} (hm : m.len = m'.len)
    (hn : n.len = n'.len) (φ : m' ⟶ n') {i : Fin (m.len + 1)} {i' : Fin (m'.len + 1)}
    (h : i.val = i'.val) : ((castHom hm hn φ).toFun i).val = (φ.toFun i').val :=
  congrArg (fun j ↦ (φ.toFun j).val) (Fin.ext h)

section degree

variable {I : Type (u + 1)} [SmallCategory I]
  {s : nerve I ⟶ SimplicialNerve (MultilinearOperators K P)} {J : I ⥤ FinPointed.{u + 1}}

/-- Equal chains of maps of finite pointed sets have the same values. -/
private lemma map_toFun_val {n : ℕ} {G G' : ComposableArrows FinPointed.{u + 1} n} (h : G = G')
    {i j : Fin (n + 1)} (f : i ⟶ j) {x : Fin ((G.obj i).len + 1)} {x' : Fin ((G'.obj i).len + 1)}
    (hx : x.val = x'.val) : ((G.map f).toFun x).val = ((G'.map f).toFun x').val := by
  subst h
  obtain rfl := Fin.ext hx
  rfl

/-- The maps of finite pointed sets underlying the simplices of the mapping spaces of a simplex of a
diagram are the values of the index functor. -/
private lemma map_app_fst_toFun_val (hs : s ≫ projection (toFinPointed K P) = nerveMap J)
    {n : SimplexCategoryᵒᵖ} (σ : (nerve I).obj n)
    {F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
      (MultilinearOperators K P)} (hF : s.app n σ = F)
    {i j : Fin (n.unop.len + 1)} (h : i ⟶ j) {k : SimplexCategoryᵒᵖ}
    (p : ((⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) ⟶[SSet] ⟨⟨j⟩⟩).obj k)
    {x : Fin ((F.obj ⟨⟨i⟩⟩).idx.len + 1)} {x' : Fin ((J.obj (σ.obj i)).len + 1)}
    (hx : x.val = x'.val) :
    ((show (mapping (F.obj ⟨⟨i⟩⟩) (F.obj ⟨⟨j⟩⟩)).obj k from
      (F.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app k p).1.toFun x).val = ((J.map (σ.map h)).toFun x').val := by
  subst hF
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hs n) σ
  refine .trans ?_ (map_toFun_val h₁ h (x := x) hx)
  let v : ⦋0⦌ ⟶ k.unop := SimplexCategory.const _ _ 0
  let q := ((⟨⟨i⟩⟩ : SimplicialThickening
    (ULift.{u} (Fin (n.unop.len + 1)))) ⟶[SSet] ⟨⟨j⟩⟩).map v.op p
  have hij : (⟨i⟩ : ULift.{u} (Fin (n.unop.len + 1))) ≤ ⟨j⟩ := (leOfHom h : i ≤ j)
  have h₂ := map_app_path (toFinPointed K P) (s.app n σ) (i := ⟨⟨i⟩⟩) (j := ⟨⟨j⟩⟩) q (homOfLE hij)
  refine .trans ?_ (congrArg (fun f : FinPointed.mk.{u + 1} ((s.app n σ).obj ⟨⟨i⟩⟩).idx.len ⟶
    .mk ((s.app n σ).obj ⟨⟨j⟩⟩).idx.len ↦ (f.toFun x).val) h₂)
  rw [homEquiv'_symm_apply]
  exact (congrArg (fun z : (mapping _ _) _⦋0⦌ ↦ (z.1.toFun x).val)
    (NatTrans.naturality_apply ((s.app n σ).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩) v.op p)).symm

private lemma len_obj (hs : s ≫ projection (toFinPointed K P) = nerveMap J)
    {n : SimplexCategoryᵒᵖ} (σ : (nerve I).obj n)
    {F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
      (MultilinearOperators K P)} (hF : s.app n σ = F) (i : Fin (n.unop.len + 1)) :
    (F.obj ⟨⟨i⟩⟩).idx.len = (J.obj (σ.obj i)).len := by
  subst hF
  have h := congrArg (fun G : ComposableArrows FinPointed.{u + 1} n.unop.len ↦ (G.obj i).len)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs n) σ)
  exact h

lemma len_diagramObj (hs : s ≫ projection (toFinPointed K P) = nerveMap J) (i : I) :
    (diagramObj s i).idx.len = (J.obj i).len := by
  have h := congrArg (fun G : ComposableArrows FinPointed.{u + 1} 0 ↦ (G.obj 0).len)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) (nerveEquiv.symm i))
  exact h

variable (hs : s ≫ projection (toFinPointed K P) = nerveMap J)

/-- The finite pointed sets underlying the values of a diagram. -/
@[expose, simps obj]
def strictIndex : I ⥤ FinPointed.{u} where
  obj i := (diagramObj s i).idx
  map {i j} φ := castHom (len_diagramObj hs i) (len_diagramObj hs j) (J.map φ)
  map_id i := FinPointed.hom_ext fun a ↦ Fin.ext (by
    rw [castHom_toFun_val _ _ _ (i' := Fin.cast (congrArg (· + 1) (len_diagramObj hs i)) a) rfl,
      J.map_id]
    rfl)
  map_comp f g := FinPointed.hom_ext fun a ↦ Fin.ext (by
    rw [castHom_toFun_val _ _ _ (i' := Fin.cast (congrArg (· + 1) (len_diagramObj hs _)) a) rfl,
      J.map_comp]
    exact (castHom_toFun_val (len_diagramObj hs _) (len_diagramObj hs _) (J.map g)
      (castHom_toFun_val _ _ _ rfl)).symm)

lemma strictIndex_map_toFun_val {i j : I} (φ : i ⟶ j) {x : Fin ((diagramObj s i).idx.len + 1)}
    {x' : Fin ((J.obj i).len + 1)} (hx : x.val = x'.val) :
    (((strictIndex hs).map φ).toFun x).val = ((J.map φ).toFun x').val :=
  castHom_toFun_val (len_diagramObj hs i) (len_diagramObj hs j) _ hx

/-- Every value of a diagram on a morphism is a morphism of sequences over the value of the index
functor. -/
lemma exists_edgeMk_edge_eq {i j : I} (φ : i ⟶ j) : ∃ g : diagramObj s i ⟶ diagramObj s j,
    s.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) = (edgeMk g).edge ∧ g.1 = (strictIndex hs).map φ := by
  have hv (i : I) : s.app (op ⦋0⦌) (nerveEquiv.symm i) = (vertexEquiv _).symm (diagramObj s i) :=
    ((vertexEquiv _).symm_apply_eq.2 (vertexEquiv_apply _ _).symm).symm
  let e := ((nerve.edgeMk φ).map s).ofEq (hv i) (hv j)
  have he : e.edge = s.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) :=
    (Edge.ofEq_edge _ (hv i) (hv j)).trans (Edge.map_edge _ _)
  obtain ⟨g, hg⟩ := edgeMk_surjective e
  have hg' : s.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) = (edgeMk g).edge :=
    he.symm.trans (congrArg Edge.edge hg.symm)
  refine ⟨g, hg', FinPointed.hom_ext fun a ↦ Fin.ext ?_⟩
  refine .trans ?_ (strictIndex_map_toFun_val hs φ
    (x' := Fin.cast (congrArg (· + 1) (len_diagramObj hs i)) a) rfl).symm
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋1⦌)) (ComposableArrows.mk₁ φ)
  have h' := (projection_app_edgeMk_edge (toFinPointed K P) g).symm.trans
    ((congrArg _ hg'.symm).trans h)
  exact map_toFun_val h' (i := 0) (j := 1) (homOfLE zero_le_one) (x := a)
    (x' := Fin.cast (congrArg (· + 1) (len_diagramObj hs i)) a) rfl

end degree

lemma tautological_toFunctor_map_proj {X Y : MultilinearOperators K P} (g : X ⟶ Y)
    (j : Fin Y.idx.len) : (tautological K P).toFunctor.map g ≫ piObj.proj Y.fam j =
      piObj.lift (fun r : FinPointed.Hom.Over g.1 j ↦ piObj.proj X.fam r.val) ≫ functor g j := by
  refine .trans ?_ (congrArg (_ ≫ ·) (ihomObj₀Equiv_apply _).symm)
  rfl

variable [IsColimitClass K P]

lemma quasicategory_tautological (X : MultilinearOperators K P) :
    ((tautological K P).obj X).Quasicategory :=
  have (j : Fin X.idx.len) : (X.fam j).Quasicategory := IsColimitClass.quasicategory K (X.prop j)
  inferInstanceAs (Quasicategory (piObj X.fam))

section model

attribute [local instance] uliftCategory

variable {I : Type (u + 1)} [SmallCategory I]
  {s : nerve I ⟶ SimplicialNerve (MultilinearOperators K P)} {J : I ⥤ FinPointed.{u + 1}}
  (hs : s ≫ projection (toFinPointed K P) = nerveMap J)
  {L : Type u} [SmallCategory L] {E : I ⥤ ULift.{u + 1} L} {G : ULift.{u + 1} L ⥤ I} (adj : G ⊣ E)
  [∀ A l, Small.{u} (CoherentSections (tautological K P) E s A l)]

/-- **The strict model of a diagram of multilinear functors.** Its values are the simplicial sets of
sections of coherent points of the tautological copresheaf over undercategories. The projections are
the components of the evaluation at the initial object of the undercategory. -/
@[expose, simps]
noncomputable def strictModel : MultilinearDiagram L where
  index := ULift.upFunctor ⋙ G ⋙ strictIndex hs
  functor := ULift.upFunctor ⋙ sectionModel (tautological K P) E s
  factor l j := (diagramObj s (G.obj (.up l))).fam j
  proj l j := sectionModel.eval (adj.unit.app (.up l)) ≫ piObj.proj _ j

private lemma toSections_eval (hM : ∀ X, ((tautological K P).obj X).Quasicategory)
    {l : ULift.{u + 1} L} {i : I} (f : l ⟶ E.obj i) :
    (sectionModel.toSections (M := tautological K P) (s := s) hM (𝟙 _)).eval f =
      sectionModel.eval f := by
  rw [← sectionModel.ofSections_comp_eval, sectionModel.ofSections_toSections, Category.id_comp]

variable {hs adj}

/-- The components of the evaluations of the strict model are multilinear. -/
private lemma isMultilinearOver_eval {l : L} {i : I} (f : ULift.up l ⟶ E.obj i)
    (d : (strictModel hs adj).index.obj l ⟶ (diagramObj s i).idx)
    (hd : ∀ a, (d.toFun a).val = (((strictIndex hs).map ((adj.homEquiv _ _).symm f)).toFun a).val)
    (j : Fin (diagramObj s i).idx.len) :
    IsMultilinearOver K ((strictModel hs adj).fiberProjections d j)
      (sectionModel.eval (M := tautological K P) (s := s) f ≫ piObj.proj _ j) := by
  let φ := (adj.homEquiv _ _).symm f
  obtain ⟨g, hg, hg'⟩ := exists_edgeMk_edge_eq hs φ
  obtain rfl : d = g.1 := FinPointed.hom_ext fun a ↦ Fin.ext ((hd a).trans
    (congrArg (fun k : _ ⟶ _ ↦ (FinPointed.Hom.toFun k a).val) hg'.symm))
  have hM := quasicategory_tautological (K := K) (P := P)
  let v : ULift.up l ⟶ E.obj (G.obj (.up l)) := adj.unit.app (.up l)
  have h := CoherentSections.equivalentFunctors_eval hM (sectionModel.toSections hM (𝟙 _)) v φ hg
  have hf : v ≫ E.map φ = f :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply f)
  rw [hf, toSections_eval, toSections_eval] at h
  have h' := h.comp_right (piObj.proj (diagramObj s i).fam j)
  refine ⟨MultilinearOperators.functor g j, ?_, h'.trans (.of_eq ?_)⟩
  · exact (mem_multilinear_obj_zero_iff _).1 (g.2 j).property
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (tautological_toFunctor_map_proj g j)).trans ?_
    rfl

lemma isMultilinear_strictModel : (strictModel hs adj).IsMultilinear K := by
  intro l l' β j
  have h : (adj.homEquiv _ _).symm ((ULift.upFunctor.map β : ULift.up l ⟶ .up l') ≫
      adj.unit.app (.up l')) = G.map (ULift.upFunctor.map β) := by
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [adj.homEquiv_unit]
    exact adj.unit.naturality _
  refine (isMultilinearOver_eval (adj := adj) (hs := hs)
    ((ULift.upFunctor.map β : ULift.up l ⟶ .up l') ≫ adj.unit.app (.up l'))
      ((strictModel hs adj).index.map β) (fun a ↦ ?_) j).of_equivalentFunctors (.of_eq ?_)
  · exact congrArg (fun k : G.obj (.up l) ⟶ G.obj (.up l') ↦
      (((strictIndex hs).map k).toFun a).val) h.symm
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact sectionModel.map_comp_eval _ _

/-- The components of the maps of the strict model are given by the values of the diagram. -/
lemma exists_equivalentFunctors_map_proj {l l' : L} (β : l ⟶ l') :
    ∃ g : diagramObj s (G.obj (.up l)) ⟶ diagramObj s (G.obj (.up l')),
      s.app (op ⦋1⦌) (ComposableArrows.mk₁ (G.map (ULift.upFunctor.map β))) = (edgeMk g).edge ∧
      g.1 = (strictModel hs adj).index.map β ∧ ∀ j, EquivalentFunctors
        ((strictModel hs adj).functor.map β ≫ (strictModel hs adj).proj l' j)
        (sectionModel.eval (adj.unit.app (.up l)) ≫ (tautological K P).toFunctor.map g ≫
          piObj.proj _ j) := by
  let φ : G.obj (.up l) ⟶ G.obj (.up l') := G.map (ULift.upFunctor.map β)
  obtain ⟨g, hg, hg'⟩ := exists_edgeMk_edge_eq hs φ
  refine ⟨g, hg, hg', fun j ↦ ?_⟩
  have hM := quasicategory_tautological (K := K) (P := P)
  let v : ULift.up l ⟶ E.obj (G.obj (.up l)) := adj.unit.app (.up l)
  have h := CoherentSections.equivalentFunctors_eval hM (sectionModel.toSections hM (𝟙 _)) v φ hg
  have hf : v ≫ E.map φ = (ULift.upFunctor.map β : ULift.up l ⟶ .up l') ≫ adj.unit.app (.up l') :=
    (adj.unit.naturality _).symm
  rw [hf, toSections_eval, toSections_eval] at h
  refine .trans (.of_eq ?_) ((h.comp_right (piObj.proj _ j)).trans
    (.of_eq (Category.assoc _ _ _)))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact sectionModel.map_comp_eval _ _

/-- The object of the diagram of a coherent point and its value there, as a functor. -/
private def valueAt {A : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (p : (points ((tautological K P).cotensor A)).obj n) (i : Fin (n.unop.len + 1)) :
    Σ X : MultilinearOperators K P, A ⟶ (tautological K P).obj X :=
  ⟨p.1.obj ⟨⟨i⟩⟩, ihomObj₀Equiv _ _ (p.2.vertexAt ⟨i⟩).val⟩

private lemma valueAt_map {A : SSet.{u}} {n m : SimplexCategoryᵒᵖ}
    (p : (points ((tautological K P).cotensor A)).obj n) (θ : n ⟶ m) (i : Fin (m.unop.len + 1)) :
    valueAt ((points _).map θ p) i = valueAt p (θ.unop.toOrderHom i) :=
  congrArg (fun v : (((tautological K P).cotensor A).obj
    (p.1.obj ⟨⟨θ.unop.toOrderHom i⟩⟩)) _⦋0⦌ ↦ (⟨p.1.obj ⟨⟨θ.unop.toOrderHom i⟩⟩,
      ihomObj₀Equiv _ _ v.val⟩ : Σ X : MultilinearOperators K P, A ⟶ (tautological K P).obj X))
    (p.2.vertexAt_restrict θ.unop.toOrderHom.uliftMap ⟨i⟩)

omit [∀ A l, Small.{u} (CoherentSections (tautological K P) E s A l)] in
/-- The values at the objects of the coherent points of a section are its evaluations. -/
private lemma valueAt_hom_app {A : SSet.{u}} {l : ULift.{u + 1} L}
    (a : CoherentSections (tautological K P) E s A l) {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (StructuredArrow l E)).obj n) (i : Fin (n.unop.len + 1)) :
    valueAt (a.hom.app n σ) i = ⟨diagramObj s (σ.obj i).right, a.eval (σ.obj i).hom⟩ := by
  let θ : n ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ n.unop i).op
  have h₁ : (nerve (StructuredArrow l E)).map θ σ =
      nerveEquiv.symm (StructuredArrow.mk (σ.obj i).hom) := ComposableArrows.ext₀ rfl
  have h₂ := NatTrans.naturality_apply a.hom θ σ
  refine (valueAt_map (a.hom.app n σ) θ 0).symm.trans ?_
  refine (congrArg (valueAt · 0) (h₂.symm.trans (congrArg _ h₁))).trans ?_
  refine (congrArg (valueAt · 0) (mk_pointOf _ _ (a.hom_app_π (n := op ⦋0⦌)
    (nerveEquiv.symm (StructuredArrow.mk (σ.obj i).hom)))).symm).trans ?_
  refine congrArg (Sigma.mk (diagramObj s (σ.obj i).right))
    (.trans ?_ ((a.eval_eq _).trans (CoherentPoint.value_eq _)).symm)
  exact congrArg (fun v : (((tautological K P).cotensor A).obj _) _⦋0⦌ ↦ ihomObj₀Equiv _ _ v.val)
    (CoherentPoint.vertexAt_zero _)

instance (l : L) (j) : Quasicategory ((strictModel hs adj).factor l j) :=
  IsColimitClass.quasicategory K ((diagramObj s (G.obj (.up l))).prop j)

variable (hs adj) in
/-- The maps of finite pointed sets underlying the values of the section of coherent points. -/
private noncomputable def pointDegree {l : ULift.{u + 1} L} {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (StructuredArrow l E)).obj n) (i : ULift.{u} (Fin (n.unop.len + 1))) :
    (strictModel hs adj).index.obj l.down ⟶ (EnrichedFunctor.obj
      (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) _
        from s.app n ((nerveMap (StructuredArrow.proj l E)).app n σ)) ⟨i⟩).idx :=
  castHom (len_diagramObj hs _) (len_obj hs ((nerveMap (StructuredArrow.proj l E)).app n σ) rfl _)
    (J.map ((adj.homEquiv _ _).symm (σ.obj i.down).hom))

private lemma pointDegree_comp {l : ULift.{u + 1} L} {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (StructuredArrow l E)).obj n) (i j : ULift.{u} (Fin (n.unop.len + 1))) (h : i ≤ j)
    (k : SimplexCategoryᵒᵖ)
    (p : ((⟨i⟩ : SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) ⟶[SSet] ⟨j⟩).obj k) :
    pointDegree hs adj σ i ≫ (show (mapping _ _).obj k from ((show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) (MultilinearOperators K P)
        from s.app n ((nerveMap (StructuredArrow.proj l E)).app n σ)).map ⟨i⟩ ⟨j⟩).app k p).1 =
      pointDegree hs adj σ j := by
  refine FinPointed.hom_ext fun a ↦ Fin.ext ?_
  let a' : Fin ((J.obj (G.obj l)).len + 1) := Fin.cast (congrArg (· + 1) (len_diagramObj hs _)) a
  have hij : i.down ⟶ j.down := homOfLE h
  have hf : (σ.obj i.down).hom ≫ E.map (σ.map hij).right = (σ.obj j.down).hom :=
    StructuredArrow.w (σ.map hij)
  refine (map_app_fst_toFun_val hs ((nerveMap (StructuredArrow.proj l E)).app n σ) rfl
    (i := i.down) (j := j.down) hij p (x' := (J.map ((adj.homEquiv _ _).symm
      (σ.obj i.down).hom)).toFun a') (castHom_toFun_val _ _ _ rfl)).trans ?_
  refine .trans ?_ (castHom_toFun_val _ _ _ (i' := a') rfl).symm
  have key : J.map ((adj.homEquiv _ _).symm (σ.obj i.down).hom) ≫ J.map (σ.map hij).right =
      J.map ((adj.homEquiv _ _).symm (σ.obj j.down).hom) := by
    refine (J.map_comp _ _).symm.trans (congrArg J.map ?_)
    rw [← hf]
    exact (adj.homEquiv_naturality_right_symm _ _).symm
  exact congrArg (fun φ : J.obj (G.obj l) ⟶ J.obj (σ.obj j.down).right ↦ (φ.toFun a').val) key

private lemma isMultilinearOver_of_eq {l : L} {δ : Fin (((strictModel hs adj).index.obj l).len + 1)
    → ℕ} {v w : Σ X : MultilinearOperators K P, (strictModel hs adj).functor.obj l ⟶
      (tautological K P).obj X} (h : v = w)
    (hw : ∀ d : (strictModel hs adj).index.obj l ⟶ w.1.idx, (∀ a, (d.toFun a).val = δ a) →
      ∀ j, IsMultilinearOver K ((strictModel hs adj).fiberProjections d j)
        (w.2 ≫ piObj.proj w.1.fam j))
    (d : (strictModel hs adj).index.obj l ⟶ v.1.idx) (hd : ∀ a, (d.toFun a).val = δ a) (j) :
    IsMultilinearOver K ((strictModel hs adj).fiberProjections d j)
      (v.2 ≫ piObj.proj v.1.fam j) := by
  subst h
  exact hw d hd j

/-- The values of the section of coherent points are multilinear. -/
private lemma isMultilinearOver_vertexAt (hM : ∀ X, ((tautological K P).obj X).Quasicategory)
    {l : ULift.{u + 1} L} {n : SimplexCategoryᵒᵖ} (σ : (nerve (StructuredArrow l E)).obj n)
    (i : ULift.{u} (Fin (n.unop.len + 1))) (j) :
    IsMultilinearOver K ((strictModel hs adj).fiberProjections (pointDegree hs adj σ i) j)
      (ihomObj₀Equiv _ _ ((pointOf (((sectionModel.coneSection (s := s) (E := E) hM).app l).app n σ)
        _ ((sectionModel.toSections hM (𝟙 _)).hom_app_π σ)).vertexAt i).val ≫
          piObj.proj (EnrichedFunctor.obj (show EnrichedFunctor SSet.{u}
            (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) (MultilinearOperators K P)
              from s.app n ((nerveMap (StructuredArrow.proj l E)).app n σ)) ⟨i⟩).fam j) := by
  let c := ((sectionModel.coneSection (s := s) (E := E) hM).app l).app n σ
  have h := (congrArg (valueAt · i.down) (mk_pointOf c _
    ((sectionModel.toSections hM (𝟙 _)).hom_app_π σ))).trans
      (valueAt_hom_app (sectionModel.toSections (s := s) (E := E) hM (𝟙 _)) σ i.down)
  refine isMultilinearOver_of_eq (hs := hs) (adj := adj) (l := l.down) h (δ := fun a ↦
    ((pointDegree hs adj σ i).toFun a).val) (fun d hd j ↦ ?_) (pointDegree hs adj σ i)
      (fun _ ↦ rfl) j
  refine (isMultilinearOver_eval (hs := hs) (adj := adj) (σ.obj i.down).hom d (fun a ↦ ?_)
    j).of_equivalentFunctors (.of_eq (congrArg (· ≫ _) (toSections_eval hM _)))
  let a' : Fin ((J.obj (G.obj l)).len + 1) := Fin.cast (congrArg (· + 1) (len_diagramObj hs _)) a
  exact (hd a).trans ((castHom_toFun_val _ _ _ (i' := a') rfl).trans
    (strictIndex_map_toFun_val hs _ (x' := a') rfl).symm)

variable (hs adj) in
/-- The simplices of the section of coherent points. -/
private noncomputable def pointSimplex {l : ULift.{u + 1} L} {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (StructuredArrow l E)).obj n) :
    (points (MultilinearDiagram.copresheaf K (strictModel hs adj) P l.down)).obj n :=
  ⟨s.app n ((nerveMap (StructuredArrow.proj l E)).app n σ),
    MultilinearDiagram.liftPoint _ (pointDegree hs adj σ) (pointDegree_comp σ)
      (isMultilinearOver_vertexAt (quasicategory_tautological (K := K) (P := P)) σ)⟩

private lemma toCotensor_pointSimplex {l : ULift.{u + 1} L} {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (StructuredArrow l E)).obj n) :
    (MultilinearDiagram.toCotensor (strictModel hs adj) l.down).pointsMap.app n
      (pointSimplex hs adj σ) = ((sectionModel.coneSection (s := s) (E := E)
        (quasicategory_tautological (K := K) (P := P))).app l).app n σ :=
  (congrArg (Sigma.mk _) MultilinearDiagram.liftPoint_postcomp).trans (mk_pointOf _ _ _)

private lemma pointSimplex_val {l : ULift.{u + 1} L} {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (StructuredArrow l E)).obj n) (i : ULift.{u} (Fin (n.unop.len + 1)))
    {k : SimplexCategoryᵒᵖ} (S : (nerve (TopSet i)).obj k)
    (a : Fin ((diagramObj s (G.obj l)).idx.len + 1)) {a' : Fin ((J.obj (G.obj l)).len + 1)}
    (h : a.val = a'.val) :
    (((((pointSimplex hs adj σ).2.app i).app k S).1.toFun a).val) =
      ((J.map ((adj.homEquiv _ _).symm (σ.obj i.down).hom)).toFun a').val :=
  (congrArg (fun d : (strictModel hs adj).index.obj l.down ⟶ _ ↦ (d.toFun a).val)
    (MultilinearDiagram.liftPoint_app_fst i S)).trans (castHom_toFun_val _ _ _ h)

/-- **The section of coherent points of a diagram of multilinear functors given by its strict
model.** -/
noncomputable def strictModelSection :
    ((isMultilinear_strictModel (hs := hs) (adj := adj)).diagram P :
      CopresheafDiagram (ULift.{u + 1} L) (MultilinearOperators K P)).ConeSection E s where
  app l :=
    { app n := ↾fun σ ↦ pointSimplex hs adj σ
      naturality n m θ := ConcreteCategory.hom_ext _ _ fun σ ↦ by
        refine MultilinearDiagram.points_ext ?_ fun i a ↦ ?_
        · refine (toCotensor_pointSimplex _).trans (.trans ?_
            (NatTrans.naturality_apply (Hom.pointsMap _) θ _).symm)
          exact (NatTrans.naturality_apply (((sectionModel.coneSection (s := s) (E := E)
            (quasicategory_tautological (K := K) (P := P))).app l)) θ σ).trans
              (congrArg _ (toCotensor_pointSimplex σ).symm)
        · let a' : Fin ((J.obj (G.obj l)).len + 1) :=
            Fin.cast (congrArg (· + 1) (len_diagramObj hs _)) a
          exact (pointSimplex_val _ i _ a (a' := a') rfl).trans
            (pointSimplex_val σ (θ.unop.toOrderHom.uliftMap i) _ a (a' := a') rfl).symm }
  app_π l := rfl
  naturality {l l'} f := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine MultilinearDiagram.points_ext ?_ fun i a ↦ ?_
    · refine (toCotensor_pointSimplex _).trans ?_
      refine .trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (MultilinearDiagram.diagram_map_pointsMap_toCotensor (P := P)
          (isMultilinear_strictModel (hs := hs) (adj := adj)) (l := l.down) (l' := l'.down) f) n)
            (pointSimplex hs adj σ)).symm
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((sectionModel.coneSection (s := s) (E := E)
          (quasicategory_tautological (K := K) (P := P))).naturality f) n) σ).trans ?_
      exact congrArg (((tautological K P).cotensorMap ((sectionModel _ E s).map f)).pointsMap.app n)
        (toCotensor_pointSimplex (hs := hs) (adj := adj) σ).symm
    · let a' : Fin ((J.obj (G.obj l)).len + 1) :=
        Fin.cast (congrArg (· + 1) (len_diagramObj hs _)) a
      refine (pointSimplex_val _ i _ a (a' := a') rfl).trans (.trans ?_ (pointSimplex_val σ i _
        (((strictIndex hs).map (G.map f)).toFun a) (a' := (J.map (G.map f)).toFun a')
          (strictIndex_map_toFun_val hs _ rfl)).symm)
      have key : J.map (G.map f) ≫ J.map ((adj.homEquiv _ _).symm (σ.obj i.down).hom) =
          J.map ((adj.homEquiv _ _).symm (f ≫ (σ.obj i.down).hom)) :=
        (J.map_comp _ _).symm.trans
          (congrArg J.map (adj.homEquiv_naturality_left_symm _ _).symm)
      exact congrArg (fun φ : J.obj (G.obj l) ⟶ J.obj (σ.obj i.down).right ↦
        (φ.toFun a').val) key.symm)

variable (hs adj) in
/-- The value of the strict model at `l` is equivalent to the product of the members of the sequence
of its factors. -/
theorem rlp_strictModel_proj [E.IsEquivalence] (l : L) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (piObj.lift ((strictModel hs adj).proj l)) := by
  let v : ULift.up l ⟶ E.obj (G.obj (.up l)) := adj.unit.app (.up l)
  have := adj.isEquivalence_left_of_isEquivalence_right
  have : IsIso v := inferInstanceAs (IsIso (adj.unit.app _))
  have h : piObj.lift ((strictModel hs adj).proj l) =
      (sectionModel (tautological K P) E s).map v ≫ sectionModel.eval (𝟙 _) :=
    .trans rfl ((congrArg sectionModel.eval (Category.comp_id v).symm).trans
      (sectionModel.map_comp_eval v (𝟙 _)).symm)
  rw [h]
  refine MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) ?_
  exact sectionModel.rlp_eval quasicategory_tautological _

instance [E.IsEquivalence] (l : L) : Quasicategory ((strictModel hs adj).functor.obj l) := by
  have := CategoricalFibration.of_rlp_monomorphisms (rlp_strictModel_proj hs adj l)
  exact quasicategory_of_innerFibration (piObj.lift ((strictModel hs adj).proj l))

/-- A vertex of the coherent points is determined by its object and its value. -/
private lemma eq_of_valueAt_eq {A : SSet.{u}}
    {p q : (points ((tautological K P).cotensor A)) _⦋0⦌} (h : valueAt p 0 = valueAt q 0) :
    p = q := by
  let Ψ (v : Σ X : MultilinearOperators K P, A ⟶ (tautological K P).obj X) :
      (points ((tautological K P).cotensor A)) _⦋0⦌ :=
    pointsVertex v.1 ⟨(ihomObj₀Equiv _ _).symm v.2, mem_core_obj_zero _⟩
  have hΨ (p : (points ((tautological K P).cotensor A)) _⦋0⦌) : Ψ (valueAt p 0) = p := by
    refine .trans (congrArg (pointsVertex _) (Subtype.ext ?_)) (pointsVertex_vertex p)
    exact (Equiv.symm_apply_apply _ _).trans (congrArg Subtype.val p.2.vertexAt_zero)
  exact (hΨ p).symm.trans ((congrArg Ψ h).trans (hΨ q))

omit [∀ A l, Small.{u} (CoherentSections (tautological K P) E s A l)] in
private lemma vertexAt_pointsVertex {N : MultilinearDiagram L} {l : L}
    (Y : MultilinearOperators K P) (x : (MultilinearDiagram.values K N P l Y) _⦋0⦌) :
    (pointsVertex (M := MultilinearDiagram.copresheaf K N P l) Y x).2.vertexAt ⟨0⟩ = x :=
  (CoherentPoint.vertexAt_zero _).trans (CoherentPoint.vertex_ofVertex _)

omit [∀ A l, Small.{u} (CoherentSections (tautological K P) E s A l)] in
private lemma valueAt_pointsVertex {N : MultilinearDiagram L} {l : L}
    (Y : MultilinearOperators K P) (x : (MultilinearDiagram.values K N P l Y) _⦋0⦌) :
    valueAt ((MultilinearDiagram.toCotensor N l).pointsMap.app (op ⦋0⦌) (pointsVertex Y x)) 0 =
      ⟨Y, piObj.lift fun j ↦ ihomObj₀Equiv _ _ (x.2 j).val⟩ := by
  have h : ((MultilinearDiagram.toCotensor N l).pointsMap.app (op ⦋0⦌)
      (pointsVertex Y x)).2.vertexAt ⟨0⟩ = ((MultilinearDiagram.toCotensor N l).app Y).app _ x :=
    (CoherentPoint.vertexAt_zero _).trans ((CoherentPoint.vertex_postcomp _ _).trans
      (congrArg _ (CoherentPoint.vertex_ofVertex _)))
  refine congrArg (Sigma.mk Y) ((congrArg (fun v : (((tautological K P).cotensor _).obj Y) _⦋0⦌ ↦
    ihomObj₀Equiv _ _ v.val) h).trans ?_)
  refine (Equiv.eq_symm_apply _).1 (.trans ?_ (piObj.ihomLift_app_symm _))
  refine congrArg ((piObj.ihomLift _ Y.fam).app (op ⦋0⦌)) (funext fun j ↦ ?_)
  exact (Equiv.symm_apply_apply _ _).symm

/-- The value of the section of coherent points at the initial object of the undercategory is given
by the projections. -/
private lemma strictModelSection_app_unit (l : ULift.{u + 1} L) :
    ((strictModelSection (hs := hs) (adj := adj)).app l).app (op ⦋0⦌)
      (nerveEquiv.symm (StructuredArrow.mk (adj.unit.app l))) =
        pointsVertex _ (MultilinearDiagram.projections K (strictModel hs adj)
          (fun l j ↦ (diagramObj s (G.obj (.up l))).prop j) l.down) := by
  let N := strictModel hs adj
  let hP (l : L) (j) : P (N.factor l j) := (diagramObj s (G.obj (.up l))).prop j
  let Y := MultilinearDiagram.sequence K N hP l.down
  let x : (MultilinearDiagram.values K N P l.down Y) _⦋0⦌ :=
    MultilinearDiagram.projections K N hP l.down
  refine MultilinearDiagram.points_ext (eq_of_valueAt_eq ?_) fun i a ↦ ?_
  · refine (congrArg (valueAt · 0) (toCotensor_pointSimplex _)).trans
      ((valueAt_hom_app (sectionModel.toSections (s := s) (E := E)
        (quasicategory_tautological (K := K) (P := P)) (𝟙 _)) _ 0).trans ?_)
    refine .trans ?_ (valueAt_pointsVertex (N := N) (l := l.down) Y x).symm
    refine congrArg (Sigma.mk (diagramObj s (G.obj l))) ((toSections_eval _ _).trans ?_)
    exact piObj.hom_ext fun j ↦ ((Equiv.apply_symm_apply _ _).trans rfl).symm
  · obtain rfl : i = ⟨0⟩ := Subsingleton.elim (α := ULift (Fin 1)) _ _
    let a' : Fin ((J.obj (G.obj l)).len + 1) := Fin.cast (congrArg (· + 1) (len_diagramObj hs _)) a
    refine (pointSimplex_val _ ⟨0⟩ _ a (a' := a') rfl).trans ?_
    refine .trans ?_ (congrArg (fun v : (MultilinearDiagram.values K N P l.down Y) _⦋0⦌ ↦
      (v.1.toFun a).val) (vertexAt_pointsVertex (N := N) (l := l.down) Y x)).symm
    have key : J.map ((adj.homEquiv _ _).symm (adj.unit.app l)) = 𝟙 (J.obj (G.obj l)) :=
      (congrArg J.map ((Equiv.symm_apply_eq _).2 (adj.homEquiv_id _).symm)).trans (J.map_id _)
    exact congrArg (fun φ : J.obj (G.obj l) ⟶ J.obj (G.obj l) ↦ (φ.toFun a').val) key

private lemma isInitial_strictModelSection [E.IsEquivalence]
    (h₀ : ∀ X, P X → ∃ a, X.IsInitialVertex a) :
    (strictModelSection (hs := hs) (adj := adj)).IsInitial := by
  intro i
  let Θ := (isMultilinear_strictModel (hs := hs) (adj := adj)).diagram P
  let v : E.obj i ⟶ E.obj (G.obj (E.obj i)) := adj.unit.app (E.obj i)
  let t := strictModelSection (hs := hs) (adj := adj)
  have hΘ := (isMultilinear_strictModel (hs := hs) (adj := adj)).kanComplex_diagram (P := P)
  have := leftFibration_elementsπ _ (hΘ (E.obj i))
  have := quasicategory_of_innerFibration (Θ.obj (E.obj i)).elementsπ
  have : Quasicategory (points (Θ.obj (E.obj i))) :=
    quasicategory_of_iso (elementsPointsIso (Θ.obj (E.obj i))).symm
  have : IsIso (adj.counit.app i) := inferInstance
  let ε : StructuredArrow.mk v ≅ StructuredArrow.mk (𝟙 (E.obj i)) :=
    StructuredArrow.isoMk (asIso (adj.counit.app i)) (adj.right_triangle_components i)
  have he : ((nerve.edgeMk ε.hom).map (t.app (E.obj i))).IsEquivalence := by
    refine Edge.IsEquivalence.map ?_ _
    exact (nerve.isEquivalence_edgeMk_iff _).2 inferInstance
  refine (isInitialVertex_iff_of_isEquivalence _ he).1 ?_
  refine (congrArg (points (Θ.obj (E.obj i))).IsInitialVertex
    (strictModelSection_app_unit (hs := hs) (adj := adj) (E.obj i))).mpr ?_
  refine isInitialVertex_pointsVertex (hΘ _) _ fun Y ↦
    (congrArg IsWeakHomotopyEquivalence (CopresheafDiagram.Cograph.corepMap_eq _ Y)).mp ?_
  exact isMultilinear_strictModel.isWeakHomotopyEquivalence_corepMap _ (E.obj i).down
    (fun j ↦ (h₀ _ ((diagramObj s (G.obj (E.obj i))).prop j)).choose_spec)
      (.of_rlp_monomorphisms (rlp_strictModel_proj hs adj (E.obj i).down)) Y

/-- **Strict models of diagrams of multilinear functors.** Every diagram of multilinear functors
between quasicategories with initial objects is associated with its strict model. -/
theorem isAssociated_strictModel [E.IsEquivalence] (h₀ : ∀ X, P X → ∃ a, X.IsInitialVertex a) :
    (isMultilinear_strictModel (hs := hs) (adj := adj)).IsAssociated (P := P)
      (fun l j ↦ (diagramObj s (G.obj (.up l))).prop j) E s := by
  refine (isInitial_strictModelSection h₀).corepresents
    (isMultilinear_strictModel.kanComplex_diagram) fun l Y ↦
      isMultilinear_strictModel.isWeakHomotopyEquivalence_corepMap _ l.down
        (fun j ↦ (h₀ _ ((diagramObj s (G.obj l)).prop j)).choose_spec)
          (.of_rlp_monomorphisms (rlp_strictModel_proj hs adj l.down)) Y

end model

end SSet.MultilinearOperators
