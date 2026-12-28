/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Subcategory
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.SubcategoryColimit
public import TauCeti.AlgebraicTopology.SimplicialNerve.HomotopicMorphisms
import TauCeti.AlgebraicTopology.SimplicialNerve.SubcategorySimplices

/-!
# The functors given by the edges of Cat∞

An edge of the quasicategory of quasicategories is a functor, and a 2-simplex exhibits its long edge
as the composite of the other two up to equivalence of functors. A subquasicategory of Cat∞ given by
a class of objects and a class of functors invariant under equivalence is determined by its edges.

## Main definitions

* `SSet.catInfty.obj x`: the quasicategory given by a vertex of Cat∞.
* `SSet.catInfty.functor e`: the functor given by an edge of Cat∞.

## Main results

* `SSet.catInfty.equivalentFunctors_comp`: functors of the edges of a 2-simplex.
* `SSet.CatInftyΔ.isDeterminedByEdges_ι`.
-/

public section

open CategoryTheory SimplicialCategory SimplicialNerve MonoidalClosed Simplicial SSet.QCat

universe u

namespace SSet

namespace catInfty

/-- The quasicategory given by a vertex of Cat∞. -/
@[expose] noncomputable def obj (x : catInfty.{u} _⦋0⦌) : QCat.{u} :=
  CatInftyΔ.toQCat.obj (vertexEquiv _ x)

/-- The morphism of the simplicial presentation of Cat∞ given by an edge. -/
private noncomputable def hom {x y : catInfty.{u} _⦋0⦌} (e : Edge x y) :
    vertexEquiv _ x ⟶ vertexEquiv _ y :=
  homEquiv (e.ofEq ((vertexEquiv _).symm_apply_apply x).symm
    ((vertexEquiv _).symm_apply_apply y).symm)

private lemma edgeMk_hom_edge {x y : catInfty.{u} _⦋0⦌} (e : Edge x y) :
    (edgeMk (hom e)).edge = e.edge :=
  (congrArg Edge.edge (edgeMk_homEquiv _)).trans (Edge.ofEq_edge _ _ _)

/-- The functor given by an edge of Cat∞. -/
noncomputable def functor {x y : catInfty.{u} _⦋0⦌} (e : Edge x y) : obj x ⟶ obj y :=
  CatInftyΔ.toQCat.map (hom e)

/-- Homotopic morphisms of the simplicial presentation of Cat∞ are equivalent functors. -/
lemma equivalentFunctors_of_edge {X Y : CatInftyΔ.{u}} {f g : X ⟶ Y}
    (e : (sHom X Y).Edge (homEquiv' X Y f) (homEquiv' X Y g)) :
    EquivalentFunctors (CatInftyΔ.toQCat.map f).hom (CatInftyΔ.toQCat.map g).hom := by
  have := Y.property
  have h (f : X ⟶ Y) : (homEquiv' X Y f).val =
      (ihomObj₀Equiv _ _).symm (CatInftyΔ.toQCat.map f).hom := by
    refine Eq.trans ?_ (homEquiv'_eq (CatInftyΔ.toQCat.map f))
    refine ((homEquiv' (CatInftyΔ.toQCat.obj X) (CatInftyΔ.toQCat.obj Y)).symm_apply_eq).1 ?_
    exact (CatInftyΔ.toQCat_map_symm_homEquiv' X Y _).symm.trans
      (congrArg _ (Equiv.symm_apply_apply _ _))
  exact EquivalentFunctors.iff_exists_edge.2
    ⟨(e.map (sHom X.obj.toSSet Y.obj.toSSet).core.ι).ofEq (h f) (h g),
      (Edge.isEquivalence_ofEq_iff _ _).2 ((core.isEquivalence e).map _)⟩

/-- **The functors given by the edges of a 2-simplex.** -/
lemma equivalentFunctors_comp {x y z : catInfty.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (h : Edge.CompStruct e f g) :
    EquivalentFunctors ((functor e).hom ≫ (functor f).hom) (functor g).hom := by
  have h' : Edge.CompStruct (edgeMk (hom e)) (edgeMk (hom f)) (edgeMk (hom g)) :=
    .mk h.simplex (h.d₂.trans (edgeMk_hom_edge e).symm) (h.d₀.trans (edgeMk_hom_edge f).symm)
      (h.d₁.trans (edgeMk_hom_edge g).symm)
  obtain ⟨σ⟩ := nonempty_compStruct_iff.1 ⟨h'⟩
  exact (equivalentFunctors_of_edge σ).symm

/-- The functors given by the faces of a 2-simplex, with unspecified vertices. -/
lemma exists_equivalentFunctors (s : catInfty.{u} _⦋2⦌) :
    ∃ (x y z : catInfty.{u} _⦋0⦌) (e : Edge x y) (f : Edge y z) (g : Edge x z),
      e.edge = catInfty.δ 2 s ∧ f.edge = catInfty.δ 0 s ∧ g.edge = catInfty.δ 1 s ∧
      EquivalentFunctors ((functor e).hom ≫ (functor f).hom) (functor g).hom := by
  let e := Edge.mk' (catInfty.δ 2 s)
  let f : Edge (catInfty.δ 0 (catInfty.δ 2 s)) (catInfty.δ 0 (catInfty.δ 0 s)) :=
    .mk (catInfty.δ 0 s) (δ_comp_δ_apply (i := 0) (j := 1) (Fin.zero_le _) s).symm rfl
  let g : Edge (catInfty.δ 1 (catInfty.δ 2 s)) (catInfty.δ 0 (catInfty.δ 0 s)) :=
    .mk (catInfty.δ 1 s) (δ_comp_δ_self_apply (i := 1) s) (δ_comp_δ_self_apply (i := 0) s).symm
  exact ⟨_, _, _, e, f, g, rfl, rfl, rfl, equivalentFunctors_comp (.mk s rfl rfl rfl)⟩

/-- The functor given by a degenerate edge. -/
lemma functor_id (x : catInfty.{u} _⦋0⦌) : functor (Edge.id x) = 𝟙 (obj x) := by
  refine (congrArg CatInftyΔ.toQCat.map ?_).trans (CatInftyΔ.toQCat.map_id _)
  refine edgeMk_injective (Edge.ext ((edgeMk_hom_edge _).trans ?_))
  rw [edgeMk_edge, ← nerve.edgeMk_edge, nerve.edgeMk_id]
  refine .trans ?_ (congrArg Edge.edge (Edge.map_id (nerveEquiv.symm _) (fromNerve _))).symm
  exact congrArg (fun x ↦ (Edge.id x).edge)
    (((vertexEquiv _).symm_apply_apply x).symm.trans (vertexEquiv_symm_apply _ _))

/-- The functor given by an equivalence of Cat∞ is a categorical equivalence. -/
theorem isCategoricalEquivalence_functor {x y : catInfty.{u} _⦋0⦌} {e : Edge x y}
    (he : e.IsEquivalence) : IsCategoricalEquivalence (functor e) := by
  have h₁ := equivalentFunctors_comp he.invStruct.homInvId
  have h₂ := equivalentFunctors_comp he.invStruct.invHomId
  rw [functor_id] at h₁ h₂
  obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1 h₁
  obtain ⟨b, hb⟩ := EquivalentFunctors.iff_exists_edge.1 h₂
  exact isCategoricalEquivalence_of_isEquivalence_comp (functor he.invStruct.inv) ha hb

/-- A property of the functor of an edge depends only on the edge. -/
lemma prop_functor_iff_of_edge_eq (W : MorphismProperty QCat.{u}) {x y x' y' : catInfty.{u} _⦋0⦌}
    {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge) : W (functor e) ↔ W (functor e') := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  rw [Edge.ext h]

/-- The functor of an edge between vertices given by quasicategories. -/
private lemma prop_functor_iff (W : MorphismProperty QCat.{u}) {x y : catInfty.{u} _⦋0⦌}
    (e : Edge x y) {X Y : CatInftyΔ.{u}} (hx : x = (vertexEquiv _).symm X)
    (hy : y = (vertexEquiv _).symm Y) :
    W (functor e) ↔ W (CatInftyΔ.toQCat.map (homEquiv (e.ofEq hx hy))) := by
  obtain rfl : vertexEquiv _ x = X := (Equiv.eq_symm_apply _).1 hx
  obtain rfl : vertexEquiv _ y = Y := (Equiv.eq_symm_apply _).1 hy
  rfl

/-- The functor given by the edge of a morphism of the simplicial presentation of Cat∞. -/
lemma arrow_functor_edgeMk {X Y : CatInftyΔ.{u}} (f : X ⟶ Y) :
    Arrow.mk (functor (edgeMk f)) = Arrow.mk (CatInftyΔ.toQCat.map f) := by
  let W : MorphismProperty QCat.{u} := fun _ _ g ↦ Arrow.mk g = Arrow.mk (CatInftyΔ.toQCat.map f)
  refine (prop_functor_iff W _ rfl rfl).2 ?_
  exact congrArg (fun g ↦ Arrow.mk (CatInftyΔ.toQCat.map g)) (homEquiv_edgeMk f)

/-- The functor given by an edge with the same underlying simplex as the edge of a morphism of the
simplicial presentation of Cat∞. -/
lemma arrow_functor_eq {x y : catInfty.{u} _⦋0⦌} (e : Edge x y) {X Y : CatInftyΔ.{u}} (f : X ⟶ Y)
    (h : e.edge = (edgeMk f).edge) :
    Arrow.mk (functor e) = Arrow.mk (CatInftyΔ.toQCat.map f) :=
  (prop_functor_iff_of_edge_eq
    (fun _ _ g ↦ Arrow.mk g = Arrow.mk (CatInftyΔ.toQCat.map f)) h).2 (arrow_functor_edgeMk f)

end catInfty

namespace CatInftyΔ

variable (P : ObjectProperty QCat.{u}) (W : FunctorProperty.{u}) [W.IsMultiplicative]

variable {P W} in
/-- The vertices of a subquasicategory of Cat∞. -/
lemma property_obj (x : nerve P W _⦋0⦌) : P (catInfty.obj ((ι P W).app _ x)) := by
  have h := vertexEquiv_map_inclusion (fun X ↦ P (toQCat.obj X)) (W.inverseImage toQCat) x
  exact (congrArg (fun X ↦ P (toQCat.obj X)) h).mpr (restrictedVertexEquiv _ _ x).property

variable {P W} in
/-- The edges of a subquasicategory of Cat∞. -/
lemma property_functor {x y : nerve P W _⦋0⦌} (e : Edge x y) :
    W (catInfty.functor (e.map (ι P W))) := by
  obtain ⟨X, rfl⟩ := (vertexEquiv _).symm.surjective x
  obtain ⟨Y, rfl⟩ := (vertexEquiv _).symm.surjective y
  refine (catInfty.prop_functor_iff W _ (simplicialNerveMap_app_vertexEquiv_symm _ X)
    (simplicialNerveMap_app_vertexEquiv_symm _ Y)).2 ?_
  have h := homEquiv_map_inclusion (fun X ↦ P (toQCat.obj X)) (W.inverseImage toQCat) e
  exact (congrArg (fun f ↦ W (toQCat.map f)) h).mpr (restrictedEdgeEquiv _ _ X Y e).property

variable {P W} in
/-- The functor of an edge of a subquasicategory of Cat∞. -/
lemma prop_functor_map_ι_iff (Q : MorphismProperty QCat.{u}) {X Y : QCat.{u}} (hX : P X)
    (hY : P Y) (e : Edge (vertex P W X hX) (vertex P W Y hY)) :
    Q (catInfty.functor (e.map (ι P W))) ↔ Q (edgeEquiv P W hX hY e).val := by
  rw [edgeEquiv_val]
  exact catInfty.prop_functor_iff Q _ _ _

variable {P W} in
/-- An edge of Cat∞ belongs to a subquasicategory if its end points and its functor do. -/
lemma exists_comp_ι_eq {x y : catInfty.{u} _⦋0⦌} (e : Edge x y) (hx : P (catInfty.obj x))
    (hy : P (catInfty.obj y)) (he : W (catInfty.functor e)) :
    ∃ e' : Δ[1] ⟶ nerve P W, e' ≫ ι P W = SSet.yonedaEquiv.symm e.edge := by
  let X : subcategory P W := ⟨⟨vertexEquiv _ x⟩, hx⟩
  let Y : subcategory P W := ⟨⟨vertexEquiv _ y⟩, hy⟩
  let f : X ⟶ Y := ObjectProperty.homMk ⟨catInfty.hom e, he⟩
  refine ⟨SSet.yonedaEquiv.symm (edgeMk f).edge, ?_⟩
  rw [SSet.yonedaEquiv_symm_comp]
  refine congrArg _ ?_
  have h := homEquiv_map_inclusion (fun X ↦ P (toQCat.obj X)) (W.inverseImage toQCat) (edgeMk f)
  rw [restrictedEdgeEquiv_edgeMk] at h
  have h' := congrArg Edge.edge (homEquiv.injective (h.trans (homEquiv_edgeMk _).symm))
  exact ((Edge.ofEq_edge _ _ _).symm.trans h').trans (catInfty.edgeMk_hom_edge e)

/-- **Subquasicategories of Cat∞ are determined by edges**, if the class of functors is invariant
under equivalence. -/
theorem isDeterminedByEdges_ι
    (hW : ∀ ⦃X Y : QCat.{u}⦄ ⦃f g : X ⟶ Y⦄, EquivalentFunctors f.hom g.hom → W f → W g) :
    IsDeterminedByEdges (ι P W) := fun _ f hf ↦
  exists_comp_simplicialNerveMap_inclusion_eq (W := W.inverseImage toQCat)
    (fun _ _ _ _ e h ↦ hW (catInfty.equivalentFunctors_of_edge e) h) f hf

end CatInftyΔ

end SSet
