/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Tautological
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.CoherentValue

/-!
# Coherent points of the copresheaves of multilinear functors

Let `M` be a diagram of simplicial sets with projections to factors. An element of the copresheaf of
functors out of `M l` that are multilinear over the projections, at a sequence `Y`, is a map of
finite pointed sets together with a family of functors `M l ⟶ Y j`. Such a family is a functor from
`M l` to the product of the members of `Y`, and this gives a morphism to the copresheaf
`Y ↦ Fun(M l, ∏ Y)^≃`. A coherent point is determined by its image under this morphism and by the
underlying maps of finite pointed sets. Conversely, a coherent point of `Y ↦ Fun(M l, ∏ Y)^≃`,
together with compatible maps of finite pointed sets over which its values are multilinear, comes
from a coherent point of the copresheaf of multilinear functors.

## Main definitions

* `SSet.MultilinearDiagram.toCotensor M l`: the morphism of copresheaves.
* `CategoryTheory.SimplicialCopresheaf.CoherentPoint.vertexAt`: the values of a coherent point.
* `SSet.MultilinearDiagram.liftPoint`: the lift of a coherent point.

## Main results

* `SSet.MultilinearDiagram.points_ext`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' v u

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Simplicial SimplicialCategory SimplicialNerve TauCeti

namespace CategoryTheory.SimplicialCopresheaf.CoherentPoint

open SSet

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {M N : SimplicialCopresheaf C}
  {n m : ℕ} {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C}

/-- The set `{i}`, as a set with greatest element `i`. -/
@[expose]
def topSingleton {L : Type v} [LinearOrder L] (i : L) : TopSet i := ⟨{i}, rfl, fun _ hk ↦ hk.le⟩

/-- The value of a coherent point at an object of its diagram. -/
@[expose]
def vertexAt (a : CoherentPoint M F) (i : ULift.{v} (Fin (n + 1))) : (M.obj (F.obj ⟨i⟩)) _⦋0⦌ :=
  (a.app i).app (op ⦋0⦌) (nerveEquiv.symm (topSingleton i))

lemma vertexAt_zero {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C}
    (a : CoherentPoint M F) : a.vertexAt ⟨0⟩ = a.vertex := a.vertex_eq.symm

lemma vertexAt_postcomp (a : CoherentPoint M F) (φ : Hom M N) (i : ULift.{v} (Fin (n + 1))) :
    (a.postcomp φ).vertexAt i = (φ.app _).app _ (a.vertexAt i) := rfl

lemma vertexAt_restrict (a : CoherentPoint M F)
    (θ : ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (n + 1))) (i : ULift.{v} (Fin (m + 1))) :
    (a.restrict θ).vertexAt i = a.vertexAt (θ i) :=
  congrArg ((a.app (θ i)).app (op ⦋0⦌)) (nerve.ext_of_isThin (C := TopSet (θ i))
    (funext fun _ ↦ Subtype.ext Set.image_singleton))

/-- Every value of a coherent point receives an edge from the value at the object. -/
lemma nonempty_edge_vertexAt (a : CoherentPoint M F) (i : ULift.{v} (Fin (n + 1)))
    (S : (nerve (TopSet i)) _⦋0⦌) :
    Nonempty (Edge (a.vertexAt i) ((a.app i).app (op ⦋0⦌) S)) := by
  let S' : TopSet i := nerveEquiv S
  have h : topSingleton i ≤ S' := by
    rintro _ rfl
    exact S'.property.1
  exact ⟨((nerve.edgeMk (homOfLE h)).map (a.app i)).ofEq rfl
    (congrArg _ (nerveEquiv.symm_apply_apply S))⟩

end CategoryTheory.SimplicialCopresheaf.CoherentPoint

namespace SSet

open MultilinearOperators SimplicialCopresheaf

/-- A family of simplices of the maximal Kan complexes of the functor quasicategories gives one for
the product. -/
lemma piObj.ihomLift_app_mem_core {J : Type} (A : SSet.{u}) (Y : J → SSet.{u})
    {k : SimplexCategoryᵒᵖ} {x : ∀ j, ((ihom A).obj (Y j)).obj k}
    (hx : ∀ j, x j ∈ ((ihom A).obj (Y j)).core.obj k) :
    (ihomLift A Y).app k x ∈ ((ihom A).obj (piObj Y)).core.obj k := by
  refine image_core_le (ihomLift A Y) _ ⟨x, (mem_core_iff _).2 fun f ↦ ?_, rfl⟩
  exact piObj.isEquivalence_of_forall _ fun j ↦ (mem_core_iff _).1 (hx j) f

/-- The value of the composite of a simplex of functors with a map. -/
lemma ihom_map_app_app {A Y Z : SSet.{u}} (p : Y ⟶ Z) {k c : SimplexCategoryᵒᵖ}
    (x : ((ihom A).obj Y).obj k) (a : k ⟶ c) (z : A.obj c) :
    Functor.HomObj.app (((ihom A).map p).app k x) c a z = p.app c (Functor.HomObj.app x c a z) :=
  rfl

/-- Functors equivalent to multilinear functors are multilinear. -/
lemma IsMultilinearOver.of_equivalentFunctors {ι : Type w'} {K : ι → SSet.{u}} {I : Type}
    {A : I → SSet.{u}} {T D : SSet.{u}} {q : ∀ i, T ⟶ A i} {F G : T ⟶ D}
    (hF : IsMultilinearOver K q F) (h : EquivalentFunctors G F) : IsMultilinearOver K q G := by
  obtain ⟨g, hg, hg'⟩ := hF
  exact ⟨g, hg, h.trans hg'⟩

namespace MultilinearDiagram

attribute [local instance] uliftCategory

variable {ι : Type w'} {K : ι → SSet.{u}} {L : Type u} [SmallCategory L]
  (M : MultilinearDiagram L) {P : SSet.{u} → Prop} [IsColimitClass K P]

/-- The functor to the product of the members of a sequence given by a multilinear family. -/
@[expose]
def toCotensor (l : L) :
    Hom (copresheaf K M P l) ((tautological K P).cotensor (M.functor.obj l)) where
  app Y :=
    { app k := ↾fun x ↦ ⟨(piObj.ihomLift (M.functor.obj l) Y.fam).app k fun j ↦ (x.2 j).val,
        piObj.ihomLift_app_mem_core _ _ fun j ↦ (x.2 j).property.2⟩
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
        (NatTrans.naturality_apply (piObj.ihomLift (M.functor.obj l) Y.fam) θ
          fun j ↦ (x.2 j).val) }
  naturality Y Z := by
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext (Functor.functorHom_ext fun c a ↦ ?_))
    ext z
    refine funext fun j ↦ ?_
    exact congrArg (fun p : k ⟶ c ↦ Functor.HomObj.app (x.2.2 j).val c p
      fun i ↦ Functor.HomObj.app (x.1.2 i.val).val c a z) (Category.comp_id a).symm

variable {M}

lemma toCotensor_app_app {l : L} {Y : MultilinearOperators K P} {k c : SimplexCategoryᵒᵖ}
    (x : (values K M P l Y).obj k) (a : k ⟶ c) (z : (M.functor.obj l).obj c) (j : Fin Y.idx.len) :
    Functor.HomObj.app (((toCotensor M l).app Y).app k x).val c a z j =
      Functor.HomObj.app (x.2 j).val c a z := rfl

/-- An element is determined by its underlying map and its image in the product. -/
lemma values_ext_of_toCotensor {l : L} {Y : MultilinearOperators K P} {k : SimplexCategoryᵒᵖ}
    {x y : (values K M P l Y).obj k} (h : ∀ i, (x.1.toFun i).val = (y.1.toFun i).val)
    (h' : ((toCotensor M l).app Y).app k x = ((toCotensor M l).app Y).app k y) : x = y := by
  refine values_ext (FinPointed.hom_ext fun i ↦ Fin.ext (h i)) fun j ↦ ?_
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext z
  exact congrFun (congrArg (fun w : (((tautological K P).cotensor (M.functor.obj l)).obj Y).obj k ↦
    (show (piObj Y.fam).obj c from Functor.HomObj.app w.val c a z)) h') j

/-- The underlying maps of finite pointed sets of the values of a coherent point are constant. -/
lemma app_fst_eq_vertexAt {l : L} {n : ℕ} {F : EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin (n + 1)))) (MultilinearOperators K P)}
    (a : CoherentPoint (copresheaf K M P l) F) (i : ULift.{u} (Fin (n + 1)))
    {k : SimplexCategoryᵒᵖ} (S : (nerve (TopSet i)).obj k) :
    ((a.app i).app k S).1 = (a.vertexAt i).1 := by
  let v : k ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ k.unop 0).op
  obtain ⟨e⟩ := a.nonempty_edge_vertexAt i ((nerve (TopSet i)).map v S)
  have h : ((a.app i).app (op ⦋0⦌) ((nerve (TopSet i)).map v S)).1 = ((a.app i).app k S).1 :=
    congrArg Sigma.fst (NatTrans.naturality_apply (a.app i) v S)
  have h' : ((values K M P l (F.obj ⟨i⟩)).δ 0 e.edge).1 =
    ((values K M P l (F.obj ⟨i⟩)).δ 1 e.edge).1 := rfl
  exact h.symm.trans ((congrArg Sigma.fst e.tgt_eq).symm.trans
    (h'.trans (congrArg Sigma.fst e.src_eq)))

/-- **Coherent points of the copresheaf of multilinear functors** are determined by the underlying
maps of finite pointed sets and by the functors to the products. -/
lemma points_ext {l : L} {n : SimplexCategoryᵒᵖ} {x y : (points (copresheaf K M P l)).obj n}
    (h : (toCotensor M l).pointsMap.app n x = (toCotensor M l).pointsMap.app n y)
    (h' : ∀ (i : ULift.{u} (Fin (n.unop.len + 1))) (a : Fin ((M.index.obj l).len + 1)),
      ((x.2.vertexAt i).1.toFun a).val = ((y.2.vertexAt i).1.toFun a).val) : x = y := by
  obtain ⟨F, a⟩ := x
  obtain ⟨F', a'⟩ := y
  obtain rfl : F = F' := congrArg Sigma.fst h
  have h₁ : a.postcomp (toCotensor M l) = a'.postcomp (toCotensor M l) :=
    eq_of_heq (Sigma.mk.inj h).2
  refine congrArg (Sigma.mk F) (CoherentPoint.ext fun i ↦ NatTrans.ext (funext fun k ↦
    ConcreteCategory.hom_ext _ _ fun S ↦ values_ext_of_toCotensor (fun r ↦ ?_) ?_))
  · refine (congrArg (fun f : _ ⟶ _ ↦ (FinPointed.Hom.toFun f r).val)
      (app_fst_eq_vertexAt a i S)).trans ((h' i r).trans ?_)
    exact (congrArg (fun f : _ ⟶ _ ↦ (FinPointed.Hom.toFun f r).val)
      (app_fst_eq_vertexAt a' i S)).symm
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun b ↦ b.app i) h₁) k) S

/-- The morphisms to `Y ↦ Fun(M l, ∏ Y)^≃` are natural in `l`. -/
lemma diagram_map_pointsMap_toCotensor [∀ l i, Quasicategory (M.factor l i)]
    (hM : M.IsMultilinear K) {l l' : L} (β : l ⟶ l') :
    ((hM.diagram P).map (l := .up l) (l' := .up l') β).pointsMap ≫ (toCotensor M l).pointsMap =
      (toCotensor M l').pointsMap ≫
        ((tautological K P).cotensorMap (M.functor.map β)).pointsMap := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨F, a⟩ ↦
    congrArg (Sigma.mk F) (CoherentPoint.ext fun i ↦ NatTrans.ext (funext fun k ↦
      ConcreteCategory.hom_ext _ _ fun S ↦ Subtype.ext (Functor.functorHom_ext fun c t ↦ ?_))))
  ext z
  refine .trans ?_ (cotensorMap_app_app _ (M.functor.map β) _ _ t z).symm
  exact funext fun j ↦ pre_app_app_app (M.functor.map β) (((a.app i).app k S).2 j).val t z

section lift

variable {l : L} {n : ℕ} {F : EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin (n + 1)))) (MultilinearOperators K P)}

/-- The components of the values of a coherent point are functors in a given family of
multilinear functors. -/
private lemma component_mem (b : CoherentPoint ((tautological K P).cotensor (M.functor.obj l)) F)
    (i : ULift.{u} (Fin (n + 1))) (d : M.index.obj l ⟶ (F.obj ⟨i⟩).idx)
    (hb : ∀ j, IsMultilinearOver K (M.fiberProjections d j)
      (ihomObj₀Equiv _ _ (b.vertexAt i).val ≫ piObj.proj (F.obj ⟨i⟩).fam j))
    {k : SimplexCategoryᵒᵖ} (S : (nerve (TopSet i)).obj k) (j : Fin (F.obj ⟨i⟩).idx.len) :
    ((ihom (M.functor.obj l)).map (piObj.proj (F.obj ⟨i⟩).fam j)).app k ((b.app i).app k S).val ∈
      (multilinearOver K ((F.obj ⟨i⟩).fam j) (M.fiberProjections d j)).obj k := by
  have : ((F.obj ⟨i⟩).fam j).Quasicategory := IsColimitClass.quasicategory K ((F.obj ⟨i⟩).prop j)
  refine ⟨(mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ ?_,
    image_core_le _ _ ⟨_, ((b.app i).app k S).property, rfl⟩⟩
  obtain ⟨e⟩ := b.nonempty_edge_vertexAt i ((nerve (TopSet i)).map v.op S)
  let f := (Subcomplex.ι _ ≫ (ihom (M.functor.obj l)).map (piObj.proj (F.obj ⟨i⟩).fam j) :
    (((ihom (M.functor.obj l)).obj (piObj (F.obj ⟨i⟩).fam)).core : SSet) ⟶ _)
  have he : (e.map f).IsEquivalence :=
    (Edge.isEquivalence_iff_of_edge_eq rfl).1 (((core.isEquivalence e).map (Subcomplex.ι _)).map
      ((ihom (M.functor.obj l)).map (piObj.proj (F.obj ⟨i⟩).fam j)))
  refine (hb j).of_equivalentFunctors (EquivalentFunctors.iff_exists_edge.2
    ⟨(e.map f).ofEq ?_ ?_, (Edge.isEquivalence_ofEq_iff _ _).2 he⟩).symm
  · exact (Equiv.eq_symm_apply _).2 (ihomObj₀Equiv_ihom_map_app _ _ _)
  · refine (Equiv.eq_symm_apply _).2 (congrArg (ihomObj₀Equiv _ _) ?_)
    refine .trans ?_ (NatTrans.naturality_apply
      ((ihom (M.functor.obj l)).map (piObj.proj (F.obj ⟨i⟩).fam j)) v.op _)
    exact congrArg (fun w : (((tautological K P).cotensor (M.functor.obj l)).obj (F.obj ⟨i⟩)) _⦋0⦌ ↦
      ((ihom (M.functor.obj l)).map (piObj.proj (F.obj ⟨i⟩).fam j)).app _ w.val)
        (NatTrans.naturality_apply (b.app i) v.op S)

/-- **Lifts of coherent points.** Let `b` be a coherent point of the copresheaf
`Y ↦ Fun(M l, ∏ Y)^≃`, and let `d i` be compatible maps of finite pointed sets, over which the
values of `b` at the objects are multilinear. Then `b` and `d` form a coherent point of the
copresheaf of multilinear functors. -/
def liftPoint (b : CoherentPoint ((tautological K P).cotensor (M.functor.obj l)) F)
    (d : ∀ i, M.index.obj l ⟶ (F.obj ⟨i⟩).idx)
    (hd : ∀ (i j : ULift.{u} (Fin (n + 1))) (_ : i ≤ j) (k : SimplexCategoryᵒᵖ)
      (p : ((⟨i⟩ : SimplicialThickening (ULift.{u} (Fin (n + 1)))) ⟶[SSet] ⟨j⟩).obj k),
      d i ≫ (show (mapping (F.obj ⟨i⟩) (F.obj ⟨j⟩)).obj k from (F.map ⟨i⟩ ⟨j⟩).app k p).1 = d j)
    (hb : ∀ i j, IsMultilinearOver K (M.fiberProjections (d i) j)
      (ihomObj₀Equiv _ _ (b.vertexAt i).val ≫ piObj.proj (F.obj ⟨i⟩).fam j)) :
    CoherentPoint (copresheaf K M P l) F where
  app i :=
    { app k := ↾fun S ↦ ⟨d i, fun j ↦ ⟨_, component_mem b i (d i) (hb i) S j⟩⟩
      naturality k k' θ := ConcreteCategory.hom_ext _ _ fun S ↦ by
        refine Sigma.ext rfl (heq_of_eq (funext fun j ↦ Subtype.ext ?_))
        refine .trans ?_ (NatTrans.naturality_apply
          ((ihom (M.functor.obj l)).map (piObj.proj (F.obj ⟨i⟩).fam j)) θ _)
        exact congrArg (fun w : (((tautological K P).cotensor (M.functor.obj l)).obj
          (F.obj ⟨i⟩)).obj k' ↦ ((ihom (M.functor.obj l)).map
            (piObj.proj (F.obj ⟨i⟩).fam j)).app _ w.val) (NatTrans.naturality_apply (b.app i) θ S) }
  comp i j h := by
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun S ↦ ?_)
    refine values_ext (hd i j h k ((nerveMap (tailPath i j h)).app k S)).symm fun r ↦ ?_
    refine Functor.functorHom_ext fun c a ↦ ?_
    ext z
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (b.comp i j h) k) S
    refine (congrFun (congrArg (fun w : (((tautological K P).cotensor (M.functor.obj l)).obj
      (F.obj ⟨j⟩)).obj k ↦ (show (piObj (F.obj ⟨j⟩).fam).obj c from
        Functor.HomObj.app w.val c a z)) h₁) r).trans ?_
    let q := (nerveMap (tailPath i j h)).app k S
    let y : ((tautological K P).cotensor (M.functor.obj l)).obj (F.obj ⟨i⟩) |>.obj k :=
      (b.app i).app k ((nerveMapOrderHom (TopSet.trunc i j)).app k S)
    exact congrArg (fun p : k ⟶ c ↦ Functor.HomObj.app
      ((show (mapping (F.obj ⟨i⟩) (F.obj ⟨j⟩)).obj k from (F.map ⟨i⟩ ⟨j⟩).app k q).2 r).val c p
        fun t ↦ (show (piObj (F.obj ⟨i⟩).fam).obj c from Functor.HomObj.app y.val c a z) t.val)
          (Category.comp_id a)

variable {b : CoherentPoint ((tautological K P).cotensor (M.functor.obj l)) F}
  {d : ∀ i, M.index.obj l ⟶ (F.obj ⟨i⟩).idx}
  {hd : ∀ (i j : ULift.{u} (Fin (n + 1))) (_ : i ≤ j) (k : SimplexCategoryᵒᵖ)
    (p : ((⟨i⟩ : SimplicialThickening (ULift.{u} (Fin (n + 1)))) ⟶[SSet] ⟨j⟩).obj k),
    d i ≫ (show (mapping (F.obj ⟨i⟩) (F.obj ⟨j⟩)).obj k from (F.map ⟨i⟩ ⟨j⟩).app k p).1 = d j}
  {hb : ∀ i j, IsMultilinearOver K (M.fiberProjections (d i) j)
    (ihomObj₀Equiv _ _ (b.vertexAt i).val ≫ piObj.proj (F.obj ⟨i⟩).fam j)}

lemma liftPoint_postcomp : (liftPoint b d hd hb).postcomp (toCotensor M l) = b :=
  CoherentPoint.ext fun _ ↦ NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Subtype.ext rfl)

lemma liftPoint_app_fst (i : ULift.{u} (Fin (n + 1))) {k : SimplexCategoryᵒᵖ}
    (S : (nerve (TopSet i)).obj k) :
    (((liftPoint b d hd hb).app i).app k S).1 = d i := by
  rfl

end lift

end MultilinearDiagram

end SSet
