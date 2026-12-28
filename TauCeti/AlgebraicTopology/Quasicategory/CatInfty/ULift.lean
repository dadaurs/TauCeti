/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.ULift
public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.OfMono
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ULift
import TauCeti.AlgebraicTopology.SimplicialNerve.TrivialFibration

/-!
# The universe lift as a functor between subcategories of `Cat∞`

The universe lift of quasicategories defines a functor from the universe lift of `Cat∞` to the
`Cat∞` of the larger universe. We construct it for all subcategories of `Cat∞` given by a class of
objects and a class of functors, and we show that it is fully faithful.

## Main definitions

* `SSet.uliftHom X Y`: the universe lift of the simplicial set of maps from `X` to `Y`.
* `SSet.CatInftyΔ.uliftSubcategory`: the simplicial functor.
* `SSet.CatInftyΔ.uliftNerve`: the induced functor of quasicategories.

## Main results

* `SSet.CatInftyΔ.isWeakHomotopyEquivalence_rightMappingSpace_map_uliftNerve`: the universe lift is
  fully faithful.

## References

* J. Lurie, *Higher Topos Theory*, Section 3.
-/

public section

open CategoryTheory SimplicialCategory SimplicialNerve MonoidalClosed MonoidalCategory
  MorphismProperty Simplicial SSet.QCat Limits Opposite EnrichedCategory

universe v u

namespace SSet

/-- The universe lift of an edge is an equivalence exactly when the edge is an equivalence. -/
lemma Edge.isEquivalence_uliftEquiv_iff {C : SSet.{u}} {x y : C _⦋0⦌} (e : C.Edge x y) :
    (Edge.uliftEquiv.{v} e).IsEquivalence ↔ e.IsEquivalence := by
  constructor
  · intro h
    let I := h.invStruct
    obtain ⟨f, hf⟩ := Edge.uliftEquiv.surjective I.inv
    have s : CompStruct (uliftEquiv.{v} e) (uliftEquiv f) (uliftEquiv (.id x)) := by
      rw [Edge.uliftEquiv_id, hf]
      exact I.homInvId
    have t : CompStruct (uliftEquiv.{v} f) (uliftEquiv e) (uliftEquiv (.id y)) := by
      rw [Edge.uliftEquiv_id, hf]
      exact I.invHomId
    obtain ⟨s⟩ := Edge.nonempty_compStruct_uliftEquiv_iff.1 ⟨s⟩
    obtain ⟨t⟩ := Edge.nonempty_compStruct_uliftEquiv_iff.1 ⟨t⟩
    exact InvStruct.isEquivalence ⟨f, s, t⟩
  · intro h
    let I := h.invStruct
    obtain ⟨s⟩ := Edge.nonempty_compStruct_uliftEquiv_iff.{v}.2 ⟨I.homInvId⟩
    obtain ⟨t⟩ := Edge.nonempty_compStruct_uliftEquiv_iff.{v}.2 ⟨I.invHomId⟩
    rw [Edge.uliftEquiv_id] at s t
    exact InvStruct.isEquivalence ⟨_, s, t⟩

/-- A simplex lies in the core exactly when its universe lift does. -/
lemma uliftFunctorObjEquiv_mem_core_iff {C : SSet.{u}} {n : SimplexCategoryᵒᵖ} (s : C.obj n) :
    C.uliftFunctorObjEquiv.{v} n s ∈ (uliftFunctor.{v}.obj C).core.obj n ↔
      s ∈ C.core.obj n := by
  rw [mem_core_iff, mem_core_iff]
  refine forall_congr' fun f ↦ ?_
  refine Iff.trans ?_ (Edge.isEquivalence_uliftEquiv_iff.{v} (Edge.mk' (C.map f.op s)))
  exact Edge.isEquivalence_iff_of_edge_eq
    (e := Edge.mk' ((uliftFunctor.{v}.obj C).map f.op (C.uliftFunctorObjEquiv _ s)))
    (e' := Edge.uliftEquiv.{v} (Edge.mk' (C.map f.op s))) (by
    rw [Edge.mk'_edge, Edge.uliftEquiv_edge, Edge.mk'_edge,
      uliftFunctor_obj_map_uliftFunctorObjEquiv])

/-- An isomorphism preserves and detects the simplices of the core. -/
lemma app_mem_core_iff {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] {n : SimplexCategoryᵒᵖ}
    (s : X.obj n) : f.app n s ∈ Y.core.obj n ↔ s ∈ X.core.obj n := by
  refine ⟨fun h ↦ ?_, fun h ↦ image_core_le f _ ⟨s, h, rfl⟩⟩
  have := image_core_le (inv f) _ ⟨_, h, rfl⟩
  have hs : (inv f).app n (f.app n s) = s :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id f) n) s
  rwa [hs] at this

/-- The universe lift of the simplicial set of maps `X ⟶ Y` is the simplicial set of maps between
the universe lifts. -/
@[expose]
def uliftHom (X Y : SSet.{u}) : uliftFunctor.{v}.obj (sHom X Y) ⟶
    sHom (uliftFunctor.{v}.obj X) (uliftFunctor.{v}.obj Y) where
  app n := ↾fun σ ↦
    { app c a := ↾fun x ↦ ⟨σ.down.app c a x.down⟩
      naturality f a := by
        ext x
        exact ULift.ext (congr($(σ.down.naturality f a) x.down)) }
  naturality n m f := by
    ext σ
    rfl

instance (X Y : SSet.{u}) : IsIso (uliftHom.{v} X Y) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n ↦ (isIso_iff_bijective _).2 ⟨fun σ τ h ↦ ?_,
    fun σ ↦ ⟨⟨⟨fun c a ↦ ↾fun x ↦ (σ.app c a ⟨x⟩).down, fun f a ↦ ?_⟩⟩, rfl⟩⟩
  · refine ULift.ext (Functor.functorHom_ext fun c a ↦ ?_)
    ext x
    exact congrArg (fun ρ : (sHom (uliftFunctor.{v}.obj X) (uliftFunctor.{v}.obj Y)).obj n
      ↦ (ρ.app c a ⟨x⟩).down) h
  · ext x
    exact congrArg ULift.down (congr($(σ.naturality f a) ⟨x⟩))

/-- The universe lift as a simplicial functor from the universe lift of the simplicial category of
simplicial sets. -/
@[expose]
def uliftSimplicialFunctor : EnrichedFunctor SSet.{max u v}
    (SimplicialULift.{max u v + 1} SSet.{u}) SSet.{max u v} where
  obj X := uliftFunctor.{v}.obj X.down
  map X Y := uliftHom.{v} X.down Y.down
  map_id X := by
    refine SSet.hom_ext fun n ↦ ?_
    ext p
    rfl
  map_comp X Y Z := by
    refine SSet.hom_ext fun n ↦ ?_
    ext p
    rfl

namespace QCat

/-- The universe lift of a quasicategory. -/
@[expose]
def ulift (X : QCat.{u}) : QCat.{max u v} := ⟨uliftFunctor.{v}.obj X.obj, inferInstance⟩

/-- The universe lift of a functor. -/
@[expose]
def uliftMap {X Y : QCat.{u}} (f : X ⟶ Y) : ulift.{v} X ⟶ ulift.{v} Y :=
  ObjectProperty.homMk (uliftFunctor.{v}.map f.hom)

lemma homEquiv'_uliftMap {X Y : QCat.{u}} (f : X ⟶ Y) :
    homEquiv' (ulift.{v} X) (ulift.{v} Y) (uliftMap f) =
      (uliftHom.{v} X.obj Y.obj).app _
        ((sHom X.obj Y.obj).uliftFunctorObjEquiv _ (homEquiv' X Y f)) :=
  congrArg ((uliftHom.{v} X.obj Y.obj).app _)
    (ULift.ext (uliftFunctorObjEquiv_down ..).symm :
      (⟨homEquiv' X Y f⟩ : (uliftFunctor.{v}.obj (sHom X.obj Y.obj)) _⦋0⦌) = _)

end QCat

private lemma exists_isIso_comp_eq {A A' B : SSet.{u}} (f : A ⟶ B) (g : A' ⟶ B)
    [hf : Mono f] [hg : Mono g] (h : Subcomplex.range f = Subcomplex.range g) :
    ∃ φ : A ⟶ A', IsIso φ ∧ φ ≫ g = f := by
  refine ⟨Subcomplex.toRange f ≫ (Subcomplex.eqToIso h).hom ≫ inv (Subcomplex.toRange g),
    inferInstance, ?_⟩
  have hg' : inv (Subcomplex.toRange g) ≫ g = (Subcomplex.range g).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  rw [Category.assoc, Category.assoc, hg']
  exact Subcomplex.toRange_ι f

namespace CatInftyΔ

section

variable {P : ObjectProperty QCat.{u}} {W : FunctorProperty.{u}} [W.IsMultiplicative]

/-- The simplices of the mapping spaces of a subcategory of `Cat∞`, as simplices of the simplicial
set of maps. -/
lemma mem_range_toSSet_map_iff {X Y : QCat.{u}} (hX : P X) (hY : P Y) {n : SimplexCategoryᵒᵖ}
    (s : (sHom X.obj Y.obj).obj n) :
    s ∈ (Subcomplex.range ((toSSet P W).map (objMk P W X hX) (objMk P W Y hY))).obj n ↔
      s ∈ (sHom X.obj Y.obj).core.obj n ∧ ∀ i : ⦋0⦌ ⟶ n.unop,
        W ((homEquiv' X Y).symm ((sHom X.obj Y.obj).map i.op s)) := by
  have hF (t : (sHom X.obj Y.obj).obj n) : t ∈ (functorsOfProperty W X Y).obj n ↔
      ∀ i : ⦋0⦌ ⟶ n.unop, W ((homEquiv' X Y).symm ((sHom X.obj Y.obj).map i.op t)) :=
    mem_fullEnhancedSubcategory_obj_iff _ _
  rw [← sHomIso_hom_ι_ι P W hX hY]
  constructor
  · rintro ⟨t, rfl⟩
    let t' := (sHomIso P W hX hY).hom.app _ t
    exact ⟨image_core_le (functorsOfProperty W X Y).ι _ ⟨t'.val, t'.property, rfl⟩,
      (hF _).1 t'.val.property⟩
  · rintro ⟨h, h'⟩
    let t : (functorsOfProperty W X Y : SSet).obj n := ⟨s, (hF _).2 h'⟩
    have ht : t ∈ (functorsOfProperty W X Y : SSet).core.obj n :=
      (mem_core_iff _).2 fun f ↦ (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ _).1
        ((mem_core_iff _).1 h f)
    exact ⟨(sHomIso P W hX hY).inv.app _ ⟨t, ht⟩,
      ConcreteCategory.congr_hom (NatTrans.congr_app ((sHomIso P W hX hY).inv_hom_id_assoc
        ((functorsOfProperty W X Y : SSet).core.ι ≫ (functorsOfProperty W X Y).ι)) n) ⟨t, ht⟩⟩

variable {P' : ObjectProperty QCat.{max u v}} {W' : FunctorProperty.{max u v}} [W'.IsMultiplicative]
  (hP : ∀ X, P X → P' (ulift.{v} X))
  (hW : ∀ ⦃X Y : QCat.{u}⦄ (f : X ⟶ Y), P X → P Y → (W' (uliftMap.{v} f) ↔ W f))

/-- The simplicial functor to simplicial sets that sends a quasicategory to its universe lift. -/
noncomputable abbrev uliftToSSet (P : ObjectProperty QCat.{u}) (W : FunctorProperty.{u})
    [W.IsMultiplicative] : EnrichedFunctor SSet.{max u v}
      (SimplicialULift.{max u v + 1} (subcategory P W)) SSet.{max u v} :=
  (SimplicialULift.mapFunctor (toSSet P W)).comp SSet uliftSimplicialFunctor.{v, u}

include hW in
private lemma range_uliftToSSet_map {X Y : QCat.{u}} (hX : P X) (hY : P Y) :
    Subcomplex.range ((uliftToSSet.{v} P W).map ⟨objMk P W X hX⟩ ⟨objMk P W Y hY⟩) =
      Subcomplex.range ((toSSet P' W').map (objMk P' W' (ulift.{v} X) (hP X hX))
        (objMk P' W' (ulift.{v} Y) (hP Y hY))) := by
  ext n s
  have hb : Function.Bijective ((uliftHom.{v} X.obj Y.obj).app n) :=
    (isIso_iff_bijective _).1 ((NatTrans.isIso_iff_isIso_app (uliftHom.{v} X.obj Y.obj)).1
      inferInstance n)
  obtain ⟨s, rfl⟩ := hb.2 s
  obtain ⟨s, rfl⟩ := ((sHom X.obj Y.obj).uliftFunctorObjEquiv n).surjective s
  refine Iff.trans ?_ ((mem_range_toSSet_map_iff (P := P) (W := W) hX hY s).trans
    (Iff.trans (and_congr ?_ (forall_congr' fun i ↦ ?_)) (mem_range_toSSet_map_iff _ _ _).symm))
  · constructor
    · rintro ⟨⟨t⟩, ht⟩
      exact ⟨t, (congrArg ULift.down (hb.1 ht)).trans (uliftFunctorObjEquiv_down ..)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨t⟩, congrArg ((uliftHom.{v} X.obj Y.obj).app n)
        (ULift.ext (uliftFunctorObjEquiv_down ..).symm)⟩
  · exact (uliftFunctorObjEquiv_mem_core_iff s).symm.trans 
      (app_mem_core_iff (uliftHom.{v} X.obj Y.obj) _).symm
  · obtain ⟨F, hF⟩ := (homEquiv' X Y).surjective ((sHom X.obj Y.obj).map i.op s)
    have h : (sHom (ulift.{v} X).obj (ulift.{v} Y).obj).map i.op ((uliftHom.{v} X.obj Y.obj).app n
        ((sHom X.obj Y.obj).uliftFunctorObjEquiv n s)) =
          homEquiv' (ulift.{v} X) (ulift.{v} Y) (uliftMap F) := by
      rw [homEquiv'_uliftMap, hF, ← uliftFunctor_obj_map_uliftFunctorObjEquiv]
      exact (NatTrans.naturality_apply (uliftHom.{v} X.obj Y.obj) i.op _).symm
    refine Iff.trans ?_ (iff_of_eq (congrArg (fun t ↦ W' ((homEquiv' _ _).symm t)) h)).symm
    rw [← hF, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (hW F hX hY).symm

instance (X Y : SimplicialULift.{max u v + 1} (subcategory P W)) :
    Mono ((uliftToSSet.{v} P W).map X Y) := by
  have : Mono (uliftFunctor.{v}.map ((toSSet P W).map X.down Y.down)) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2 fun s t h ↦ ?_
    exact ULift.ext ((mono_iff_injective (((toSSet P W).map X.down Y.down).app n)).1
      inferInstance (congrArg ULift.down h))
  exact mono_comp (uliftFunctor.{v}.map ((toSSet P W).map X.down Y.down))
    (uliftHom.{v} ((toSSet P W).obj X.down) ((toSSet P W).obj Y.down))

variable (P W P' W') in
/-- The object of a subcategory of `Cat∞` given by the universe lift of a quasicategory. -/
noncomputable abbrev uliftObj (hP : ∀ X, P X → P' (ulift.{v} X))
    (X : SimplicialULift.{max u v + 1} (subcategory P W)) : subcategory P' W' :=
  objMk P' W' (ulift.{v} (toQCat.obj X.down.obj.obj)) (hP _ X.down.property)

include hW in
private lemma exists_uliftSubcategoryMap (X Y : SimplicialULift.{max u v + 1} (subcategory P W)) :
    ∃ φ : (X ⟶[SSet] Y) ⟶ (uliftObj P W P' W' hP X ⟶[SSet] uliftObj P W P' W' hP Y),
      IsIso φ ∧ φ ≫ (toSSet P' W').map _ _ = (uliftToSSet.{v} P W).map X Y :=
  exists_isIso_comp_eq (h := range_uliftToSSet_map hP hW X.down.property Y.down.property)
    (hf := inferInstanceAs (Mono ((uliftToSSet.{v} P W).map X Y)))
    (hg := inferInstanceAs (Mono ((toSSet P' W').map (uliftObj P W P' W' hP X)
      (uliftObj P W P' W' hP Y))))

/-- The simplicial functor between restrictions of the simplicial presentation of `Cat∞` given by
the universe lift of quasicategories. -/
noncomputable def uliftSubcategory : EnrichedFunctor SSet.{max u v}
    (SimplicialULift.{max u v + 1} (subcategory P W)) (subcategory P' W') :=
  .ofMono (uliftToSSet.{v} P W) (toSSet P' W') (uliftObj P W P' W' hP) (fun _ ↦ 𝟙 _)
    (fun K X ↦ by
      have : Mono (eHomWhiskerLeft SSet K (𝟙 ((uliftToSSet.{v} P W).obj X))) := by
        rw [eHomWhiskerLeft_id]
        infer_instance
      exact this)
    (fun X Y ↦ (exists_uliftSubcategoryMap hP hW X Y).choose) fun X Y ↦ by
      refine (congrArg (_ ≫ _ ≫ ·) (eHomWhiskerLeft_id SSet _ _)).trans (.trans ?_
        (congrArg (_ ≫ ·) (eHomWhiskerRight_id SSet _ _)).symm)
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        ((exists_uliftSubcategoryMap hP hW X Y).choose_spec.2.trans (Category.comp_id _).symm)

@[simp]
lemma uliftSubcategory_obj (X : SimplicialULift.{max u v + 1} (subcategory P W)) :
    (uliftSubcategory hP hW).obj X = uliftObj P W P' W' hP X := (rfl)

instance (X Y : SimplicialULift.{max u v + 1} (subcategory P W)) :
    IsIso ((uliftSubcategory hP hW).map X Y) :=
  (exists_uliftSubcategoryMap hP hW X Y).choose_spec.1

/-- The functor between subcategories of `Cat∞` given by the universe lift of quasicategories. -/
noncomputable def uliftNerve : uliftFunctor.{max u v + 1}.obj (nerve P W) ⟶ nerve P' W' :=
  (SimplicialULift.nerveIso.{max u v + 1, v} (subcategory P W)).hom ≫
    simplicialNerveMap (uliftSubcategory hP hW)

lemma uliftNerve_app_vertex (X : QCat.{u}) (hX : P X) :
    (uliftNerve hP hW).app _ ((nerve P W).uliftFunctorObjEquiv _ (vertex P W X hX)) =
      vertex P' W' (ulift.{v} X) (hP X hX) := by
  have h : (nerve P W).uliftFunctorObjEquiv.{max u v + 1} _ (vertex P W X hX) =
      (⟨vertex P W X hX⟩ : (uliftFunctor.{max u v + 1}.obj (nerve P W)) _⦋0⦌) :=
    ULift.ext (uliftFunctorObjEquiv_down ..)
  rw [h]
  refine (congrArg ((simplicialNerveMap (uliftSubcategory hP hW)).app _)
    (SimplicialULift.nerveIso_hom_app_vertexEquiv_symm (objMk P W X hX))).trans ?_
  exact simplicialNerveMap_app_vertexEquiv_symm _ _

/-- The universe lift is fully faithful. -/
theorem isWeakHomotopyEquivalence_rightMappingSpace_map_uliftNerve
    (x y : (uliftFunctor.{max u v + 1}.obj (nerve P W)) _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y (uliftNerve hP hW)) := by
  have h (X Y) : (monomorphisms SSet).rlp ((uliftSubcategory hP hW).map X Y) := fun _ _ i _ ↦
    inferInstance
  have hK (X Y : subcategory P W) : KanComplex (X ⟶[SSet] Y) :=
    instKanComplexSHomRestricted _ _ X Y
  have hK' (X Y : subcategory P' W') : KanComplex (X ⟶[SSet] Y) :=
    instKanComplexSHomRestricted _ _ X Y
  have hK'' (X Y : SimplicialULift.{max u v + 1} (subcategory P W)) : KanComplex (X ⟶[SSet] Y) :=
    inferInstanceAs (KanComplex (uliftFunctor.{v}.obj (X.down ⟶[SSet] Y.down)))
  have := isWeakHomotopyEquivalence_rightMappingSpace_map_simplicialNerveMap
    (uliftSubcategory hP hW) h
  rw [uliftNerve, rightMappingSpace.map_comp]
  infer_instance

end

end CatInftyΔ

end SSet
