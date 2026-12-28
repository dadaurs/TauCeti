/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift

/-!
# Quasicategories of compact objects in a larger universe

Let `κ` be a regular cardinal of the universe `w`. An essentially small idempotent complete
quasicategory `A` with `κ`-small colimits is equivalent to the quasicategory of `κ`-compact objects
of a `κ`-accessible quasicategory with small colimits. The construction of `Ind_κ` gives such a
quasicategory in the universe `w + 1`. Here it is lifted to every larger universe
(`SSet.IsRexObject.exists_isCategoricalEquivalence_compactPart_max`), and Gabriel–Ulmer duality is
extended accordingly (`SSet.isCategoricalEquivalence_compactObjectsFunctor_max`).
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w v u

namespace SSet

open QCat

variable {κ : Cardinal.{w}}

/-- The universe lift of a quasicategory. -/
@[expose]
def QCat.ulift (X : QCat.{u}) : QCat.{max u v} := ⟨uliftFunctor.{v}.obj X.obj, inferInstance⟩

/-- The universe lift of a functor. -/
@[expose]
def QCat.uliftMap {X Y : QCat.{u}} (f : X ⟶ Y) : QCat.ulift.{v} X ⟶ QCat.ulift.{v} Y :=
  ObjectProperty.homMk (uliftFunctor.{v}.map f.hom)

private lemma up_eq {X : SSet.{u}} {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    (ULift.up x : (uliftFunctor.{v}.obj X).obj m) = X.uliftFunctorObjEquiv.{v} m x :=
  (Equiv.symm_apply_eq _).1 (uliftFunctorObjEquiv_symm_eq_down X m (ULift.up x))

private lemma isCategoricalEquivalence_homMk {X Y : QCat.{u}} (e : X.obj ≅ Y.obj) :
    IsCategoricalEquivalence (ObjectProperty.homMk e.hom : X ⟶ Y) :=
  have : IsIso (ObjectProperty.homMk e.hom : X ⟶ Y) :=
    ⟨ObjectProperty.homMk e.inv, ObjectProperty.hom_ext _ e.hom_inv_id,
      ObjectProperty.hom_ext _ e.inv_hom_id⟩
  .of_isIso _

/-- The universe lift of a categorical equivalence is a categorical equivalence. -/
theorem QCat.IsCategoricalEquivalence.uliftMap {X Y : QCat.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) : IsCategoricalEquivalence (QCat.uliftMap.{v} f) := by
  rw [isCategoricalEquivalence_iff] at hf ⊢
  refine ⟨fun x y ↦ ?_, fun y ↦ ?_⟩
  · have := hf.1 x.down y.down
    have := IsWeakHomotopyEquivalence.ulift.{v} (rightMappingSpace.map x.down y.down f.hom)
    have h := rightMappingSpace.map_comp_uliftIso_hom.{u, v} x.down y.down f.hom
    have : IsWeakHomotopyEquivalence (rightMappingSpace.map (ULift.up x.down) (ULift.up y.down)
        (uliftFunctor.{v}.map f.hom) ≫ (rightMappingSpace.uliftIso.{u, v} _ _).hom) := by
      rw [h]
      infer_instance
    have hi : IsWeakHomotopyEquivalence
        (rightMappingSpace.uliftIso.{u, v} (f.hom.app _ x.down) (f.hom.app _ y.down)).hom :=
      .of_isIso _
    exact @IsWeakHomotopyEquivalence.of_postcomp _ _ _ _ _ hi this
  · obtain ⟨y, rfl⟩ := (Y.obj.uliftFunctorObjEquiv.{v} _).surjective y
    obtain ⟨x, e, he⟩ := hf.2 y
    have h := HomotopyCategory.nonempty_iso_mk_uliftFunctorObjEquiv_iff.{v}.2
      (HomotopyCategory.nonempty_iso_mk_iff.2 ⟨e, he⟩)
    rw [← uliftFunctor_map_uliftFunctorObjEquiv] at h
    exact ⟨X.obj.uliftFunctorObjEquiv _ x, HomotopyCategory.nonempty_iso_mk_iff.1 h⟩

/-- The `κ`-compact objects of the universe lift of a `κ`-accessible quasicategory form the universe
lift of the quasicategory of `κ`-compact objects. -/
theorem exists_isCategoricalEquivalence_ulift_compactPart (D : QCat.{max w u})
    [IsCardinalAccessible D.obj κ] :
    ∃ f : QCat.ulift.{v} (compactPart D κ) ⟶ compactPart (QCat.ulift.{v} D) κ,
      IsCategoricalEquivalence f := by
  have h' {n : ℕ} (s : D.obj _⦋n⦌) : D.obj.uliftFunctorObjEquiv.{v} _ s ∈
      ((uliftFunctor.{v}.obj D.obj).compactObjects κ).obj _ ↔
        s ∈ (D.obj.compactObjects κ).obj _ := by
    rw [mem_compactObjects_obj_iff, mem_compactObjects_obj_iff]
    refine forall_congr' fun i ↦ ?_
    rw [uliftFunctor_obj_map_uliftFunctorObjEquiv, isCardinalCompact_uliftFunctorObjEquiv_iff]
  have h {n : ℕ} (s : D.obj _⦋n⦌) : (ULift.up s : (uliftFunctor.{v}.obj D.obj) _⦋n⦌) ∈
      ((uliftFunctor.{v}.obj D.obj).compactObjects κ).obj _ ↔
        s ∈ (D.obj.compactObjects κ).obj _ :=
    (iff_of_eq (congrArg (· ∈ ((uliftFunctor.{v}.obj D.obj).compactObjects κ).obj _)
      (up_eq s))).trans (h' s)
  let F : uliftFunctor.{v}.obj (D.obj.compactObjects κ : SSet) ⟶
      ((uliftFunctor.{v}.obj D.obj).compactObjects κ : SSet) :=
    Subcomplex.lift (uliftFunctor.{v}.map (D.obj.compactObjects κ).ι) (by
      rintro ⟨n⟩ _ ⟨s, rfl⟩
      induction n using SimplexCategory.rec with | _ n
      exact (h _).2 s.down.property)
  have : IsIso F := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun ⟨n⟩ ↦ ?_
    induction n using SimplexCategory.rec with | _ n
    refine (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro s t hst
      exact ULift.ext (Subtype.ext (congrArg (fun z ↦ z.val.down) hst))
    · rintro ⟨s, hs⟩
      exact ⟨ULift.up ⟨s.down, (h _).1 hs⟩, rfl⟩
  let e := asIso F
  exact ⟨_, isCategoricalEquivalence_homMk (X := QCat.ulift.{v} (compactPart D κ))
    (Y := compactPart (QCat.ulift.{v} D) κ) e⟩

/-- If the universe lift of a simplicial set has `κ`-small colimits, then so does the simplicial
set. -/
theorem hasCardinalSmallColimits_of_uliftFunctor_obj {C : SSet.{u}}
    [(uliftFunctor.{v}.obj C).HasCardinalSmallColimits κ] : C.HasCardinalSmallColimits κ where
  exists_isColimit K hK p := by
    obtain ⟨φ, h, hφ⟩ := (exists_isColimitCocone_iff _).2
      (HasCardinalSmallColimits.exists_isColimit κ
        ((hasCardinalLT_N_uliftFunctor_obj_iff.{w, v} K).2 hK) (uliftFunctor.{v}.map p))
    obtain ⟨φ, rfl⟩ := uliftCocone_bijective.2 φ
    exact (exists_isColimitCocone_iff _).1 ⟨φ, uliftFunctor.{v}.map_injective (by
      rw [← inl_uliftCocone, h]), (isColimitCocone_uliftCocone_iff φ).1 hφ⟩

/-- **Essentially small quasicategories with `κ`-small colimits as quasicategories of `κ`-compact
objects.** Let `κ` be an uncountable regular cardinal. An essentially small idempotent complete
quasicategory with `κ`-small colimits, in any universe containing `w + 1`, is equivalent to the
quasicategory of `κ`-compact objects of a `κ`-accessible quasicategory with small colimits in the
same universe. -/
theorem IsRexObject.exists_isCategoricalEquivalence_compactPart_max (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) {A : QCat.{max (w + 1) v}} (hA : IsRexObject κ A) :
    ∃ D : QCat.{max (w + 1) v}, cardinalPresentableObjects.{w, max (w + 1) v} κ D ∧
      ∃ f : A ⟶ compactPart D κ, IsCategoricalEquivalence f := by
  obtain ⟨L, _, f, hf, hL⟩ := IsRexObject.exists_small_model.{w, max (w + 1) v} hA
  have : Quasicategory L := (quasicategory_uliftFunctor_obj_iff L).1 inferInstance
  let L₀ : QCat.{w + 1} := ⟨uliftFunctor.{w + 1}.obj L, inferInstance⟩
  have h₀ : IsCategoricalEquivalence (X := QCat.ulift.{v} L₀)
      (Y := ⟨uliftFunctor.{max (w + 1) v}.obj L, inferInstance⟩)
      (ObjectProperty.homMk (uliftFunctorCompIso.app L).hom) :=
    isCategoricalEquivalence_homMk (X := QCat.ulift.{v} L₀)
      (Y := ⟨uliftFunctor.{max (w + 1) v}.obj L, inferInstance⟩) (uliftFunctorCompIso.app L)
  have := hL.hasCardinalSmallColimits
  have : (uliftFunctor.{v}.obj L₀.obj).HasCardinalSmallColimits κ := h₀.hasCardinalSmallColimits
  have := hasCardinalSmallColimits_of_uliftFunctor_obj.{w, v} (κ := κ) (C := L₀.obj)
  obtain ⟨D, ⟨_, _⟩, g, hg⟩ := IsRexObject.exists_isCategoricalEquivalence_compactPart hκ
    (isRexObject_uliftFunctor.{w, w + 1} hκ' L)
  obtain ⟨t, ht⟩ := exists_isCategoricalEquivalence_ulift_compactPart.{w, v, w + 1} (κ := κ) D
  obtain ⟨e, -⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 (h₀.comp hf)
  exact ⟨QCat.ulift.{v} D, ⟨isCardinalAccessible_uliftFunctor_obj.{w, v, w + 1},
    hasColimitsOfSize_uliftFunctor_obj.{w, v, w + 1}⟩, _,
    ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩).comp
      (hg.uliftMap.{v}.comp ht)⟩

/-- **Gabriel–Ulmer duality in larger universes.** For an uncountable regular
cardinal `κ`, the functor `C ↦ C^κ` is a categorical equivalence from `PrLCardinal κ` to
`RexCardinal κ` in every universe containing `w + 1`. -/
theorem isCategoricalEquivalence_compactObjectsFunctor_max (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) :
    IsCategoricalEquivalence (X := ⟨PrLCardinal.{w, max (w + 1) v} κ, inferInstance⟩)
      (Y := ⟨RexCardinal.{w, max (w + 1) v} κ, inferInstance⟩)
      (ObjectProperty.homMk (compactObjectsFunctor.{w, max (w + 1) v} κ)) := by
  refine (isCategoricalEquivalence_iff _).2
    ⟨isWeakHomotopyEquivalence_rightMappingSpace_map_compactObjectsFunctor κ, fun y ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ : ∃ (A : QCat.{max (w + 1) v}) (hA : IsRexObject.{w} κ A),
      CatInftyΔ.vertex _ _ A hA = y := by
    let E := CatInftyΔ.objEquiv (IsRexObject.{w, max (w + 1) v} κ)
      (preservesCardinalSmallColimits.{w} κ)
    exact ⟨(E y).val, (E y).property, E.injective (CatInftyΔ.objEquiv_vertex _ _ _ _)⟩
  obtain ⟨D, hD, f, hf⟩ :=
    IsRexObject.exists_isCategoricalEquivalence_compactPart_max.{w, v} hκ hκ' hA
  exact exists_isEquivalence_compactObjectsFunctor hA hD f hf

end SSet
