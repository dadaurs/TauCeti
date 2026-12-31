/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.SimplicialSet.Elementwise

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.LeftFibration
import TauCeti.AlgebraicTopology.SimplicialSet.ElementwiseWeakEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SmallFiber
import TauCeti.AlgebraicTopology.SimplicialSet.SmallModelEquivalence

/-!
# Local smallness of limits

Products, and pullbacks along inner fibrations, of locally small quasicategories are locally small,
since their mapping spaces are products and pullbacks of mapping spaces. Hence the quasicategory of
coherent sections of a diagram of locally small quasicategories indexed by a directed graph is
locally small. This applies to the coherent limit of a tower.

## Main results

* `SSet.isLocallySmall_piObj`: products.
* `SSet.IsLocallySmall.of_isPullback`: pullbacks along inner fibrations.
* `SSet.isoInserter.isLocallySmall`: iso-inserters.
* `SSet.SectionDiagram.isLocallySmall_sections`: coherent sections.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.1.
-/

public section

universe w u

open CategoryTheory Limits Simplicial HomotopicalAlgebra TauCeti Opposite MonoidalClosed
open scoped SSet.modelCategoryQuillen

namespace SSet

/-! ### Products -/

section Products

variable {J : Type} (X : J → SSet.{u})

/-- The mapping spaces of a product are the products of the mapping spaces. -/
noncomputable def rightMappingSpace.piObjIso (x y : (piObj X) _⦋0⦌) :
    ((piObj X).rightMappingSpace x y : SSet.{u}) ≅
      piObj fun j ↦ ((X j).rightMappingSpace (x j) (y j) : SSet.{u}) where
  hom := piObj.lift fun j ↦ map x y (piObj.proj X j)
  inv := Subcomplex.lift
    { app n := ↾fun s j ↦ (s j).val
      naturality _ _ f := rfl } (by
      rintro ⟨n⟩ _ ⟨s, rfl⟩
      exact (mem_rightMappingSpace_obj_iff _).2
        ⟨funext fun j ↦ ((mem_rightMappingSpace_obj_iff _).1 (s j).property).1,
          funext fun j ↦ ((mem_rightMappingSpace_obj_iff _).1 (s j).property).2⟩)
  hom_inv_id := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_)
    exact (funext fun j ↦ map_app_coe _ _)
  inv_hom_id := piObj.hom_ext fun j ↦ by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext ?_)
    exact (map_app_coe _ _)

private noncomputable def piObjUliftIso (X : J → SSet.{u}) :
    uliftFunctor.{w}.obj (piObj X) ≅ piObj fun j ↦ uliftFunctor.{w}.obj (X j) where
  hom := piObj.lift fun j ↦ uliftFunctor.{w}.map (piObj.proj X j)
  inv := { app n := ↾fun s ↦ ULift.up fun j ↦ (s j).down }

private lemma hasSmallSpaceModel_piObj [∀ j, KanComplex (X j)]
    (h : ∀ j, HasSmallSpaceModel.{w} (X j)) : HasSmallSpaceModel.{w} (piObj X) := by
  let M j := ((hasSmallSpaceModel_iff_nonempty _).1 (h j)).some
  have (j : J) : IsWeakHomotopyEquivalence (M j).hom :=
    .of_homotopy _ (g := (M j).inv) (M j).homotopyHomInvId (M j).homotopyInvHomId
  have := piObj.isWeakHomotopyEquivalence_map fun j ↦ (M j).hom
  rw [← hasSmallSpaceModel_uliftFunctor_obj_iff.{w, u, w}, hasSmallSpaceModel_iff_of_iso
    (piObjUliftIso X), ← hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence
      (piObj.map fun j ↦ (M j).hom), ← hasSmallSpaceModel_iff_of_iso (piObjUliftIso _),
      hasSmallSpaceModel_uliftFunctor_obj_iff]
  exact hasSmallSpaceModel_self _

instance isLocallySmall_piObj [∀ j, Quasicategory (X j)] [∀ j, IsLocallySmall.{w} (X j)] :
    IsLocallySmall.{w} (piObj X) where
  hasSmallSpaceModel x y := by
    rw [hasSmallSpaceModel_iff_of_iso (rightMappingSpace.piObjIso X x y)]
    have (j : J) : KanComplex ((X j).rightMappingSpace (x j) (y j) : SSet.{u}) := inferInstance
    exact hasSmallSpaceModel_piObj _ fun j ↦ IsLocallySmall.hasSmallSpaceModel _ _

end Products

/-! ### Pullbacks -/

section Pullback

variable {E B E' B' : SSet.{u}} {t : E' ⟶ E} {q : E' ⟶ B'} {p : E ⟶ B} {b : B' ⟶ B}

/-- The fibres of the mapping spaces of a pullback are fibres of mapping spaces. -/
private theorem nonempty_fiber_iso (sq : IsPullback t q p b) {x y : E' _⦋0⦌}
    (e : Edge (q.app _ x) (q.app _ y)) (e' : Edge (p.app _ (t.app _ x)) (p.app _ (t.app _ y)))
    (he : e'.edge = b.app _ e.edge) :
    Nonempty ((fiber (rightMappingSpace.map x y q) (rightMappingSpace.obj₀Equiv.symm e) : SSet) ≅
      fiber (rightMappingSpace.map _ _ p) (rightMappingSpace.obj₀Equiv.symm e')) := by
  have hF {X S : SSet.{u}} (r : X ⟶ S) {x y : X _⦋0⦌} (e : Edge (r.app _ x) (r.app _ y))
      {m : SimplexCategory} (s : (X.rightMappingSpace x y : SSet.{u}).obj (op m)) :
      s ∈ (fiber (rightMappingSpace.map x y r) (rightMappingSpace.obj₀Equiv.symm e)).obj (op m) ↔
        r.app _ s.val = S.map (SimplexCategory.joinVertex.map (m.const ⦋0⦌ 0)).op
          (rightMappingSpace.obj₀Equiv.symm e).val := by
    rw [mem_fiber_iff, ← Subtype.val_inj, rightMappingSpace.map_app_coe]
    rfl
  have he' : (rightMappingSpace.obj₀Equiv.symm e').val =
      b.app (op ⦋1⦌) (rightMappingSpace.obj₀Equiv.symm e).val := by
    rw [rightMappingSpace.obj₀Equiv_symm_apply_coe, rightMappingSpace.obj₀Equiv_symm_apply_coe, he]
  have sq' (m : SimplexCategory) :=
    (Types.isPullback_iff _ _ _ _).1 (sq.map ((evaluation _ _).obj (op m)))
  let f := (fiber (rightMappingSpace.map x y q) (rightMappingSpace.obj₀Equiv.symm e)).ι ≫
    rightMappingSpace.map x y t
  have hf {m : SimplexCategory} (s) : (f.app (op m) s).val = t.app _ s.val.val :=
    rightMappingSpace.map_app_coe _ _
  let g := Subcomplex.lift (B := fiber (rightMappingSpace.map _ _ p)
    (rightMappingSpace.obj₀Equiv.symm e')) f (by
      rintro ⟨m⟩ _ ⟨s, rfl⟩
      refine (hF _ _ _).2 ?_
      rw [hf]
      refine (congrArg (fun f ↦ f.app _ s.val.val) sq.w).trans ?_
      refine (congrArg (b.app _) ((hF q e _).1 s.property)).trans ?_
      exact (NatTrans.naturality_apply b _ _).trans (congrArg _ he'.symm))
  have : IsIso g := by
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨m⟩
    rw [isIso_iff_bijective]
    refine ⟨fun s s' h ↦ ?_, fun s ↦ ?_⟩
    · have h₁ : t.app _ s.val.val = t.app _ s'.val.val := (hf s).symm.trans
        ((congrArg (fun r ↦ r.val.val) h).trans (hf s'))
      have h₂ := ((hF q e _).1 s.property).trans ((hF q e _).1 s'.property).symm
      exact Subtype.ext (Subtype.ext ((sq' _).2.1 _ _ ⟨h₁, h₂⟩))
    · obtain ⟨r, hr, hr'⟩ := (sq' _).2.2 s.val.val
        (B'.map (SimplexCategory.joinVertex.map (m.const ⦋0⦌ 0)).op
          (rightMappingSpace.obj₀Equiv.symm e).val) (by
          refine ((hF p e' _).1 s.property).trans ?_
          exact (congrArg _ he').trans (NatTrans.naturality_apply b _ _).symm)
      obtain ⟨h₁, h₂⟩ := (mem_rightMappingSpace_obj_iff _).1 s.val.property
      have h : r ∈ (E'.rightMappingSpace x y).obj (op m) := by
        let v := (B'.rightMappingSpace (q.app _ x) (q.app _ y) : SSet.{u}).map (m.const ⦋0⦌ 0).op
          (rightMappingSpace.obj₀Equiv.symm e)
        obtain ⟨h₃, h₄⟩ := (mem_rightMappingSpace_obj_iff _).1 v.property
        have hrv : q.app (op (SimplexCategory.joinVertex.obj m)) r = v.val := hr'
        rw [← hrv] at h₃ h₄
        rw [← hr] at h₁ h₂
        exact (mem_rightMappingSpace_obj_iff _).2
          ⟨(sq' _).2.1 _ _ ⟨(NatTrans.naturality_apply t _ _).trans
            (h₁.trans (NatTrans.naturality_apply t _ _).symm),
            (NatTrans.naturality_apply q _ _).trans
              (h₃.trans (NatTrans.naturality_apply q _ _).symm)⟩,
          (sq' _).2.1 _ _ ⟨(NatTrans.naturality_apply t _ _).trans h₂,
            (NatTrans.naturality_apply q _ _).trans h₄⟩⟩
      exact ⟨⟨⟨r, h⟩, (hF q e _).2 hr'⟩, Subtype.ext (Subtype.ext ((hf _).trans hr))⟩
  exact ⟨asIso g⟩

/-- **Pullbacks of locally small quasicategories along inner fibrations are locally small.** -/
theorem IsLocallySmall.of_isPullback (sq : IsPullback t q p b) [InnerFibration p]
    [B.Quasicategory] [B'.Quasicategory] [IsLocallySmall.{w} E] [IsLocallySmall.{w} B]
    [IsLocallySmall.{w} B'] : IsLocallySmall.{w} E' := by
  have : InnerFibration q := .of_isPullback sq
  have : E.Quasicategory := quasicategory_of_innerFibration p
  have : E'.Quasicategory := quasicategory_of_innerFibration q
  refine ⟨fun x y ↦ ?_⟩
  have : Fibration (rightMappingSpace.map x y q) := RightFibration.fibration_of_kanComplex _
  refine .of_fiber (p := rightMappingSpace.map x y q) (hasSmallSpaceModel _ _) fun e ↦ ?_
  obtain ⟨e, rfl⟩ := rightMappingSpace.obj₀Equiv.symm.surjective e
  have hw (z) : b.app _ (q.app _ z) = p.app _ (t.app _ z) :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) z) sq.w.symm
  let e' : Edge (p.app _ (t.app _ x)) (p.app _ (t.app _ y)) := .mk (b.app _ e.edge)
    ((e.map b).src_eq.trans (hw x)) ((e.map b).tgt_eq.trans (hw y))
  obtain ⟨i⟩ := nonempty_fiber_iso sq e e' rfl
  rw [hasSmallSpaceModel_iff_of_iso i]
  have : Fibration (rightMappingSpace.map (t.app _ x) (t.app _ y) p) :=
    RightFibration.fibration_of_kanComplex _
  exact (hasSmallSpaceModel _ _).fiber (hasSmallSpaceModel _ _) _

end Pullback

/-! ### Coherent sections -/

namespace isoInserter

open coherentIso

variable {X Y : SSet.{u}} (f g : X ⟶ Y)

/-- The two maps inserted by an iso-inserter, as a map to a product. -/
private def pair : X ⟶ piObj fun _ : Bool ↦ Y := piObj.lift fun i ↦ i.rec f g

private noncomputable abbrev universal (Y : SSet.{u}) : SSet.{u} :=
  isoInserter (piObj.proj (fun _ : Bool ↦ Y) false) (piObj.proj (fun _ : Bool ↦ Y) true)

private noncomputable def toUniversal {K : SSet.{u}} (p : K ⟶ (ihom coherentIso).obj Y) :
    K ⟶ universal Y :=
  lift (pair (p ≫ evalAt x₀ Y) (p ≫ evalAt x₁ Y)) p rfl rfl

private lemma toUniversal_path {K : SSet.{u}} (p : K ⟶ (ihom coherentIso).obj Y) :
    toUniversal p ≫ path _ _ = p := lift_path _ _ _ _

private lemma path_injective {K : SSet.{u}} {a b : K ⟶ universal Y}
    (h : a ≫ path _ _ = b ≫ path _ _) : a = b := by
  refine hom_ext (piObj.hom_ext fun i ↦ ?_) h
  cases i
  · exact (congrArg (a ≫ ·) (path_source _ _)).symm.trans
      ((congrArg (· ≫ evalAt x₀ Y) h).trans (congrArg (b ≫ ·) (path_source _ _)))
  · exact (congrArg (a ≫ ·) (path_target _ _)).symm.trans
      ((congrArg (· ≫ evalAt x₁ Y) h).trans (congrArg (b ≫ ·) (path_target _ _)))

/-- The universal iso-inserter is the simplicial set of coherent isomorphisms. -/
private noncomputable def universalIso (Y : SSet.{u}) :
    (ihom coherentIso).obj Y ≅ universal Y where
  hom := toUniversal (𝟙 _)
  inv := path _ _
  hom_inv_id := toUniversal_path _
  inv_hom_id := path_injective (congrArg (path _ _ ≫ ·) (toUniversal_path _))

private lemma isPullback :
    IsPullback (toUniversal (path f g)) (forget f g) (forget _ _) (pair f g) where
  w := piObj.hom_ext fun i ↦ by
    cases i
    · exact (congrArg (· ≫ piObj.proj _ false) (lift_forget _ _ _ _)).trans (path_source f g)
    · exact (congrArg (· ≫ piObj.proj _ true) (lift_forget _ _ _ _)).trans (path_target f g)
  isLimit' := ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift s.snd (s.fst ≫ path _ _)
      ((congrArg (s.fst ≫ ·) (path_source _ _)).trans
        (congrArg (· ≫ piObj.proj _ false) s.condition))
      ((congrArg (s.fst ≫ ·) (path_target _ _)).trans
        (congrArg (· ≫ piObj.proj _ true) s.condition)))
    (fun s ↦ path_injective ((congrArg (_ ≫ ·) (toUniversal_path _)).trans (lift_path _ _ _ _)))
    (fun s ↦ lift_forget _ _ _ _)
    (fun s m hm hm' ↦ by
      ext1
      · rw [hm', lift_forget]
      · rw [lift_path, ← hm]
        exact (congrArg (m ≫ ·) (toUniversal_path _)).symm)⟩

/-- An iso-inserter between locally small quasicategories is locally small. -/
theorem isLocallySmall {X Y : SSet.{max w u}} (f g : X ⟶ Y) [Quasicategory X] [Quasicategory Y]
    [IsLocallySmall.{w} X] [IsLocallySmall.{w} Y] : IsLocallySmall.{w} (isoInserter f g) := by
  have (n : ℕ) : Small.{w} ((coherentIso : SSet.{max w u}) _⦋n⦌) :=
    small_map (Codiscrete.equivFun (X := ULift Bool) (n := n))
  have := isLocallySmall_ihom.{w, u} coherentIso Y
  have := (isLocallySmall_iff_of_iso.{w} (universalIso Y)).1 this
  exact .of_isPullback (isPullback f g)

end isoInserter

private noncomputable def piIso {J : Type} (X : J → SSet.{u}) : ∏ᶜ X ≅ piObj X where
  hom := piObj.lift (Pi.π X)
  inv := Pi.lift (piObj.proj X)
  hom_inv_id := Pi.hom_ext _ _ fun j ↦ by
    exact (congrArg (piObj.lift (Pi.π X) ≫ ·) 
      (limit.lift_π (Fan.mk _ (piObj.proj X)) ⟨j⟩)).trans (Category.id_comp _).symm
  inv_hom_id := piObj.hom_ext fun j ↦ by
    exact limit.lift_π (Fan.mk _ (piObj.proj X)) ⟨j⟩

/-- **Coherent sections of locally small quasicategories are locally small.** -/
theorem SectionDiagram.isLocallySmall_sections {V E : Type} (D : SectionDiagram.{max w u} V E)
    [∀ i, Quasicategory (D.obj i)] [∀ i, IsLocallySmall.{w} (D.obj i)] :
    IsLocallySmall.{w} D.sections := by
  have h₁ := (isLocallySmall_iff_of_iso.{w} (piIso D.obj)).2 inferInstance
  have h₂ := (isLocallySmall_iff_of_iso.{w} (piIso fun e ↦ D.obj (D.tgt e))).2 inferInstance
  exact isoInserter.isLocallySmall.{w, u} _ _

end SSet

end
