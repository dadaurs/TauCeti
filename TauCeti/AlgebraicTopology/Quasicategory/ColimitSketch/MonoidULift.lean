/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.ULift
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidProduct
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensor
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Product
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.ULift
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpaceULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FreeCompletion
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorEvaluation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexULift

/-!
# Homotopy commutative monoids and universe lifts

A homotopy commutative monoid in quasicategories is a functor `M` from finite pointed sets to
quasicategories such that the Segal maps `M⟨n⟩ ⟶ M⟨1⟩ⁿ` are equivalences. We show that this
condition, and the condition that multiplication by each object preserves `κ`-small colimits, are
invariant under natural equivalences and under universe lifts, in both directions.

## Main definitions

* `TauCeti.FinPointed.changeUniverse`: finite pointed sets in different universes.
* `SSet.uliftMonoid L`: the universe lift of a functor from finite pointed sets to simplicial sets.
* `SSet.IsSegalDiagram M`: the Segal condition.

## Main results

* `SSet.equivalentFunctors_uliftFunctor_map_iff`
* `SSet.QCat.isCategoricalEquivalence_uliftMap_iff`
* `SSet.isSegalDiagram_uliftMonoid_iff`, `SSet.preservesProductColimits_uliftMonoid_iff`
* `SSet.IsSegalDiagram.of_natTrans`, `SSet.PreservesProductColimits.of_natTrans`

## References

* J. Lurie, *Higher Algebra*, Remark 2.4.2.6.
-/

public section

universe w' w v u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial SimplicialCategory TauCeti

namespace TauCeti.FinPointed

/-- Finite pointed sets do not depend on the universe. -/
@[expose]
def changeUniverse : FinPointed.{u} ⥤ FinPointed.{v} where
  obj n := .mk n.len
  map f := .mk f.toFun f.map_zero

lemma changeUniverse_map_toFun {m n : FinPointed.{u}} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    Hom.toFun (m := .mk.{v} m.len) (n := .mk n.len) (changeUniverse.{v, u}.map f) i = f.toFun i :=
  rfl

lemma changeUniverse_map_ρ {n : FinPointed.{u}} (i : Fin n.len) :
    changeUniverse.{v, u}.map (ρ i) = ρ (n := .mk n.len) i :=
  hom_ext fun j ↦ (changeUniverse_map_toFun _ _).trans
    ((ρ_toFun _ _).trans (ρ_toFun (n := .mk.{v} n.len) i j).symm)

lemma changeUniverse_map_fold (n : ℕ) :
    changeUniverse.{v, u}.map (fold (.mk n)) = fold (.mk n) :=
  hom_ext fun j ↦ (changeUniverse_map_toFun _ _).trans
    ((fold_toFun _).trans (fold_toFun (n := .mk.{v} n) j).symm)

end TauCeti.FinPointed

namespace SSet

open HomotopyCategory Limits QCat

/-- Functors are equivalent if and only if their universe lifts are. -/
theorem equivalentFunctors_uliftFunctor_map_iff {X Y : SSet.{u}} [Quasicategory Y] (f g : X ⟶ Y) :
    EquivalentFunctors (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g) ↔
      EquivalentFunctors f g := by
  have : Quasicategory ((ihom X).obj Y) := inferInstance
  have : IsIso (uliftHom.{v} X Y) := inferInstance
  let i : uliftFunctor.{v}.obj ((ihom X).obj Y) ⟶
      (ihom (uliftFunctor.{v}.obj X)).obj (uliftFunctor.{v}.obj Y) := uliftHom.{v} X Y
  let j₀ := inv (uliftHom.{v} X Y)
  have hj₀ : uliftHom.{v} X Y ≫ j₀ = 𝟙 _ := IsIso.hom_inv_id _
  let j : (ihom (uliftFunctor.{v}.obj X)).obj (uliftFunctor.{v}.obj Y) ⟶
      uliftFunctor.{v}.obj ((ihom X).obj Y) := j₀
  have hij : i ≫ j = 𝟙 _ := hj₀
  have hi (f : X ⟶ Y) : i.app _ (((ihom X).obj Y).uliftFunctorObjEquiv _
      ((ihomObj₀Equiv _ _).symm f)) = (ihomObj₀Equiv _ _).symm (uliftFunctor.{v}.map f) := by
    have h₀ : ((ihom X).obj Y).uliftFunctorObjEquiv.{v} (op ⦋0⦌) ((ihomObj₀Equiv X Y).symm f) =
        ⟨(ihomObj₀Equiv X Y).symm f⟩ := ULift.ext (uliftFunctorObjEquiv_down ..)
    rw [h₀]
    refine Functor.functorHom_ext fun c a ↦ ?_
    ext x
    refine .trans ?_ (ihomObj₀Equiv_symm_app (uliftFunctor.{v}.map f) a x).symm
    exact ULift.ext (ihomObj₀Equiv_symm_app f a x.down)
  have key : (Nonempty (mk (i.app _ (((ihom X).obj Y).uliftFunctorObjEquiv _
      ((ihomObj₀Equiv _ _).symm f))) ≅ mk (i.app _ (((ihom X).obj Y).uliftFunctorObjEquiv _
        ((ihomObj₀Equiv _ _).symm g))))) ↔ EquivalentFunctors f g := by
    refine Iff.trans ⟨fun ⟨l⟩ ↦ ?_, fun ⟨l⟩ ↦ ⟨(mapHomotopyCategory i).mapIso l⟩⟩
      nonempty_iso_mk_uliftFunctorObjEquiv_iff.{v}
    have h (x) : j.app _ (i.app (op ⦋0⦌) x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hij _) x
    have l' := (mapHomotopyCategory j).mapIso l
    exact ⟨eqToIso (congrArg mk (h _)).symm ≪≫ l' ≪≫ eqToIso (congrArg mk (h _))⟩
  rwa [hi, hi] at key

lemma QCat.uliftMap_app {X Y : QCat.{u}} (f : X ⟶ Y) (x : X.obj _⦋0⦌) :
    (QCat.uliftMap.{v} f).hom.app (op ⦋0⦌) (X.obj.uliftFunctorObjEquiv _ x) =
      Y.obj.uliftFunctorObjEquiv _ (f.hom.app _ x) := uliftFunctor_map_uliftFunctorObjEquiv _ _ _

private lemma exists_edge_uliftMap_iff {X Y : QCat.{u}} (f : X ⟶ Y) (x : X.obj _⦋0⦌)
    (y : Y.obj _⦋0⦌) : (∃ e : Edge ((QCat.uliftMap.{v} f).hom.app (op ⦋0⦌)
      (X.obj.uliftFunctorObjEquiv _ x)) (Y.obj.uliftFunctorObjEquiv _ y), e.IsEquivalence) ↔
        ∃ e : Edge (f.hom.app _ x) y, e.IsEquivalence := by
  refine nonempty_iso_mk_iff.symm.trans (.trans ?_ nonempty_iso_mk_iff)
  exact (iff_of_eq (congrArg (fun z : (QCat.ulift.{v} Y).obj _⦋0⦌ ↦ Nonempty (mk z ≅ _))
    (QCat.uliftMap_app f x))).trans nonempty_iso_mk_uliftFunctorObjEquiv_iff.{v}

/-- A functor is a categorical equivalence if and only if its universe lift is. -/
theorem QCat.isCategoricalEquivalence_uliftMap_iff {X Y : QCat.{u}} (f : X ⟶ Y) :
    IsCategoricalEquivalence (SSet.QCat.uliftMap.{v} f) ↔ IsCategoricalEquivalence f := by
  rw [isCategoricalEquivalence_iff, isCategoricalEquivalence_iff]
  refine and_congr ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩ ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · exact (rightMappingSpace.isWeakHomotopyEquivalence_map_uliftFunctor_map_iff.{v} f.hom x y).1
      (h ⟨x⟩ ⟨y⟩)
  · exact (rightMappingSpace.isWeakHomotopyEquivalence_map_uliftFunctor_map_iff.{v} f.hom _ _).2
      (h x.down y.down)
  · obtain ⟨x, h'⟩ := h (Y.obj.uliftFunctorObjEquiv.{v} _ y)
    obtain ⟨x, rfl⟩ := (X.obj.uliftFunctorObjEquiv.{v} _).surjective x
    exact ⟨x, (exists_edge_uliftMap_iff f x y).1 h'⟩
  · obtain ⟨y, rfl⟩ := (Y.obj.uliftFunctorObjEquiv.{v} _).surjective y
    obtain ⟨x, h'⟩ := h y
    exact ⟨X.obj.uliftFunctorObjEquiv _ x, (exists_edge_uliftMap_iff f x y).2 h'⟩

/-- The Segal condition for a functor from finite pointed sets to quasicategories: the inert
projections induce equivalences `M⟨n⟩ ≃ M⟨1⟩ⁿ`. -/
@[expose]
def IsSegalDiagram (M : FinPointed.{u} ⥤ SSet.{u}) [∀ n, Quasicategory (M.obj n)] : Prop :=
  ∀ n : FinPointed.{u}, IsCategoricalEquivalence (X := ⟨M.obj n, inferInstance⟩)
    (Y := ⟨piObj fun _ : Fin n.len ↦ M.obj (.mk 1), inferInstance⟩)
      (ObjectProperty.homMk (piObj.lift fun i ↦ M.map (FinPointed.ρ i)))

/-- The universe lift of a functor from finite pointed sets to simplicial sets. -/
@[expose]
def uliftMonoid (L : FinPointed.{w} ⥤ SSet.{w}) : FinPointed.{max w v} ⥤ SSet.{max w v} :=
  FinPointed.changeUniverse.{w, max w v} ⋙ L ⋙ uliftFunctor.{v}

section ULift

variable (L : FinPointed.{w} ⥤ SSet.{w}) [∀ n, Quasicategory (L.obj n)]

instance (n) : Quasicategory ((uliftMonoid.{w, v} L).obj n) :=
  inferInstanceAs (Quasicategory (uliftFunctor.{v}.obj (L.obj _)))

omit [∀ n, Quasicategory (L.obj n)] in
lemma uliftMonoid_map_ρ (n : FinPointed.{max w v}) (i : Fin n.len) :
    (uliftMonoid.{w, v} L).map (FinPointed.ρ i) =
      uliftFunctor.{v}.map (L.map (FinPointed.ρ (n := .mk n.len) i)) :=
  congrArg (fun f ↦ uliftFunctor.{v}.map (L.map f)) (FinPointed.changeUniverse_map_ρ i)

omit [∀ n, Quasicategory (L.obj n)] in
lemma uliftMonoid_map_fold (n : ℕ) : (uliftMonoid.{w, v} L).map (FinPointed.fold (.mk n)) =
    uliftFunctor.{v}.map (L.map (FinPointed.fold (.mk n))) :=
  congrArg (fun f ↦ uliftFunctor.{v}.map (L.map f)) (FinPointed.changeUniverse_map_fold n)

/-- The Segal condition is invariant under universe lifts. -/
theorem isSegalDiagram_uliftMonoid_iff :
    IsSegalDiagram (uliftMonoid.{w, v} L) ↔ IsSegalDiagram L := by
  have h (n : ℕ) : IsCategoricalEquivalence
      (X := ⟨(uliftMonoid.{w, v} L).obj (.mk n), inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n ↦ (uliftMonoid.{w, v} L).obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift fun i ↦ (uliftMonoid.{w, v} L).map
          (FinPointed.ρ (n := .mk n) i))) ↔
      IsCategoricalEquivalence (X := ⟨L.obj (.mk n), inferInstance⟩)
        (Y := ⟨piObj fun _ : Fin n ↦ L.obj (.mk 1), inferInstance⟩)
          (ObjectProperty.homMk (piObj.lift fun i ↦ L.map (FinPointed.ρ (n := .mk n) i))) := by
    refine Iff.trans ?_ (QCat.isCategoricalEquivalence_uliftMap_iff.{v} _)
    refine IsCategoricalEquivalence.iff_of_comm_iso (Iso.refl _)
      (RexTensor.uliftPiIso.{w, v} fun _ : Fin n ↦ L.obj (.mk 1)).symm ?_
    rw [Iso.refl_hom, Category.id_comp]
    refine (Iso.comp_inv_eq _).2 (piObj.hom_ext fun i ↦ ?_)
    refine (piObj.lift_proj _ i).trans ((uliftMonoid_map_ρ L (.mk n) i).trans ?_)
    rfl
  exact ⟨fun H n ↦ (h n.len).1 (H (.mk n.len)), fun H n ↦ (h n.len).2 (H (.mk n.len))⟩

variable {κ : Cardinal.{w}}

/-- The condition that multiplication by each object preserves colimits is invariant under universe
lifts, if this is so for the condition that an endofunctor of `L⟨1⟩` preserves colimits. -/
theorem preservesProductColimits_uliftMonoid_iff_of_forall {ι : Type*} {ι' : Type*}
    {K : ι → SSet.{max w v}} {K' : ι' → SSet.{w}} (hf : ∀ f : L.obj (.mk 1) ⟶ L.obj (.mk 1),
      PreservesColimitsOfShapes K (uliftFunctor.{v}.map f) ↔ PreservesColimitsOfShapes K' f) :
    PreservesProductColimits K (uliftMonoid.{w, v} L) ↔ PreservesProductColimits K' L := by
  let s' (s : L.obj (.mk 1) ⟶ L.obj (.mk 2)) : (uliftMonoid.{w, v} L).obj (.mk 1) ⟶
      (uliftMonoid.{w, v} L).obj (.mk 2) := uliftFunctor.{v}.map s
  have h₁ (s : L.obj (.mk 1) ⟶ L.obj (.mk 2)) (i : Fin 2) (g : L.obj (.mk 1) ⟶ L.obj (.mk 1)) :
      EquivalentFunctors (s' s ≫ (uliftMonoid.{w, v} L).map (FinPointed.ρ (n := .mk 2) i))
        (uliftFunctor.{v}.map g) ↔
      EquivalentFunctors (s ≫ L.map (FinPointed.ρ (n := .mk 2) i)) g := by
    rw [uliftMonoid_map_ρ]
    exact (iff_of_eq (congrArg (EquivalentFunctors · _) (uliftFunctor.{v}.map_comp _ _).symm)).trans
      (equivalentFunctors_uliftFunctor_map_iff.{v} _ _)
  have h₂ (s : L.obj (.mk 1) ⟶ L.obj (.mk 2)) : PreservesColimitsOfShapes K
      (s' s ≫ (uliftMonoid.{w, v} L).map (FinPointed.fold (.mk 2))) ↔
        PreservesColimitsOfShapes K'
          (s ≫ L.map (FinPointed.fold (.mk 2))) := by
    rw [uliftMonoid_map_fold]
    exact (iff_of_eq (congrArg (PreservesColimitsOfShapes _ ·)
      (uliftFunctor.{v}.map_comp _ _).symm)).trans (hf _)
  have h₃ (a : (L.obj (.mk 1)) _⦋0⦌) : (const ((L.obj (.mk 1)).uliftFunctorObjEquiv.{v} _ a) :
      uliftFunctor.{v}.obj (L.obj (.mk 1)) ⟶ _) = uliftFunctor.{v}.map (const a) := by
    have h : (L.obj (.mk 1)).uliftFunctorObjEquiv.{v} (op ⦋0⦌) a = ⟨a⟩ :=
      ULift.ext (uliftFunctorObjEquiv_down ..)
    rw [h]
    rfl
  have h₄ : 𝟙 ((uliftMonoid.{w, v} L).obj (.mk 1)) = uliftFunctor.{v}.map (𝟙 _) :=
    (uliftFunctor.{v}.map_id _).symm
  constructor
  · intro h a
    obtain ⟨s, hs₀, hs₁, hs⟩ := h ((L.obj (.mk 1)).uliftFunctorObjEquiv.{v} _ a)
    obtain ⟨s, rfl⟩ : ∃ t, s = s' t :=
      ⟨_, (fullyFaithfulUliftFunctor.{w, v}.map_preimage (X := L.obj (.mk 1))
        (Y := L.obj (.mk 2)) s).symm⟩
    exact ⟨s, (h₁ s 0 _).1 ((congrArg (EquivalentFunctors _ ·) (h₃ a)).mp hs₀),
      (h₁ s 1 _).1 ((congrArg (EquivalentFunctors _ ·) h₄).mp hs₁), (h₂ s).1 hs⟩
  · intro h a
    obtain ⟨a, rfl⟩ := ((L.obj (.mk 1)).uliftFunctorObjEquiv.{v} _).surjective a
    obtain ⟨s, hs₀, hs₁, hs⟩ := h a
    exact ⟨s' s, (congrArg (EquivalentFunctors _ ·) (h₃ a)).mpr ((h₁ s 0 _).2 hs₀),
      (congrArg (EquivalentFunctors _ ·) h₄).mpr ((h₁ s 1 _).2 hs₁), (h₂ s).2 hs⟩

/-- The condition that multiplication by each object preserves `κ`-small colimits is invariant under
universe lifts. -/
theorem preservesProductColimits_uliftMonoid_iff [(L.obj (.mk 1)).HasCardinalSmallColimits κ] :
    PreservesProductColimits (RexTensor.shape.{w, v} κ) (uliftMonoid.{w, v} L) ↔
      PreservesProductColimits (RexTensor.shape.{w, w} κ) L := by
  have := hasCardinalSmallColimits_uliftFunctor_obj.{w, v} (κ := κ) (L.obj (.mk 1))
  have hK := RexTensor.isCardinalShapeFamily_shape.{w, v} κ
  have hK' := RexTensor.isCardinalShapeFamily_shape.{w, w} κ
  exact preservesProductColimits_uliftMonoid_iff_of_forall L fun f ↦
    ((hK.preservesColimitsOfShapes_iff _).trans
      (preservesCardinalSmallColimits_uliftFunctor_map_iff.{w, v} f)).trans
        (hK'.preservesColimitsOfShapes_iff _).symm

end ULift

section NatTrans

variable {M N : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (M.obj n)]
  [∀ n, Quasicategory (N.obj n)] (α : N ⟶ M)
  (hα : ∀ n, IsCategoricalEquivalence (X := ⟨N.obj n, inferInstance⟩)
    (Y := ⟨M.obj n, inferInstance⟩) (ObjectProperty.homMk (α.app n)))

include hα

omit [∀ n, Quasicategory (M.obj n)] [∀ n, Quasicategory (N.obj n)] hα in
/-- Products of categorical equivalences are categorical equivalences. -/
theorem isCategoricalEquivalence_piObjMap {J : Type} {X Y : J → SSet.{u}}
    [∀ j, Quasicategory (X j)] [∀ j, Quasicategory (Y j)] {f : ∀ j, X j ⟶ Y j}
    (hf : ∀ j, IsCategoricalEquivalence (X := ⟨X j, inferInstance⟩) (Y := ⟨Y j, inferInstance⟩)
      (ObjectProperty.homMk (f j))) :
    IsCategoricalEquivalence (X := ⟨piObj X, inferInstance⟩) (Y := ⟨piObj Y, inferInstance⟩)
      (ObjectProperty.homMk (piObj.map f)) := by
  let hA (A : J → SSet.{u}) : IsLimit (Fan.mk (piObj A) (piObj.proj A)) := Fan.IsLimit.mk _
    (fun s ↦ piObj.lift s.proj) (fun _ _ ↦ rfl) fun _ _ h ↦ piObj.hom_ext h
  let c (A : J → SSet.{u}) : piObj A ≅ ∏ᶜ A :=
    (hA A).conePointUniqueUpToIso (limit.isLimit _)
  have hc (A : J → SSet.{u}) (i) : (c A).hom ≫ Pi.π A i = piObj.proj A i :=
    (hA A).conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨i⟩
  refine (IsCategoricalEquivalence.iff_of_comm_iso (c X) (c Y) ?_).2
    (IsCategoricalEquivalence.piMap hf)
  refine Pi.hom_ext _ _ fun j ↦ ?_
  rw [ObjectProperty.homMk_hom, ObjectProperty.homMk_hom, Category.assoc, Category.assoc, hc,
    Pi.map_π, reassoc_of% hc]
  rfl

/-- The Segal condition is invariant under natural equivalences. -/
theorem IsSegalDiagram.of_natTrans (hM : IsSegalDiagram M) : IsSegalDiagram N := by
  intro n
  have h₁ := isCategoricalEquivalence_piObjMap fun _ : Fin n.len ↦ hα (.mk 1)
  let P (T : SSet.{u}) (_ : Quasicategory T) : QCat.{u} :=
    ⟨piObj fun _ : Fin n.len ↦ T, inferInstance⟩
  let σM : (⟨M.obj n, inferInstance⟩ : QCat.{u}) ⟶ P (M.obj (.mk 1)) inferInstance :=
    ObjectProperty.homMk (piObj.lift fun i ↦ M.map (FinPointed.ρ i))
  let σN : (⟨N.obj n, inferInstance⟩ : QCat.{u}) ⟶ P (N.obj (.mk 1)) inferInstance :=
    ObjectProperty.homMk (piObj.lift fun i ↦ N.map (FinPointed.ρ i))
  let α₁ : P (N.obj (.mk 1)) inferInstance ⟶ P (M.obj (.mk 1)) inferInstance :=
    ObjectProperty.homMk (piObj.map fun _ : Fin n.len ↦ α.app (.mk 1))
  let αₙ : (⟨N.obj n, inferInstance⟩ : QCat.{u}) ⟶ ⟨M.obj n, inferInstance⟩ :=
    ObjectProperty.homMk (α.app n)
  have h : σN ≫ α₁ = αₙ ≫ σM :=
    ObjectProperty.hom_ext _ (piObj.hom_ext fun i ↦ α.naturality (FinPointed.ρ i))
  have h₂ : IsCategoricalEquivalence (αₙ ≫ σM) := (hα n).comp (hM n)
  exact IsCategoricalEquivalence.of_comp_right (f := σN) h₁ (h ▸ h₂)

/-- The condition that multiplication by each object preserves colimits is invariant under natural
equivalences. -/
theorem PreservesProductColimits.of_natTrans {ι : Type w'} {K : ι → SSet.{u}}
    (h : PreservesProductColimits K M) :
    PreservesProductColimits K N := by
  intro a
  obtain ⟨s, hs₀, hs₁, hs⟩ := h ((α.app _).app _ a)
  obtain ⟨β, -, hβ⟩ := (hα (.mk 2)).exists_equivalentFunctors
  have h₁ {f : FinPointed.mk.{u} 2 ⟶ .mk 1} : EquivalentFunctors
      ((α.app (.mk 1) ≫ s ≫ β) ≫ N.map f ≫ α.app (.mk 1)) (α.app (.mk 1) ≫ s ≫ M.map f) := by
    have := ((hβ.comp_right (M.map f)).comp_left s).comp_left (α.app (.mk 1))
    rw [α.naturality]
    simpa only [Category.assoc, Category.id_comp, ObjectProperty.homMk_hom] using this
  refine ⟨α.app (.mk 1) ≫ s ≫ β, .of_comp_right (hα (.mk 1)) ?_, .of_comp_right (hα (.mk 1)) ?_,
    .of_comp_right (Y := ⟨N.obj (.mk 1), inferInstance⟩) (Z := ⟨M.obj (.mk 1), inferInstance⟩)
      (hα (.mk 1)) ?_⟩
  · rw [Category.assoc]
    refine h₁.trans ((hs₀.comp_left _).trans (.of_eq ?_))
    rw [comp_const, const_comp]
  · rw [Category.assoc]
    refine h₁.trans ((hs₁.comp_left _).trans (.of_eq ?_))
    rw [Category.comp_id, Category.id_comp]
  · rw [Category.assoc, ObjectProperty.homMk_hom]
    exact (h₁.preservesColimitsOfShapes_iff K).2
      ((IsCategoricalEquivalence.preservesColimitsOfShapes K (hα (.mk 1))).comp hs)

end NatTrans

end SSet
