/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ClassifyObject
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.ConservativeRightAdjoint
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictReplacement
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.StrictMonoid

/-!
# Classification of symmetric monoidal functors out of a member

Let `S` be the universal strict family of `κ`-presentable symmetric monoidal quasicategories over
`𝒮`, and let `V` be its member at an object `c`. Let `F : V^⊗ ⟶ D^⊗` be a symmetric monoidal functor
to a `κ`-presentably symmetric monoidal quasicategory whose underlying functor has a conservative
right adjoint which preserves small colimits. We show that `F` is given, up to equivalence, by an
object of `𝒮_{c/}`.

## Main results

* `SSet.UniversalPresentableFamily.exists_object_of_functor`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

namespace SSet

open QCat MultilinearOperators SimplexIndex LiftCategory
open Functor.weightedNerve (π map map_π mapCoCartesianFunctor mapCoCartesianFunctor_hom fiberIso
  fiberIso_hom_naturality)

/-- Equal lifts are isomorphic. -/
private noncomputable def isoOfEq {K X B : SSet.{u}} {p : X ⟶ B} [InnerFibration p] {r : K ⟶ B}
    {f g : K ⟶ X} {hf : f ≫ p = r} {hg : g ≫ p = r} (h : f = g) : of f hf ≅ of g hg :=
  eqToIso (Subtype.ext h)

section

variable {V W : FinPointed.{w + 1} ⥤ SSet.{w + 1}} [∀ n, Quasicategory (V.obj n)]
  [∀ n, Quasicategory (W.obj n)] (v : V ⟶ W)

private lemma isCategoricalEquivalence_fiberIso_hom (V : FinPointed.{w + 1} ⥤ SSet.{w + 1})
    [∀ n, Quasicategory (V.obj n)] (n : FinPointed.{w + 1}) :
    IsCategoricalEquivalence (X := ⟨fiber (π V) n.vertex, inferInstance⟩)
      (Y := ⟨V.obj n, inferInstance⟩) (ObjectProperty.homMk (fiberIso V n).hom) :=
  @IsCategoricalEquivalence.of_isIso _ _ _ ⟨ObjectProperty.homMk (fiberIso V n).inv,
    ObjectProperty.hom_ext _ (fiberIso V n).hom_inv_id,
    ObjectProperty.hom_ext _ (fiberIso V n).inv_hom_id⟩

private lemma isCategoricalEquivalence_fiberIso_inv (V : FinPointed.{w + 1} ⥤ SSet.{w + 1})
    [∀ n, Quasicategory (V.obj n)] (n : FinPointed.{w + 1}) :
    IsCategoricalEquivalence (Y := ⟨fiber (π V) n.vertex, inferInstance⟩)
      (X := ⟨V.obj n, inferInstance⟩) (ObjectProperty.homMk (fiberIso V n).inv) :=
  @IsCategoricalEquivalence.of_isIso _ _ _ ⟨ObjectProperty.homMk (fiberIso V n).hom,
    ObjectProperty.hom_ext _ (fiberIso V n).inv_hom_id,
    ObjectProperty.hom_ext _ (fiberIso V n).hom_inv_id⟩

/-- The component of a strict transformation is the functor of the fibres. -/
lemma HasConservativeRightAdjoint.app_of_fiberMap (n : FinPointed.{w + 1})
    (h : HasConservativeRightAdjoint.{w} (C := ⟨fiber (π V) n.vertex, inferInstance⟩)
      (D := ⟨fiber (π W) n.vertex, inferInstance⟩)
        (ObjectProperty.homMk ((mapCoCartesianFunctor v).fiberMap n.vertex))) :
    HasConservativeRightAdjoint.{w} (C := ⟨V.obj n, inferInstance⟩)
      (D := ⟨W.obj n, inferInstance⟩) (ObjectProperty.homMk (v.app n)) := by
  have h' := (h.comp (isCategoricalEquivalence_fiberIso_hom W n)).comp_left
    (isCategoricalEquivalence_fiberIso_inv V n)
  refine (congrArg (HasConservativeRightAdjoint.{w} (C := ⟨V.obj n, inferInstance⟩)
    (D := ⟨W.obj n, inferInstance⟩)) (ObjectProperty.hom_ext _ ?_)).mp h'
  have h₁ : (mapCoCartesianFunctor v).fiberMap n.vertex ≫ (fiberIso W n).hom =
      (fiberIso V n).hom ≫ v.app n := by
    refine Eq.trans ?_ (fiberIso_hom_naturality v n)
    refine congrArg (· ≫ (fiberIso W n).hom) ?_
    simp only [CoCartesianFunctor.fiberMap, mapCoCartesianFunctor_hom]
  exact (congrArg ((fiberIso V n).inv ≫ ·) h₁).trans (Iso.inv_hom_id_assoc _ _)

/-- A strict transformation which is equivalent to a functor with a conservative right adjoint has
such a right adjoint. -/
lemma HasConservativeRightAdjoint.app_of_iso {F : CoCartesianFunctor (π V) (π W)}
    (n : FinPointed.{w + 1})
    (h : HasConservativeRightAdjoint.{w} (C := ⟨fiber (π V) n.vertex, inferInstance⟩)
      (D := ⟨fiber (π W) n.vertex, inferInstance⟩) (ObjectProperty.homMk (F.fiberMap n.vertex)))
    (e : of (p := π W) (r := π V) F.hom F.hom_comp ≅ of (map v) (map_π v)) :
    HasConservativeRightAdjoint.{w} (C := ⟨V.obj n, inferInstance⟩)
      (D := ⟨W.obj n, inferInstance⟩) (ObjectProperty.homMk (v.app n)) := by
  obtain ⟨i⟩ := CoCartesianFunctor.nonempty_fiberMap_iso (F := F) (G := mapCoCartesianFunctor v)
    (e.trans (isoOfEq (mapCoCartesianFunctor_hom v).symm)) n.vertex
  exact .app_of_fiberMap v n (h.of_iso i)

end

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌}

/-- **Classification of functors out of a member.** -/
theorem exists_object_of_functor {Y : SSet.{w + 1}} {y : Y ⟶ nerve FinPointed.{w + 1}}
    (hy : IsCardinalPresentablyMonoidal.{w, w + 1} κ y) [CoCartesianFibration y]
    {F : CoCartesianFunctor (π (S.member c)) y}
    (hF : HasConservativeRightAdjoint.{w}
      (C := ⟨fiber (π (S.member c)) (FinPointed.mk 1).vertex, inferInstance⟩)
      (D := ⟨fiber y (FinPointed.mk 1).vertex, inferInstance⟩)
      (ObjectProperty.homMk (F.fiberMap (FinPointed.mk 1).vertex))) :
    ∃ (x : (cosliceModel S.base c : SSet.{w + 1}) _⦋0⦌)
      (m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x)),
      (∀ n, m.app n = (coneMap S.family.functor (coneVertex c)).app (n, vertex x)) ∧
      HasConservativeRightAdjoint.{w} (C := ⟨(S.member c).obj (.mk 1), inferInstance⟩)
        (D := ⟨(monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x)).obj (.mk 1),
          inferInstance⟩) (ObjectProperty.homMk (m.app (.mk 1))) ∧
      ∃ E : CoCartesianFunctor y
          (π (monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x))),
        E.IsFiberwiseEquivalence ∧
          Nonempty (of (p := π _) (r := π (S.member c)) (F.hom ≫ E.hom)
            (by rw [Category.assoc, E.hom_comp, F.hom_comp]) ≅
              of (mapCoCartesianFunctor m).hom (mapCoCartesianFunctor m).hom_comp) := by
  obtain ⟨E, hE, hE'⟩ := strictModel.exists_iso_map_lift y
  obtain ⟨e⟩ := hE' F
  let v := strictModel.lift F
  have := hy.symmetricMonoidal
  have hM₁ := hy.presentable_strictModel
  have hv : HasConservativeRightAdjoint.{w} (C := ⟨(S.member c).obj (.mk 1), inferInstance⟩)
      (D := ⟨(strictModel y).obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk (v.app (.mk 1))) := by
    refine .app_of_iso (F := F.comp E) v (.mk 1) ?_
      ((isoOfEq (CoCartesianFunctor.comp_hom F E)).trans e)
    refine (congrArg (HasConservativeRightAdjoint.{w}
      (C := ⟨fiber (π (S.member c)) (FinPointed.mk 1).vertex, inferInstance⟩)
      (D := ⟨fiber (π (strictModel y)) (FinPointed.mk 1).vertex, inferInstance⟩))
        (ObjectProperty.hom_ext _ (CoCartesianFunctor.comp_fiberMap F E _))).mpr
          (hF.comp (hE (FinPointed.mk 1).vertex))
  have : HasColimitsOfSize.{w, w + 1} ((strictModel y).obj (.mk 1)) := hM₁.choose_spec.2
  obtain ⟨x, m, hm, h⟩ := S.exists_equivalentUnder (fun _ ↦ inferInstance)
    (strictModel.isCategoricalEquivalence_segal _ hy.symmetricMonoidal.isSegal) hM₁
      hy.isMultilinearMonoid_strictModel hy.preservesCompactTuples_strictModel (v := v)
        hv.preservesColimitsOfShapes_smallShape (fun x hx ↦ hv.isCardinalCompact_obj hκ x hx)
  obtain ⟨D, hD, ⟨d⟩⟩ := h.exists_coCartesianFunctor
  have i : of (p := π _) (r := π (S.member c)) (F.hom ≫ (E.comp D).hom)
      (by rw [Category.assoc, (E.comp D).hom_comp, F.hom_comp]) ≅ of (map m) (map_π m) :=
    (isoOfEq (congrArg (F.hom ≫ ·) (CoCartesianFunctor.comp_hom E D))).trans
      (((push D.hom D.hom_comp _).mapIso e).trans d)
  refine ⟨x, m, hm, ?_, E.comp D, hE.comp hD,
    ⟨i.trans (isoOfEq (mapCoCartesianFunctor_hom m).symm)⟩⟩
  refine .app_of_iso (F := F.comp (E.comp D)) m (.mk 1) ?_
    ((isoOfEq (CoCartesianFunctor.comp_hom F _)).trans i)
  refine (congrArg (HasConservativeRightAdjoint.{w}
    (C := ⟨fiber (π (S.member c)) (FinPointed.mk 1).vertex, inferInstance⟩)
    (D := ⟨fiber (π _) (FinPointed.mk 1).vertex, inferInstance⟩))
      (ObjectProperty.hom_ext _ (CoCartesianFunctor.comp_fiberMap F (E.comp D) _))).mpr
        (hF.comp ((hE.comp hD) (FinPointed.mk 1).vertex))

end UniversalPresentableFamily

end SSet

end
