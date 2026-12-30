/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionMonoid
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerveColimit
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.MarkedFamilyLift
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChange
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness

/-!
# The functor to coherent sections given by a cone

A strict natural family of symmetric monoidal functors `f_t : C ⟶ D_t`, for `t` in a category `T`,
gives a symmetric monoidal functor from `C` to the coCartesian sections of the family `D_t`. It
sends `c` to the section `t ↦ f_t(c)`. It preserves geometric realizations if all the `f_t` do.

## Main definitions and results

* `SSet.sectionFunctor f`: the functor to coherent sections.
* `SSet.preservesFiberwiseRealizations_sectionFunctor`.

## References

* J. Lurie, *Higher Algebra*, §§2.1.3 and 3.3.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  Functor

open scoped Prod

namespace SSet

variable {T : Type u} [SmallCategory T]

@[reassoc (attr := simp)]
lemma sectionBase_fst :
    sectionBase T ≫ nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T) = snd _ _ := by
  rw [sectionBase_def, ← nerve.prodIso_hom_fst, Category.assoc, Iso.inv_hom_id_assoc,
    braiding_hom_fst]

/-- The value of `sectionBase` on constant maps. -/
lemma lift_const_sectionBase {W : SSet.{u}} (t : T) (n : FinPointed.{u}) :
    CartesianMonoidalCategory.lift (const (nerveEquiv.symm t : (nerve T) _⦋0⦌))
      (const n.vertex : W ⟶ _) ≫ sectionBase T =
        const (nerveEquiv.symm (n, t) : (nerve (FinPointed.{u} × T)) _⦋0⦌) := by
  have h : CartesianMonoidalCategory.lift (const (nerveEquiv.symm t : (nerve T) _⦋0⦌))
      (const n.vertex : W ⟶ _) =
        const (Y := (nerve T ⊗ nerve FinPointed.{u} : SSet.{u})) (nerveEquiv.symm t, n.vertex) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, const_comp]
      rfl
    · rw [lift_snd, const_comp]
      rfl
  rw [h, const_comp]
  exact congrArg const (sectionBase_app_vertex t n)

variable (T) (V : FinPointed.{u} ⥤ SSet.{u})

/-- The constant family with value `C`, as a product. -/
noncomputable def constantFamily : nerve T ⊗ V.weightedNerve ⟶
    (CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V).weightedNerve :=
  (weightedNerve.isPullback_baseChange V (CategoryTheory.Prod.fst FinPointed.{u} T)).lift (snd _ _)
    (nerve T ◁ weightedNerve.π V ≫ sectionBase T) (by
      rw [Category.assoc, sectionBase_fst, whiskerLeft_snd])

@[reassoc (attr := simp)]
lemma constantFamily_baseChange :
    constantFamily T V ≫ weightedNerve.baseChange V (CategoryTheory.Prod.fst FinPointed.{u} T) =
      snd _ _ := IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
lemma constantFamily_π : constantFamily T V ≫ weightedNerve.π _ =
    nerve T ◁ weightedNerve.π V ≫ sectionBase T := IsPullback.lift_snd _ _ _ _

variable {T V}

/-- The members of the constant family. -/
lemma ι_constantFamily (n : FinPointed.{u}) (t : T) : weightedNerve.ι V n ≫
    CartesianMonoidalCategory.lift (const (nerveEquiv.symm t : (nerve T) _⦋0⦌)) (𝟙 _) ≫
      constantFamily T V =
      weightedNerve.ι (CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V) (n, t) := by
  refine (weightedNerve.isPullback_baseChange V
    (CategoryTheory.Prod.fst FinPointed.{u} T)).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, constantFamily_baseChange, lift_snd, Category.comp_id,
      weightedNerve.ι_baseChange]
    rfl
  · rw [Category.assoc, Category.assoc, constantFamily_π, lift_whiskerLeft_assoc, Category.id_comp,
      weightedNerve.ι_π, comp_lift_assoc, weightedNerve.ι_π]
    exact (congrArg (fun a ↦ CartesianMonoidalCategory.lift a (const n.vertex) ≫ sectionBase T)
      (comp_const _ _)).trans (lift_const_sectionBase t n)

variable [∀ n, Quasicategory (V.obj n)]

/-- An edge of the constant family is coCartesian if its image in `C` is. -/
lemma isCoCartesian_map_constantFamily {a b : (nerve T ⊗ V.weightedNerve) _⦋0⦌} (e : Edge a b)
    (he : (e.map (snd _ _)).IsCoCartesian (weightedNerve.π V)) :
    (e.map (constantFamily T V)).IsCoCartesian (weightedNerve.π _) :=
  (Edge.isCoCartesian_iff_map_of_isPullback (weightedNerve.isPullback_baseChange V _) _).2
    (he.of_edge_eq (congrArg (fun F ↦ F.app (op ⦋1⦌) e.edge) (constantFamily_baseChange T V)).symm)

variable {X : FinPointed.{u} × T ⥤ SSet.{u}} [∀ l, Quasicategory (X.obj l)]
  (f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X)

/-- **The functor to coherent sections** `c ↦ (t ↦ f_t(c))`. -/
noncomputable def sectionFunctor :
    CoCartesianFunctor (weightedNerve.π V) (sectionMonoid.π X) :=
  have (l : FinPointed.{u} × T) :
      Quasicategory ((CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V).obj l) :=
    inferInstanceAs (Quasicategory (V.obj l.1))
  markedFamily.liftFunctor (weightedNerve.π V) (constantFamily T V ≫ weightedNerve.map f)
    (by rw [Category.assoc, weightedNerve.map_π, constantFamily_π])
    (fun y _ _ e _ ↦ ((weightedNerve.mapCoCartesianFunctor f).isCoCartesian_map _
      (isCoCartesian_map_constantFamily (e.tensor (Edge.id y))
        ((Edge.isEquivalence_id y).isCoCartesian (weightedNerve.π V)))).of_edge_eq
        ((congrArg (fun F ↦ F.app (op ⦋1⦌) ((e.tensor (Edge.id y)).map (constantFamily T V)).edge)
          (weightedNerve.mapCoCartesianFunctor_hom f)).trans
            (congrArg ((constantFamily T V ≫ weightedNerve.map f).app (op ⦋1⦌))
              (lift_id_const_app_one y e.edge).symm)))
    (fun t _ _ e he ↦ ((weightedNerve.mapCoCartesianFunctor f).isCoCartesian_map _
      (isCoCartesian_map_constantFamily
        (e.map (CartesianMonoidalCategory.lift (const t) (𝟙 _))) (he.of_edge_eq rfl))).of_edge_eq
          (congrArg (fun F ↦ F.app (op ⦋1⦌) ((e.map (CartesianMonoidalCategory.lift (const t)
            (𝟙 _))).map (constantFamily T V)).edge) (weightedNerve.mapCoCartesianFunctor_hom f)))

/-- The family of functors which defines the functor to coherent sections. -/
@[reassoc]
lemma whiskerLeft_sectionFunctor_ev : nerve T ◁ ((sectionFunctor f).hom ≫ markedFamily.ι _ _ _) ≫
    ihomFamily.ev _ _ = constantFamily T V ≫ weightedNerve.map f := by
  rw [sectionFunctor, markedFamily.liftFunctor_hom, markedFamily.lift_ι,
    ihomFamily.whiskerLeft_lift_ev]

/-- **The functor to coherent sections preserves geometric realizations** if the functors `f_t`,
the tensor products and the transition functors do. -/
theorem preservesFiberwiseRealizations_sectionFunctor
    (hV : weightedNerve.HasStrictColimits V simplicialShape.{u})
    (hX : weightedNerve.HasStrictColimits X simplicialShape.{u})
    (hf : ∀ (l : FinPointed.{u} × T) {φ : join simplicialShape.{u} Δ[0] ⟶ V.obj l.1},
      IsColimitCocone φ → IsColimitCocone (φ ≫ f.app l)) :
    (sectionFunctor f).PreservesFiberwiseRealizations := by
  have := simplicialShape.isConnected.{u}
  refine markedFamily.preservesFiberwiseRealizations_liftFunctor _ fun k z φ hz hφ ↦ ?_
  obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective z
  -- Compare with a colimit cocone in the fibre.
  obtain ⟨φ', h, hφ'⟩ := hV.exists_isColimitCocone n (fiber.lift (join.inl _ _ ≫ φ) _ _
    (by rw [Category.assoc, hz]; exact comp_const _ _) ≫ (weightedNerve.fiberIso V n).hom)
  refine (weightedNerve.isColimitCocone_comp_ι fun g ↦
    hV.isColimitCocone_comp_map g hφ').comp_of_comp hφ ?_ ?_
  · rw [reassoc_of% h, weightedNerve.fiberIso_hom_ι]
    exact fiber.lift_ι _ _ _ _
  · have h₁ : (φ' ≫ weightedNerve.ι V n) ≫ CartesianMonoidalCategory.lift
        (const (nerveEquiv.symm t : (nerve T) _⦋0⦌)) (𝟙 _) ≫ constantFamily T V ≫
          weightedNerve.map f = (φ' ≫ f.app (n, t)) ≫ weightedNerve.ι X (n, t) := by
      have h₂ := congrArg (φ' ≫ · ≫ weightedNerve.map f) (ι_constantFamily (V := V) n t)
      simp only [Category.assoc] at h₂ ⊢
      rw [h₂, weightedNerve.ι_map]
    exact (congrArg IsColimitCocone h₁).mpr
      (weightedNerve.isColimitCocone_comp_ι fun g ↦
        hX.isColimitCocone_comp_map g (hf (n, t) hφ'))

end SSet

end
