/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module



public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Free
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtensionPostcomposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationPreservation
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Fibration

/-!
# Functoriality of modules in the symmetric monoidal quasicategory

Let `T : C ⟶ D` be a symmetric monoidal functor. It sends modules in `C` over a commutative algebra
`A` to modules in `D` over `T A`. If `T` preserves geometric realizations, then this functor
commutes with base change along maps of algebras, and with relative tensor products. Both are
statements about coCartesian edges of the family of modules over the family of algebras. They hold
for free modules, since `T` commutes with the free module functor, and every module is a realization
of free modules.

## Main definitions

* `SSet.CoCartesianFunctor.PreservesFiberwiseRealizations`: the condition on `T`.
* `SSet.CoCartesianFunctor.mapModuleFamily`: the induced map of families of modules.

## Main results

* `SSet.CoCartesianFunctor.isCoCartesian_mapModuleFamily`: the preservation of coCartesian edges.

## References

* J. Lurie, *Higher Algebra*, Theorem 4.5.3.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed

namespace SSet

/-- A homotopy between maps to a full subcategory. -/
lemma Homotopy.exists_lift_fullEnhancedSubcategory {Y X : SSet.{u}} {P : X _⦋0⦌ → Prop}
    {F G : Y ⟶ X.fullEnhancedSubcategory P}
    (H : Homotopy (F ≫ (X.fullEnhancedSubcategory P).ι) (G ≫ (X.fullEnhancedSubcategory P).ι)) :
    ∃ H' : Homotopy F G, H'.h ≫ (X.fullEnhancedSubcategory P).ι = H.h := by
  have hr : Subcomplex.range H.h ≤ X.fullEnhancedSubcategory P := by
    rw [range_cylinder_le_fullEnhancedSubcategory_iff, H.h₀, H.h₁,
      range_le_fullEnhancedSubcategory_iff, range_le_fullEnhancedSubcategory_iff]
    exact ⟨fun y ↦ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (F.app _ y).property,
      fun y ↦ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (G.app _ y).property⟩
  have h : Subcomplex.lift H.h hr ≫ (X.fullEnhancedSubcategory P).ι = H.h := Subcomplex.lift_ι _ _
  exact ⟨.mk' (Subcomplex.lift H.h hr)
    (by rw [← cancel_mono (X.fullEnhancedSubcategory P).ι, Category.assoc, h, H.h₀])
    (by rw [← cancel_mono (X.fullEnhancedSubcategory P).ι, Category.assoc, h, H.h₁]), h⟩

namespace CoCartesianFunctor

section

variable {X X' B : SSet.{u}} {p : X ⟶ B} {p' : X' ⟶ B}

/-- A functor over the base preserves realizations in the fibres. -/
def PreservesFiberwiseRealizations (T : CoCartesianFunctor p p') : Prop :=
  ∀ (b : B _⦋0⦌) (φ : join simplicialShape.{u} Δ[0] ⟶ X), φ ≫ p = const b →
    IsColimitCocone φ → IsColimitCocone (φ ≫ T.hom)

lemma preservesFiberwiseRealizations_iff {T : CoCartesianFunctor p p'} :
    T.PreservesFiberwiseRealizations ↔
      ∀ (b : B _⦋0⦌) (φ : join simplicialShape.{u} Δ[0] ⟶ X), φ ≫ p = const b →
        IsColimitCocone φ → IsColimitCocone (φ ≫ T.hom) := Iff.rfl

variable {K K' Z : SSet.{u}} {f : K ⊗ Z ⟶ B} {f' : K' ⊗ Z ⟶ B} {M : Set (K _⦋1⦌)}
  {M' : Set (K' _⦋1⦌)}

/-- Postcomposition commutes with restriction. -/
@[reassoc]
lemma mapMarkedFamily_restr (T : CoCartesianFunctor p p') (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f)
    (hj : ∀ e ∈ M', j.app _ e ∈ M) :
    T.mapMarkedFamily f M ≫ markedFamily.restr p' j h hj =
      markedFamily.restr p j h hj ≫ T.mapMarkedFamily f' M' := by
  rw [← cancel_mono (markedFamily.ι p' f' M'), Category.assoc, Category.assoc,
    markedFamily.restr_ι, mapMarkedFamily_ι, mapMarkedFamily_ι_assoc, markedFamily.restr_ι_assoc]
  refine congrArg (markedFamily.ι p f M ≫ ·) (ihomFamily.hom_ext ?_ ?_)
  · simp
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev,
      whisker_exchange_assoc, ihomFamily.whiskerLeft_postcomp_ev,
      MonoidalCategory.whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_postcomp_ev,
      ihomFamily.whiskerLeft_restr_ev_assoc]

@[reassoc]
lemma mapMarkedFamily_evalAt (T : CoCartesianFunctor p p') (k : K _⦋0⦌) :
    T.mapMarkedFamily f M ≫ markedFamily.ι p' f M ≫ ihomFamily.evalAt p' f k =
      markedFamily.ι p f M ≫ ihomFamily.evalAt p f k ≫ T.hom := by
  rw [mapMarkedFamily_ι_assoc, ihomFamily.postcomp_evalAt]

@[reassoc]
lemma mapMarkedFamily_π (T : CoCartesianFunctor p p') :
    T.mapMarkedFamily f M ≫ markedFamily.ι p' f M ≫ ihomFamily.π p' f =
      markedFamily.ι p f M ≫ ihomFamily.π p f := by
  rw [mapMarkedFamily_ι_assoc, ihomFamily.postcomp_π]

/-- Realizations of families of functors are pointwise, hence preserved by postcomposition. -/
lemma isColimitCocone_comp_mapMarkedFamily [B.Quasicategory] [Z.Quasicategory]
    [CoCartesianFibration p] [CoCartesianFibration p']
    {T : CoCartesianFunctor p p'} (hT : T.PreservesFiberwiseRealizations)
    (hp : HasFiberwiseRealizations p) {ψ : join simplicialShape.{u} Δ[0] ⟶ markedFamily p f M}
    {z : Z _⦋0⦌} (hz : ψ ≫ markedFamily.ι p f M ≫ ihomFamily.π p f = const z)
    (hψ : IsColimitCocone ψ) : IsColimitCocone (ψ ≫ T.mapMarkedFamily f M) := by
  refine markedFamily.isColimitCocone_of_forall_evalAt (z := z) ?_ fun k ↦ ?_
  · rw [Category.assoc, mapMarkedFamily_π, hz]
  · rw [Category.assoc, mapMarkedFamily_evalAt, ← Category.assoc, ← Category.assoc]
    refine hT (f.app _ (k, z)) _ ?_ ?_
    · rw [Category.assoc ψ]
      exact ihomFamily.evalAt_comp (by rwa [Category.assoc]) k
    · rw [Category.assoc]
      exact markedFamily.isColimitCocone_comp_evalAt hp hψ
        ((congrArg _ hz).trans (comp_const _ _)) k

end

variable {X X' : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {q' : X' ⟶ nerve FinPointed.{u}}
  {A : Type u} [Category.{u} A]

/-- The map of families of modules induced by a symmetric monoidal functor. -/
noncomputable abbrev mapModuleFamily (T : CoCartesianFunctor q q') (J : A ⥤ MarkedFinPointed.{u}) :
    moduleFamily q J ⟶ moduleFamily q' J :=
  T.mapMarkedFamily (moduleShape J) (inertEdges J)

open moduleFamily

/-- A symmetric monoidal functor commutes with the free module functor. -/
theorem exists_homotopy_freeAdjunction_left [CoCartesianFibration q] [CoCartesianFibration q']
    (T : CoCartesianFunctor q q') (c : UnitalCleavage q) (c' : UnitalCleavage q') :
    ∃ H : Homotopy ((freeAdjunction c).left ≫ T.mapModuleFamily (𝟭 _))
        (T.mapModuleFamily linear.{u} ≫ (freeAdjunction c').left),
      ∀ G, Edge.IsEquivalence (H.component G) := by
  have : X'.Quasicategory := quasicategory_of_innerFibration q'
  obtain ⟨H, -, hH⟩ := linearAdjunction.{u}.nerveCoreflection.exists_homotopy_freeFunctor_postcomp
    c c' (moduleShape (𝟭 _)) T
  let H₁ := H.precomp (markedFamily.ι q (moduleShape linear.{u}) (inertEdges linear))
  have h₀ : markedFamily.ι q (moduleShape linear.{u}) (inertEdges linear) ≫
      linearAdjunction.nerveCoreflection.freeFunctor c (moduleShape (𝟭 _)) ≫
        ihomFamily.postcomp (moduleShape (𝟭 _)) T.hom T.hom_comp =
      ((freeAdjunction c).left ≫ T.mapModuleFamily (𝟭 _)) ≫ markedFamily.ι q' _ _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ihomFamily.postcomp _ T.hom T.hom_comp)
      (freeAdjunction_left_ι c).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg ((freeAdjunction c).left ≫ ·) T.mapMarkedFamily_ι.symm).trans
          (Category.assoc _ _ _).symm)))
  have h₁ : markedFamily.ι q (moduleShape linear.{u}) (inertEdges linear) ≫
      ihomFamily.postcomp (moduleShape linear) T.hom T.hom_comp ≫
        linearAdjunction.nerveCoreflection.freeFunctor c' (moduleShape (𝟭 _)) =
      (T.mapModuleFamily linear.{u} ≫ (freeAdjunction c').left) ≫ markedFamily.ι q' _ _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
      linearAdjunction.nerveCoreflection.freeFunctor c' (moduleShape (𝟭 _)))
        T.mapMarkedFamily_ι.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (T.mapModuleFamily linear.{u} ≫ ·) (freeAdjunction_left_ι c').symm).trans
            (Category.assoc _ _ _).symm)))
  obtain ⟨H', hH'⟩ := Homotopy.exists_lift_fullEnhancedSubcategory
    (F := (freeAdjunction c).left ≫ T.mapModuleFamily (𝟭 _))
    (G := T.mapModuleFamily linear.{u} ≫ (freeAdjunction c').left)
    (.mk' H₁.h (H₁.h₀.trans h₀) (H₁.h₁.trans h₁))
  refine ⟨H', fun G ↦ (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ _).1
    ((Edge.isEquivalence_iff_of_edge_eq ?_).1 (hH G.val))⟩
  refine .trans ?_ (H₁.component_edge G |>.trans ?_)
  · have hG : lift (const G) (𝟙 Δ[1]) ≫ H₁.h = lift (const G.val) (𝟙 Δ[1]) ≫ H.h :=
      (congrArg (lift (const G) (𝟙 Δ[1]) ≫ ·) (H.precomp_h _)).trans
        ((lift_whiskerRight_assoc _ _ _ _).trans (congrArg (lift · (𝟙 Δ[1]) ≫ H.h)
          (const_comp G (markedFamily.ι q (moduleShape linear.{u}) (inertEdges linear)))))
    exact (H.component_edge G.val).trans (hG ▸ (H₁.component_edge G).symm)
  · rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, hH',
      Homotopy.mk'_h]

/-- **Functoriality of base change and of relative tensor products.** A symmetric monoidal functor
which preserves realizations induces a map of families of modules over the families of algebras
which preserves coCartesian edges. -/
theorem isCoCartesian_mapModuleFamily [SymmetricMonoidal q] [SymmetricMonoidal q']
    {T : CoCartesianFunctor q q'} (hT : T.PreservesFiberwiseRealizations)
    (hq : HasFiberwiseRealizations q) (hq' : HasFiberwiseRealizations q')
    {M N : (moduleFamily q (𝟭 MarkedFinPointed.{u})) _⦋0⦌} (e : Edge M N)
    (he : e.IsCoCartesian (toAlgebra q)) :
    (e.map (T.mapModuleFamily (𝟭 _))).IsCoCartesian (toAlgebra q') := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : X'.Quasicategory := quasicategory_of_innerFibration q'
  have := coCartesianFibration_toAlgebra hq
  have := coCartesianFibration_toAlgebra hq'
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  obtain ⟨c'⟩ := CoCartesianFibration.nonempty_unitalCleavage q'
  have hπ (A : (moduleFamily q (nullShape ⋙ linear.{u})) _⦋0⦌)
      (ψ : join simplicialShape.{u} Δ[0] ⟶ moduleFamily q (𝟭 MarkedFinPointed.{u}))
      (hψ : ψ ≫ toAlgebra q = const A) : ψ ≫ π q _ = const ((π q _).app _ A) := by
    rw [← const_comp, ← hψ, Category.assoc]
    exact congrArg _ ((markedFamily.restr_ι_assoc _ _ _ _).trans
      (congrArg _ (ihomFamily.restr_π _ _))).symm
  refine (freeAdjunction c).isCoCartesian_map_of_free (isIso_zigzag_freeAdjunction c)
    (markedFamily.hasFiberwiseColimits_restr hq _ _ _) ?_ ?_
    (T.mapMarkedFamily_restr (nerveMap (nullShape ⋙ linear.{u}))
      (moduleShape_comp (nullShape ⋙ linear) (𝟭 _)) fun _ h ↦ h)
    (fun A ψ hA hψ ↦ isColimitCocone_comp_mapMarkedFamily hT hq (hπ A ψ hA) hψ) ?_ e he
  · rw [freeAdjunction_right]
    exact fun _ _ e he ↦ isEquivalence_of_map_forgetAction e he
  · rw [freeAdjunction_right]
    exact fun A ψ hA hψ ↦ isColimitCocone_comp_forgetAction hq (hπ A ψ hA) hψ
  intro G M' f hf
  have h := (freeAdjunction c).left_comp
  -- Compare with the image of a coCartesian edge under the free functor.
  obtain ⟨G', φ, hφ, hφe⟩ := exists_edge_restr_nullShape_eq q (G := G)
    (Edge.mk (f.map (toAlgebra q)).edge ((f.map (toAlgebra q)).src_eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h _) G)) (f.map (toAlgebra q)).tgt_eq)
  have hF := (freeAdjunction c).isCoCartesian_map (isIso_zigzag_freeAdjunction c)
    (isCoCartesian_restr_nullShape q φ hφ)
  refine hF.map_of_map (T := T.mapModuleFamily (𝟭 _)) ?_ hf
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h _) φ.edge).trans hφe).symm
  -- The image of `φ` is coCartesian, and `T` commutes with the free functor.
  have hφ' : ((φ.map (T.mapModuleFamily linear.{u})).map (evalMod q')).IsCoCartesian q' := by
    refine (T.isCoCartesian_map _ hφ).of_edge_eq ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (T.mapMarkedFamily_evalAt _) _)
      φ.edge).symm
  have hF' := (freeAdjunction c').isCoCartesian_map (isIso_zigzag_freeAdjunction c')
    (isCoCartesian_restr_nullShape q' _ hφ')
  obtain ⟨H, hH⟩ := T.exists_homotopy_freeAdjunction_left c c'
  obtain ⟨g, hg⟩ := HomotopyCategory.homMk_surjective
    (HomotopyCategory.homMk (H.component G) ≫ HomotopyCategory.homMk
      (φ.map (T.mapModuleFamily linear.{u} ≫ (freeAdjunction c').left)))
  have hgc : g.IsCoCartesian (toAlgebra q') := ((hH G).isCoCartesian _).of_compStruct
    (hF'.of_edge_eq rfl) ((HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).1 hg.symm).some
  exact (hgc.left_of_compStruct (hH G') ((HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).1
    ((H.homMk_component_naturality φ).trans hg.symm)).some).of_edge_eq rfl

end CoCartesianFunctor

end SSet
