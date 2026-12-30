/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.LocallySmall
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.CompactValues
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Completeness
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.CoCartesian
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidalAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Object
import TauCeti.CategoryTheory.Category.Pointed.Countable
import Mathlib.Basic.Countable.Small

/-!
# Commutative algebras in essentially small symmetric monoidal quasicategories

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory whose underlying quasicategory is
locally small and has an essentially small homotopy category. We show that the same holds for `C^⊗`
and for the quasicategory of commutative algebras in `C`.

## Main results

* `SSet.SymmetricMonoidal.essentiallySmall`
* `SSet.algebraFunctors.essentiallySmall`
* `SSet.commAlgebras.exists_isCategoricalEquivalence_uliftFunctor_obj`: a small model of the
  quasicategory of commutative algebras.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.1.
* J. Lurie, *Higher Algebra*, §2.4.2.
-/

public section

universe w u

open CategoryTheory MonoidalClosed Simplicial Opposite TauCeti SSet.InfinityOperad

namespace SSet

open HomotopyCategory QCat

private lemma essentiallySmall_iff_of_isCategoricalEquivalence {X Y : QCat.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) : EssentiallySmall.{w} X.obj.HomotopyCategory ↔
      EssentiallySmall.{w} Y.obj.HomotopyCategory :=
  have := hf.isEquivalence_mapHomotopyCategory
  essentiallySmall_congr (mapHomotopyCategory f.hom).asEquivalence

variable {X : SSet.{max w u}} (q : X ⟶ nerve FinPointed.{max w u}) [SymmetricMonoidal q]
  [IsLocallySmall.{w} (fiber q (FinPointed.mk 1).vertex : SSet)]

/-- The total space of an essentially small symmetric monoidal quasicategory is essentially small.
-/
theorem SymmetricMonoidal.essentiallySmall [InnerFibration q] [X.Quasicategory]
    [EssentiallySmall.{w} (fiber q (FinPointed.mk 1).vertex : SSet).HomotopyCategory] :
    EssentiallySmall.{w} X.HomotopyCategory := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := SymmetricMonoidal.isLocallySmall.{w, u} q
  let M := strictModel q
  have he (n) := strictModel.isCategoricalEquivalence_eval q n
  have : EssentiallySmall.{w} (M.obj (.mk 1)).HomotopyCategory :=
    (essentiallySmall_iff_of_isCategoricalEquivalence (he (.mk 1))).2 inferInstance
  have h₁ (n) : IsLocallySmall.{w} (M.obj n) := by
    have := IsLocallySmall.fiber.{w} q n.vertex
    exact (he n).isLocallySmall
  have h₂ (n) : EssentiallySmall.{w} (M.obj n).HomotopyCategory :=
    IsSegalDiagram.essentiallySmall (strictModel.isCategoricalEquivalence_segal _
      SymmetricMonoidal.isSegal) n
  have h₃ (n : FinPointed.{max w u}) :
      EssentiallySmall.{w} (fiber q n.vertex : SSet).HomotopyCategory :=
    (essentiallySmall_iff_of_isCategoricalEquivalence (he n)).1 (h₂ n)
  have := IsLocallySmall.locallySmall_homotopyCategory.{w} X
  refine (essentiallySmall_iff _).2 ⟨?_, inferInstance⟩
  have h₄ (n) : Small.{w} (Skeleton (fiber q (FinPointed.mk.{max w u} n).vertex :
    SSet).HomotopyCategory) := ((essentiallySmall_iff _).1 (h₃ _)).1
  refine small_of_surjective (f := fun p : Σ n : ℕ, Skeleton (fiber q
    (FinPointed.mk.{max w u} n).vertex : SSet).HomotopyCategory ↦
      toSkeleton ((mapHomotopyCategory (fiber q _).ι).obj ((fromSkeleton _).obj p.2)))
    fun c ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x, HomotopyCategory.mk x = (fromSkeleton _).obj c :=
    ⟨HomotopyCategory.objEquiv _, rfl⟩
  obtain ⟨⟨n⟩, hn⟩ := (nerveEquiv.symm : FinPointed.{max w u} ≃ _).surjective (q.app _ x)
  let y : (fiber q (FinPointed.mk.{max w u} n).vertex : SSet) _⦋0⦌ :=
    ⟨x, mem_fiber_of_app_eq_map q _ x (𝟙 _) (hn.symm.trans
      (ConcreteCategory.congr_hom ((nerve FinPointed).map_id (op ⦋0⦌)) _).symm)⟩
  refine ⟨⟨n, toSkeleton (HomotopyCategory.mk y)⟩, .trans ?_ (toSkeleton_fromSkeleton_obj c)⟩
  rw [← hx, toSkeleton_eq_toSkeleton_iff]
  exact ⟨(mapHomotopyCategory (fiber q _).ι).mapIso (fromSkeletonToSkeletonIso _)⟩

/-- **Essential smallness of commutative algebras.** -/
theorem algebraFunctors.essentiallySmall
    [InnerFibration q] [EssentiallySmall.{w} (fiber q (FinPointed.mk 1).vertex :
      SSet).HomotopyCategory] :
    EssentiallySmall.{w} (algebraFunctors q : SSet).HomotopyCategory := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have := SymmetricMonoidal.isLocallySmall.{w, u} q
  have := SymmetricMonoidal.essentiallySmall.{w, u} q
  have := algebraFunctors.isLocallySmall.{w, u} q
  have := IsLocallySmall.locallySmall_homotopyCategory.{w} (algebraFunctors q : SSet)
  have := nerve.small_sigma_of_locallySmall.{w} FinPointed.{max w u}
  obtain ⟨_, _⟩ := isLocallySmall_and_essentiallySmall_of_small.{w, u} (nerve FinPointed.{max w u})
  have := essentiallySmall_homotopyCategory_ihom.{w, u} (nerve FinPointed.{max w u}) X
  obtain ⟨S, _, hS⟩ := exists_small_representatives.{w} ((ihom (nerve FinPointed.{max w u})).obj X)
  refine (essentiallySmall_iff _).2 ⟨?_, inferInstance⟩
  let S' := {F : S // ∃ B : (algebraFunctors q) _⦋0⦌,
    EquivalentFunctors (algebraFunctors.toSection B) (ihomObj₀Equiv _ _ F.val)}
  have hS' : Small.{w} S' := inferInstance
  refine @small_of_surjective S' _ hS' (fun F ↦ toSkeleton (HomotopyCategory.mk F.property.choose))
    fun c ↦ ?_
  obtain ⟨A, hA⟩ : ∃ x, HomotopyCategory.mk x = (fromSkeleton _).obj c :=
    ⟨HomotopyCategory.objEquiv _, rfl⟩
  obtain ⟨F, hF, e, he⟩ := hS ((ihomObj₀Equiv _ _).symm (algebraFunctors.toSection A))
  obtain ⟨F, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
  have h : EquivalentFunctors (algebraFunctors.toSection A) F :=
    EquivalentFunctors.iff_exists_edge.2 ⟨e, he⟩
  let F' : S' := ⟨⟨_, hF⟩, A, by rwa [Equiv.apply_symm_apply]⟩
  refine ⟨F', .trans ?_ (toSkeleton_fromSkeleton_obj c)⟩
  rw [← hA, toSkeleton_eq_toSkeleton_iff]
  have h' := F'.property.choose_spec.trans (.of_eq ((ihomObj₀Equiv _ _).apply_symm_apply F))
  exact nonempty_iso_mk_iff.2 (algebraFunctors.exists_isEquivalence_of_equivalentFunctors
    (h'.trans h.symm))

/-- **Small models of quasicategories of commutative algebras.** -/
theorem commAlgebras.exists_isCategoricalEquivalence_uliftFunctor_obj
    [InnerFibration q] [EssentiallySmall.{w} (fiber q (FinPointed.mk 1).vertex :
      SSet).HomotopyCategory] :
    ∃ (K : SSet.{w}) (_ : Quasicategory K) (f : uliftFunctor.{u}.obj K ⟶ commAlgebras q),
      IsCategoricalEquivalence (X := ⟨uliftFunctor.{u}.obj K, inferInstance⟩)
        (Y := ⟨commAlgebras q, inferInstance⟩) (ObjectProperty.homMk f) := by
  have := algebraFunctors.isLocallySmall.{w, u} q
  have := algebraFunctors.essentiallySmall.{w, u} q
  obtain ⟨K, _, f, hf⟩ := exists_isCategoricalEquivalence_of_essentiallySmall.{w, u}
    (algebraFunctors q : SSet)
  let i : (⟨algebraFunctors q, inferInstance⟩ : QCat) ⟶ ⟨commAlgebras q, inferInstance⟩ :=
    ObjectProperty.homMk (commAlgebrasIso q).inv
  have : IsIso i := ⟨ObjectProperty.homMk (commAlgebrasIso q).hom,
    ObjectProperty.hom_ext _ (commAlgebrasIso q).inv_hom_id,
    ObjectProperty.hom_ext _ (commAlgebrasIso q).hom_inv_id⟩
  exact ⟨K, inferInstance, f ≫ (commAlgebrasIso q).inv, hf.comp (.of_isIso i)⟩

end SSet

end
