/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Undercategory
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.UndercategoryModel

/-!
# The forgetful map of operads of modules over a commutative algebra

Let `C` be a symmetric monoidal quasicategory with fibrewise geometric realizations and let `A` be a
commutative algebra in `C`. The forgetful functor `Mod_A(C)^⊗ ⟶ C^⊗` is a map of `∞`-operads. We
restate the equivalence `CAlg(Mod_A(C)) ≃ CAlg(C)_{A/}` for the quasicategories of commutative
algebras and for a small model of `CAlg(C)`.

## Main definitions and results

* `SSet.modulesOver.forgetHom`: the forgetful map of `∞`-operads.
* `SSet.QCat.IsCategoricalEquivalence.exists_equivalentFunctors_comp`: factorization through a
  categorical equivalence.
* `SSet.modulesOver.exists_isCategoricalEquivalence_cosliceModel`: if the universe lift of `K` is
  equivalent to `CAlg(C)`, then `CAlg(Mod_A(C))` is equivalent to the universe lift of an
  undercategory of `K`.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.4.1.7.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  SSet.InfinityOperad

namespace SSet

/-- A categorical equivalence can be factored through any categorical equivalence with the same
target, up to equivalence. -/
theorem QCat.IsCategoricalEquivalence.exists_equivalentFunctors_comp {A B T : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [T.Quasicategory] {V : A ⟶ T} {W : B ⟶ T}
    (hV : QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨T, inferInstance⟩)
      (ObjectProperty.homMk V))
    (hW : QCat.IsCategoricalEquivalence (X := ⟨B, inferInstance⟩) (Y := ⟨T, inferInstance⟩)
      (ObjectProperty.homMk W)) :
    ∃ U : A ⟶ B, EquivalentFunctors (U ≫ W) V ∧
      QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
        (ObjectProperty.homMk U) := by
  obtain ⟨W', h₁, h₂⟩ := hW.exists_equivalentFunctors
  obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge.1 h₂
  obtain ⟨β, hβ⟩ := EquivalentFunctors.iff_exists_edge.1 h₁
  have h₃ := QCat.isCategoricalEquivalence_of_isEquivalence_comp (f := ObjectProperty.homMk W')
    (ObjectProperty.homMk W) hα hβ
  exact ⟨V ≫ W', (h₂.comp_left V).trans (.of_eq (Category.comp_id V)), hV.comp h₃⟩

namespace modulesOver

section

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)
  [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)

/-- The forgetful functor `Mod_A(C)^⊗ ⟶ C^⊗` as a map of `∞`-operads. -/
@[expose, simps]
noncomputable def forgetHom : InfinityOperad.Hom (π A) q where
  hom := forgetTensor A
  hom_comp := forgetTensor_comp A
  isCoCartesian_map _ he hi := isCoCartesian_map_forgetTensor A hq he hi

/-- The forgetful functor of commutative algebras is induced by the forgetful map of `∞`-operads. -/
lemma commAlgebrasIso_hom_algebraForget :
    (commAlgebrasIso (π A)).hom ≫ algebraForget A hq =
      functors.map (𝟙 _) (forgetHom A hq) ≫ (commAlgebrasIso q).hom := by
  have key : (commAlgebrasIso (π A)).inv ≫ functors.map (𝟙 _) (forgetHom A hq) =
      algebraForget A hq ≫ (commAlgebrasIso q).inv := by
    rw [← cancel_mono (commAlgebras q).ι]
    refine ihomOver.homEquiv.injective (Subtype.ext ?_)
    rw [Category.assoc, Category.assoc, commAlgebrasIso_inv, commAlgebrasIso_inv]
    refine (functors.homEquiv_comp_map_ι_coe _ _ _).trans ?_
    rw [homEquiv_ofAlgebraFunctors_ι, ihomOver.homEquiv_comp_coe, homEquiv_ofAlgebraFunctors_ι,
      ← MonoidalCategory.whiskerLeft_comp_assoc, algebraForget_ev, Category.assoc, forgetHom_hom]
  exact ((Iso.eq_comp_inv _).1 (((Iso.inv_comp_eq _).1 key).trans (Category.assoc _ _ _).symm)).symm

end

variable {K : SSet.{u}} [K.Quasicategory] {X : SSet.{max u v}}
  {q : X ⟶ nerve FinPointed.{max u v}} [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)

/-- **Commutative algebras in `Mod_A(C)` and small models.** Let the universe lift of `K` be
equivalent to `CAlg(C)`, and let `c` be a vertex of `K` with image `A`. Then `CAlg(Mod_A(C))` is
equivalent to the universe lift of the undercategory `K_{c/}`, compatibly with the forgetful
functors to `CAlg(C)`. -/
theorem exists_isCategoricalEquivalence_cosliceModel
    [(commAlgebras q : SSet).Quasicategory]
    (f : uliftFunctor.{v}.obj K ⟶ (commAlgebras q : SSet))
    (hf : QCat.IsCategoricalEquivalence (X := ⟨uliftFunctor.{v}.obj K, inferInstance⟩)
      (Y := ⟨commAlgebras q, inferInstance⟩) (ObjectProperty.homMk f))
    (b : (uliftFunctor.{v}.obj K) _⦋0⦌)
    [(commAlgebras (π (f.app _ b)) : SSet).Quasicategory] :
    ∃ V : (commAlgebras (π (f.app _ b)) : SSet) ⟶
        uliftFunctor.{v}.obj (cosliceModel K b.down : SSet.{u}),
      EquivalentFunctors (V ≫ uliftFunctor.{v}.map (cosliceModelπ K b.down) ≫ f)
        (functors.map (𝟙 _) (forgetHom (f.app _ b) hq)) ∧
      QCat.IsCategoricalEquivalence (X := ⟨commAlgebras (π (f.app _ b)), inferInstance⟩)
        (Y := ⟨uliftFunctor.{v}.obj (cosliceModel K b.down : SSet.{u}), inferInstance⟩)
          (ObjectProperty.homMk V) := by
  have i₁ : (algebraFunctors q).Quasicategory :=
    quasicategory_of_iso (commAlgebrasIso q).symm
  have i₂ : (algebraFunctors (π (f.app _ b))).Quasicategory :=
    quasicategory_of_iso (commAlgebrasIso _).symm
  have iso {Y Z : SSet.{max u v}} [Y.Quasicategory] [Z.Quasicategory] (e : Y ≅ Z) :
      QCat.IsCategoricalEquivalence (X := ⟨Y, inferInstance⟩) (Y := ⟨Z, inferInstance⟩)
        (ObjectProperty.homMk e.hom) := by
    let e' : (⟨Y, inferInstance⟩ : QCat.{max u v}) ⟶ ⟨Z, inferInstance⟩ :=
      ObjectProperty.homMk e.hom
    have : IsIso e' := ⟨ObjectProperty.homMk e.inv, ObjectProperty.hom_ext _ e.hom_inv_id,
      ObjectProperty.hom_ext _ e.inv_hom_id⟩
    exact .of_isIso e'
  obtain ⟨W, hW, hW'⟩ := comma.exists_isCategoricalEquivalence_cosliceModel b
    (f ≫ (commAlgebrasIso q).hom) (hf.comp (iso (commAlgebrasIso q)))
  obtain ⟨V, hV, hV'⟩ : ∃ V : algebraFunctors (π (f.app _ b)) ⟶ comma (𝟙 (algebraFunctors q))
        ((f ≫ (commAlgebrasIso q).hom).app _ b),
      V ≫ comma.π _ _ = algebraForget _ hq ∧ QCat.IsCategoricalEquivalence
        (X := ⟨algebraFunctors (π (f.app _ b)), inferInstance⟩) (Y := ⟨comma _ _, inferInstance⟩)
        (ObjectProperty.homMk V) := exists_isCategoricalEquivalence_comma (f.app _ b) hq
  obtain ⟨U, hU, hU'⟩ := QCat.IsCategoricalEquivalence.exists_equivalentFunctors_comp
    (V := (commAlgebrasIso _).hom ≫ V) ((iso (commAlgebrasIso _)).comp hV') hW'
  refine ⟨U, ?_, hU'⟩
  refine (EquivalentFunctors.of_eq ?_).trans
    ((hU.comp_right (comma.π _ _ ≫ (commAlgebrasIso q).inv)).trans (.of_eq ?_))
  · rw [Category.assoc, reassoc_of% hW, Iso.hom_inv_id, Category.comp_id]
  · refine (Category.assoc _ _ _).trans ?_
    rw [reassoc_of% hV]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (commAlgebrasIso_hom_algebraForget _ hq)).trans ?_
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end modulesOver

end SSet

end
