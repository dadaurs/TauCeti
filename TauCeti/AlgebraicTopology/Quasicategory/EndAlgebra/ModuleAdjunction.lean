/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.EndFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ModuleObject
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithfulCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Invariance

/-!
# Commutative algebras and their categories of modules

Let `κ` be an uncountable regular cardinal and let `C` be a `κ`-presentably symmetric monoidal
quasicategory. We prove that the functor

`End(1) : CAlg(Mod_C(Pr^L_κ)) ⟶ CAlg(C)`

has a fully faithful left adjoint, which sends a commutative algebra `A` of `C` to the
symmetric monoidal quasicategory `Mod_A(C)` under `C`. This is Theorem 3.11 of Scholze's *Geometry
and Higher Category Theory*.

## Main results

* `SSet.UniversalPresentableFamily.exists_adjunction_strict`: the case of the members of the
  universal family.
* `SSet.UniversalPresentableFamily.EndFunctor.exists_adjunction`: the general case.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
* J. Lurie, *Higher Algebra*, Corollary 4.8.5.21 and Remark 4.8.5.12.
-/

public section

universe w u

open CategoryTheory Simplicial Opposite TauCeti SSet.InfinityOperad

namespace SSet

open Functor.weightedNerve (π)

private lemma nonempty_iso_of_adjunction {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) [IsFullyFaithful F.hom] (x : C.obj _⦋0⦌) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk (G.hom.app _ (F.hom.app _ x))) :=
  have := adj.isIso_unit_iff.1 adj.isIso_unit_of_isFullyFaithful
  ⟨(asIso adj.mapHomotopyCategory.unit).app (HomotopyCategory.mk x)⟩

/-- Fully faithful left adjoints of composites with equivalences. -/
private lemma exists_adjunction_comp {X Y Z W : QCat.{u}} {U : X ⟶ Y} {R : Y ⟶ Z} {J : Z ⟶ W}
    (hU : QCat.IsCategoricalEquivalence U) (hJ : QCat.IsCategoricalEquivalence J) {L₀ : Z ⟶ Y}
    (adj : Bicategory.Adjunction L₀ R) [IsFullyFaithful L₀.hom] :
    ∃ L : W ⟶ X, Nonempty (Bicategory.Adjunction L (U ≫ R ≫ J)) ∧ IsFullyFaithful L.hom ∧
      ∀ z, Nonempty (HomotopyCategory.mk (U.hom.app _ (L.hom.app _ (J.hom.app _ z))) ≅
        HomotopyCategory.mk (L₀.hom.app _ z)) := by
  obtain ⟨V, hV, -, ⟨b⟩⟩ := hU.exists_mutual_adjunction
  obtain ⟨K, hK, ⟨c⟩, ⟨d⟩⟩ := hJ.exists_mutual_adjunction
  have := hV.isFullyFaithful
  have := hK.isFullyFaithful
  have := hJ.isFullyFaithful
  refine ⟨K ≫ L₀ ≫ V, ⟨Category.assoc U R J ▸ d.comp (adj.comp b)⟩,
    inferInstanceAs (IsFullyFaithful (K.hom ≫ L₀.hom ≫ V.hom)), fun z ↦ ?_⟩
  obtain ⟨e₁⟩ := nonempty_iso_of_adjunction c z
  obtain ⟨e₂⟩ := nonempty_iso_of_adjunction b (L₀.hom.app _ (K.hom.app _ (J.hom.app _ z)))
  exact ⟨e₂.symm ≪≫ (mapHomotopyCategory L₀.hom).mapIso e₁.symm⟩

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ')

/-- **The functor `A ↦ Mod_A(V)` for a member `V` of the universal family.** The functor `End(1)`
has a fully faithful left adjoint, and its value at `A` is `Mod_A(V)`. -/
theorem exists_adjunction_strict {c : S.base _⦋0⦌}
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {u₀ : ((S.member c).obj (.mk 0)) _⦋0⦌} (hR : IsEndFunctor S.family.functor c u₀ R) :
    ∃ L : (⟨uliftFunctor.{w + 2}.obj (commAlgebras (π (S.member c)) : SSet), inferInstance⟩ :
        QCat.{w + 2}) ⟶
          ⟨uliftFunctor.{w + 2}.obj (cosliceModel S.base c : SSet.{w + 1}), inferInstance⟩,
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk (uliftFunctor.{w + 2}.map R))) ∧
        IsFullyFaithful L.hom ∧ ∀ A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌,
          ∃ x, S.IsModuleObject A x ∧
            Nonempty (HomotopyCategory.mk (L.hom.app _ (uliftFunctorObjEquiv.{w + 2} _ _ A)) ≅
              HomotopyCategory.mk (uliftFunctorObjEquiv.{w + 2} _ _ x)) := by
  have key (A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌) :
      ∃ z, (comma R A).IsInitialVertex z ∧
        (comma (𝟙 _) A).IsInitialVertex ((comma.map R (Category.comp_id R)).app _ z) ∧
          S.IsModuleObject A ((comma.π R A).app _ z) := by
    obtain ⟨e, he, h⟩ := (Bicategory.Adjunction.id
      (⟨commAlgebras (π (S.member c)), inferInstance⟩ : QCat)).exists_isInitialVertex_comma A
    obtain ⟨z, h₁, h₂, h₃⟩ := S.exists_isInitialVertex_undercategory hR
      (comma.isPullback_map (b := A) R (Category.comp_id R)).flip he
    exact ⟨z, h₁, h₂, (congrArg (S.IsModuleObject · _) h).mp h₃⟩
  obtain ⟨L, hL, hL', h⟩ := QCat.exists_adjunction_uliftFunctor_map.{w + 1, w + 2} R
    fun A ↦ (key A).imp fun _ hz ↦ ⟨hz.1, hz.2.1⟩
  refine ⟨L, hL, hL', fun A ↦ ?_⟩
  obtain ⟨z, h₁, -, h₂⟩ := key A
  exact ⟨_, h₂, h A z h₁⟩

variable {S} {X : SSet.{w + 2}} {q : X ⟶ nerve FinPointed.{w + 2}}

/-- The equivalence of the commutative algebras of the strict model of `C` with those of `C`. -/
@[expose]
noncomputable def EndFunctor.algebraComparison (E : S.EndFunctor q) :
    uliftFunctor.{w + 2}.obj (commAlgebras (π (S.member E.vertex)) : SSet) ⟶ commAlgebras q :=
  (uliftCommAlgebrasIso (S.member E.vertex)).hom ≫ functors.map (𝟙 _) E.identification.toHom

/-- The comparison of commutative algebras is an equivalence. -/
theorem EndFunctor.isCategoricalEquivalence_algebraComparison (E : S.EndFunctor q)
    [CoCartesianFibration q] [(commAlgebras q : SSet).Quasicategory] : QCat.IsCategoricalEquivalence
      (X := ⟨uliftFunctor.{w + 2}.obj (commAlgebras (π (S.member E.vertex)) : SSet), inferInstance⟩)
      (Y := ⟨commAlgebras q, inferInstance⟩) (ObjectProperty.homMk E.algebraComparison) := by
  have h₁ := QCat.IsCategoricalEquivalence.of_isIso (@asIso _ _ _ _ (ObjectProperty.homMk
    (uliftCommAlgebrasIso.{w + 1, w + 2} (S.member E.vertex)).hom :
      (⟨uliftFunctor.{w + 2}.obj (commAlgebras (π (S.member E.vertex)) : SSet), inferInstance⟩ :
        QCat.{w + 2}) ⟶ ⟨commAlgebras (π (uliftMonoid.{w + 1, w + 2} (S.member E.vertex))),
          inferInstance⟩) ⟨ObjectProperty.homMk
            (uliftCommAlgebrasIso.{w + 1, w + 2} (S.member E.vertex)).inv,
              ObjectProperty.hom_ext _ (Iso.hom_inv_id _),
                ObjectProperty.hom_ext _ (Iso.inv_hom_id _)⟩).hom
  exact h₁.comp (commAlgebras.isCategoricalEquivalence_map E.isFiberwiseEquivalence)

/-- **The functor `A ↦ Mod_A(C)`** (Theorem 3.11 of Scholze's *Geometry and Higher Category
Theory*). The functor `End(1) : CAlg(Mod_C(Pr^L_κ)) ⟶ CAlg(C)` has a fully faithful left adjoint.
Its value at a commutative algebra `A` is the category `Mod_A(C)`, as an object under `C`. -/
theorem EndFunctor.exists_adjunction (E : S.EndFunctor q)
    (hq : IsCardinalPresentablyMonoidal.{w, w + 2} κ q)
    [(commAlgebras q : SSet).Quasicategory]
    [(commAlgebras (modulesOver.π (S.algebra E.vertex)) : SSet).Quasicategory] :
    ∃ L : (⟨commAlgebras q, inferInstance⟩ : QCat.{w + 2}) ⟶
        ⟨commAlgebras (modulesOver.π (S.algebra E.vertex)), inferInstance⟩,
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk E.functor)) ∧
        IsFullyFaithful L.hom ∧ ∀ A : (commAlgebras (π (S.member E.vertex)) : SSet) _⦋0⦌,
          ∃ x, S.IsModuleObject A x ∧
            Nonempty (HomotopyCategory.mk (E.under.app _ (L.hom.app _ (E.algebraComparison.app _
              (uliftFunctorObjEquiv.{w + 2} _ _ A)))) ≅
                HomotopyCategory.mk (uliftFunctorObjEquiv.{w + 2} _ _ x)) := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := hq.innerFibration
  have hJ := E.isCategoricalEquivalence_algebraComparison
  obtain ⟨L₀, ⟨adj⟩, _, h⟩ := S.exists_adjunction_strict E.isEndFunctor
  obtain ⟨L, hL, hL', h'⟩ := exists_adjunction_comp E.isCategoricalEquivalence_under hJ adj
  refine ⟨L, by rw [E.functor_def]; exact hL, hL', fun A ↦ ?_⟩
  obtain ⟨x, hx, ⟨e⟩⟩ := h A
  obtain ⟨e'⟩ := h' (uliftFunctorObjEquiv.{w + 2} _ _ A)
  exact ⟨x, hx, ⟨e' ≪≫ e⟩⟩

end UniversalPresentableFamily

end SSet

end
