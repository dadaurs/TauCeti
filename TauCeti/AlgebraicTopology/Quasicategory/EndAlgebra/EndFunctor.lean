/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UniversalFamily
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Invariance
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.ULift
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.ForgetHom
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorSelf
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UniversalMember
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Presentable

/-!
# The functor `End(1)` for a presentably symmetric monoidal quasicategory

Let `κ` be an uncountable regular cardinal and let `C` be a `κ`-presentably symmetric monoidal
quasicategory in the universe of `Pr^L_κ`. We represent `C` by a vertex of the base of the universal
family of `κ`-presentable symmetric monoidal quasicategories, hence by a commutative algebra `A` of
`Pr^L_κ`. We then construct the functor

`End(1) : CAlg(Mod_C(Pr^L_κ)) ⟶ CAlg(C)`,

which sends a `κ`-presentably symmetric monoidal quasicategory `D` under `C` to the commutative
algebra `End_D(1)` of `C`. It is the composite of the following functors.

* The equivalence of `CAlg(Mod_C(Pr^L_κ))` with the undercategory `CAlg(Pr^L_κ)_{C/}`.
* The functor `End(1)` of the universal family, with values in the commutative algebras of the
  strict model of `C`.
* The equivalence of the latter with `CAlg(C)`.

## Main definitions and results

* `SSet.UniversalPresentableFamily.algebra`: the commutative algebra of `Pr^L_κ` at a vertex.
* `SSet.UniversalPresentableFamily.EndFunctor`: the data that define `End(1)`.
* `SSet.UniversalPresentableFamily.EndFunctor.functor`: the functor `End(1)`.
* `SSet.UniversalPresentableFamily.nonempty_endFunctor`: the data exist.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe v u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SSet.InfinityOperad

namespace SSet

/-- Universe lifts of functors from finite pointed sets preserve levelwise equivalences. -/
lemma LevelwiseEquivalent.uliftMonoid {L L' : FinPointed.{u} ⥤ SSet.{u}}
    (h : LevelwiseEquivalent L L') :
    LevelwiseEquivalent (uliftMonoid.{u, v} L) (uliftMonoid.{u, v} L') := by
  induction h with
  | rel _ _ h =>
    obtain ⟨θ, h₁, h₂, hθ⟩ := h
    exact .rel _ _ ⟨FinPointed.changeUniverse.whiskerLeft (Functor.whiskerRight θ _),
      inferInstance, inferInstance,
      fun n ↦ (QCat.isCategoricalEquivalence_uliftMap_iff.{v} _).2 (hθ _)⟩
  | refl _ => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- The forgetful map of `∞`-operads `Mod_A(C)^⊗ ⟶ C^⊗` for a `κ`-presentably symmetric monoidal
quasicategory `C`. -/
@[expose, simps]
noncomputable def IsCardinalPresentablyMonoidal.forgetHom {κ : Cardinal.{w}} {X : SSet.{w + 2}}
    {q : X ⟶ nerve FinPointed.{w + 2}} (hq : IsCardinalPresentablyMonoidal.{w, w + 2} κ q)
    (A : (commAlgebras q : SSet) _⦋0⦌) : InfinityOperad.Hom (modulesOver.π A) q where
  hom := modulesOver.forgetTensor A
  hom_comp := modulesOver.forgetTensor_comp A
  isCoCartesian_map _ he hi := by
    have := hq.symmetricMonoidal
    have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
    have := hq.hasColimitsOfSize
    exact modulesOver.isCoCartesian_map_forgetTensor A
      (hq.preservesTensorColimits.hasFiberwiseRealizations_of_small.{w, w + 2}) he hi

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ')

/-- The commutative algebra of `Pr^L_κ` represented by a vertex of the small model. It is the
commutative algebra which classifies the member of the universal family at this vertex. -/
noncomputable abbrev algebra (c : S.base _⦋0⦌) :
    (commAlgebras (RexTensor.proj.{w, w + 1} κ) : SSet) _⦋0⦌ :=
  S.comparison.app _ ⟨c⟩

/-- The data that define the functor `End(1)` for the symmetric monoidal quasicategory `q`. -/
structure EndFunctor {X : SSet.{w + 2}} (q : X ⟶ nerve FinPointed.{w + 2}) where
  /-- The vertex which represents `q`. -/
  vertex : S.base _⦋0⦌
  /-- The symmetric monoidal functor from the member of the universal family to `q`. -/
  identification :
    CoCartesianFunctor (Functor.weightedNerve.π (uliftMonoid.{w + 1, w + 2} (S.member vertex))) q
  /-- It is an equivalence. -/
  isFiberwiseEquivalence [InnerFibration q] : identification.IsFiberwiseEquivalence
  /-- The functor from the commutative algebras in modules to the undercategory. -/
  under : (commAlgebras (modulesOver.π (S.algebra vertex)) : SSet) ⟶
    uliftFunctor.{w + 2}.obj (cosliceModel S.base vertex : SSet.{w + 1})
  /-- It is compatible with the forgetful functors. -/
  under_comp : EquivalentFunctors
    (under ≫ uliftFunctor.{w + 2}.map (cosliceModelπ S.base vertex) ≫ S.comparison)
    (functors.map (𝟙 _) ((RexTensor.isCardinalPresentablyMonoidal_proj hκ hκ').forgetHom
      (S.algebra vertex)))
  /-- It is an equivalence. -/
  isCategoricalEquivalence_under
    [(commAlgebras (modulesOver.π (S.algebra vertex)) : SSet).Quasicategory] :
    QCat.IsCategoricalEquivalence
      (X := ⟨commAlgebras (modulesOver.π (S.algebra vertex)), inferInstance⟩)
      (Y := ⟨uliftFunctor.{w + 2}.obj (cosliceModel S.base vertex : SSet.{w + 1}), inferInstance⟩)
      (ObjectProperty.homMk under)
  /-- The unit of the strict model. -/
  unit : ((S.member vertex).obj (.mk 0)) _⦋0⦌
  /-- The functor `End(1)` with values in the commutative algebras of the strict model. -/
  strict : (cosliceModel S.base vertex : SSet.{w + 1}) ⟶
    commAlgebras (Functor.weightedNerve.π (S.member vertex))
  /-- It is given by the endomorphism algebras of the units. -/
  isEndFunctor : IsEndFunctor S.family.functor vertex unit strict

variable {S} {X : SSet.{w + 2}} {q : X ⟶ nerve FinPointed.{w + 2}}

/-- **The functor `End(1)`** from the commutative algebras of `Mod_C(Pr^L_κ)` to the commutative
algebras of `C`. -/
noncomputable def EndFunctor.functor (E : S.EndFunctor q) :
    (commAlgebras (modulesOver.π (S.algebra E.vertex)) : SSet) ⟶ commAlgebras q :=
  E.under ≫ uliftFunctor.{w + 2}.map E.strict ≫ (uliftCommAlgebrasIso (S.member E.vertex)).hom ≫
    functors.map (𝟙 _) E.identification.toHom

lemma EndFunctor.functor_def (E : S.EndFunctor q) : E.functor =
    E.under ≫ uliftFunctor.{w + 2}.map E.strict ≫ (uliftCommAlgebrasIso (S.member E.vertex)).hom ≫
      functors.map (𝟙 _) E.identification.toHom := (rfl)

variable (S) in
/-- **Existence of `End(1)`.** Each `κ`-presentably symmetric monoidal quasicategory is represented
by a vertex of the universal family, and it has a functor `End(1)`. -/
theorem nonempty_endFunctor (hq : IsCardinalPresentablyMonoidal.{w, w + 2} κ q) :
    Nonempty (S.EndFunctor q) := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := hq.innerFibration
  obtain ⟨L⟩ := hq.nonempty_presentableMonoidModel
  obtain ⟨c, hc, -⟩ := S.exists_levelwiseEquivalent_member hq L
  have h₁ : LevelwiseEquivalent (uliftMonoid.{w + 1, w + 2} (S.member c)) (strictModel q) :=
    hc.uliftMonoid.trans (.rel _ _ ⟨L.comparison, inferInstance, inferInstance,
      L.isCategoricalEquivalence hq⟩)
  obtain ⟨F, hF⟩ := h₁.exists_coCartesianFunctor_of_strictModel
  have hR := RexTensor.isCardinalPresentablyMonoidal_proj hκ hκ'
  have := hR.symmetricMonoidal
  have : CoCartesianFibration (RexTensor.proj.{w, w + 1} κ) :=
    SymmetricMonoidal.toCoCartesianFibration
  have := hR.hasColimitsOfSize
  have := (hR.modulesOver hκ' (S.algebra c)).innerFibration
  obtain ⟨V, hV, hV'⟩ := modulesOver.exists_isCategoricalEquivalence_cosliceModel
    (hR.preservesTensorColimits.hasFiberwiseRealizations_of_small.{w, w + 2})
    S.comparison S.isCategoricalEquivalence_comparison ⟨c⟩
  obtain ⟨u, -⟩ := (S.family.isSegalDiagram (SimplexIndex.vertex c) (.mk 0)).exists_isEquivalence
    ((piObj.lift (A := Δ[0]) fun i : Fin 0 ↦ i.elim0).app _ (stdSimplex.objEquiv.symm (𝟙 _)))
  obtain ⟨R, hR⟩ := S.exists_isEndFunctor c u
  exact ⟨⟨c, F, hF, V, hV, hV', u, R, hR⟩⟩

end UniversalPresentableFamily

end SSet

end
