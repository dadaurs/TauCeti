/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UniversalObject
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfSection
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ClassifyFunctor
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FreeModules
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.StrictMonoid

/-!
# The category of modules as an object under a member

Let `S` be the universal strict family of `κ`-presentable symmetric monoidal quasicategories over
`𝒮`, let `V` be its member at an object `c` and let `A` be a commutative algebra of `V`. The free
module functor `V ⟶ Mod_A(V)` is given by an object of `𝒮_{c/}`. With the map `A ⊗ A ⟶ A` it has the
extension property, is rigid and universal. Therefore it is an initial object of the undercategory
`A ↓ End(1)` of the functor which sends `V ⟶ D` to the commutative algebra of endomorphisms of the
unit of `D`, and the map from `A` to the endomorphism algebra of the unit of `Mod_A(V)` is an
equivalence.

## Main declarations

* `SSet.UniversalPresentableFamily.IsModuleObject`: the objects of `𝒮_{c/}` given by `Mod_A(V)`.
* `SSet.UniversalPresentableFamily.exists_moduleObject`
* `SSet.UniversalPresentableFamily.exists_isInitialVertex_undercategory`

## References

* J. Lurie, *Higher Algebra*, §4.8.5.
* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w u

open CategoryTheory Limits Opposite Simplicial TauCeti SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators SimplexIndex LiftCategory
open modulesOver hiding π
open Functor.weightedNerve (π mapCoCartesianFunctor mapCoCartesianFunctor_hom)

/-- A commutative algebra, as a section. -/
lemma modulesOver.obj₀Equiv_eq_algebraSection {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
    (A : (commAlgebras q : SSet) _⦋0⦌) :
    (ihomOver.obj₀Equiv A.val).val = algebraSection A :=
  ihomOver.obj₀Equiv_app_coe (commAlgebras q).ι A

/-- Trivial Kan fibrations have sections. -/
private lemma exists_section_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : ∃ s, s ≫ p = 𝟙 Y := by
  have := hp (initial.to Y) (.infer_property _)
  have sq : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) := ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌}

/-- Each member of the universal family is `κ`-presentably symmetric monoidal. -/
theorem isCardinalPresentablyMonoidal_member (c : S.base _⦋0⦌) :
    IsCardinalPresentablyMonoidal.{w, w + 1} κ (π (S.member c)) :=
  (S.family.isSegalDiagram (vertex c)).isCardinalPresentablyMonoidal_π
    (S.family.presentable (vertex c)) (S.family.isMultilinearFamily.isMultilinearMonoid _)
      fun _ _ β x hx i ↦ S.preservesCompactObjects (β ×ₘ 𝟙 (vertex c)) x hx i

instance symmetricMonoidal_member (c : S.base _⦋0⦌) : SymmetricMonoidal (π (S.member c)) :=
  (S.isCardinalPresentablyMonoidal_member c).symmetricMonoidal

/-- An object `x` of `𝒮_{c/}` is *the category of modules* over a commutative algebra `A` of `V` if
there is a symmetric monoidal equivalence from `Mod_A(V)` to the member at `x` which identifies the
free module functor with the structure functor of `x`. -/
def IsModuleObject (A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌)
    (x : (cosliceModel S.base c : SSet.{w + 1}) _⦋0⦌) : Prop :=
  ∃ (_ : InnerFibration (modulesOver.π A)) (hr : HasFiberwiseRealizations (π (S.member c)))
    (u : UnitalCleavage (π (S.member c))) (s : (S.member c).weightedNerve ⟶ bare A)
    (hs : s ≫ bareEval A = 𝟙 _)
    (m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x))
    (E : CoCartesianFunctor (modulesOver.π A)
      (π (monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x)))),
    (∀ n, m.app n = (coneMap S.family.functor (coneVertex c)).app (n, vertex x)) ∧
      E.IsFiberwiseEquivalence ∧
        Nonempty (of (p := π _) (r := π (S.member c)) ((freeFunctor A hr u hs).hom ≫ E.hom)
          (by rw [Category.assoc, E.hom_comp, CoCartesianFunctor.hom_comp]) ≅
            of (mapCoCartesianFunctor m).hom (mapCoCartesianFunctor m).hom_comp)

/-- **The category of modules as an object under `V`.** -/
theorem exists_moduleObject (A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌) :
    ∃ (x : (cosliceModel S.base c : SSet.{w + 1}) _⦋0⦌)
      (m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x))
      (a : SectionCategory (S.member c)) (b : SectionCategory (monoidFamily.member
        (coneFamily S.family.functor (cone c)) (vertex x)))
      (φ : (push (mapCoCartesianFunctor m).hom (mapCoCartesianFunctor m).hom_comp (𝟙 _)).obj a ⟶ b),
      (∀ n, m.app n = (coneMap S.family.functor (coneVertex c)).app (n, vertex x)) ∧
      HasConservativeRightAdjoint.{w} (C := ⟨(S.member c).obj (.mk 1), inferInstance⟩)
        (D := ⟨(monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x)).obj (.mk 1),
          inferInstance⟩) (ObjectProperty.homMk (m.app (.mk 1))) ∧
      (ihomOver.obj₀Equiv A.val).val = a.val ∧ IsCoCartesianLift (π _) b.val ∧
        (mapCoCartesianFunctor m).HasExtensionProperty φ ∧
          (mapCoCartesianFunctor m).IsRigid φ ∧ (mapCoCartesianFunctor m).IsUniversal φ ∧
            S.IsModuleObject A x := by
  have hq := S.isCardinalPresentablyMonoidal_member c
  have := hq.hasColimitsOfSize
  have hr := hq.preservesTensorColimits.hasFiberwiseRealizations_of_small.{w, w + 1}
  have hπ : CoCartesianFibration (modulesOver.π A) := coCartesianFibration_π A hr
  obtain ⟨u⟩ := CoCartesianFibration.nonempty_unitalCleavage (π (S.member c))
  obtain ⟨s, hs⟩ := exists_section_of_rlp (rlp_bareEval A)
  obtain ⟨ε, hε⟩ := exists_freeCounitHom A hr u hs
  let F := freeFunctor A hr u hs
  obtain ⟨x, m, hm, hm', E, hE, ⟨χ⟩⟩ := S.exists_object_of_functor (hq.modulesOver hκ' A) (F := F)
    (hq.hasConservativeRightAdjoint_freeFunctor A hr u hs)
  let a : SectionCategory (S.member c) := of (self A ≫ forgetTensor A)
      (by rw [Category.assoc, forgetTensor_comp, self_π])
  let P := push E.hom E.hom_comp (𝟙 (nerve FinPointed.{w + 1}))
  let φ : (push F.hom F.hom_comp (𝟙 _)).obj a ⟶ of (self A) (self_π A) :=
    (precomp (self A) (modulesOver.π A) (self_π A)).map ε
  let ψ := ((precomp a.val _ a.property).mapIso χ).inv ≫ P.map φ
  have hψ : P.map φ ≫ (Iso.refl _).hom = ((precomp a.val _ a.property).mapIso χ).hom ≫ ψ :=
    (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm
  refine ⟨x, m, a, P.obj (of (self A) (self_π A)), ψ, hm, hm', ?_, fun k n e ↦ ?_, ?_, ?_, ?_,
    ⟨inferInstance, hr, u, s, hs, m, E, hm, hE, ⟨χ⟩⟩⟩
  · exact (obj₀Equiv_eq_algebraSection A).trans (self_forgetTensor A).symm
  · exact (E.isCoCartesian_map _ (isCoCartesian_map_self_of_symmetricMonoidal A hr e)).of_edge_eq
      rfl
  · exact (hasExtensionProperty_freeFunctor A hr u hs hε).comp hE χ (.refl _) hψ
  · exact (isRigid_freeFunctor A hr u hs hε).comp hE χ (.refl _) hψ
  · exact (isUniversal_freeFunctor A hr u hs hε).comp hE χ (.refl _) hψ

/-- **Initial objects of the undercategories of the endomorphism functor.** For each commutative
algebra `A` of `V`, the undercategory at `A` of the functor `End(1)` has an initial object. It is
given by the free module functor `V ⟶ Mod_A(V)`, and the map from `A` to the endomorphism algebra of
the unit of `Mod_A(V)` is an equivalence. -/
theorem exists_isInitialVertex_undercategory
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {u₀ : ((S.member c).obj (.mk 0)) _⦋0⦌} (hR : IsEndFunctor S.family.functor c u₀ R)
    {E E₀ : SSet.{w + 1}} [E.Quasicategory] [E₀.Quasicategory] {g : E₀ ⟶ E}
    {k₀ : E₀ ⟶ (cosliceModel S.base c : SSet.{w + 1})}
    {q : E ⟶ commAlgebras (π (S.member c))} [LeftFibration q] (sq : IsPullback g k₀ q R)
    {e : E _⦋0⦌} (he : E.IsInitialVertex e) :
    ∃ w₀ : E₀ _⦋0⦌, E₀.IsInitialVertex w₀ ∧ E.IsInitialVertex (g.app _ w₀) ∧
      S.IsModuleObject (q.app _ e) (k₀.app _ w₀) := by
  obtain ⟨x, m, a, b, φ, hm, hm', ha, hb, h₁, h₂, h₃, h₄⟩ := S.exists_moduleObject (q.app _ e)
  obtain ⟨w₀, rfl, hw₀, hw₁⟩ := S.exists_isInitialVertex hR sq he ha hm hm'
    (mapCoCartesianFunctor_hom m) h₁ h₂ hb
  exact ⟨w₀, hw₀, hw₁ h₃, h₄⟩

end UniversalPresentableFamily

end SSet

end
