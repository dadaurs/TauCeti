/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.InitialObject
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UniversalProperty

/-!
# Equivalences to the algebra of endomorphisms of the unit

Let `F : V ⟶ D` be a symmetric monoidal functor. A map `φ : F A ⟶ 1` of commutative algebras of `D`
corresponds to a map `A ⟶ End_D(1)` of commutative algebras of `V`. If `φ` is universal, then
`A ⟶ End_D(1)` is an equivalence. This is proved for the members `D` of the universal family of
`κ`-presentable symmetric monoidal quasicategories, where the map `A ⟶ End_D(1)` is an object of the
undercategory of the endomorphism functor.

## Main results

* `SSet.UniversalPresentableFamily.isEquivalence_component_of_isUniversal`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe u w

open CategoryTheory MonoidalCategory Simplicial Opposite TauCeti SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators SimplexIndex HomotopyCategory
open MapCategory (cls isIso_cls_iff)
open commAlgebras (toSection transpose)
open Functor.weightedNerve
open SectionCategory (restrict restrictHom arrow_restrictHom)

private lemma bijective_of_agreeUpToTarget {C D : Type*} [Category* C] [Category* D] {P P' : C ⥤ D}
    (hP : P = P') {r r' : C} (hr : r = r') {v v' : D} {e : P.obj r ⟶ v} {e' : P'.obj r' ⟶ v'}
    (h : AgreeUpToTarget e e')
    (h' : ∀ c, Function.Bijective fun ψ : c ⟶ r' ↦ P'.map ψ ≫ e') (c : C) :
    Function.Bijective fun ψ : c ⟶ r ↦ P.map ψ ≫ e := by
  subst hP hr
  obtain ⟨h₀, θ, hθ⟩ := h
  rw [eqToHom_refl, Category.id_comp] at hθ
  subst hθ
  refine ⟨fun ψ ψ' h ↦ (h' c).1 ?_, fun χ ↦ ?_⟩
  · simpa only [Category.assoc] using congrArg (· ≫ θ.hom) h
  · obtain ⟨ψ, hψ⟩ := (h' c).2 (χ ≫ θ.hom)
    exact ⟨ψ, (cancel_mono θ.hom).1 (by simpa only [Category.assoc] using hψ)⟩

private lemma isIso_of_comp_eq_comp_eqToHom {C : Type*} [Category* C] {x y z z' : C} {f : x ⟶ y}
    {g : y ⟶ z} {k : x ⟶ z'} {h : z' = z} (w : f ≫ g = k ≫ eqToHom h) [IsIso f] [IsIso g] :
    IsIso k := by
  subst h
  rw [eqToHom_refl, Category.comp_id] at w
  exact w ▸ inferInstance

/-- A universal map of commutative algebras is a universal morphism of sections. -/
theorem CoCartesianFunctor.IsUniversal.isUniversal_section {V W : FinPointed.{u} ⥤ SSet.{u}}
    [∀ n, Quasicategory (V.obj n)] [∀ n, Quasicategory (W.obj n)]
    {F : CoCartesianFunctor (π V) (π W)}
    {a : SectionCategory V} {b : SectionCategory W}
    {φ : (LiftCategory.push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.IsUniversal φ) {m : V ⟶ W}
    (hF : F.hom = Functor.weightedNerve.map m) :
    ∃ φ' : (SectionCategory.map m).obj a ⟶ b, Arrow.mk φ' = Arrow.mk φ ∧
      SectionCategory.IsUniversal φ' := by
  obtain ⟨F, hF₀, hF₁⟩ := F
  subst hF
  exact ⟨φ, rfl, SectionCategory.isUniversal_of_bijective _ fun G c ↦ h (nerveMap G) c⟩

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌} {E₀ : SSet.{w + 1}}

/-- **Objects of the undercategory given by universal maps.** Let `w₀` be an object of the
undercategory at `A` of the endomorphism functor, corresponding to a universal map `φ : F A ⟶ 1`.
Then the map from `A` to the endomorphism algebra at `w₀` is an equivalence. -/
theorem isEquivalence_component_of_isUniversal
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {R' : nerve (SimplexIndex (cosliceModel S.base c : SSet.{w + 1})) ⟶
      commAlgebras (π (S.member c))}
    (ρ : Homotopy R' (lastVertex _ ≫ R)) (hρ : ∀ x, (ρ.component x).IsEquivalence)
    {u : SectionCategory (coneFamily S.family.functor (cone c))}
    {ε : (SectionCategory.map (coneMap S.family.functor (coneVertex c))).obj (toSection R') ⟶ u}
    (hε : SectionCategory.IsUniversal ε)
    {k₀ : E₀ ⟶ (cosliceModel S.base c : SSet.{w + 1})}
    {A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌} (τ : Homotopy (const A) (k₀ ≫ R))
    (w₀ : E₀ _⦋0⦌)
    {m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (cone c))
      (vertex (k₀.app _ w₀))}
    (hm : ∀ n, m.app n =
      (coneMap S.family.functor (coneVertex c)).app (n, vertex (k₀.app _ w₀)))
    {F : CoCartesianFunctor (π (S.member c))
      (π (monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex (k₀.app _ w₀))))}
    (hF : F.hom = Functor.weightedNerve.map m) {a : SectionCategory (S.member c)}
    (hA : (ihomOver.obj₀Equiv A.val).val = a.val)
    {b : SectionCategory (monoidFamily.member (coneFamily S.family.functor (cone c))
      (vertex (k₀.app _ w₀)))}
    {φ : (LiftCategory.push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.IsUniversal φ)
    {D : Type (w + 1)} [SmallCategory D] (y : D)
    (β : Homotopy (const A) (nerveMap ((Functor.const D).obj (vertex (k₀.app _ w₀))) ≫ R'))
    (hβ : cls β ≫
      cls (ρ.precomp (nerveMap ((Functor.const D).obj (vertex (k₀.app _ w₀))))) =
        cls (τ.precomp (const w₀) : Homotopy (const A) (const w₀ ≫ k₀ ≫ R)) ≫
          eqToHom (by
            rw [← Category.assoc, const_comp, ← Category.assoc, nerveMap_const_comp_lastVertex]))
    (hφ : AgreeUpToTarget (transpose ε ((Functor.const D).obj (vertex (k₀.app _ w₀))) β)
      ((restrict (CategoryTheory.Prod.fst FinPointed.{w + 1} D)
        (monoidFamily.member (coneFamily S.family.functor (cone c))
          (vertex (k₀.app _ w₀)))).map φ)) :
    (τ.component w₀).IsEquivalence := by
  obtain ⟨φ', hφ', hU⟩ := h.isUniversal_section hF
  let G : D ⥤ SimplexIndex (cosliceModel S.base c : SSet.{w + 1}) :=
    (Functor.const D).obj (vertex (k₀.app _ w₀))
  have h₁ : ((𝟭 FinPointed.{w + 1}).prod G).whiskerLeft
      (coneMap S.family.functor (coneVertex c)) =
        (CategoryTheory.Prod.fst FinPointed.{w + 1} D).whiskerLeft m := by
    ext l : 2
    exact (hm l.1).symm
  have h₂ : IsIso (cls β) := by
    refine commAlgebras.isIso_cls_of_bijective_transpose hε G β
      (bijective_of_agreeUpToTarget (congrArg (SectionCategory.map ·) h₁)
        (commAlgebras.toSection_const a A hA) (hφ.trans (.of_arrow_eq ?_))
          (hU (CategoryTheory.Prod.fst FinPointed.{w + 1} D)))
    exact (Functor.arrow_map_eq _ hφ'.symm).trans (arrow_restrictHom _ φ').symm
  have h₃ : IsIso (cls (ρ.precomp (nerveMap G))) :=
    (isIso_cls_iff _).2 fun x ↦ by
      rw [Homotopy.component_precomp]
      exact hρ _
  have h₄ := (isIso_cls_iff _).1 (isIso_of_comp_eq_comp_eqToHom hβ) (nerveEquiv.symm y)
  have h₅ := (congrArg Edge.IsEquivalence (Homotopy.component_precomp τ (const w₀ : nerve D ⟶ E₀)
    (nerveEquiv.symm y))).mp h₄
  have h₆ : (const w₀ : nerve D ⟶ E₀).app (op ⦋0⦌) (nerveEquiv.symm y : (nerve D) _⦋0⦌) = w₀ := by
    simp
  exact h₆ ▸ h₅

end UniversalPresentableFamily

end SSet

end
