/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.EndomorphismRigidity
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.Descent
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UnitEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UniversalSection
import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.UndercategoryModel
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer

/-!
# Initial objects of the undercategories of the endomorphism functor

Let `V` be a member of the universal family of presentably symmetric monoidal `∞`-categories, and
let `A` be a commutative algebra in `V`. We give a criterion for an object `x` under `V`, with a map
from `A` to the endomorphism algebra of its unit, to be initial among all such objects. In terms of
the functor `F : V ⟶ x` and the corresponding map `φ : F A ⟶ 1`, it asks for the extension property
and for rigidity. Both hold for the `∞`-category of `A`-modules.

## Main statements

* `SSet.IsEndAlgebra.exists_isUniversal`: the universal map to the units.
* `SSet.UniversalPresentableFamily.exists_isInitialVertex`: the criterion.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11
* J. Lurie, *Higher Algebra*, §4.8.5
-/

public section

universe u w

open CategoryTheory Limits Opposite Simplicial TauCeti CartesianMonoidalCategory
  MonoidalCategory SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators SimplexIndex HomotopyCategory
open MapCategory (cls)
open commAlgebras (toSection transpose)
open Functor.weightedNerve
open SectionCategory (restrict)

/-- **The universal map to the units.** The endomorphism algebras of a family of objects `x` have
a universal map from their images to `x`. -/
theorem IsEndAlgebra.exists_isUniversal {T : Type u} [SmallCategory T]
    {V : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (V.obj n)]
    {X : FinPointed.{u} × T ⥤ SSet.{u}} [∀ l, Quasicategory (X.obj l)]
    {f : CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V ⟶ X} {x : ∀ l, (X.obj l) _⦋0⦌}
    {hx : ∀ {l l' : FinPointed.{u} × T} (g : l ⟶ l'), (X.map g).app _ (x l) = x l'}
    {R : nerve T ⟶ commAlgebras (π V)} (hR : IsEndAlgebra f x hx R) :
    ∃ (u : SectionCategory X) (ε : (SectionCategory.map f).obj (toSection R) ⟶ u),
      IsCoCartesianLift (π X) u.val ∧ SectionCategory.IsUniversal ε := by
  have (l : FinPointed.{u} × T) :
      Quasicategory ((CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V).obj l) :=
      inferInstanceAs (Quasicategory (V.obj l.1))
  obtain ⟨s, hs, hs', h⟩ := hR
  obtain ⟨r, u, ε, hr, hu, hε⟩ := SectionCategory.exists_isUniversal f x hx hs hs'
  obtain rfl : r = toSection R := by
    refine Subtype.ext ((isPullback_baseChange V _).hom_ext ?_ (r.property.trans
      (toSection R).property.symm))
    rw [commAlgebras.toSection_val_baseChange, h, hr, arrowsToBase_def, Category.assoc]
  exact ⟨u, ε, hu, hε⟩

/-- The nerve of the category with one morphism is a point. -/
private noncomputable def isTerminalNerve : IsTerminal (nerve (Discrete PUnit.{u + 1})) :=
  IsTerminal.ofUniqueHom (fun X ↦ const (nerveEquiv.symm ⟨.unit⟩)) fun X g ↦ by
    ext

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌}

/-- **Initial objects of the undercategories of the endomorphism functor.** Let `x` be an object
under `c` with a map `φ : F a ⟶ b` from the image of a commutative algebra `A` to a unit. If `φ` has
the extension property and is rigid, and the functor `F` has a conservative right adjoint which
preserves small colimits, then `x` lifts to an initial object of the undercategory at `A` of the
endomorphism functor. If moreover `φ` is universal, then the map from `A` to the endomorphism
algebra of `x` is an equivalence, that is, an initial object of the undercategory of `CAlg(V)`. -/
theorem exists_isInitialVertex
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {u₀ : ((S.member c).obj (.mk 0)) _⦋0⦌} (hR : IsEndFunctor S.family.functor c u₀ R)
    {E E₀ : SSet.{w + 1}} [E.Quasicategory] [E₀.Quasicategory] {g : E₀ ⟶ E}
    {k₀ : E₀ ⟶ (cosliceModel S.base c : SSet.{w + 1})}
    {q : E ⟶ commAlgebras (π (S.member c))} [LeftFibration q] (sq : IsPullback g k₀ q R)
    {e : E _⦋0⦌} (he : E.IsInitialVertex e) {a : SectionCategory (S.member c)}
    (ha : (ihomOver.obj₀Equiv (q.app _ e).val).val = a.val)
    {x : (cosliceModel S.base c : SSet.{w + 1}) _⦋0⦌}
    {m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x)}
    (hm : ∀ n, m.app n = (coneMap S.family.functor (coneVertex c)).app (n, vertex x))
    (hm' : HasConservativeRightAdjoint.{w} (C := ⟨(S.member c).obj (.mk 1), inferInstance⟩)
      (D := ⟨(monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x)).obj (.mk 1),
        inferInstance⟩) (ObjectProperty.homMk (m.app (.mk 1))))
    {F : CoCartesianFunctor (π (S.member c))
      (π (monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x)))}
    (hF : F.hom = Functor.weightedNerve.map m)
    {b : SectionCategory (monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x))}
    {φ : (LiftCategory.push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.HasExtensionProperty φ)
    (h' : F.IsRigid φ) (hb : IsCoCartesianLift (π _) b.val) :
    ∃ w₀ : E₀ _⦋0⦌, k₀.app _ w₀ = x ∧ E₀.IsInitialVertex w₀ ∧
      (F.IsUniversal φ → E.IsInitialVertex (g.app _ w₀)) := by
  obtain ⟨R', hR', hρ⟩ := hR
  obtain ⟨u, ε, hu, hε⟩ := hR'.exists_isUniversal
    (hx := coneUnit_map S.family.functor (coneVertex c) u₀)
  have := (S.family.isSegalDiagram (vertex c)).symmetricMonoidal_π
  have : (commAlgebras (π (S.member c)) : SSet).Quasicategory := inferInstance
  have : (cosliceModel S.base c : SSet.{w + 1}).Quasicategory := inferInstance
  have : LeftFibration k₀ :=
    ⟨MorphismProperty.of_isPullback sq (mem_leftFibrations q)⟩
  obtain ⟨ρ, hρ⟩ := hρ.symm.exists_homotopy
  obtain ⟨τ, hτ, hτe, hτ'⟩ := LeftFibration.exists_tautologicalHomotopy_of_isLocalization sq he rfl
  let y : Discrete PUnit.{w + 2} := ⟨.unit⟩
  obtain ⟨w₀, rfl, β, hβ, hφ⟩ := S.exists_vertex_of_map ρ hu hε hτ hm hF ha φ hb isTerminalNerve y
  obtain ⟨W, hW⟩ := exists_isLocalization_lastVertex E₀
  obtain ⟨c', hc', t, ht⟩ := S.exists_homotopy_of_hasExtensionProperty ρ hρ hu hε τ w₀ hm hm' hF ha
    h hb y β hβ hφ
  exact ⟨w₀, rfl, hτ' hW (S.isEquivalence_of_isRigid ρ hρ hu hε τ w₀ hm hF h' y β hβ hφ) c' hc' t
    ht, fun hφ' ↦ hτe w₀ (S.isEquivalence_component_of_isUniversal ρ hρ hε τ w₀ hm hF ha hφ' y β hβ
      hφ)⟩

end UniversalPresentableFamily

end SSet

end
