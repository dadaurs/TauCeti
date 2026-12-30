/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.Strict
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableOperators
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SegalAdjoint

/-!
# Endomorphism algebras for families of presentable symmetric monoidal quasicategories

Let `S` be a strict family of symmetric monoidal quasicategories, indexed by a category `J`. Let
`j : T ⥤ J` be a functor with a natural transformation `η` from the constant functor at an object
`j₀`. Then we have a family of symmetric monoidal functors `S(-, j₀) ⟶ S(-, j t)`, indexed by `T`,
and the units of the targets are the images of the unit of `S(-, j₀)`. If the members of `S` are
presentable and the functors preserve small colimits, then the endomorphism algebras of the units
are the values of a functor from `T` to the commutative algebras of `S(-, j₀)`.

## Main definitions

* `SSet.coneFamily S j`, `SSet.coneMap S η`, `SSet.coneUnit S η u`: the family of targets, the
  transformation, and the units.

## Main results

* `SSet.exists_isEndAlgebra_cone`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w u

open CategoryTheory Limits Simplicial Opposite TauCeti Functor.weightedNerve

open scoped Prod

namespace TauCeti.FinPointed

/-- The map from `⟨0⟩`. -/
@[expose]
def fromZero (n : FinPointed.{u}) : FinPointed.mk.{u} 0 ⟶ n := ⟨fun _ ↦ 0, rfl⟩

lemma fromZero_comp {m n : FinPointed.{u}} (f : m ⟶ n) : fromZero m ≫ f = fromZero n :=
  FinPointed.hom_ext fun _ ↦ f.map_zero

end TauCeti.FinPointed

namespace SSet

open InfinityOperad

variable {J T : Type u} [SmallCategory J] [SmallCategory T] (S : FinPointed.{u} × J ⥤ SSet.{u})

/-- The restriction of a family along a functor. -/
abbrev coneFamily (j : T ⥤ J) : FinPointed.{u} × T ⥤ SSet.{u} := (𝟭 _).prod j ⋙ S

instance [∀ l, Quasicategory (S.obj l)] (j : T ⥤ J) (l) : Quasicategory ((coneFamily S j).obj l) :=
  inferInstanceAs (Quasicategory (S.obj (l.1, j.obj l.2)))

variable {S} in
/-- The members of the restriction of a family satisfy the Segal condition. -/
lemma isSegalDiagram_coneFamily [∀ l, Quasicategory (S.obj l)]
    (hS : ∀ i, IsSegalDiagram (monoidFamily.member S i)) (j : T ⥤ J) (t : T) :
    IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ coneFamily S j) := by
  intro n
  have h (i : Fin n.len) : (CategoryTheory.Prod.sectL _ t ⋙ coneFamily S j).map (FinPointed.ρ i) =
      (monoidFamily.member S (j.obj t)).map (FinPointed.ρ i) :=
    congrArg S.map (Prod.ext rfl (j.map_id t))
  have h' : (piObj.lift fun i ↦ (CategoryTheory.Prod.sectL _ t ⋙ coneFamily S j).map
      (FinPointed.ρ i)) = piObj.lift fun i : Fin n.len ↦
        (monoidFamily.member S (j.obj t)).map (FinPointed.ρ i) := congrArg piObj.lift (funext h)
  exact (congrArg (fun F ↦ QCat.IsCategoricalEquivalence (X := ⟨S.obj (n, j.obj t), inferInstance⟩)
    (Y := ⟨piObj fun _ : Fin n.len ↦ S.obj (.mk 1, j.obj t), inferInstance⟩)
      (ObjectProperty.homMk F)) h').mpr (hS (j.obj t) n)

variable {j₀ : J} {j : T ⥤ J} (η : (Functor.const T).obj j₀ ⟶ j)

/-- The transformation from the constant family to the restriction of `S` along `j`. -/
@[expose, simps]
def coneMap : CategoryTheory.Prod.fst _ _ ⋙ monoidFamily.member S j₀ ⟶ coneFamily S j where
  app l := S.map (𝟙 l.1 ×ₘ η.app l.2)
  naturality l l' g := by
    refine (S.map_comp _ _).symm.trans (Eq.trans (congrArg S.map ?_) (S.map_comp _ _))
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    exact η.naturality g.2

/-- The images of an object of `S(⟨0⟩, j₀)`. For the final object these are the units. -/
@[expose]
def coneUnit (u : (S.obj (.mk 0, j₀)) _⦋0⦌) (l : FinPointed.{u} × T) :
    ((coneFamily S j).obj l) _⦋0⦌ :=
  (S.map (FinPointed.fromZero l.1 ×ₘ η.app l.2)).app _ u

lemma coneUnit_map (u : (S.obj (.mk 0, j₀)) _⦋0⦌) {l l' : FinPointed.{u} × T} (g : l ⟶ l') :
    ((coneFamily S j).map g).app _ (coneUnit S η u l) = coneUnit S η u l' := by
  refine Eq.trans ?_ (congrArg (fun φ ↦ (S.map φ).app _ u) (Prod.ext
    (FinPointed.fromZero_comp g.1) ((η.naturality g.2).symm.trans (Category.id_comp _)) :
    (FinPointed.fromZero l.1 ×ₘ η.app l.2) ≫ (g.1 ×ₘ j.map g.2) = _))
  rw [S.map_comp]
  rfl

/-- **Endomorphism algebras of units in families of presentable quasicategories.** -/
theorem exists_isEndAlgebra_cone {J T : Type (w + 1)} [SmallCategory J] [SmallCategory T]
    {S : FinPointed.{w + 1} × J ⥤ SSet.{w + 1}} [∀ l, Quasicategory (S.obj l)] {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    (hS : ∀ i, IsSegalDiagram (monoidFamily.member S i))
    (hP : ∀ i, PresentableTensor.objects.{w, w + 1} κ (S.obj (.mk 1, i)))
    (hf : ∀ {i i' : J} (g : i ⟶ i'),
      PreservesColimitsOfShapes smallShape.{w, w + 1} (monoidFamily.transition S g))
    {j₀ : J} {j : T ⥤ J} (η : (Functor.const T).obj j₀ ⟶ j) (u : (S.obj (.mk 0, j₀)) _⦋0⦌) :
    ∃ R : nerve T ⟶ commAlgebras (π (monoidFamily.member S j₀)),
      IsEndAlgebra (coneMap S η) (coneUnit S η u) (coneUnit_map S η u) R := by
  refine exists_isEndAlgebra _ _ _ (hS j₀) (isSegalDiagram_coneFamily hS j) fun ⟨n, t⟩ ↦ ?_
  have h₁ : IsCardinalAccessible ((monoidFamily.member S j₀).obj (.mk 1)) κ :=
    (hP j₀).choose_spec.1
  have h₂ : HasColimitsOfSize.{w, w + 1} ((monoidFamily.member S j₀).obj (.mk 1)) :=
    (hP j₀).choose_spec.2
  have h₃ : IsCardinalAccessible
      ((CategoryTheory.Prod.sectL _ t ⋙ coneFamily S j).obj (FinPointed.mk 1)) κ :=
    (hP (j.obj t)).choose_spec.1
  have h₄ : HasColimitsOfSize.{w, w + 1}
      ((CategoryTheory.Prod.sectL _ t ⋙ coneFamily S j).obj (FinPointed.mk 1)) :=
    (hP (j.obj t)).choose_spec.2
  exact (hS j₀).exists_isTerminalVertex_leftComma (isSegalDiagram_coneFamily hS j t)
    { app m := (coneMap S η).app (m, t)
      naturality _ _ β := (coneMap S η).naturality (β ×ₘ 𝟙 t) } hκ hκ' (hf (η.app t)) n _

end SSet

end
