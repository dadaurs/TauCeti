/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Free
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FunctorFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction

/-!
# Commutative algebras as families of functors

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. A commutative algebra object `A` of
`q` is a section of `q`, which gives for every finite pointed set `m` the functor `n ↦ A(n ∧ m)`
over `n ↦ n ∧ m`. We obtain a map from the product of the quasicategory of commutative algebras and
`N(Fin_*)` to the family of algebras over which we have constructed the family of modules.

## Main definitions

* `SSet.moduleFamily.algebraFamily`: the map `(A, m) ↦ A(- ∧ m)`.

## Main results

* `SSet.moduleFamily.isCoCartesian_algebraFamily`: inert maps `m ⟶ m'` are sent to coCartesian
  edges.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.3.1 and Notation 2.2.5.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet.moduleFamily

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- The universal commutative algebra, as a map on the product. -/
noncomputable abbrev univAlgebra : nerve FinPointed.{u} ⊗ (commAlgebras q : SSet) ⟶ X :=
  (ihomOver.homEquiv (commAlgebras q).ι).val

lemma univAlgebra_comp : univAlgebra q ≫ q = fst _ _ :=
  (ihomOver.homEquiv (commAlgebras q).ι).property.trans (Category.comp_id _)

lemma isCoCartesian_univAlgebra (A : (commAlgebras q : SSet) _⦋0⦌)
    ⦃x y : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge x y) (he : FinPointed.inert e.edge.hom) :
    ((e.tensor (Edge.id A)).map (univAlgebra q)).IsCoCartesian q := by
  have h := (mem_commAlgebras_obj₀_iff A.val).1 A.property e he
  have h₁ := ihomOver.obj₀Equiv_app_coe (commAlgebras q).ι A
  refine h.of_edge_eq ((congrArg (fun f ↦ f.app _ e.edge) h₁).trans ?_)
  exact congrArg (fun z ↦ (univAlgebra q).app _ (e.edge, z)) (const_app_one A e.edge)

/-- The smash product of edges with inert images is inert. -/
lemma inert_moduleShape {A : Type u} [Category.{u} A] {J : A ⥤ MarkedFinPointed.{u}}
    {k k' : (nerve A) _⦋0⦌} (g : Edge k k') (hg : g.edge ∈ inertEdges J)
    {m m' : (nerve FinPointed.{u}) _⦋0⦌} (ε : Edge m m') (hε : FinPointed.inert ε.edge.hom) :
    FinPointed.inert ((g.tensor ε).map (moduleShape J)).edge.hom :=
  (FinPointed.inert_iff _).2 <| FinPointed.Hom.IsInert.smash_map
    (x := ((J.obj (ComposableArrows.left g.edge)).carrier, _))
    (y := ((J.obj (ComposableArrows.right g.edge)).carrier, _))
    (f := ((J.map (ComposableArrows.hom g.edge)).hom, ComposableArrows.hom ε.edge)) hg
    ((FinPointed.inert_iff _).1 hε)

lemma inert_id (m : (nerve FinPointed.{u}) _⦋0⦌) : FinPointed.inert (Edge.id m).edge.hom := by
  have : ComposableArrows.hom ((Edge.id m).edge : (nerve FinPointed.{u}) _⦋1⦌) = 𝟙 _ := m.map_id _
  exact this ▸ FinPointed.inert.id_mem _

lemma id_mem_inertEdges {A : Type u} [Category.{u} A] (J : A ⥤ MarkedFinPointed.{u})
    (k : (nerve A) _⦋0⦌) : (Edge.id k).edge ∈ inertEdges J := by
  have h : ComposableArrows.hom ((Edge.id k).edge : (nerve A) _⦋1⦌) = 𝟙 _ := k.map_id _
  rw [mem_inertEdges_iff, h]
  exact (congrArg MarkedFinPointed.Hom.hom (J.map_id (ComposableArrows.left k))) ▸
    (FinPointed.inert_iff _).1 (FinPointed.inert.id_mem _)

section

variable {S : Type u} [Category.{u} S] (J : S ⥤ MarkedFinPointed.{u})

/-- The map `(s, (A, m)) ↦ (J(s) ∧ m, A)`. -/
private noncomputable def shuffle : nerve S ⊗ ((commAlgebras q : SSet) ⊗
    nerve FinPointed.{u}) ⟶ nerve FinPointed.{u} ⊗ (commAlgebras q : SSet) :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
    moduleShape J) (snd _ _ ≫ fst _ _)

/-- **Commutative algebras as modules.** The map which sends a commutative algebra `A` and a finite
pointed set `m` to the functor `s ↦ A(J(s) ∧ m)`. -/
noncomputable def algebraFamilyOf : (commAlgebras q : SSet) ⊗ nerve FinPointed.{u} ⟶
    moduleFamily q J :=
  markedFamily.lift (snd _ _) (shuffle q J ≫ univAlgebra q)
    (by rw [Category.assoc, univAlgebra_comp]; rfl) fun w x y e he ↦ by
      refine (isCoCartesian_univAlgebra q w.1 ((e.tensor (Edge.id w.2)).map
        (moduleShape J)) (inert_moduleShape e he _ (inert_id _))).of_edge_eq ?_
      exact congrArg₂ (fun z z' ↦ (univAlgebra q).app _
        ((moduleShape J).app _ (e.edge, z), z'))
          (const_app_one w.2 e.edge).symm (const_app_one w.1 e.edge).symm

@[reassoc]
lemma algebraFamilyOf_π : algebraFamilyOf q J ≫ π q J = snd _ _ := by
  rw [algebraFamilyOf, π, markedFamily.lift_ι_assoc, ihomFamily.lift_π]

/-- The values of the functor `s ↦ A(J(s) ∧ m)`. -/
@[reassoc]
lemma algebraFamilyOf_ev : nerve S ◁ (algebraFamilyOf q J ≫ markedFamily.ι q _ _) ≫
    ihomFamily.ev q (moduleShape J) = CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ moduleShape J)
      (snd _ _ ≫ fst _ _) ≫ univAlgebra q := by
  rw [algebraFamilyOf, markedFamily.lift_ι, ihomFamily.whiskerLeft_lift_ev, shuffle]

/-- The functor `m ↦ A(J(-) ∧ m)` sends inert maps to coCartesian edges. -/
theorem isCoCartesian_algebraFamilyOf [CoCartesianFibration q] (A : (commAlgebras q : SSet) _⦋0⦌)
    ⦃m m' : (nerve FinPointed.{u}) _⦋0⦌⦄ (ε : Edge m m') (hε : FinPointed.inert ε.edge.hom) :
    (((Edge.id A).tensor ε).map (algebraFamilyOf q J)).IsCoCartesian (π q J) := by
  refine (markedFamily.isCoCartesian_iff_forall_evalAt _).2 fun k ↦ ?_
  refine (isCoCartesian_univAlgebra q A (((Edge.id k).tensor ε).map
    (moduleShape J)) (inert_moduleShape _ (id_mem_inertEdges _ _) ε hε)).of_edge_eq ?_
  refine .trans ?_ (markedFamily.map_map_evalAt_edge (algebraFamilyOf q J) _ k).symm
  rw [algebraFamilyOf_ev]
  rfl

end

/-- **Commutative algebras as families of functors.** The map which sends a commutative algebra `A`
and a finite pointed set `m` to the functor `n ↦ A(n ∧ m)`. -/
noncomputable abbrev algebraFamily : (commAlgebras q : SSet) ⊗ nerve FinPointed.{u} ⟶
    moduleFamily q (nullShape ⋙ linear.{u}) :=
  algebraFamilyOf q (nullShape ⋙ linear)

@[reassoc]
lemma algebraFamily_π : algebraFamily q ≫ π q (nullShape ⋙ linear.{u}) = snd _ _ :=
  algebraFamilyOf_π _ _

/-- The functor `m ↦ A(- ∧ m)` sends inert maps to coCartesian edges. -/
theorem isCoCartesian_algebraFamily [CoCartesianFibration q] (A : (commAlgebras q : SSet) _⦋0⦌)
    ⦃m m' : (nerve FinPointed.{u}) _⦋0⦌⦄ (ε : Edge m m') (hε : FinPointed.inert ε.edge.hom) :
    (((Edge.id A).tensor ε).map (algebraFamily q)).IsCoCartesian
      (π q (nullShape ⋙ linear.{u})) :=
  isCoCartesian_algebraFamilyOf q _ A ε hε

end SSet.moduleFamily
