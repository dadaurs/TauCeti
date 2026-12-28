/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Correspondences over the nerve of a category

Let `q : D ⟶ N(Bᵒᵖ)` be a map of simplicial sets and `F` a class of edges of `D` which `q` sends to
isomorphisms. A span `x ⟵ w ⟶ y` in `D` whose right leg lies in `F` has an image `q x ⟶ q w ≅ q y`
in `B`, and this defines a map `corr D F ⟶ N(B)` (`SSet.corr.toNerve`).

A diagram `G` in `Bᵒᵖ` indexed by the intervals in `{0, …, n}` which inverts the inclusions
`[j, j] ⊆ [i, j]` (`SSet.corr.IsLocal`) gives a chain of `n` morphisms of `B`
(`SSet.corr.diagonal`): the object `j` is `G [j, j]`, and the map from `j` to `k` is given by the
span `G [j, j] ⟵ G [j, k] ⟶ G [k, k]`, whose second leg is inverted.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 2.3.2.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {A B : Type u} [SmallCategory A] [SmallCategory B] {n m : SimplexCategory}

/-- The functor on the poset of intervals given by a diagram in the nerve of a category. -/
noncomputable def functorOfDiagram (g : shape.{u}.obj n ⟶ nerve A) : Index.{u} n ⥤ A :=
  (nerveFunctor.{u, u}.preimage (X := Cat.of (Index.{u} n)) (Y := Cat.of A) g).toFunctor

@[simp]
lemma nerveMap_functorOfDiagram (g : shape.{u}.obj n ⟶ nerve A) :
    nerveMap (functorOfDiagram g) = g :=
  nerveFunctor.{u, u}.map_preimage (X := Cat.of (Index.{u} n)) (Y := Cat.of A) g

lemma nerveMap_injective {G G' : Index.{u} n ⥤ A} (h : nerveMap G = nerveMap G') : G = G' :=
  congrArg Cat.Hom.toFunctor
    (nerveFunctor.{u, u}.map_injective (X := Cat.of (Index.{u} n)) (Y := Cat.of A)
      (a₁ := G.toCatHom) (a₂ := G'.toCatHom) h)

lemma functorOfDiagram_nerveMap (G : Index.{u} n ⥤ A) : functorOfDiagram (nerveMap G) = G :=
  nerveMap_injective (nerveMap_functorOfDiagram _)

/-- The monotone map of posets of intervals given by a monotone map of finite ordinals. -/
def indexMap (θ : m ⟶ n) : Index.{u} m ⥤ Index.{u} n :=
  Monotone.functor
    (show Monotone (fun i : Index _ ↦
      ULift.up.{u} (OrderDual.toDual ((OrderDual.ofDual i.down).map θ.toOrderHom))) from
      fun _ _ h ↦ ⟨θ.toOrderHom.monotone h.1, θ.toOrderHom.monotone h.2⟩)

lemma functorOfDiagram_map_comp (θ : m ⟶ n) (g : shape.{u}.obj n ⟶ nerve A) :
    functorOfDiagram (shape.map θ ≫ g) = indexMap θ ⋙ functorOfDiagram g := by
  apply nerveMap_injective
  rw [nerveMap_functorOfDiagram]
  exact congrArg (shape.map θ ≫ ·) (nerveMap_functorOfDiagram g).symm

/-- The inclusion of intervals `[i', j'] ⊆ [i, j]`, as a morphism. -/
abbrev incl {i j i' j' : Fin (n.len + 1)} (h : i ≤ j) (h' : i' ≤ j') (hi : i ≤ i') (hj : j' ≤ j) :
    interval.{u} i j h ⟶ interval i' j' h' :=
  homOfLE ⟨hi, hj⟩

/-- A functor on the poset of intervals which inverts the inclusions of the upper endpoints. -/
abbrev IsLocal (G : Index.{u} n ⥤ A) : Prop :=
  ∀ (i j : Fin (n.len + 1)) (h : i ≤ j), IsIso (G.map (incl h le_rfl h le_rfl))

/-- Composition of spans whose legs `p`, `r` are inverted. -/
private lemma inv_comp_comp {X Y Z U V W : A} {m : U ⟶ V} {l : U ⟶ W} {p : V ⟶ Z} {s : V ⟶ Y}
    {r : W ⟶ Y} {t : W ⟶ X} {p' : U ⟶ Z} {t' : U ⟶ X} [IsIso p] [IsIso r] [IsIso p']
    (hp : p' = m ≫ p) (h : m ≫ s = l ≫ r) (ht : t' = l ≫ t) :
    inv p' ≫ t' = (inv p ≫ s) ≫ inv r ≫ t := by
  subst hp ht
  rw [IsIso.inv_comp_eq, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
    ← Category.assoc m, h, Category.assoc, IsIso.hom_inv_id_assoc]

/-- The functor from a finite ordinal obtained from a functor on its poset of intervals which
inverts the inclusions of the upper endpoints: it sends `j` to the value at `[j, j]`, and `j ≤ k`
to the span given by `[j, k]`, whose leg at `k` is inverted. -/
noncomputable def diagonal (G : Index.{u} n ⥤ Bᵒᵖ) (hG : IsLocal G) : Fin (n.len + 1) ⥤ B where
  obj j := (G.obj (interval j j le_rfl)).unop
  map {j k} f :=
    haveI := hG j k (leOfHom f)
    (inv (G.map (incl (leOfHom f) le_rfl (leOfHom f) le_rfl)) ≫
      G.map (incl (leOfHom f) le_rfl le_rfl (leOfHom f))).unop
  map_id j := by
    have := hG j j le_rfl
    apply Quiver.Hom.op_inj
    exact IsIso.inv_hom_id (G.map (incl (le_refl j) le_rfl le_rfl le_rfl))
  map_comp {j k l} f g := by
    have hf := leOfHom f
    have hg := leOfHom g
    have := hG j k hf
    have := hG k l hg
    have := hG j l (hf.trans hg)
    apply Quiver.Hom.op_inj
    refine inv_comp_comp (m := G.map (incl (hf.trans hg) hg hf le_rfl))
      (l := G.map (incl (hf.trans hg) hf le_rfl hg)) ?_ ?_ ?_
    all_goals
      simp only [← G.map_comp]
      exact congrArg G.map (Subsingleton.elim _ _)

lemma diagonal_congr {G G' : Index.{u} n ⥤ Bᵒᵖ} (h : G = G') (hG : IsLocal G) :
    diagonal G hG = diagonal G' (h ▸ hG) := by
  subst h
  rfl

lemma IsLocal.comp_indexMap {G : Index.{u} n ⥤ A} (hG : IsLocal G) (θ : m ⟶ n) :
    IsLocal (indexMap θ ⋙ G) :=
  fun i j h ↦ hG (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone h)

lemma diagonal_comp_indexMap (G : Index.{u} n ⥤ Bᵒᵖ) (hG : IsLocal G) (θ : m ⟶ n) :
    diagonal (indexMap θ ⋙ G) (hG.comp_indexMap θ) =
      θ.toOrderHom.monotone.functor ⋙ diagonal G hG :=
  rfl

variable {D : SSet.{u}} (q : D ⟶ nerve Bᵒᵖ) {F : Set (D _⦋1⦌)}

lemma isLocal_functorOfDiagram (hF : ∀ e ∈ F, (Edge.mk' (q.app _ e)).IsEquivalence)
    {s : shape.{u}.obj n ⟶ D} (hs : IsSimplex F s) : IsLocal (functorOfDiagram (s ≫ q)) := by
  intro i j h
  have := hF _ (hs.mem (SimplexCategory.mkOfLe i j h) j le_rfl)
  rw [nerve.isEquivalence_mk'_iff, ← yonedaEquiv_comp, Category.assoc,
    ← nerveMap_functorOfDiagram (s ≫ q)] at this
  exact this

/-- Let `q : D ⟶ N(Bᵒᵖ)` be a map which sends the edges in `F` to isomorphisms. The projection
`corr D F ⟶ N(B)` sends a simplex of correspondences to the images of its objects, and a
span `x ⟵ w ⟶ y` with right leg in `F` to the map `q x ⟶ q w ≅ q y` of `B`. -/
noncomputable def toNerve (hF : ∀ e ∈ F, (Edge.mk' (q.app _ e)).IsEquivalence) :
    corr D F ⟶ nerve B where
  app _ := ↾fun s ↦
    diagonal (functorOfDiagram (s.val ≫ q)) (isLocal_functorOfDiagram q hF s.property)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s ↦
    diagonal_congr (functorOfDiagram_map_comp θ.unop (s.val ≫ q))
      (isLocal_functorOfDiagram q hF (s.property.precomp θ.unop))

end SSet.corr
