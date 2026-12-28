/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Spaces of choices of extensions of marked diagrams

A family of diagrams on the smaller shape can be indexed by any simplicial
presheaf of choices. Pulling back restriction on sharp mapping spaces gives
the presheaf of choices together with extensions to the larger shape. Its
projection is objectwise a trivial fibration whenever restriction is.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  diagram (5.13).
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u v w

namespace TauCeti.MarkedSSet.mapSharp

variable {I : Type v} [Category.{w} I] {H A : I ⥤ MarkedSSet.{u}}

/-- The presheaf of sharp mapping spaces out of a diagram of marked shapes. -/
def presheaf (A : I ⥤ MarkedSSet.{u}) (Z : MarkedSSet.{u}) : Iᵒᵖ ⥤ SSet.{u} where
  obj i := (mapSharp (A.obj i.unop)).obj Z
  map f := precomp (A.map f.unop) Z
  map_id _ := by rw [unop_id, A.map_id, precomp_id]
  map_comp _ _ := by rw [unop_comp, A.map_comp, precomp_comp]

/-- Restrict the family along a natural transformation of marked shapes. -/
def restrict (i : H ⟶ A) (Z : MarkedSSet.{u}) : presheaf A Z ⟶ presheaf H Z where
  app x := precomp (i.app x.unop) Z
  naturality _ _ f := by
    dsimp only [presheaf]
    rw [← precomp_comp, ← precomp_comp, i.naturality]

variable {J : Type*} [Category* J] {π : J ⥤ Iᵒᵖ} {N : J ⥤ SSet.{u}}
  {Z : MarkedSSet.{u}} (i : H ⟶ A) (h : N ⟶ π ⋙ presheaf H Z)

noncomputable section

/-- Pairs consisting of a choice in `N` and an extension of its prescribed diagram. -/
abbrev extensions : J ⥤ SSet.{u} :=
  pullback h (Functor.whiskerLeft π (restrict i Z))

/-- Retain the original choice. -/
abbrev forgetExtension : extensions i h ⟶ N :=
  pullback.fst h (Functor.whiskerLeft π (restrict i Z))

/-- Retain the extended diagram. -/
abbrev extendedDiagram : extensions i h ⟶ π ⋙ presheaf A Z :=
  pullback.snd h (Functor.whiskerLeft π (restrict i Z))

/-- The extended family has precisely the specified restriction. -/
@[reassoc]
lemma extendedDiagram_restrict :
    extendedDiagram i h ≫ Functor.whiskerLeft π (restrict i Z) = forgetExtension i h ≫ h :=
  (pullback.condition (f := h) (g := Functor.whiskerLeft π (restrict i Z))).symm

/-- Evaluation at an index gives the pullback of spaces in the extension problem. -/
theorem isPullback_extensions (x : J) :
    IsPullback ((forgetExtension i h).app x) ((extendedDiagram i h).app x)
      (h.app x) ((Functor.whiskerLeft π (restrict i Z)).app x) :=
  (IsPullback.of_hasPullback h (Functor.whiskerLeft π (restrict i Z))).map
    ((evaluation J SSet.{u}).obj x)

/-- The projection to the original choices is a trivial fibration at every
index where restriction of diagrams is a trivial fibration. -/
theorem rlp_monomorphisms_forgetExtension (x : J)
    (hi : (monomorphisms SSet.{u}).rlp (precomp (i.app (π.obj x).unop) Z)) :
    (monomorphisms SSet.{u}).rlp ((forgetExtension i h).app x) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_extensions i h x).flip hi

/-- The space of extensions is Kan if the initial parameter space is Kan. -/
theorem kanComplex_extensions (x : J) [KanComplex (N.obj x)]
    (hi : (monomorphisms SSet.{u}).rlp (precomp (i.app (π.obj x).unop) Z)) :
    KanComplex ((extensions i h).obj x) := by
  have := (rlp_monomorphisms_iff.mp (rlp_monomorphisms_forgetExtension i h x hi)).1
  exact isFibrant_of_fibration ((forgetExtension i h).app x)

/-- Weak contractibility of the choices is preserved by adjoining extensions. -/
theorem isWeaklyContractible_extensions (x : J) [IsWeaklyContractible (N.obj x)]
    (hi : (monomorphisms SSet.{u}).rlp (precomp (i.app (π.obj x).unop) Z)) :
    IsWeaklyContractible ((extensions i h).obj x) := by
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_forgetExtension i h x hi)
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    ((forgetExtension i h).app x)).mpr inferInstance

variable {L : Type*} [Category* L] {M : L ⥤ SSet.{u}} (f : L ⥤ J)
    (s : M ⟶ f ⋙ N) (t : M ⟶ f ⋙ π ⋙ presheaf A Z)
    (e : s ≫ Functor.whiskerLeft f h =
      t ≫ Functor.whiskerLeft f (Functor.whiskerLeft π (restrict i Z)))

/-- A compatible choice and extension after reindexing yield a section over the
new base. This permits comparison along a subcomplex of the original base. -/
def liftExtension : M ⟶ f ⋙ extensions i h where
  app x := (isPullback_extensions i h (f.obj x)).lift (s.app x) (t.app x)
    (congr_app e x)
  naturality x y g := by
    apply (isPullback_extensions i h (f.obj y)).hom_ext
    · erw [Category.assoc, IsPullback.lift_fst, Functor.comp_map, Category.assoc,
        (forgetExtension i h).naturality, IsPullback.lift_fst_assoc]
      exact s.naturality g
    · erw [Category.assoc, IsPullback.lift_snd, Functor.comp_map, Category.assoc,
        (extendedDiagram i h).naturality, IsPullback.lift_snd_assoc]
      exact t.naturality g

@[reassoc (attr := simp)]
theorem liftExtension_forgetExtension :
    liftExtension i h f s t e ≫ Functor.whiskerLeft f (forgetExtension i h) = s := by
  apply NatTrans.ext
  funext x
  exact (isPullback_extensions i h (f.obj x)).lift_fst _ _ _

@[reassoc (attr := simp)]
theorem liftExtension_extendedDiagram :
    liftExtension i h f s t e ≫ Functor.whiskerLeft f (extendedDiagram i h) = t := by
  apply NatTrans.ext
  funext x
  exact (isPullback_extensions i h (f.obj x)).lift_snd _ _ _

end

end TauCeti.MarkedSSet.mapSharp
