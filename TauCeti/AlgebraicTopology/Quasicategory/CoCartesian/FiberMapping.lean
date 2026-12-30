/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberComma
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LastFiber
import TauCeti.AlgebraicTopology.Quasicategory.Comma

/-!
# Mapping out of an object into a fibre of a coCartesian fibration

Let `p : X ⟶ S` be a coCartesian fibration over the nerve of a category, or any strict Segal
quasicategory. Let `y` be a vertex of `X` over `b'`. The functor `Hom(y, -)` on the fibre over `b`
is the coproduct, over the edges `e : b' ⟶ b`, of the functors corepresented by the pushforwards
`e_! y`. Hence `Hom(y, -)` preserves a colimit of the fibre if all `Hom(e_! y, -)` do. For example,
if `K` is `κ`-filtered and all `e_! y` are `κ`-compact in the fibre, then `Hom(y, -)` preserves
`K`-indexed colimits in the fibre.

## Main results

* `SSet.CoCartesianFibration.isWeakHomotopyEquivalence_comma_map_of_fiber`: the reduction to the
  fibre.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

variable {A A' E X S : SSet.{u}} {p : X ⟶ S}

/-- Let `r : E ⟶ Δ[1]` be the pullback of `p` along an edge `e : s ⟶ t`. The inclusion of the fibre
over `t` in `E` has a universal arrow from each `z`, given by a coCartesian edge. -/
private lemma exists_isInitialVertex_comma [CoCartesianFibration p] [S.Quasicategory]
    {s t : S _⦋0⦌} {e : Edge s t} {g : E ⟶ X} {r : E ⟶ Δ[1]}
    (sq : IsPullback g r p (yonedaEquiv.symm e.edge)) (z : E _⦋0⦌) :
    ∃ (G : (fiber p t : SSet) ⟶ E) (u : (comma G z) _⦋0⦌), G ≫ g = (fiber p t).ι ∧
      G ≫ r = const (stdSimplex.obj₀Equiv.symm 1) ∧ (comma G z).IsInitialVertex u ∧
        ∃ f : Edge (g.app _ z) ((comma.π G z).app _ u).val, f.IsCoCartesian p := by
  have := CoCartesianFibration.of_isPullback sq
  have : E.Quasicategory := quasicategory_of_innerFibration r
  obtain ⟨L, H, ⟨adj⟩, -, hH'⟩ := exists_adjunction_fiber_last r
  have ht : (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)) = t :=
    e.yonedaEquiv_symm_edge_app_one
  let θ := fiber.isoOfIsPullbackOfEq sq ht
  have hθ : θ.hom ≫ (fiber p t).ι = (fiber r _).ι ≫ g := fiber.isoOfIsPullbackOfEq_hom_ι sq ht
  obtain ⟨u, hu, hu'⟩ := adj.exists_isInitialVertex_comma z
  have hu' : (comma.π (fiber r (stdSimplex.obj₀Equiv.symm (Fin.last 1))).ι z).app _ u =
      L.hom.app _ z := hu'
  let G := θ.inv ≫ (fiber r (stdSimplex.obj₀Equiv.symm (Fin.last 1))).ι
  let m : comma G z ⟶ comma (fiber r (stdSimplex.obj₀Equiv.symm (Fin.last 1))).ι z :=
    comma.map θ.inv rfl
  have : IsIso m := (MorphismProperty.isomorphisms SSet).of_isPullback
    (comma.isPullback_map θ.inv rfl) (.infer_property _)
  have hπ : (comma.π G z).app _ ((inv m).app _ u) = θ.hom.app _ (L.hom.app _ z) := by
    have : inv m ≫ comma.π G z = comma.π _ z ≫ θ.hom := by
      rw [IsIso.inv_comp_eq, comma.map_π_assoc, Iso.inv_hom_id, Category.comp_id]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app this _) u).trans
      (congrArg (θ.hom.app _) hu')
  refine ⟨G, (inv m).app _ u, ?_, ?_, hu.map_iso (asIso (inv m)), ?_⟩
  · rw [Category.assoc, ← hθ, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, fiber.ι_comp, comp_const]
    rfl
  · rw [hπ]
    have h := (Edge.isCoCartesian_iff_map_of_isPullback sq _).1 (hH' z)
    have hv : (θ.hom.app _ (L.hom.app _ z)).val = g.app _ (L.hom.app _ z).val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hθ _) _
    rw [hv]
    exact ⟨(H.component z).map g, h⟩

namespace CoCartesianFibration

variable [S.IsStrictSegal] [S.Quasicategory] [CoCartesianFibration p]

/-- **Mapping into a fibre of a coCartesian fibration.** Let `i : A ⟶ X_c` be a map to a fibre of a
coCartesian fibration over a strict Segal quasicategory, let `a : A' ⟶ A`, and let `y` be a vertex
of `X`. Then `a` induces a weak homotopy equivalence `A' ×_X X_{y/} ⟶ A ×_X X_{y/}` if it
induces one `A' ×_{X_c} (X_c)_{z/} ⟶ A ×_{X_c} (X_c)_{z/}` for all targets `z` of coCartesian edges from `y` to
the fibre `X_c`. -/
theorem isWeakHomotopyEquivalence_comma_map_of_fiber {c : S _⦋0⦌} (a : A' ⟶ A)
    {i : A ⟶ (fiber p c : SSet)} {i' : A' ⟶ (fiber p c : SSet)} (h : a ≫ i = i') (y : X _⦋0⦌)
    (H : ∀ (z : (fiber p c : SSet) _⦋0⦌) (f : Edge y z.val), f.IsCoCartesian p →
      IsWeakHomotopyEquivalence (comma.map (b := z) a h)) :
    IsWeakHomotopyEquivalence (comma.map (i := i ≫ (fiber p c).ι) (i' := i' ≫ (fiber p c).ι)
      (b := y) a (by rw [← Category.assoc, h])) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  refine comma.isWeakHomotopyEquivalence_map_of_forall_edge (p := p) (c := c) a _
    (by rw [Category.assoc, fiber.ι_comp, comp_const]) fun e E g r j z sq hj hj' hz _ ↦ ?_
  obtain ⟨G, u, hG, hG', hu, f, hf⟩ := exists_isInitialVertex_comma sq z
  have : CoCartesianFibration r := .of_isPullback sq
  have : E.Quasicategory := quasicategory_of_innerFibration r
  obtain rfl : j = i ≫ G := sq.hom_ext (by rw [hj, Category.assoc, hG])
    (by rw [hj', Category.assoc, hG', comp_const])
  subst hz h
  exact (comma.isWeakHomotopyEquivalence_map_iff_of_isInitialVertex G hu a rfl).1 (H _ f hf)

end CoCartesianFibration

end SSet
