/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.LeftFibration
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SmallFiber

/-!
# Local smallness of fibres

The fibres of an inner fibration between locally small quasicategories are locally small
(`SSet.IsLocallySmall.fiber`): for vertices `x` and `y` of the fibre of `p : E ⟶ B` over `b`, the
mapping space of the fibre is the fibre over `id b` of the Kan fibration
`Map_E(x, y) ⟶ Map_B(b, b)`.

## Main results

* `SSet.rightMappingSpace.fiberIso`: mapping spaces of a fibre are fibres of mapping spaces.
* `SSet.IsLocallySmall.fiber`: local smallness of fibres.
* `SSet.IsLocallySmall.fiber_of_isIso_map`: the same for a subcomplex of `E` with the same mapping
  spaces.

## References

* J. Lurie, *Higher Topos Theory*, §2.4.4 and §5.4.1.
-/

public section

universe w u

open CategoryTheory Simplicial HomotopicalAlgebra TauCeti Opposite
open scoped SSet.modelCategoryQuillen

namespace SSet

variable {A B E : SSet.{u}}

namespace rightMappingSpace

/-- A simplex of the mapping space of `E` lies in the fibre over the identity of `b` if and only if
it is a simplex of the fibre over `b`. -/
lemma mem_fiber_map_iff (p : E ⟶ B) {b : B _⦋0⦌} {x y : E _⦋0⦌}
    {e : Edge (p.app _ x) (p.app _ y)} (he : e.edge = (Edge.id b).edge) {m : SimplexCategory}
    (s : (E.rightMappingSpace x y : SSet.{u}).obj (op m)) :
    s ∈ (fiber (map x y p) (obj₀Equiv.symm e)).obj (op m) ↔
      s.val ∈ (fiber p b).obj (op (SimplexCategory.joinVertex.obj m)) := by
  rw [mem_fiber_iff, mem_fiber_iff, ← Subtype.val_inj, map_app_coe]
  refine Eq.congr_right ?_
  change B.map _ (obj₀Equiv.symm e).val = _
  rw [obj₀Equiv_symm_apply_coe, he, Edge.id_edge]
  refine (Functor.map_comp_apply B (SimplexCategory.σ 0).op
    (SimplexCategory.joinVertex.map (m.const _ 0)).op b).symm.trans ?_
  exact congrArg (fun f ↦ B.map f b) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The mapping space of a fibre is the fibre of the mapping space over the identity. -/
noncomputable def fiberIso (p : E ⟶ B) {b : B _⦋0⦌} (x y : (fiber p b : SSet) _⦋0⦌)
    {e : Edge (p.app _ x.val) (p.app _ y.val)} (he : e.edge = (Edge.id b).edge) :
    ((fiber p b : SSet).rightMappingSpace x y : SSet.{u}) ≅
      (fiber (map x.val y.val p) (obj₀Equiv.symm e) : SSet.{u}) :=
  haveI h : Subcomplex.range (map x y (fiber p b).ι) = fiber (map x.val y.val p)
      (obj₀Equiv.symm e) := by
    ext ⟨⟨n⟩⟩ s
    refine Iff.trans ⟨?_, fun hs ↦ ?_⟩ (mem_fiber_map_iff p he s).symm
    · rintro ⟨t, rfl⟩
      rw [map_app_coe]
      exact Subtype.property _
    · obtain ⟨h₁, h₂⟩ := (mem_rightMappingSpace_iff _).1 s.property
      exact ⟨⟨⟨s.val, hs⟩, (mem_rightMappingSpace_iff _).2 ⟨Subtype.ext h₁, Subtype.ext h₂⟩⟩,
        Subtype.ext (map_app_coe _ _)⟩
  asIso (Subcomplex.toRange (map x y (fiber p b).ι)) ≪≫ eqToIso (congrArg Subfunctor.toFunctor h)

private lemma val_mem (S : E.Subcomplex) {x y : (S : SSet) _⦋0⦌} {n : ℕ}
    (s : ((S : SSet).rightMappingSpace x y : SSet.{u}) _⦋n⦌) :
    (s.val.val : E _⦋n + 1⦌) ∈ (E.rightMappingSpace x.val y.val).obj (op ⦋n⦌) :=
  have ⟨h₁, h₂⟩ := (mem_rightMappingSpace_iff _).1 s.property
  (mem_rightMappingSpace_iff _).2 ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩

/-- A subcomplex with the same mapping spaces induces the same mapping spaces of fibres. -/
theorem isIso_map_fiber_map {j : A ⟶ E} {p : E ⟶ B} {q : A ⟶ B} (hq : j ≫ p = q)
    (hj : ∀ x y, IsIso (map x y j)) {b : B _⦋0⦌} (x y : (fiber q b : SSet) _⦋0⦌) :
    IsIso (map x y (fiber.map j hq b)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨n⟩⟩
  rw [isIso_iff_bijective]
  have hj' := (isIso_iff_bijective _).1
    ((NatTrans.isIso_iff_isIso_app _).1 (hj x.val y.val) (op ⦋n⦌))
  have hval (r : ((fiber q b : SSet).rightMappingSpace x y : SSet.{u}) _⦋n⦌) :
      ((map x y (fiber.map j hq b)).app _ r).val.val = j.app (op ⦋n + 1⦌) r.val.val :=
    (congrArg Subtype.val (map_app_coe _ _)).trans (fiber.coe_map_app _ _ _ _)
  refine ⟨fun s t h ↦ ?_, fun s ↦ ?_⟩
  · have hc : j.app (op ⦋n + 1⦌) s.val.val = j.app (op ⦋n + 1⦌) t.val.val :=
      (hval s).symm.trans ((congrArg (fun r ↦ r.val.val) h).trans (hval t))
    have hr (r : (A.rightMappingSpace x.val y.val : SSet.{u}) _⦋n⦌) :
        ((map x.val y.val j).app (op ⦋n⦌) r).val = j.app (op ⦋n + 1⦌) r.val := map_app_coe _ _
    have h' : (⟨s.val.val, val_mem _ s⟩ : (A.rightMappingSpace x.val y.val : SSet.{u}) _⦋n⦌) =
        ⟨t.val.val, val_mem _ t⟩ :=
      hj'.1 (Subtype.ext ((hr _).trans (hc.trans (hr ⟨t.val.val, val_mem _ t⟩).symm)))
    have h'' : s.val.val = t.val.val := by simpa only [Subtype.mk.injEq] using h'
    exact Subtype.ext (Subtype.ext h'')
  · have hs' := val_mem _ s
    rw [fiber.coe_map_app, fiber.coe_map_app] at hs'
    obtain ⟨t, ht⟩ := hj'.2 ⟨s.val.val, hs'⟩
    have ht' : j.app (op ⦋n + 1⦌) t.val = s.val.val :=
      (map_app_coe _ _).symm.trans (congrArg Subtype.val ht)
    have hs : t.val ∈ (fiber q b).obj (op ⦋n + 1⦌) := by
      refine (mem_fiber_iff q b (n := op ⦋n + 1⦌) t.val).2 ?_
      subst hq
      refine (congrArg _ ht').trans ?_
      exact (mem_fiber_iff p b (n := op ⦋n + 1⦌) s.val.val).1 s.val.property
    obtain ⟨h₁, h₂⟩ := (mem_rightMappingSpace_iff _).1 t.property
    exact ⟨⟨⟨t.val, hs⟩, (mem_rightMappingSpace_iff _).2 ⟨Subtype.ext h₁, Subtype.ext h₂⟩⟩,
      Subtype.ext (Subtype.ext ((hval _).trans ht'))⟩

end rightMappingSpace

/-- **The fibres of an inner fibration between locally small quasicategories are locally small.** -/
theorem IsLocallySmall.fiber (p : E ⟶ B) [InnerFibration p] [B.Quasicategory]
    [IsLocallySmall.{w} E] [IsLocallySmall.{w} B] (b : B _⦋0⦌) :
    IsLocallySmall.{w} (fiber p b : SSet.{u}) := by
  have : E.Quasicategory := quasicategory_of_innerFibration p
  refine ⟨fun x y ↦ ?_⟩
  let e : Edge (p.app _ x.val) (p.app _ y.val) := .mk (Edge.id b).edge
    ((Edge.id b).src_eq.trans (fiber.app_coe_obj₀ p x).symm)
    ((Edge.id b).tgt_eq.trans (fiber.app_coe_obj₀ p y).symm)
  rw [hasSmallSpaceModel_iff_of_iso (rightMappingSpace.fiberIso p x y (e := e) rfl)]
  have : Fibration (rightMappingSpace.map x.val y.val p) :=
    RightFibration.fibration_of_kanComplex _
  exact (IsLocallySmall.hasSmallSpaceModel _ _).fiber (IsLocallySmall.hasSmallSpaceModel _ _) _

/-- The fibres of the restriction of a map to a subcomplex with the same mapping spaces are locally
small if the fibres of the map are. -/
theorem IsLocallySmall.fiber_of_isIso_map {j : A ⟶ E} {p : E ⟶ B} {q : A ⟶ B} (hq : j ≫ p = q)
    (hj : ∀ x y, IsIso (rightMappingSpace.map x y j)) (b : B _⦋0⦌)
    [IsLocallySmall.{w} (SSet.fiber p b : SSet.{u})] :
    IsLocallySmall.{w} (SSet.fiber q b : SSet.{u}) where
  hasSmallSpaceModel x y := by
    have := rightMappingSpace.isIso_map_fiber_map hq hj x y
    rw [hasSmallSpaceModel_iff_of_iso (asIso (rightMappingSpace.map x y (fiber.map j hq b)))]
    exact hasSmallSpaceModel _ _

end SSet
