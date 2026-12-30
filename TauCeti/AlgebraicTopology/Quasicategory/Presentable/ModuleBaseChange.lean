/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.BaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.SmallFamily

/-!
# Base change of modules preserves compact objects

Let `κ` be an uncountable regular cardinal and let `C` be a `κ`-presentably symmetric monoidal
quasicategory. We show that the base change functor `Mod_A(C) ⟶ Mod_B(C)` along a map `A ⟶ B` of
commutative algebras of `C` preserves small colimits and `κ`-compact objects.

## Main results

* `SSet.IsCardinalPresentablyMonoidal.preservesColimitsOfShapes_transport`
* `SSet.IsCardinalPresentablyMonoidal.isCardinalCompact_transport`

## References

* J. Lurie, *Higher Algebra*, §4.5.3.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
-/

public section

universe w v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  SSet.InfinityOperad

namespace SSet.IsCardinalPresentablyMonoidal

variable {X : SSet.{max (w + 1) v}} {κ : Cardinal.{w}}
  {q : X ⟶ nerve FinPointed.{max (w + 1) v}} (hq : IsCardinalPresentablyMonoidal κ q)
  {A B : (commAlgebras q : SSet) _⦋0⦌}
  {e : Edge (X := (commAlgebras q : SSet) ⊗ nerve FinPointed.{max (w + 1) v})
    (modules.vertexOver A (FinPointed.mk 1).vertex) (modules.vertexOver B (FinPointed.mk 1).vertex)}
  (T : CoCartesianTransport (modules.π q) e)
  (he : (snd _ _ : (commAlgebras q : SSet) ⊗ nerve FinPointed.{max (w + 1) v} ⟶ _).app _ e.edge =
    (Edge.id (FinPointed.mk 1).vertex).edge)

include hq he

/-- **Base change preserves small colimits.** -/
theorem preservesColimitsOfShapes_transport :
    PreservesColimitsOfShapes smallShape.{w, max (w + 1) v} T.functor := by
  have := hq.symmetricMonoidal
  have : HasColimitsOfSize.{w, max (w + 1) v} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    hq.hasColimitsOfSize
  exact modules.preservesColimitsOfShapes_transport T he
    hq.preservesTensorColimits.simplicialShape_of_small
    HasColimitsOfSize.hasColimitsOfShapes_simplicialShape.{w, max (w + 1) v}
    (hasColimitsOfShapes_smallShape_iff.2 hq.hasColimitsOfSize) hq.preservesTensorColimits

/-- **Base change preserves compact modules.** -/
theorem isCardinalCompact_transport (hκ' : Cardinal.aleph0 < κ)
    [Quasicategory (fiber (modulesOver.π A) (FinPointed.mk 1).vertex : SSet)]
    [Quasicategory (fiber (modulesOver.π B) (FinPointed.mk 1).vertex : SSet)]
    {x : (fiber (modulesOver.π A) (FinPointed.mk 1).vertex : SSet) _⦋0⦌}
    (hx : IsCardinalCompact x κ) : IsCardinalCompact
      (((modules.fiberIsoOver A _).hom ≫ T.functor ≫ (modules.fiberIsoOver B _).inv).app _ x)
        κ := by
  have := hq.symmetricMonoidal
  have hc : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := hc.toInnerFibration
  have : HasColimitsOfSize.{w, max (w + 1) v} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    hq.hasColimitsOfSize
  have hr := hq.preservesTensorColimits.hasFiberwiseRealizations_of_small.{w, max (w + 1) v}
  let D : SSet.{max (w + 1) v} := fiber (modulesOver.π A) (FinPointed.mk 1).vertex
  let D' : SSet.{max (w + 1) v} := fiber (modulesOver.π B) (FinPointed.mk 1).vertex
  have hκ : κ.IsRegular :=
    have := hq.isCardinalAccessible
    IsCardinalAccessible.isRegular (fiber q (FinPointed.mk 1).vertex : SSet)
  have : Fact κ.IsRegular := ⟨hκ⟩
  obtain ⟨F, F', ⟨adj⟩, ⟨adj'⟩, hF⟩ := modules.exists_adjunction_transport T he hr
  obtain ⟨-, -, -, h₃⟩ := hq.isCardinalAccessible_modulesOver hκ' A adj
  obtain ⟨hD', -, h₂, -⟩ := hq.isCardinalAccessible_modulesOver hκ' B adj'
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, max (w + 1) v} D' κ
  let H : D ⟶ D' := (modules.fiberIsoOver A _).hom ≫ T.functor ≫ (modules.fiberIsoOver B _).inv
  have hH : PreservesColimitsOfSize.{w, max (w + 1) v} H := by
    refine (preservesColimitsOfShapes_smallShape_iff _).1 fun i φ hφ ↦ ?_
    have h := (isColimitCocone_comp_iff_of_isIso φ (modules.fiberIsoOver A _).hom).2 hφ
    refine (congrArg IsColimitCocone ?_).mp ((isColimitCocone_comp_iff_of_isIso _
      (modules.fiberIsoOver B _).inv).2 (hq.preservesColimitsOfShapes_transport T he i _ h))
    simp only [H, Category.assoc]
  have hFH : EquivalentFunctors (F.hom ≫ H) F'.hom := by
    refine .trans (.of_eq ?_) ((hF.comp_right (modules.fiberIsoOver B _).inv).trans (.of_eq ?_))
    · simp only [H, Category.assoc]
    · rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine h₃ (fun x ↦ IsCardinalCompact (H.app _ x) κ) (fun c hc ↦ ?_) (fun x y hxy h ↦ ?_)
    (fun K hK p c hp hc ↦ ?_) x hx
  · exact hFH.symm.prop_app (x := c) isClosedUnderEquivalences_isCardinalCompact' (h₂ _ hc)
  · obtain ⟨e, he⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 hxy
    exact (he.map H).isCardinalCompact_iff.2 h
  · have := small_of_hasCardinalLT.{w, max (w + 1) v} hK
    have h := IsCardinalCompact.of_isColimit (κ := κ) hK (d := p ≫ H) hp
      (PreservesColimitsOfSize.isColimit_map_of_small.{w, max (w + 1) v} H
        (Category.id_comp _) hc)
    rwa [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply] at h

end SSet.IsCardinalPresentablyMonoidal
