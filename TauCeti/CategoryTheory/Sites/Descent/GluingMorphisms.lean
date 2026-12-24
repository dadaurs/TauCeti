/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Gluing morphisms along a family

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor which satisfies descent of morphisms
relative to a family `f i : X i ⟶ S`, and let `M` and `N` be objects of `F` over `S`. A morphism
`M ⟶ N` is the same as a family of morphisms `φ i : (f i)^* M ⟶ (f i)^* N` whose pullbacks to every
overlap agree. If the fibre products `X i ×[S] X j` exist, it is enough to compare the pullbacks
there. This is the version for families of
`CategoryTheory.Pseudofunctor.IsPrestackFor.existsUnique_map_eq`, which is about sieves.

## Main results

* `CategoryTheory.Pseudofunctor.IsPrestackFor.existsUnique_map_eq_ofArrows`: gluing of morphisms
  whose pullbacks agree on every object `Y` with morphisms to `X i` and `X j` that have the same
  composite to `S`.
* `CategoryTheory.Pseudofunctor.IsPrestackFor.existsUnique_map_eq_ofArrows_pullback`: gluing of
  morphisms that agree on the fibre products.

## References

* The Stacks Project, Chapter 8, *Stacks*, Section 8.4, *Stacks*.
-/

public section

universe t v' v u' u

namespace CategoryTheory.Pseudofunctor.IsPrestackFor

open Opposite Bicategory Limits LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {ι : Type t}
  {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} {M N : F.obj (.mk (op S))}

/-- **Gluing of morphisms.** Let `F` satisfy descent of morphisms relative to a family
`f i : X i ⟶ S`. Morphisms `φ i : (f i)^* M ⟶ (f i)^* N` whose pullbacks agree on every object
`Y` with morphisms to `X i` and `X j` that have the same composite to `S` are the pullbacks of a
unique morphism `M ⟶ N`. -/
theorem existsUnique_map_eq_ofArrows (h : F.IsPrestackFor (.ofArrows X f))
    (φ : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ⟶ (F.map (f i).op.toLoc).toFunctor.obj N)
    (hφ : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q)
      (hb : b ≫ f j = q), pullHom (φ i) a q q ha ha = pullHom (φ j) b q q hb hb) :
    ∃! ψ : M ⟶ N, ∀ i, (F.map (f i).op.toLoc).toFunctor.map ψ = φ i := by
  obtain ⟨hF⟩ := (F.isPrestackFor_ofArrows_iff f).1 h
  let Φ := DescentData.subtypeCompatibleHomEquiv F f ⟨φ, fun i j Z a b _ ↦ by
    simpa using hφ Z.hom a.left b.left (Over.w a) (Over.w b)⟩
  refine ⟨hF.preimage Φ, fun i ↦ congr(($(hF.map_preimage Φ)).hom i), fun ψ hψ ↦ ?_⟩
  exact hF.map_injective (DescentData.hom_ext fun i ↦ (hψ i).trans
    congr(($(hF.map_preimage Φ)).hom i).symm)

/-- **Gluing of morphisms along fibre products.** Let `F` satisfy descent of morphisms relative to a
family `f i : X i ⟶ S` whose fibre products exist. Morphisms `φ i : (f i)^* M ⟶ (f i)^* N` whose
pullbacks to `X i ×[S] X j` agree are the pullbacks of a unique morphism `M ⟶ N`. -/
theorem existsUnique_map_eq_ofArrows_pullback [∀ i j, HasPullback (f i) (f j)]
    (h : F.IsPrestackFor (.ofArrows X f))
    (φ : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj M ⟶ (F.map (f i).op.toLoc).toFunctor.obj N)
    (hφ : ∀ i j, pullHom (φ i) (pullback.fst (f i) (f j)) (pullback.fst (f i) (f j) ≫ f i)
        (pullback.fst (f i) (f j) ≫ f i) =
      pullHom (φ j) (pullback.snd (f i) (f j)) (pullback.fst (f i) (f j) ≫ f i)
        (pullback.fst (f i) (f j) ≫ f i) pullback.condition.symm pullback.condition.symm) :
    ∃! ψ : M ⟶ N, ∀ i, (F.map (f i).op.toLoc).toFunctor.map ψ = φ i := by
  refine h.existsUnique_map_eq_ofArrows φ fun Y q i j a b ha hb ↦ ?_
  have hq : pullback.lift a b (ha.trans hb.symm) ≫ pullback.fst (f i) (f j) ≫ f i = q := by
    simp [ha]
  have := congr(pullHom $(hφ i j) (pullback.lift a b (ha.trans hb.symm)) q q hq hq)
  simpa only [pullHom_pullHom, limit.lift_π, PullbackCone.mk_π_app] using this

end CategoryTheory.Pseudofunctor.IsPrestackFor
