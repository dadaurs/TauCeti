/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Nerves of the shapes of pushouts and coproducts

The nerve of the shape of spans is the horn `Λ[2, 0]`, and the nerve of a discrete category is a
coproduct of points. We state this for arbitrary models of these categories.

## Main results

* `CategoryTheory.nerve.isIso_of_horn₂₀`: maps from `Λ[2, 0]` to the nerve of a shape of spans.
* `CategoryTheory.nerve.isIso_of_sigma`: maps from a coproduct of points to the nerve of a discrete
  category.
-/

public section

open CategoryTheory Limits Opposite Simplicial SSet

universe v u

namespace CategoryTheory.nerve

variable {W : Type u} [Category.{v} W]

/-- Let `H : W ⥤ Fin 3` be a faithful functor, injective on objects, such that no morphism of `W`
lies over a morphism from `1` to `2`. A map from the horn `Λ[2, 0]` to the nerve of `W` which is
compatible with the maps to `Δ[2]` is an isomorphism. -/
theorem isIso_of_horn₂₀ (H : W ⥤ Fin 3) [H.Faithful] (hH : Function.Injective H.obj)
    (hW : ∀ {x y : W} (_ : x ⟶ y), H.obj x = 1 → H.obj y = 2 → False)
    {ρ : (Λ[2, 0] : SSet.{max v u}) ⟶ nerve W}
    (h₁ : horn₂₀.ι₀₁ ≫ ρ ≫ toStdSimplex H = horn₂₀.ι₀₁ ≫ Λ[2, 0].ι)
    (h₂ : horn₂₀.ι₀₂ ≫ ρ ≫ toStdSimplex H = horn₂₀.ι₀₂ ≫ Λ[2, 0].ι) : IsIso ρ := by
  have h : ρ ≫ toStdSimplex H = Λ[2, 0].ι := horn₂₀.isPushout.hom_ext h₁ h₂
  have hinj (m) : Function.Injective
      ((toStdSimplex H : nerve W ⟶ (Δ[2] : SSet.{max v u})).app m) := by
    intro s t h
    induction m using Opposite.rec with | op m
    induction m using SimplexCategory.rec with | _ m
    refine Functor.ext (F := s) (G := t) (fun i ↦ hH ?_) fun _ _ _ ↦
      H.map_injective (Subsingleton.elim _ _)
    exact ((toStdSimplex_app_apply _ s i).symm.trans (DFunLike.congr_fun h i)).trans
      (toStdSimplex_app_apply _ t i)
  have h' (m) (x) : (toStdSimplex H).app m (ρ.app m x) = x.val :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h m) x
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun m ↦ (isIso_iff_bijective _).2 ⟨fun x y hxy ↦ Subtype.ext ?_, fun s ↦ ?_⟩
  · exact (h' m x).symm.trans ((congrArg _ hxy).trans (h' m y))
  · induction m using Opposite.rec with | op m
    induction m using SimplexCategory.rec with | _ m
    refine ⟨⟨(toStdSimplex H).app _ s, (mem_horn_iff _ _).2 fun hu ↦ ?_⟩, hinj _ (h' _ _)⟩
    have hs (k : Fin 3) (hk : k ≠ 0) : ∃ i : Fin (m + 1), H.obj (s.obj i) = k := by
      have := hu ▸ Set.mem_univ k
      obtain ⟨i, hi⟩ := this.resolve_right (by simpa using hk)
      exact ⟨i, (toStdSimplex_app_apply H s i).symm.trans hi⟩
    obtain ⟨i, hi⟩ := hs 1 (by decide)
    obtain ⟨j, hj⟩ := hs 2 (by decide)
    obtain hij | hij := le_total i j
    · exact hW (s.map (homOfLE hij)) hi hj
    · have := leOfHom (H.map (s.map (homOfLE hij)))
      rw [hi, hj] at this
      exact absurd this (by decide)

/-- A map from a coproduct of points to the nerve of a discrete category is an isomorphism if it
is bijective on objects. -/
theorem isIso_of_sigma [IsDiscrete W] {I : Type (max u v)} (b : I ≃ W)
    {ρ : (∐ fun _ : I ↦ (Δ[0] : SSet.{max u v})) ⟶ nerve W}
    (hρ : ∀ i, Sigma.ι _ i ≫ ρ = const (nerveEquiv.symm (b i))) : IsIso ρ := by
  have hρ' (m) (i : I) (x) : ρ.app m ((Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{max u v})) i).app m x) =
      (const (nerveEquiv.symm (b i)) : Δ[0] ⟶ nerve W).app m x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hρ i) m) x
  have hs (m) (x : (∐ fun _ : I ↦ (Δ[0] : SSet.{max u v})).obj m) :
      ∃ i y, (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{max u v})) i).app m y = x := by
    obtain ⟨⟨i⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj m)
        (coproductIsCoproduct fun _ : I ↦ (Δ[0] : SSet.{max u v}))) x
    exact ⟨i, y, hy⟩
  have hobj (m : ℕ) (i : I) (x : (Δ[0] : SSet.{max u v}) _⦋m⦌) (k : Fin (m + 1)) :
      ((const (nerveEquiv.symm (b i)) : Δ[0] ⟶ nerve W).app _ x).obj k = b i := rfl
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨m⟩⟩
  refine (isIso_iff_bijective _).2 ⟨fun x y hxy ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨i, x, rfl⟩ := hs _ x
    obtain ⟨j, y, rfl⟩ := hs _ y
    obtain rfl : i = j := b.injective <| (hobj m i x 0).symm.trans <|
      (congrArg (fun s : ComposableArrows W m ↦ s.obj 0)
        ((hρ' _ i x).symm.trans (hxy.trans (hρ' _ j y)))).trans (hobj m j y 0)
    exact congrArg _ (SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))
  · let s' : ComposableArrows W m := s
    obtain ⟨i, hi⟩ := b.surjective (s'.obj 0)
    let x : (Δ[0] : SSet.{max u v}) _⦋m⦌ := SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from _)
    refine ⟨_, (hρ' _ i x).trans ?_⟩
    exact Functor.ext (G := s') (fun k ↦ (hobj m i x k).trans
      (hi.trans (IsDiscrete.eq_of_hom (s'.map (homOfLE (Fin.zero_le k))))))
      fun _ _ _ ↦ Subsingleton.elim _ _

end CategoryTheory.nerve
