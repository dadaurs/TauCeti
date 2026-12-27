/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PostcompositionLift
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory
import TauCeti.AlgebraicTopology.SimplicialNerve.Prism
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract

/-!
# Lifts from equivalences of mapping spaces in the simplicial nerve

Let `C` be a simplicial category, `i : X ⟶ X'` and `F : Y ⟶ Z` morphisms of `C`, and suppose that
the restrictions `Hom(X', Y) ⟶ Hom(X, Y)` and `Hom(X', Z) ⟶ Hom(X, Z)` are Kan fibrations. If
postcomposition with `F` is a weak homotopy equivalence on the mapping spaces out of `X` and out of
`X'` in the simplicial nerve, then every commutative square `i ≫ g = f ≫ F` in `C` has a filler
`l : X' ⟶ Y` with `i ≫ l = f` and with `l ≫ F` homotopic to `g` relative to `X`.

Indeed the square gives two triangles in the simplicial nerve, which are faces of a `3`-simplex. It
gives a filler up to homotopy, which can be changed to a filler as above because of the fibrations.

## Main results

* `CategoryTheory.SimplicialNerve.exists_lift_of_isWeakHomotopyEquivalence_postcomp`.

## References

* J. Lurie, *Higher Topos Theory*, §1.1.5 and Proposition A.2.3.1.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite Simplicial SimplicialCategory

universe v u

namespace CategoryTheory.SimplicialNerve

open SSet

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- **Lifts relative to the source.** Let `i : X ⟶ X'` and `F : Y ⟶ Z` be morphisms of a
simplicial category such that restriction along `i` is a right fibration `Hom(X', Y) ⟶ Hom(X, Y)`
and a left and right fibration `Hom(X', Z) ⟶ Hom(X, Z)`. If postcomposition with `F` is a weak
homotopy equivalence on the mapping spaces out of `X` and `X'` in the simplicial nerve, then every
commutative square `i ≫ g = f ≫ F` has a filler `l` with `i ≫ l = f` and with an edge from `l ≫ F`
to `g` in `Hom(X', Z)` that is degenerate in `Hom(X, Z)`. -/
theorem exists_lift_of_isWeakHomotopyEquivalence_postcomp [(SimplicialNerve C).Quasicategory]
    {X X' Y Z : C} {i : X ⟶ X'} {F : Y ⟶ Z} [RightFibration (eHomWhiskerRight SSet i Y)]
    [LeftFibration (eHomWhiskerRight SSet i Z)] [RightFibration (eHomWhiskerRight SSet i Z)]
    (h : IsWeakHomotopyEquivalence
      (rightMappingSpace.postcomp ((vertexEquiv C).symm X) (edgeMk F)))
    (h' : IsWeakHomotopyEquivalence
      (rightMappingSpace.postcomp ((vertexEquiv C).symm X') (edgeMk F)))
    {f : X ⟶ Y} {g : X' ⟶ Z} (w : i ≫ g = f ≫ F) :
    ∃ (l : X' ⟶ Y) (k : Edge (homEquiv' X' Z (l ≫ F)) (homEquiv' X' Z g)), i ≫ l = f ∧
      (eHomWhiskerRight SSet i Z).app _ k.edge = (sHom X Z).σ 0 (homEquiv' X Z (f ≫ F)) := by
  let σ : (SimplicialNerve C) _⦋2⦌ := (fromNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f F)
  let τ : (SimplicialNerve C) _⦋2⦌ := (fromNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ i g)
  have hσ₀ : (SimplicialNerve C).δ 0 σ = (edgeMk F).edge :=
    (δ_naturality_apply (fromNerve C) 0 _).symm.trans
      ((congrArg ((fromNerve C).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq f F)).trans (edgeMk_edge _).symm)
  have hσ₁ : (SimplicialNerve C).δ 1 σ = (edgeMk (f ≫ F)).edge :=
    (δ_naturality_apply (fromNerve C) 1 _).symm.trans
      ((congrArg ((fromNerve C).app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq f F)).trans (edgeMk_edge _).symm)
  have hτ₀ : (SimplicialNerve C).δ 0 τ = (edgeMk g).edge :=
    (δ_naturality_apply (fromNerve C) 0 _).symm.trans
      ((congrArg ((fromNerve C).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq i g)).trans (edgeMk_edge _).symm)
  have hτ₁ : (SimplicialNerve C).δ 1 τ = (edgeMk (i ≫ g)).edge :=
    (δ_naturality_apply (fromNerve C) 1 _).symm.trans
      ((congrArg ((fromNerve C).app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq i g)).trans (edgeMk_edge _).symm)
  obtain ⟨r, hr₁, hr₂⟩ := rightMappingSpace.exists_simplex_of_isWeakHomotopyEquivalence_postcomp
    (edgeMk F) σ τ hσ₀ (by rw [hσ₁, hτ₁, w]) (by rw [hσ₁]; exact (edgeMk (f ≫ F)).src_eq)
    (by rw [hτ₀]; exact (edgeMk g).src_eq) h h'
  obtain ⟨f', p, q, s, t, hp₁, hp₀, hq₁, hq₀, hs₂, hs₀, ht₂, ht₀, hst⟩ :=
    exists_homotopies_of_prism r hr₁ hr₂
  have whiskerRight_app {x y z : C} (p : x ⟶ y) (q : y ⟶ z) :
      (eHomWhiskerRight SSet p z).app _ (homEquiv' y z q) = homEquiv' x z (p ≫ q) := by
    rw [homEquiv'_comp]
    rfl
  have whiskerLeft_app {x y z : C} (p : x ⟶ y) (q : y ⟶ z) :
      (eHomWhiskerLeft SSet x q).app _ (homEquiv' x y p) = homEquiv' x z (p ≫ q) := by
    rw [homEquiv'_comp]
    rfl
  let ρ := eHomWhiskerRight SSet i Z
  -- Lift the two homotopies to homotopies between `g` and `f' ≫ F`.
  let e₀ := Edge.id (homEquiv' X' Z g)
  have he₀ : ρ.app _ e₀.edge = (sHom X Z).σ 0 (homEquiv' X Z (i ≫ g)) := by
    rw [← whiskerRight_app]
    exact σ_naturality_apply ρ 0 _
  obtain ⟨d, c, hc⟩ := InnerFibration.exists_compStruct ρ t e₀ ⟨q, hq₁, hq₀⟩
    (ht₂.trans he₀.symm) ht₀
  obtain ⟨k, c', hc'⟩ := Edge.exists_compStruct_of_exists_lift_horn_zero ρ s e₀ d
    (hs₂.trans (by rw [he₀, w])) (by rw [hst, ← hc, ← c.d₁]; exact (δ_naturality_apply ρ 1 _).symm)
    fun σ₀ _ hσ₀ ↦ by
      have : HasLiftingProperty (SSet.horn.{v} 2 0).ι ρ :=
        (leftFibration_iff_hasLiftingProperty ρ).1 inferInstance 0 (by simp)
      have sq' : CommSq σ₀ (SSet.horn.{v} 2 0).ι ρ (SSet.yonedaEquiv.symm s) := ⟨hσ₀⟩
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  have hk : ρ.app _ k.edge = (eHomWhiskerLeft SSet X F).app _ p := by
    rw [← hs₀, ← hc', ← c'.d₀]
    exact δ_naturality_apply ρ 0 _
  -- Lift the homotopy `p` to a homotopy from `l` to `f'`.
  obtain ⟨m, hm, hm'⟩ := RightFibration.exists_lift_last (eHomWhiskerRight SSet i Y) (n := 1) p
    (homEquiv' X' Y f') (.trans (congrArg (fun φ ↦ (sHom X Y).map (Quiver.Hom.op φ) p)
      (by ext i; fin_cases i; rfl)) (hp₀.trans (whiskerRight_app i f').symm))
  let l := (homEquiv' X' Y).symm ((sHom X' Y).δ 1 m)
  have hl : (sHom X' Y).δ 1 m = homEquiv' X' Y l := ((homEquiv' X' Y).apply_symm_apply _).symm
  have hil : i ≫ l = f := (homEquiv' _ _).injective (by
    rw [← whiskerRight_app, ← hl, ← hp₁, ← hm]
    exact δ_naturality_apply (eHomWhiskerRight SSet i Y) 1 m)
  have hm₀ : (sHom X' Y).δ 0 m = homEquiv' X' Y f' := .trans
    (congrArg (fun φ ↦ (sHom X' Y).map (Quiver.Hom.op φ) m) (by ext i; fin_cases i; rfl)) hm'
  let n : Edge (homEquiv' X' Z (l ≫ F)) (homEquiv' X' Z (f' ≫ F)) :=
    Edge.mk ((eHomWhiskerLeft SSet X' F).app _ m)
      ((δ_naturality_apply (eHomWhiskerLeft SSet X' F) 1 m).symm.trans
        ((congrArg _ hl).trans (whiskerLeft_app l F)))
      ((δ_naturality_apply (eHomWhiskerLeft SSet X' F) 0 m).symm.trans
        ((congrArg _ hm₀).trans (whiskerLeft_app f' F)))
  have hn : ρ.app _ n.edge = ρ.app _ k.edge := by
    rw [hk, ← hm]
    exact congrArg (fun φ ↦ φ.app (op ⦋1⦌) m) (eHom_whisker_exchange SSet i F)
  have : HasLiftingProperty (SSet.horn.{v} 2 2).ι ρ :=
    (rightFibration_iff_hasLiftingProperty ρ).1 inferInstance 2 (by simp)
  obtain ⟨e, he⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₂₂ ρ n k (Edge.id _) hn
    (σ_naturality_apply ρ 0 _)
  exact ⟨l, e, hil, he.trans (by rw [whiskerRight_app, ← Category.assoc, hil])⟩

end CategoryTheory.SimplicialNerve
