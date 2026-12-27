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
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory
import TauCeti.AlgebraicTopology.SimplicialNerve.Prism
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract

/-!
# Strict lifts from equivalences of mapping spaces in the simplicial nerve

Let `C` be a simplicial category, `i : X ⟶ X'` and `F : Y ⟶ Z` morphisms of `C`, and suppose that
the restriction `Hom(X', Z) ⟶ Hom(X, Z)` and the map from `Hom(X', Y)` to the fibre product of
`Hom(X, Y)` and `Hom(X', Z)` over `Hom(X, Z)` are Kan fibrations. If postcomposition with `F` is a
weak homotopy equivalence on the mapping spaces out of `X` and out of `X'` in the simplicial nerve,
then every commutative square `i ≫ g = f ≫ F` in `C` has a diagonal filler.

Indeed the square gives two triangles in the simplicial nerve, which are faces of a `3`-simplex. It
gives a filler up to homotopy, which can be changed to a strict filler because of the fibrations.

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

/-- **Strict lifts.** Let `i : X ⟶ X'` and `F : Y ⟶ Z` be morphisms of a simplicial category such
that restriction along `i` is a left fibration `Hom(X', Z) ⟶ Hom(X, Z)`, and such that
the map from `Hom(X', Y)` to the fibre product of `Hom(X, Y)` and `Hom(X', Z)` over `Hom(X, Z)` is a
right fibration. If postcomposition with `F` is a weak homotopy equivalence on the mapping spaces out
of `X` and `X'` in the simplicial nerve, then `F` has the right lifting property with respect to
`i`. -/
theorem exists_lift_of_isWeakHomotopyEquivalence_postcomp [(SimplicialNerve C).Quasicategory]
    {X X' Y Z : C} {i : X ⟶ X'} {F : Y ⟶ Z} [LeftFibration (eHomWhiskerRight SSet i Z)]
    {P : SSet.{v}} {a : P ⟶ (X ⟶[SSet] Y)} {b : P ⟶ (X' ⟶[SSet] Z)}
    (sq : IsPullback a b (eHomWhiskerLeft SSet X F) (eHomWhiskerRight SSet i Z))
    (θ : (X' ⟶[SSet] Y) ⟶ P) [RightFibration θ] (hθ : θ ≫ a = eHomWhiskerRight SSet i Y)
    (hθ' : θ ≫ b = eHomWhiskerLeft SSet X' F)
    (h : IsWeakHomotopyEquivalence
      (rightMappingSpace.postcomp ((vertexEquiv C).symm X) (edgeMk F)))
    (h' : IsWeakHomotopyEquivalence
      (rightMappingSpace.postcomp ((vertexEquiv C).symm X') (edgeMk F)))
    {f : X ⟶ Y} {g : X' ⟶ Z} (w : i ≫ g = f ≫ F) :
    ∃ l : X' ⟶ Y, i ≫ l = f ∧ l ≫ F = g := by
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
  obtain ⟨d, c, hc⟩ := InnerFibration.exists_compStruct ρ t e₀ ⟨q, hq₁, hq₀⟩ (ht₂.trans he₀.symm) ht₀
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
  -- The homotopies `p` and `k` give an edge of the fibre product.
  obtain ⟨e, he, he'⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj (op ⦋1⦌))) p k.edge
    hk.symm
  have he₁ : P.δ 0 e = θ.app _ (homEquiv' X' Y f') := by
    refine Types.ext_of_isPullback (sq.map ((evaluation _ _).obj (op ⦋0⦌))) ?_ ?_
    · refine (δ_naturality_apply a 0 _).trans ((congrArg _ he).trans (hp₀.trans ?_))
      rw [← whiskerRight_app, ← hθ]
      rfl
    · refine (δ_naturality_apply b 0 _).trans ((congrArg _ he').trans (k.tgt_eq.trans ?_))
      rw [← whiskerLeft_app, ← hθ']
      rfl
  obtain ⟨l, hl, -⟩ := RightFibration.exists_lift_last θ (n := 1) e (homEquiv' X' Y f') (.trans
    (congrArg (fun φ ↦ P.map (Quiver.Hom.op φ) e) (by ext i; fin_cases i; rfl)) he₁)
  refine ⟨(homEquiv' X' Y).symm ((sHom X' Y).δ 1 l), (homEquiv' _ _).injective ?_,
    (homEquiv' _ _).injective ?_⟩
  · rw [← whiskerRight_app, Equiv.apply_symm_apply, ← hp₁, ← hθ]
    refine (δ_naturality_apply (θ ≫ a) 1 l).trans (congrArg _ ?_)
    exact (congrArg (a.app _) hl).trans he
  · rw [← whiskerLeft_app, Equiv.apply_symm_apply, ← k.src_eq, ← hθ']
    refine (δ_naturality_apply (θ ≫ b) 1 l).trans (congrArg _ ?_)
    exact (congrArg (b.app _) hl).trans he'

end CategoryTheory.SimplicialNerve
