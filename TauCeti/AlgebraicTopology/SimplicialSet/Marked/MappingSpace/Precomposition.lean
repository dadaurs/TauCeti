/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Adjunction

/-!
# Precomposition on sharp mapping spaces

For marked simplicial sets, a map `i : X ⟶ Y` gives a restriction map
`Map♯(Y, Z) ⟶ Map♯(X, Z)`. Under the tensor adjunction, lifting against this
map amounts to extending marked maps on a product with a prescribed restriction.
To test lifting against every monomorphism it suffices to use subcomplex inclusions
in the parameter.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3.
* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.35.
-/

public section

open CategoryTheory MonoidalCategory MorphismProperty Simplicial

universe u

namespace TauCeti.MarkedSSet.mapSharp

variable {X Y Z : MarkedSSet.{u}} {K R : SSet.{u}}

/-- Restrict a family of maps of marked simplicial sets along `i`. -/
def precomp (i : X ⟶ Y) (Z : MarkedSSet.{u}) : (mapSharp Y).obj Z ⟶ (mapSharp X).obj Z where
  app n := ↾fun φ ↦ ULift.up (sharp.obj (SSet.stdSimplex.obj n.unop) ◁ i ≫ φ.down)
  naturality _ _ _ := by
    ext φ
    exact ULift.ext (hom_ext rfl)

@[simp]
lemma objEquiv_precomp {n : ℕ} (i : X ⟶ Y) (φ : ((mapSharp Y).obj Z) _⦋n⦌) :
    objEquiv ((precomp i Z).app _ φ) = sharp.obj Δ[n] ◁ i ≫ objEquiv φ := by
  rw [objEquiv_apply, objEquiv_apply]
  rfl

@[simp]
lemma precomp_id (X Z : MarkedSSet.{u}) : precomp (𝟙 X) Z = 𝟙 _ := by
  ext ⟨⟨n⟩⟩ φ
  apply objEquiv.injective
  simp

lemma precomp_comp (i : X ⟶ Y) (j : Y ⟶ Z) (W : MarkedSSet.{u}) :
    precomp (i ≫ j) W = precomp j W ≫ precomp i W := by
  ext ⟨⟨n⟩⟩ φ
  apply objEquiv.injective
  simp

@[reassoc]
lemma precomp_naturality (i : X ⟶ Y) {W : MarkedSSet.{u}} (f : Z ⟶ W) :
    precomp i Z ≫ (mapSharp X).map f = (mapSharp Y).map f ≫ precomp i W := by
  ext ⟨⟨n⟩⟩ φ
  apply objEquiv.injective
  simp

/-- Transposing a family intertwines restriction with precomposition on the tensor. -/
@[reassoc]
lemma homEquiv_precomp (i : X ⟶ Y) (f : sharp.obj K ⊗ Y ⟶ Z) :
    (adjunction Y).homEquiv K Z f ≫ precomp i Z =
      (adjunction X).homEquiv K Z (sharp.obj K ◁ i ≫ f) := by
  ext ⟨⟨n⟩⟩ : 1
  apply ConcreteCategory.hom_ext
  intro z
  apply objEquiv.injective
  rw [NatTrans.comp_app_apply, objEquiv_precomp, objEquiv_homEquiv, objEquiv_homEquiv,
    whisker_exchange_assoc]

/-- The inverse transpose of a restriction is obtained by restricting the family. -/
lemma homEquiv_symm_precomp (i : X ⟶ Y) (f : K ⟶ (mapSharp Y).obj Z) :
    ((adjunction X).homEquiv K Z).symm (f ≫ precomp i Z) =
      sharp.obj K ◁ i ≫ ((adjunction Y).homEquiv K Z).symm f := by
  apply ((adjunction X).homEquiv K Z).injective
  rw [Equiv.apply_symm_apply, ← homEquiv_precomp, Equiv.apply_symm_apply]

/-- Lifting against restriction is equivalent to extending a family with a given restriction. -/
lemma hasLiftingProperty_precomp_iff (j : K ⟶ R) (i : X ⟶ Y) (Z : MarkedSSet.{u}) :
    HasLiftingProperty j (precomp i Z) ↔
      ∀ (u : sharp.obj K ⊗ Y ⟶ Z) (v : sharp.obj R ⊗ X ⟶ Z),
        sharp.obj K ◁ i ≫ u = sharp.map j ▷ X ≫ v →
        ∃ t : sharp.obj R ⊗ Y ⟶ Z, sharp.map j ▷ Y ≫ t = u ∧ sharp.obj R ◁ i ≫ t = v := by
  constructor
  · intro h u v w
    have sq : CommSq ((adjunction Y).homEquiv K Z u) j (precomp i Z)
        ((adjunction X).homEquiv R Z v) := ⟨by
      rw [homEquiv_precomp, w]
      exact (adjunction X).homEquiv_naturality_left j v⟩
    refine ⟨((adjunction Y).homEquiv R Z).symm sq.lift, ?_, ?_⟩
    · have e := (adjunction Y).homEquiv_naturality_left_symm j sq.lift
      rw [sq.fac_left, Equiv.symm_apply_apply] at e
      exact e.symm
    · rw [← homEquiv_symm_precomp, sq.fac_right, Equiv.symm_apply_apply]
  · intro h
    refine ⟨fun {f g} sq ↦ ?_⟩
    have w := congrArg ((adjunction X).homEquiv K Z).symm sq.w
    rw [homEquiv_symm_precomp, Adjunction.homEquiv_naturality_left_symm] at w
    obtain ⟨t, ht, ht'⟩ := h _ _ w
    refine CommSq.HasLift.mk' ⟨(adjunction Y).homEquiv R Z t, ?_, ?_⟩
    · rw [← Adjunction.homEquiv_naturality_left]
      exact (congrArg ((adjunction Y).homEquiv K Z) ht).trans (Equiv.apply_symm_apply _ _)
    · rw [homEquiv_precomp, ht', Equiv.apply_symm_apply]

/-- Restriction on sharp mapping spaces lifts against all monomorphisms exactly when
the relative extension problem can be solved for every subcomplex of the parameter. -/
theorem rlp_monomorphisms_precomp_iff (i : X ⟶ Y) (Z : MarkedSSet.{u}) :
    (monomorphisms SSet.{u}).rlp (precomp i Z) ↔
      ∀ (R : SSet.{u}) (T : R.Subcomplex) (u : sharp.obj (T : SSet) ⊗ Y ⟶ Z)
        (v : sharp.obj R ⊗ X ⟶ Z), sharp.obj (T : SSet) ◁ i ≫ u = sharp.map T.ι ▷ X ≫ v →
          ∃ t : sharp.obj R ⊗ Y ⟶ Z, sharp.map T.ι ▷ Y ≫ t = u ∧ sharp.obj R ◁ i ≫ t = v := by
  constructor
  · exact fun h _ T ↦ (hasLiftingProperty_precomp_iff T.ι i Z).mp
      (h _ (monomorphisms.infer_property T.ι))
  · intro h K R j hj
    have : Mono j := hj
    have := (hasLiftingProperty_precomp_iff (SSet.Subcomplex.range j).ι i Z).mpr (h R _)
    rw [← SSet.Subcomplex.toRange_ι j]
    infer_instance

end TauCeti.MarkedSSet.mapSharp
