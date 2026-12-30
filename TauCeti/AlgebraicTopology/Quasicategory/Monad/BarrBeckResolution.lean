/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Resolution

/-!
# Resolutions by free objects for monadic adjunctions

Let `F ⊣ G` be an adjunction of quasicategories, with `F : C ⟶ D`, such that `G` satisfies the
conditions of the Barr–Beck–Lurie theorem. Then every object of `D` is the colimit of a `G`-split
simplicial object whose terms are of the form `F c`. This is the bar resolution of an algebra over
the monad `F ≫ G`, transported along the equivalence of `D` with the algebras over this monad.

## Main results

* `CategoryTheory.Bicategory.Adjunction.exists_isColimitCocone_of_isBarrBeck`: the resolution.

## References

* J. Lurie, *Higher Algebra*, Proposition 4.7.3.14.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory MonoidalClosed SSet SSet.QCat
  SSet.HomotopyCategory

namespace CategoryTheory.Bicategory.Adjunction

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A categorical equivalence reflects the relation of being equivalent. -/
private lemma exists_isEquivalence_of_map {X Y : QCat.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) {x y : X.obj _⦋0⦌}
    (h : ∃ e : Edge (f.hom.app _ x) (f.hom.app _ y), e.IsEquivalence) :
    ∃ e : Edge x y, e.IsEquivalence := by
  have := hf.isEquivalence_mapHomotopyCategory
  obtain ⟨i⟩ := nonempty_iso_mk_iff.2 h
  exact nonempty_iso_mk_iff.1 ⟨(SSet.mapHomotopyCategory f.hom).preimageIso i⟩

/-- **The bar resolution.** Let `F ⊣ G` be an adjunction of quasicategories such that `G` satisfies
the conditions of the Barr–Beck–Lurie theorem. Every object `d` of `D` is the colimit of a `G`-split
simplicial object of `D` whose terms are equivalent to the objects `F (G F)ⁿ G d`. -/
theorem exists_isColimitCocone_of_isBarrBeck (adj : Bicategory.Adjunction F G)
    (hG : IsBarrBeck G.hom) (d : D.obj _⦋0⦌) :
    ∃ ψ : join simplicialShape.{u} Δ[0] ⟶ D.obj, IsColimitCocone ψ ∧
      IsSplitSimplicialObject ((join.inl _ _ ≫ ψ) ≫ G.hom) ∧
      (∃ e : Edge (SSet.yonedaEquiv (join.inr _ _ ≫ ψ)) d, e.IsEquivalence) ∧
      ∀ k : simplicialShape.{u} _⦋0⦌, ∃ (n : ℕ)
        (e : Edge (F.hom.app _ (((F.hom ≫ G.hom).app (op ⦋0⦌))^[n] (G.hom.app _ d)))
          ((join.inl _ _ ≫ ψ).app _ k)), e.IsEquivalence := by
  obtain ⟨T, K, hT, hK, hfree, h⟩ := adj.exists_coherentMonad_isCategoricalEquivalence_iff
  have hKe := h.2 hG
  obtain ⟨φ, hφ, hy, hφk, S, hS⟩ :=
    CoherentMonad.algebras.exists_isColimitCocone_free (K.hom.app _ d)
  -- Lift the resolution of `K d` to `D`.
  obtain ⟨L', e, he⟩ := (hKe.ihom_map simplicialShape.{u}).exists_isEquivalence
    ((ihomObj₀Equiv _ _).symm (join.inl _ _ ≫ φ))
  obtain ⟨L, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective L'
  have hL : ((ihom simplicialShape.{u}).map K.hom).app _ ((ihomObj₀Equiv _ _).symm L) =
      (ihomObj₀Equiv _ _).symm (L ≫ K.hom) := by
    rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply]
  let e₁ := e.ofEq hL rfl
  have he₁ : e₁.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 he
  obtain ⟨e', he'⟩ := nonempty_iso_mk_iff.1 ⟨(nonempty_iso_mk_iff.2
    ⟨_, he₁.map ((ihom _).map T.forget)⟩).some.symm⟩
  have hs : IsSplitSimplicialObject (L ≫ G.hom) := by
    refine IsSplitSimplicialObject.of_isEquivalence (p := join.inl _ _ ≫ φ ≫ T.forget)
      ((isSplitSimplicialObject_iff _).2 ⟨S, hS.symm⟩) (e'.ofEq ?_ ?_)
      ((Edge.isEquivalence_ofEq_iff _ _).2 he')
    · rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, Category.assoc]
    · rw [Equiv.eq_symm_apply, ihomObj₀Equiv_ihom_map_app, Equiv.apply_symm_apply, Category.assoc,
        hK]
  obtain ⟨ψ, rfl, hψ⟩ := hG.exists_isColimitCocone L hs
  have hψK : IsColimitCocone (ψ ≫ K.hom) :=
    CoherentMonad.algebras.isColimitCocone_of_isSplitSimplicialObject
      (by rwa [Category.assoc, hK, ← Category.assoc])
      (by rw [Category.assoc, hK]; exact hG.isColimitCocone_comp ψ hs hψ)
  refine ⟨ψ, hψ, hs, exists_isEquivalence_of_map hKe ?_, fun k ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hψK.exists_isEquivalence hφ (a := e₁.ofEq (by rw [Category.assoc]) rfl)
      ((Edge.isEquivalence_ofEq_iff _ _).2 he₁)
    refine ⟨(b.map (evalAt (SSet.yonedaEquiv (join.inr _ _)) _)).ofEq ?_ ?_,
      (Edge.isEquivalence_ofEq_iff _ _).2 (hb.map _)⟩
    · rw [evalAt_app_ihomObj₀Equiv_symm, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
        Category.assoc]
    · rw [evalAt_app_ihomObj₀Equiv_symm, ← SSet.yonedaEquiv_comp, hy,
        Equiv.apply_symm_apply]
  · obtain ⟨n, hx⟩ := hφk k
    have hn : (T.pow n).app _ (T.forget.app _ (K.hom.app _ d)) =
        ((F.hom ≫ G.hom).app (op ⦋0⦌))^[n] (G.hom.app _ d) := by
      rw [← hT, ← hK, NatTrans.comp_app_apply]
      exact T.pow_app_eq_iterate n _
    rw [hn] at hx
    refine ⟨n, exists_isEquivalence_of_map hKe (nonempty_iso_mk_iff.1 ⟨?_⟩)⟩
    refine (nonempty_iso_mk_iff.2 (hfree _)).some.symm ≪≫ (nonempty_iso_mk_iff.2
      ⟨((e₁.map (evalAt k _)).ofEq ?_ ?_),
        (Edge.isEquivalence_ofEq_iff _ _).2 (he₁.map _)⟩).some.symm
    · rw [evalAt_app_ihomObj₀Equiv_symm, NatTrans.comp_app_apply]
    · rw [evalAt_app_ihomObj₀Equiv_symm, NatTrans.comp_app_apply, hx]

end CategoryTheory.Bicategory.Adjunction
