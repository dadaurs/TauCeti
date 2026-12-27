/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Determined
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Accessible
import TauCeti.AlgebraicTopology.Quasicategory.Product
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.SmallInner

/-!
# Functors with values in a presentable quasicategory

We prove that every `κ`-presentable quasicategory is equivalent to a localization of the presheaves
of spaces on a small quasicategory, at a class of maps between `κ`-compact presheaves
(`SSet.QCat.cardinalPresentableObjects.exists_presheaves_localization`). We deduce that the
functors from a small simplicial set `K` to a presentable quasicategory `D` form a presentable
quasicategory (`SSet.isPresentable_ihom`): one may assume that `K` is a quasicategory; for presheaves of spaces on `L` the quasicategory
`Fun(K, D)` consists of the presheaves of spaces on `L × Kᵒᵖ`, and a localization of `D` induces a
localization of `Fun(K, D)`.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 5.5.1.1 and Proposition 5.5.3.6.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

universe w

namespace SSet

open QCat

/-- **Presentable quasicategories are localizations of presheaves of spaces.** A `κ`-presentable
quasicategory `D` is equivalent to the quasicategory of presheaves of spaces on a small
quasicategory `L` which are local for a class `W` of maps between `κ`-compact presheaves. -/
theorem cardinalPresentableObjects.exists_presheaves_localization {κ : Cardinal.{w}}
    {D : QCat.{w + 1}} (hD : cardinalPresentableObjects.{w, w + 1} κ D) :
    ∃ (L : SSet.{w + 1}) (_ : Quasicategory L) (_ : Small.{w} (Σ n : ℕ, L _⦋n⦌))
      (W : Set ((presheaves L) _⦋1⦌)), HasCompactEndpoints W κ ∧
        ∃ F : locals (C := ⟨presheaves L, inferInstance⟩) W ⟶ D, IsCategoricalEquivalence F := by
  have := hD.1
  obtain ⟨L, _, _, W, hW, hW', f, hf⟩ :=
    hD.isRexObject_compactPart.exists_isCategoricalEquivalence_compactPart_locals
      (IsCardinalAccessible.isRegular D.obj)
  have := hW'.1
  obtain ⟨F, hF, -⟩ := exists_isCategoricalEquivalence_of_compactPart hf
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence F).1 hF
  exact ⟨L, inferInstance, inferInstance, W, hW, e.inv,
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩⟩

/-- Functors from `K` to presheaves of spaces on `L` are presheaves of spaces on `L × Kᵒᵖ`. -/
private noncomputable def presheavesIhomIso (L K : SSet.{w + 1}) :
    presheaves (L ⊗ K.op) ≅ (ihom K).obj (presheaves L) :=
  (MonoidalClosed.internalHom.mapIso
    (whiskerLeftIso L.op (opEquivalence.unitIso.app K)).op).app smallSpaces.{w} ≪≫
  (Adjunction.rightAdjointUniq (ihom.adjunction (L.op ⊗ K))
    (((ihom.adjunction K).comp (ihom.adjunction L.op)).ofNatIsoLeft
      (tensorLeftTensor L.op K).symm)).app smallSpaces.{w}

private lemma small_sigma_tensor_op (K L : SSet.{w + 1}) [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [Small.{w} (Σ n : ℕ, L _⦋n⦌)] :
    Small.{w} (Σ n : ℕ, (L ⊗ K.op) _⦋n⦌) :=
  small_of_injective (β := (Σ n : ℕ, L _⦋n⦌) × (Σ n : ℕ, K _⦋n⦌))
    (f := fun x ↦ (⟨x.1, x.2.1⟩, ⟨x.1, x.2.2⟩)) (by
      rintro ⟨n, x, y⟩ ⟨m, x', y'⟩ h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.1 h₁
      obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 h₂
      obtain rfl := eq_of_heq h₁
      obtain rfl := eq_of_heq h₂
      rfl)

/-- The functors from a small quasicategory `K` to a presentable quasicategory `D` form a presentable
quasicategory. -/
private lemma isPresentable_ihom_of_quasicategory (K : SSet.{w + 1}) [Quasicategory K]
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (D : SSet.{w + 1}) [Quasicategory D] [IsPresentable.{w, w + 1} D] :
    IsPresentable.{w, w + 1} ((ihom K).obj D) := by
  obtain ⟨κ, hκ⟩ := IsAccessible.exists_cardinal.{w} (C := D)
  obtain ⟨L, _, _, W, hW, F, hF⟩ := cardinalPresentableObjects.exists_presheaves_localization
    (D := ⟨D, inferInstance⟩) ⟨hκ, inferInstance⟩
  have hκ' : κ.IsRegular := IsCardinalAccessible.isRegular D
  have := small_sigma_tensor_op K L
  have := presheaves.isCardinalAccessible L hκ'
  have := presheaves.isCardinalAccessible (L ⊗ K.op) hκ'
  let P : QCat.{w + 1} := ⟨presheaves L, inferInstance⟩
  let i : locals (C := P) W ⟶ P := localIncl (C := P) W
  -- Functors to presheaves of spaces.
  let e : (⟨presheaves (L ⊗ K.op), inferInstance⟩ : QCat.{w + 1}) ≅
      diagrams K P := ObjectProperty.isoMk _ (presheavesIhomIso L K)
  have he := IsCategoricalEquivalence.of_isIso e.hom
  have : IsCardinalAccessible (diagrams K P).obj κ :=
    he.isCardinalAccessible κ
  have : IsPresentable.{w, w + 1} (diagrams K P).obj :=
    he.isPresentable
  -- The localization induces a localization of functors.
  obtain ⟨R, adj, -⟩ := HasCompactEndpoints.exists_adjunction_localIncl
    (C := P) hW
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := presheaves L) (κ := κ)
  have : PreservesCardinalFilteredColimits i.hom κ :=
    hW.preservesCardinalFilteredColimits
  have : IsFullyFaithful i.hom := inferInstanceAs (IsFullyFaithful (localObjects W).ι)
  have := adj.hasCardinalFilteredColimits_of_isFullyFaithful_right κ
  have : IsFullyFaithful (postcomposition K i).hom :=
    isFullyFaithful_ihom_map_fullEnhancedSubcategory_ι (K := K) (IsLocalObject W)
  have : PreservesCardinalFilteredColimits (postcomposition K i).hom κ :=
    inferInstanceAs (PreservesCardinalFilteredColimits ((ihom K).map i.hom) κ)
  have := (adj.postcompose K).isPresentable_of_isFullyFaithful_right κ
  exact (hF.ihom_map K).isPresentable

/-- **Functors to a presentable quasicategory.** The functors from a small simplicial set `K` to a
presentable quasicategory `D` form a presentable quasicategory. -/
instance isPresentable_ihom (K : SSet.{w + 1}) [Small.{w} (Σ n : ℕ, K _⦋n⦌)] (D : SSet.{w + 1})
    [Quasicategory D] [IsPresentable.{w, w + 1} D] : IsPresentable.{w, w + 1} ((ihom K).obj D) := by
  obtain ⟨K', _, _, i, hi⟩ := exists_small_innerAnodyneExtensions.{w, w + 1} K
  have := isPresentable_ihom_of_quasicategory K' D
  -- Restriction along an inner anodyne extension is a trivial fibration.
  exact (IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨(ihom K').obj D, inferInstance⟩)
    (Y := ⟨(ihom K).obj D, inferInstance⟩) (p := ObjectProperty.homMk ((pre i).app D))
    (hi.rlp_monomorphisms_pre_app D)).isPresentable

end SSet
