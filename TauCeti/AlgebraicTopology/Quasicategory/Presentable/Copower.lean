/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.TensorUnit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.ColimitDetection
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Recognition
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Colimit

/-!
# Copowers by spaces

Let `D` be a locally small quasicategory with small colimits and `b` an object of `D`. By the
universal property of the quasicategory of spaces there is a functor `T : Ani ⟶ D` which preserves
small colimits and takes the point to `b`, the copower `X ↦ X ⊗ b`. It has a right adjoint, the
mapping space functor `Map(b, -)`. If `b` is `κ`-compact, then `T` preserves `κ`-compact objects.

## Main results

* `SSet.smallSpaces.IsGeneratingPoint.isEquivalence`: equivalences of spaces are detected
  by the maps out of the point.
* `SSet.exists_copower_adjunction`, `SSet.exists_copower`: the copower functor and its right
  adjoint.
-/

public section

universe w

open CategoryTheory Simplicial

namespace SSet

open QCat HomotopyCategory smallSpaces
open ColimitSketch hiding mk

namespace smallSpaces

/-- An edge of the quasicategory of spaces is an equivalence if it is one as seen from a generating
point. -/
theorem IsGeneratingPoint.isEquivalence {x : smallSpaces.{w} _⦋0⦌} (hx : IsGeneratingPoint x)
    {y z : smallSpaces.{w} _⦋0⦌} (e : Edge y z) (he : e.IsEquivalenceFrom x) :
    e.IsEquivalence := by
  have := (cardinalPresentableObjects.{w} Cardinal.isRegular_aleph0).1
  have : Fact (Cardinal.aleph0.{w}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  refine IsCardinalAccessible.isEquivalence_of_isEquivalenceFrom (κ := Cardinal.aleph0.{w}) e
    fun u _ ↦ ?_
  have : Small.{w} ((fibration (const u : Δ[0] ⟶ smallSpaces.{w})).total : SSet).N := by
    have := small_sigma_stdSimplex.{w, w + 1} 0
    have := small_sigma_of_hasSmallFibers.{w} (fibration (const u : Δ[0] ⟶ smallSpaces.{w})).proj
    exact small_of_injective (f := fun s ↦ (⟨s.dim, s.simplex⟩ : Σ n : ℕ,
      ((fibration (const u : Δ[0] ⟶ smallSpaces.{w})).total : SSet) _⦋n⦌)) fun s t h ↦
        (N.ext_iff _ _).2 (congrArg (fun z : Σ n : ℕ, _ _⦋n⦌ ↦ SSet.S.mk z.2) h)
  obtain ⟨κ, hκ⟩ : ∃ κ : Cardinal.{w},
      HasCardinalLT ((fibration (const u : Δ[0] ⟶ smallSpaces.{w})).total : SSet).N κ :=
    ⟨Order.succ (Cardinal.mk (Shrink.{w} _)),
      (hasCardinalLT_iff_of_equiv (equivShrink _) _).2 (by
        rw [hasCardinalLT_iff_cardinal_mk_lt]; exact Order.lt_succ _)⟩
  exact hx u hκ (e.IsEquivalenceFrom ·) he fun _ _ _ _ h hc ↦ .of_isColimit h hc

end smallSpaces

/-- The copower functor of an object `b` of a locally small quasicategory `D` with small colimits,
and its right adjoint `Map(b, -)`, together with a point `x` of the quasicategory of spaces which is
taken to `b`. -/
theorem exists_copower_adjunction (D : QCat.{w + 1}) [IsLocallySmall.{w} D.obj]
    [HasColimitsOfSize.{w, w + 1} D.obj] (b : D.obj _⦋0⦌) :
    ∃ (x : smallSpaces.{w} _⦋0⦌) (T : (⟨smallSpaces.{w}, inferInstance⟩ : QCat.{w + 1}) ⟶ D)
      (M : D ⟶ (⟨smallSpaces.{w}, inferInstance⟩ : QCat.{w + 1})),
      IsIso (fibration (const x : Δ[0] ⟶ smallSpaces.{w})).proj ∧
      (∀ κ : Cardinal.{w}, IsCardinalCompact x κ) ∧ IsGeneratingPoint x ∧
      Nonempty (Bicategory.Adjunction T M) ∧ Nonempty (mk (T.hom.app _ x) ≅ mk b) := by
  obtain ⟨x, h₀, hx, hx', hu⟩ := smallSpaces.exists_isPresentableTensor_const.{w}
  let C : Empty → SSet.{w + 1} := isEmptyElim
  have : ∀ j, Quasicategory (C j) := isEmptyElim
  let v : (piObj C) _⦋0⦌ := fun j ↦ j.elim
  obtain ⟨T, hT, ⟨i⟩⟩ := (hu C).exists_nonempty_iso (hX := piObj.quasicategory C)
    (B := ⟨smallSpaces.{w}, inferInstance⟩) (m := ObjectProperty.homMk (const x))
    (D := D) ⟨‹_›, ‹_›⟩ (ObjectProperty.homMk (const b)) fun _ _ h ↦ h.elim fun j ↦ j.elim
  have := (preservesColimitsOfShapes_smallShape_iff _).1 hT
  obtain ⟨a⟩ : Nonempty (mk (T.hom.app _ x) ≅ mk b) := by
    have h := nonempty_iso_app i v
    have h₁ : ((const x : piObj C ⟶ smallSpaces.{w}) ≫ T.hom).app _ v = T.hom.app _ x := by
      simp [SSet.const]
    have h₂ : (const b : piObj C ⟶ D.obj).app _ v = b := by
      simp [SSet.const]
    exact (congrArg₂ (fun p q ↦ Nonempty (HomotopyCategory.mk p ≅ HomotopyCategory.mk q))
      h₁ h₂).mp h
  have := (smallSpaces.cardinalPresentableObjects.{w} Cardinal.isRegular_aleph0).1
  have : IsPresentable.{w, w + 1} smallSpaces.{w} :=
    { (inferInstance : HasColimitsOfSize.{w, w + 1} smallSpaces.{w}) with
      exists_cardinal := ⟨_, this⟩ }
  obtain ⟨M, ⟨adj⟩⟩ := exists_adjunction_of_preservesColimitsOfSize.{w, w + 1} T
  exact ⟨x, T, M, h₀, hx, hx', ⟨adj⟩, ⟨a⟩⟩

/-- **Copowers.** Let `b` be an object of a locally small quasicategory `D` with small colimits.
There is an adjunction `T ⊣ M` between the quasicategory of spaces and `D` in which `T` takes a
point to `b`. An edge of `D` is taken to an equivalence by `M` exactly when it is an equivalence as
seen from `b`. If `b` is `κ`-compact, then `T` preserves `κ`-compact objects. -/
theorem exists_copower (D : QCat.{w + 1}) [IsLocallySmall.{w} D.obj]
    [HasColimitsOfSize.{w, w + 1} D.obj] (b : D.obj _⦋0⦌) :
    ∃ (T : (⟨smallSpaces.{w}, inferInstance⟩ : QCat.{w + 1}) ⟶ D)
      (M : D ⟶ (⟨smallSpaces.{w}, inferInstance⟩ : QCat.{w + 1})),
      Nonempty (Bicategory.Adjunction T M) ∧
      (∀ ⦃y z : D.obj _⦋0⦌⦄ (e : Edge y z), e.IsEquivalenceFrom b ↔
        (e.map M.hom).IsEquivalence) ∧
      ∀ κ : Cardinal.{w}, κ.IsRegular → Cardinal.aleph0 < κ → IsCardinalCompact b κ →
        ∀ y, IsCardinalCompact y κ → IsCardinalCompact (T.hom.app _ y) κ := by
  obtain ⟨x, T, M, -, hx, hx', ⟨adj⟩, ⟨a⟩⟩ := exists_copower_adjunction D b
  refine ⟨T, M, ⟨adj⟩, fun y z e ↦ ⟨fun he ↦ hx'.isEquivalence _ ?_, fun he ↦ ?_⟩,
    fun κ hκ hκ' hb y hy ↦ ?_⟩
  · exact (Edge.isEquivalenceFrom_iff_of_adjunction adj e x).1
      ((Edge.isEquivalenceFrom_iff_of_iso e a).2 he)
  · exact (Edge.isEquivalenceFrom_iff_of_iso e a).1
      ((Edge.isEquivalenceFrom_iff_of_adjunction adj e x).2 (he.isEquivalenceFrom x))
  · have := (smallSpaces.cardinalPresentableObjects.{w} hκ).1
    have : Fact κ.IsRegular := ⟨hκ⟩
    have := IsCardinalAccessible.isLocallySmall (C := smallSpaces.{w}) (κ := κ)
    have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} D.obj κ
    have hiso {y z : D.obj _⦋0⦌} (h : Nonempty (mk y ≅ mk z)) (hz : IsCardinalCompact z κ) :
        IsCardinalCompact y κ := by
      obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 h
      exact he.isCardinalCompact_iff.2 hz
    refine (isCardinalAccessible_of_isCardinalCompact_generators.{w, w + 1} hκ hκ' {x}
      (by rintro _ rfl; exact hx κ) fun y z e he ↦ hx'.isEquivalence e (he x rfl)).2
      (fun y ↦ IsCardinalCompact (T.hom.app _ y) κ) (by rintro _ rfl; exact hiso ⟨a⟩ hb)
      (fun y z ⟨i⟩ ↦ hiso ⟨(mapHomotopyCategory T.hom).mapIso i⟩) (fun K hK p c hp hc ↦ ?_) y hy
    have := IsCardinalCompact.of_isColimit hK (d := p ≫ T.hom) (fun k ↦ hp k)
      (adj.leftAdjoint_isColimit_map hc)
    have h : (coslice.π (p ≫ T.hom)).app _
        ((coslice.map (𝟙 K) T.hom (Category.id_comp _)).app _ c) =
          T.hom.app _ ((coslice.π p).app _ c) := by
      rw [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply]
    exact (congrArg (IsCardinalCompact · κ) h).mp this

end SSet

end
