/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactRestriction
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PrLSequentialColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSequence
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactPartULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel

/-!
# Sequential colimits of `κ`-presentable quasicategories

Let `κ` be an uncountable regular cardinal, and let `L n : C n ⟶ C (n + 1)` be a sequence of
functors between `κ`-presentable quasicategories that preserve small colimits and `κ`-compact
objects. We construct a `κ`-presentable quasicategory `P` with a cocone over the sequence, which has
a two-dimensional universal property for cocones of left adjoint functors to an arbitrary locally
small quasicategory with small colimits, and which is a colimit in the quasicategory `PrLCardinal
κ`.

The sequence of the quasicategories of `κ`-compact objects is represented by a sequence of
monomorphisms between small quasicategories, and `P` is the quasicategory whose `κ`-compact objects
are the colimit of this sequence.

## Main results

* `SSet.exists_isCompactModel_sequence`: the strict sequence of compact objects.
* `SSet.exists_isWeakColimitAt_isLeftAdjoint`: the sequential colimit.
-/

public section

universe w v u

open CategoryTheory Simplicial Bicategory MonoidalClosed MorphismProperty

namespace SSet

open QCat

variable {κ : Cardinal.{w}}

/-- **Strict models of a sequence of compact objects.** A sequence of functors between
`κ`-presentable quasicategories that preserve small colimits and `κ`-compact objects is represented
by a sequence of monomorphisms between small models of the quasicategories of `κ`-compact
objects. -/
theorem exists_isCompactModel_sequence {C : ℕ → QCat.{max w u}}
    (hC : ∀ n, cardinalPresentableObjects.{w, u} κ (C n)) {L : ∀ n, C n ⟶ C (n + 1)}
    (hL : ∀ n, preservesColimitsAndCompactObjects.{w} κ (L n)) :
    ∃ (F : ℕ ⥤ SSet.{w}) (_ : ∀ n, Quasicategory (uliftFunctor.{u}.obj (F.obj n)))
      (_ : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ))) (j : ∀ n, rexSequenceObj.{w, u} F n ⟶ C n),
      (∀ n, IsRexObject κ (rexSequenceObj.{w, u} F n)) ∧
      (∀ n, PreservesCardinalSmallColimits (rexSequenceMap.{w, u} F n).hom κ) ∧
      (∀ n, IsCompactModel κ (j n)) ∧
      Nonempty (∀ n, rexSequenceMap F n ≫ j (n + 1) ≅ j n ≫ L n) := by
  let S (n : ℕ) := Σ' (A : SSet.{w}) (_ : Quasicategory (uliftFunctor.{u}.obj A))
    (j : (⟨uliftFunctor.{u}.obj A, inferInstance⟩ : QCat.{max w u}) ⟶ C n), IsCompactModel κ j
  let T (n : ℕ) (s : S n) (s' : S (n + 1)) := {i : s.1 ⟶ s'.1 // Mono i ∧
    PreservesCardinalSmallColimits (uliftFunctor.{u}.map i) κ ∧
      Nonempty ((ObjectProperty.homMk (uliftFunctor.{u}.map i) :
        (⟨uliftFunctor.{u}.obj s.1, s.2.1⟩ : QCat.{max w u}) ⟶
          ⟨uliftFunctor.{u}.obj s'.1, s'.2.1⟩) ≫ s'.2.2.1 ≅ s.2.2.1 ≫ L n)}
  have h₀ : Nonempty (S 0) := by
    obtain ⟨B, _, f, hf, -⟩ := (hC 0).isRexObject_compactPart.exists_small_model.{w, u}
    exact ⟨B, inferInstance, _, f, hf, rfl⟩
  have h (n : ℕ) (s : S n) : ∃ s' : S (n + 1), Nonempty (T n s s') := by
    obtain ⟨A, _, j, hj⟩ := s
    obtain ⟨E, hE, i, k, h₁, h₂, h₃, h₄⟩ := hj.exists_mono (hC n) (hC (n + 1)) (hL n)
    exact ⟨⟨E, hE, k, h₂⟩, ⟨i, h₁, h₃, h₄⟩⟩
  choose next t using h
  let s (n : ℕ) : S n := Nat.rec h₀.some next n
  let i (n : ℕ) : T n (s n) (s (n + 1)) := (t n (s n)).some
  let F : ℕ ⥤ SSet.{w} := Functor.ofSequence (X := fun n ↦ (s n).1) fun n ↦ (i n).val
  have hF (n : ℕ) : F.map (homOfLE n.le_succ) = (i n).val := Functor.ofSequence_map_homOfLE_succ _ n
  have (n : ℕ) : Quasicategory (uliftFunctor.{u}.obj (F.obj n)) := (s n).2.1
  let j (n : ℕ) : rexSequenceObj.{w, u} F n ⟶ C n := (s n).2.2.1
  have hj (n : ℕ) : IsCompactModel κ (j n) := (s n).2.2.2
  refine ⟨F, inferInstance, fun n ↦ hF n ▸ (i n).property.1, j, fun n ↦ ?_, fun n ↦ ?_, hj,
    ⟨fun n ↦ ?_⟩⟩
  · obtain ⟨a, ha, -⟩ := hj n
    exact .of_isCategoricalEquivalence ha (hC n).isRexObject_compactPart
  · change PreservesCardinalSmallColimits (uliftFunctor.{u}.map (F.map _)) κ
    rw [hF]
    exact (i n).property.2.1
  · refine eqToIso (congrArg (· ≫ j (n + 1)) ?_) ≪≫ (i n).property.2.2.some
    exact ObjectProperty.hom_ext _ (congrArg uliftFunctor.{u}.map (hF n))

/-- **Sequential colimits of `κ`-presentable quasicategories.** A sequence of functors between
`κ`-presentable quasicategories that preserve small colimits and `κ`-compact objects has a cocone
of such functors to a `κ`-presentable quasicategory which is a colimit for cocones of left adjoint
functors to locally small quasicategories with small colimits, and which is a colimit in the
quasicategory `PrLCardinal κ`. -/
theorem exists_isWeakColimitAt_isLeftAdjoint (hκ : Cardinal.aleph0 < κ) (hκ' : κ.IsRegular)
    {C : ℕ → QCat.{max (w + 1) v}} (hC : ∀ n, cardinalPresentableObjects.{w, max (w + 1) v} κ (C n))
    {L : ∀ n, C n ⟶ C (n + 1)} (hL : ∀ n, preservesColimitsAndCompactObjects.{w} κ (L n)) :
    ∃ (P : QCat.{max (w + 1) v}) (hP : cardinalPresentableObjects.{w, max (w + 1) v} κ P)
      (c : TowerCocone L P)
      (hc : ∀ n, preservesColimitsAndCompactObjects.{w} κ (c.ι n)),
      (∀ (M : QCat.{max (w + 1) v})
        [IsLocallySmall.{w} M.obj] [HasColimitsOfSize.{w, max (w + 1) v} M.obj],
        c.IsWeakColimitAt fun X (f : X ⟶ M) ↦ IsLeftAdjoint f) ∧
      IsSequentialColimit (fun n ↦ prLEdge (hC n) (hC (n + 1)) (L n) (hL n))
        fun n ↦ prLEdge (hC n) hP (c.ι n) (hc n) := by
  obtain ⟨F, _, _, j, hF, hF', hj, ⟨s⟩⟩ := exists_isCompactModel_sequence hC hL
  obtain ⟨B, hB, b, hb, hw, hu, r, hr, hr₁, hr₂⟩ :=
    exists_rexSequentialColimit.{w, max (w + 1) v} hκ hF hF'
  obtain ⟨P, hP, f, hf⟩ := hB.exists_isCategoricalEquivalence_compactPart_max.{w, v} hκ' hκ
  let k : B ⟶ P := f ≫ compactPartι P κ
  have hk : IsCompactModel κ k := ⟨f, hf, rfl⟩
  have := hP.isPresentable
  have := hP.1
  have := hP.2
  have := IsCardinalAccessible.isLocallySmall (C := P.obj) (κ := κ)
  have hL' (n : ℕ) : IsLeftAdjoint (L n) := by
    have := (hC n).isPresentable
    have : IsLocallySmall.{w} (C (n + 1)).obj :=
      (hC (n + 1)).isPresentable.toIsAccessible.isLocallySmall
    exact (preservesSmallColimits_iff_isLeftAdjoint.{w, max (w + 1) v} _).1 (hL n).1
  have hcomp {X Y Z : QCat.{max (w + 1) v}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsLeftAdjoint f)
      (hg : IsLeftAdjoint g) : IsLeftAdjoint (f ≫ g) :=
    .mk ((Adjunction.ofIsLeftAdjoint f).comp (Adjunction.ofIsLeftAdjoint g))
  have hk' : PreservesCardinalSmallColimits k.hom κ :=
    (hk.isPrecompEquivalence hP (M := P)).comp (𝟙 P) (.mk (.id P))
  obtain ⟨c, hc, hc'⟩ := TowerCocone.exists_restrict_equivalent s
    (Q := fun X (f : X ⟶ P) ↦ PreservesCardinalSmallColimits f.hom κ)
    (Q' := fun X (f : X ⟶ P) ↦ IsLeftAdjoint f) (fun n ↦ (hj n).isPrecompEquivalence (hC n))
    (fun n f hf ↦ hcomp (hL' n) hf) ((TowerCocone.ofEq b hw).postcomp k)
    fun n ↦ (preservesCardinalSmallColimits κ).comp_mem _ _ (hb n) hk'
  have hc₁ (n : ℕ) : preservesSmallColimits.{w} (c.ι n) :=
    have := (hC n).isPresentable
    (preservesSmallColimits_iff_isLeftAdjoint.{w, max (w + 1) v} (c.ι n)).2 (hc n)
  have hc₂ (n : ℕ) : preservesColimitsAndCompactObjects.{w} κ (c.ι n) := by
    refine ⟨hc₁ n, ((hj n).preservesCompactObjects_iff _).2 fun a ↦ ?_⟩
    obtain ⟨θ, -⟩ := hc'
    obtain ⟨e⟩ := nonempty_iso_app (θ n) a
    obtain ⟨g, hg⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨e⟩
    exact hg.isCardinalCompact_iff.2
      ((mem_compactObjects_obj_zero_iff _).1 (f.hom.app _ ((b n).hom.app _ a)).property)
  refine ⟨P, hP, c, hc₂, fun M _ _ ↦ (hu M).of_isPrecompEquivalence s
    (fun n ↦ (hj n).isPrecompEquivalence (hC n)) (hk.isPrecompEquivalence hP) hc'
      fun n f hf ↦ hcomp (hc n) hf, ?_⟩
  obtain ⟨θ, -⟩ := hc'
  exact isSequentialColimit_prLEdge_of_isCompactModel hκ' hκ hF hC hB hP hF' hb hL hc₂ hj hk
    (fun n ↦ ⟨s n⟩) (fun n ↦ ⟨(θ n).symm⟩) (hr.isSequentialColimit hr₁ hr₂)

end SSet

end
