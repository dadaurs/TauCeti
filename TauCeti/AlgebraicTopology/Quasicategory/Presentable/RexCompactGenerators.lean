/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCellularDiagram
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Completeness
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexLocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.SmallClosureProperty
import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.CardinalPresentable

/-!
# Compact generators of the quasicategory of small quasicategories with small colimits

The quasicategories presented by a simplicial set with marked cocones which is `κ`-presentable
generate, under `κ`-small colimits, a class of objects of `RexCardinal κ` which has a small set of
representatives, and out of which the mapping spaces commute with strict `κ`-directed colimits.

## Main definitions

* `SSet.saturatedVertex`: the object of `RexCardinal κ` given by a saturated simplicial set with
  marked cocones.

## Main results

* `SSet.IsExactAt.of_isColimit`: closure under `κ`-small colimits.
* `SSet.exists_rexGenerators`: the class of generators.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.7.
-/

public section

open CategoryTheory Limits SimplicialCategory SimplicialNerve Simplicial Opposite

universe w u

namespace SSet

open HomotopyCategory

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)

/-- The nerve of a universe lift of a `κ`-directed preorder is `κ`-filtered. -/
lemma isCardinalFiltered_nerve_asSmall (D : Type w) [Preorder D]
    [CategoryTheory.IsCardinalFiltered D κ] :
    (nerve (AsSmall.{u} D)).IsCardinalFiltered κ := by
  let F : ULift.{max w u} D ⥤ AsSmall.{u} D :=
    Monotone.functor (f := ULift.down) (fun _ _ h ↦ h) ⋙ AsSmall.up
  let G : AsSmall.{u} D ⥤ ULift.{max w u} D :=
    AsSmall.down ⋙ Monotone.functor (f := ULift.up) fun _ _ h ↦ h
  have hD := (isCardinalFiltered_preorder_iff D κ).1 ‹CategoryTheory.IsCardinalFiltered D κ›
  have : (nerve (ULift.{max w u} D)).IsCardinalFiltered κ :=
    isCardinalFiltered_nerve_iff.2 fun s hs ↦ by
      obtain ⟨b, hb⟩ := hD (ULift.down '' s) (hs.of_surjective
        (fun x ↦ ⟨x.val.down, x, x.property, rfl⟩)
        (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩))
      exact ⟨⟨b⟩, fun x hx ↦ hb ⟨x, hx, rfl⟩⟩
  exact .of_iso (K := nerve (ULift.{max w u} D))
    { hom := nerveMap F
      inv := nerveMap G }

/-- The object of `RexCardinal κ` given by a saturated simplicial set with marked cocones. -/
@[expose]
noncomputable def saturatedVertex (M : (saturated e).FullSubcategory) :
    RexCardinal.{w, max w u} κ _⦋0⦌ :=
  (vertexEquiv _).symm ((saturatedToRex e hκ hK).obj M)

variable {e hκ hK} in
/-- The objects out of which the mapping spaces commute with strict `κ`-filtered colimits are
closed under equivalences. -/
lemma IsExactAt.of_iso {x y : RexCardinal.{w, max w u} κ _⦋0⦌} (h : Nonempty (mk x ≅ mk y))
    (hy : IsExactAt e hκ hK y) : IsExactAt e hκ hK x := fun D _ _ G hG ↦ by
  obtain ⟨a, ha⟩ := nonempty_iso_mk_iff.1 h
  exact (comma.isWeakHomotopyEquivalence_map_iff_of_isEquivalence ha _ _).2 (hy D G hG)

variable {e hκ hK} in
/-- The objects out of which the mapping spaces commute with strict `κ`-filtered colimits are
closed under `κ`-small colimits. -/
lemma IsExactAt.of_isColimit {Y : SSet.{max w u + 1}} (hY : HasCardinalLT Y.N κ)
    {d : Y ⟶ RexCardinal.{w, max w u} κ} {b : (coslice d) _⦋0⦌}
    (hd : ∀ y, IsExactAt e hκ hK (d.app _ y)) (hb : coslice.IsColimit d b) :
    IsExactAt e hκ hK ((coslice.π d).app _ b) := fun D _ _ G hG ↦ by
  have := isCardinalFiltered_nerve_asSmall.{w, max w u + 1} (κ := κ) D
  have : Small.{w} (AsSmall.{max w u + 1} D) := small_of_injective (β := D) ULift.down_injective
  have : LocallySmall.{w} (AsSmall.{max w u + 1} D) :=
    ⟨fun X Y ↦ small_of_injective (β := AsSmall.down.obj X ⟶ AsSmall.down.obj Y)
      AsSmall.equiv.symm.functor.map_injective⟩
  have := nerve.small_sigma_of_locallySmall.{w} (AsSmall.{max w u + 1} D)
  exact isWeakHomotopyEquivalence_comma_map_of_isColimit _ hY (fun y ↦ hd y D G hG) hb

variable {R : ShapeMarked T ⥤ ShapeMarked T} (η : 𝟭 _ ⟶ R)
  (hR : ∀ A, HasColimitExtensions e (R.obj A)) (hη : ∀ A, IsColimitCellular e (η.app A))

include hη in
/-- The mapping spaces out of the replacement of a presentable object commute with strict
`κ`-filtered colimits. -/
lemma isExactAt_saturatedVertex (A : ShapeMarked T) [IsCardinalPresentable A κ] :
    IsExactAt e hκ hK (saturatedVertex e hκ hK ⟨R.obj A, (hR A).saturated⟩) := fun D _ _ G hG ↦ by
  obtain ⟨hG⟩ := hG
  have hk := (hR A).saturated.isColimitPresentation
    ((ShapeMarked.uliftFunctor.{w, u} e).map (η.app A)) (hη A)
  have := isCardinalPresentable_shape e hκ hK
  obtain ⟨h₁, h₂⟩ := (ShapeMarked.isCardinalPresentable_iff hκ A).1 ‹_›
  have : Small.{w} (Σ n : ℕ, ((ShapeMarked.uliftFunctor.{w, u} e).obj A).right _⦋n⦌) :=
    small_sigma_uliftFunctor.{w, w, u} A.right
  refine isWeakHomotopyEquivalence_comma_map_liftDiagram e hκ hK G hG
    ((ShapeMarked.uliftFunctor.{w, u} e).obj A)
    ((hasCardinalLT_N_uliftFunctor_iff.{w, w, u} hκ _).2 h₁)
    (h₂.of_injective (fun x ↦ ⟨x.1, ShapeMarked.uliftLabelEquiv e A x.1 x.2⟩) ?_)
    (isRexObject_saturatedQCat hκ hK ⟨R.obj A, (hR A).saturated⟩) hk
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  exact Sigma.ext rfl (heq_of_eq ((ShapeMarked.uliftLabelEquiv e A _).injective (eq_of_heq h)))

omit [Fact κ.IsRegular] in
/-- An equivalence between saturated objects. -/
lemma nonempty_iso_saturatedVertex {M N : (saturated e).FullSubcategory} (f : M ⟶ N)
    (hf : QCat.IsCategoricalEquivalence (saturatedQCatMap e f)) :
    Nonempty (mk (saturatedVertex e hκ hK M) ≅ mk (saturatedVertex e hκ hK N)) :=
  nonempty_iso_mk_iff.2 ⟨_, isEquivalence_edgeEquiv_rexCardinal hf
    (isRexObject_saturatedQCat hκ hK M) (isRexObject_saturatedQCat hκ hK N)⟩

/-- Two saturated objects with cellular morphisms from the same object are equivalent: they are
presented by the same generators and relations. -/
lemma nonempty_iso_saturatedVertex_of_cellular {A : ShapeMarked T}
    [∀ i, IsCardinalPresentable (T i) κ] {M N : (saturated e).FullSubcategory}
    {q : A ⟶ M.obj} (hq : IsColimitCellular e q) {q' : A ⟶ N.obj} (hq' : IsColimitCellular e q') :
    Nonempty (mk (saturatedVertex e hκ hK M) ≅ mk (saturatedVertex e hκ hK N)) := by
  let U := ShapeMarked.uliftFunctor.{w, u} e
  have hk := IsSaturated.isColimitPresentation (B := U.obj M.obj) M.property (U.map q) hq
  have hk' := IsSaturated.isColimitPresentation (B := U.obj N.obj) N.property (U.map q') hq'
  obtain ⟨v, hv, h⟩ := hk.exists_isInitialVertex_elements_relationMaps hK
    (isRexObject_saturatedQCat hκ hK M)
  obtain ⟨v', hv', h'⟩ := hk'.exists_isInitialVertex_elements_relationMaps hK
    (isRexObject_saturatedQCat hκ hK N)
  have i := (mapHomotopyCategory (relationMaps K (U.obj A).relations hK).elementsπ).mapIso
    (hv.isInitialMk.uniqueUpToIso hv'.isInitialMk)
  have i' : mk ((relationMaps K (U.obj A).relations hK).elementsπ.app _ v) ≅
    mk ((relationMaps K (U.obj A).relations hK).elementsπ.app _ v') := i
  rw [h, h'] at i'
  exact ⟨i'⟩

include hη in
/-- **Generators of `RexCardinal κ`.** Let `R` be a cellular saturated replacement. There is a class
`P` of objects of `RexCardinal κ`, with a small set `S` of representatives, which is closed under
equivalences and `κ`-small colimits and contains the replacements of the `κ`-presentable simplicial
sets with marked cocones. The mapping spaces out of its objects commute with strict `κ`-directed
colimits. -/
theorem exists_rexGenerators :
    ∃ (P : RexCardinal.{w, max w u} κ _⦋0⦌ → Prop) (S : Set (RexCardinal.{w, max w u} κ _⦋0⦌)),
      Small.{w} S ∧ (∀ x ∈ S, P x) ∧ (∀ x, P x → ∃ y ∈ S, Nonempty (mk x ≅ mk y)) ∧
      (∀ x y, Nonempty (mk x ≅ mk y) → P y → P x) ∧
      (∀ ⦃Y : SSet.{max w u + 1}⦄, HasCardinalLT Y.N κ →
        ∀ φ : join Y Δ[0] ⟶ RexCardinal.{w, max w u} κ, IsColimitCocone φ →
          (∀ k : Y _⦋0⦌, P ((join.inl Y Δ[0] ≫ φ).app _ k)) →
            P (yonedaEquiv (join.inr Y Δ[0] ≫ φ))) ∧
      (∀ (A : ShapeMarked T) [IsCardinalPresentable A κ],
        P (saturatedVertex e hκ hK ⟨R.obj A, (hR A).saturated⟩)) ∧
      ∀ x, P x → IsExactAt e hκ hK x := by
  have := isCardinalPresentable_shape e hκ hK
  have := ShapeMarked.isCardinalAccessibleCategory κ T
  obtain ⟨Q, _, hQ, hQ'⟩ :=
    ObjectProperty.EssentiallySmall.exists_small_le.{w} (isCardinalPresentable (ShapeMarked T) κ)
  let v (A : ShapeMarked T) := saturatedVertex e hκ hK ⟨R.obj A, (hR A).saturated⟩
  have := hasColimitsOfSize_rexCardinal.{w, u} (κ := κ) hκ
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, max w u + 1}
    (RexCardinal.{w, max w u} κ : SSet) κ
  obtain ⟨P, S, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    exists_property_closed_under_cardinalSmallColimits.{w, max w u + 1}
      (C := RexCardinal.{w, max w u} κ) (μ := κ) Fact.out (Set.range fun A : Subtype Q ↦ v A.val)
  refine ⟨P, S, h₁, h₃, h₄, h₅, h₆, fun A hA ↦ ?_, fun x ↦ h₇ (IsExactAt e hκ hK) ?_
    (fun _ _ h hy ↦ hy.of_iso h) (fun _ hY _ _ hd hb ↦ .of_isColimit hY hd hb) x⟩
  · obtain ⟨A', hA', ⟨i⟩⟩ := hQ' _ hA
    let j : (⟨R.obj A, (hR A).saturated⟩ : (saturated e).FullSubcategory) ≅
        ⟨R.obj A', (hR A').saturated⟩ := (saturated e).isoMk (R.mapIso i)
    refine h₅ _ _ (nonempty_iso_saturatedVertex e hκ hK j.hom ?_) (h₂ _ ⟨⟨A', hA'⟩, rfl⟩)
    have : IsIso (saturatedQCatMap e j.hom) := by
      refine ⟨saturatedQCatMap e j.inv, ?_, ?_⟩
      · ext : 1
        exact (uliftFunctor.{u}.map_comp _ _).symm.trans ((congrArg (fun f ↦
          uliftFunctor.{u}.map f.hom.right) j.hom_inv_id).trans (uliftFunctor.{u}.map_id _))
      · ext : 1
        exact (uliftFunctor.{u}.map_comp _ _).symm.trans ((congrArg (fun f ↦
          uliftFunctor.{u}.map f.hom.right) j.inv_hom_id).trans (uliftFunctor.{u}.map_id _))
    exact .of_isIso _
  · rintro _ ⟨⟨A, hA⟩, rfl⟩
    have : IsCardinalPresentable A κ := hQ _ hA
    exact isExactAt_saturatedVertex e hκ hK η hR hη A

end SSet
