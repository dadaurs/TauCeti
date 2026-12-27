/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Equivalence

/-!
# The internal Hom of quasicategories with `κ`-small colimits

Let `A` and `B` be essentially small idempotent complete quasicategories with `κ`-small colimits,
where `κ` is a regular cardinal. We prove that the quasicategory `SSet.rexFunctors κ A B` of the
functors `A ⟶ B` that preserve `κ`-small colimits has the same properties.

Essential smallness holds for the whole functor quasicategory `Fun(A, B)`: replace `A` and `B` by
small models. For idempotent completeness (which is automatic if `κ` is uncountable) we use that
`B` is equivalent to the quasicategory `D^κ` of `κ`-compact objects of a `κ`-presentable
quasicategory `D`. The quasicategory `rexFunctors κ A D` has all small colimits, hence is idempotent
complete, and `rexFunctors κ A D^κ` is its full subcategory on the functors with `κ`-compact values,
which is closed under retracts.

## Main results

* `SSet.isLocallySmall_ihom_of_essentiallySmall` and
  `SSet.essentiallySmall_homotopyCategory_ihom`: functor quasicategories between essentially small
  quasicategories are essentially small.
* `SSet.IsRexObject.rexFunctors`: the internal Hom of `RexCardinal κ`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.7.8 and Proposition 5.5.7.10.
* J. Lurie, *Higher Algebra*, Lemma 4.8.4.2.
-/

public section

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

open QCat HomotopyCategory

/-! ### Essential smallness -/

private lemma small_ihom_obj (X Y : SSet.{u}) [Small.{w} (Σ n : ℕ, X _⦋n⦌)]
    [Small.{w} (Σ n : ℕ, Y _⦋n⦌)] (n : ℕ) : Small.{w} (((ihom X).obj Y) _⦋n⦌) := by
  have (m : ℕ) := small_obj_of_small_sigma.{w} X m
  have (m : ℕ) := small_obj_of_small_sigma.{w} Y m
  have := small_sigma_stdSimplex.{w, u} n
  have (m : ℕ) := small_obj_of_small_sigma.{w} (Δ[n] : SSet.{u}) m
  have (m : ℕ) : Small.{w} ((X ⊗ Δ[n] : SSet.{u}) _⦋m⦌) :=
    inferInstanceAs (Small.{w} (X _⦋m⦌ × (Δ[n] : SSet.{u}) _⦋m⦌))
  let φ (f : X ⊗ Δ[n] ⟶ Y) (m : ℕ) : (X ⊗ Δ[n] : SSet.{u}) _⦋m⦌ → Y _⦋m⦌ := f.app (op ⦋m⦌)
  have hφ : Function.Injective φ := fun f g h ↦ by
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with
    | _ m => exact congrFun (congrFun h m) x
  have := small_of_injective.{w} hφ
  exact small_of_injective.{w} (ihomObjEquiv X Y).injective

/-- A quasicategory with a small set of simplices is essentially small. -/
private lemma isLocallySmall_and_essentiallySmall_of_small (X : SSet.{max w u}) [X.Quasicategory]
    [Small.{w} (Σ n : ℕ, X _⦋n⦌)] :
    IsLocallySmall.{w} X ∧ EssentiallySmall.{w} X.HomotopyCategory := by
  have h : IsLocallySmall.{w} X := by
    obtain ⟨L, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} X
    have : Quasicategory (uliftFunctor.{u}.obj L) := quasicategory_of_iso e
    have : Quasicategory L := (quasicategory_uliftFunctor_obj_iff L).1 inferInstance
    exact (isLocallySmall_iff_of_iso e).1 inferInstance
  have := IsLocallySmall.locallySmall_homotopyCategory.{w} X
  have := small_obj_of_small_sigma.{w} X 0
  have : Small.{w} X.HomotopyCategory := small_of_injective HomotopyCategory.objEquiv.injective
  exact ⟨h, inferInstance⟩

/-- Essential smallness is invariant under categorical equivalences. -/
private lemma isLocallySmall_and_essentiallySmall_of_isCategoricalEquivalence {X Y : QCat.{u}}
    {f : X ⟶ Y} (hf : IsCategoricalEquivalence f) (hY : IsLocallySmall.{w} Y.obj)
    (hY' : EssentiallySmall.{w} Y.obj.HomotopyCategory) :
    IsLocallySmall.{w} X.obj ∧ EssentiallySmall.{w} X.obj.HomotopyCategory := by
  have := hf.isEquivalence_mapHomotopyCategory
  refine ⟨⟨fun a b ↦ ?_⟩,
    (essentiallySmall_congr (mapHomotopyCategory f.hom).asEquivalence).2 inferInstance⟩
  have := ((isCategoricalEquivalence_iff f).1 hf).1 a b
  exact (TauCeti.hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence
    (rightMappingSpace.map a b f.hom)).2 (IsLocallySmall.hasSmallSpaceModel _ _)

section Ihom

variable (A B : SSet.{max w u}) [A.Quasicategory] [B.Quasicategory]
  [IsLocallySmall.{w} A] [EssentiallySmall.{w} A.HomotopyCategory]
  [IsLocallySmall.{w} B] [EssentiallySmall.{w} B.HomotopyCategory]

private lemma isLocallySmall_and_essentiallySmall_ihom :
    IsLocallySmall.{w} ((ihom A).obj B) ∧
      EssentiallySmall.{w} ((ihom A).obj B).HomotopyCategory := by
  obtain ⟨L, _, f, hf⟩ := exists_isCategoricalEquivalence_of_essentiallySmall.{w, u} A
  obtain ⟨M, _, g, hg⟩ := exists_isCategoricalEquivalence_of_essentiallySmall.{w, u} B
  obtain ⟨e, he⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hg
  have hg' : IsCategoricalEquivalence e.inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  have := small_sigma_uliftFunctor.{w, w, u} L
  have := small_sigma_uliftFunctor.{w, w, u} M
  have (n : ℕ) := small_ihom_obj.{w} (uliftFunctor.{u}.obj L) (uliftFunctor.{u}.obj M) n
  obtain ⟨h₁, h₂⟩ := isLocallySmall_and_essentiallySmall_of_small.{w, u}
    ((ihom (uliftFunctor.{u}.obj L)).obj (uliftFunctor.{u}.obj M))
  obtain ⟨h₃, h₄⟩ := isLocallySmall_and_essentiallySmall_of_isCategoricalEquivalence
    (hg'.ihom_map (uliftFunctor.{u}.obj L)) h₁ h₂
  exact isLocallySmall_and_essentiallySmall_of_isCategoricalEquivalence (hf.pre_app B) h₃ h₄

/-- Functor quasicategories between essentially small quasicategories are locally small. -/
theorem isLocallySmall_ihom_of_essentiallySmall : IsLocallySmall.{w} ((ihom A).obj B) :=
  (isLocallySmall_and_essentiallySmall_ihom A B).1

/-- Functor quasicategories between essentially small quasicategories have a small set of
equivalence classes of objects. -/
theorem essentiallySmall_homotopyCategory_ihom :
    EssentiallySmall.{w} ((ihom A).obj B).HomotopyCategory :=
  (isLocallySmall_and_essentiallySmall_ihom A B).2

end Ihom

/-! ### Idempotent completeness -/

/-- Functors that preserve `κ`-small colimits with values in the `κ`-compact objects of a
`κ`-presentable quasicategory form an idempotent complete quasicategory. -/
private lemma isIdempotentComplete_rexFunctors_compactPart {κ : Cardinal.{w}} (S : SSet.{max w u})
    {D : QCat.{max w u}} [IsCardinalAccessible D.obj κ] [HasColimitsOfSize.{w, u} D.obj] :
    IsIdempotentComplete (rexFunctors κ S (compactPart D κ).obj : SSet) := by
  let X : SSet.{max w u} := rexFunctors κ S D.obj
  let P (x : X _⦋0⦌) : Prop :=
    ∀ s : S _⦋0⦌, IsCardinalCompact (((rexFunctors κ S D.obj).ι ≫ evalAt s D.obj).app _ x) κ
  have : IsIdempotentComplete X := isIdempotentComplete_of_hasColimitsOfSize.{w, u} X
  have : IsIdempotentComplete (X.fullEnhancedSubcategory P : SSet) :=
    isIdempotentComplete_fullEnhancedSubcategory fun {x y} hx r s ↦
      have := hx s
      .of_retract (x := ((rexFunctors κ S D.obj).ι ≫ evalAt s D.obj).app _ y)
        (y := ((rexFunctors κ S D.obj).ι ≫ evalAt s D.obj).app _ x)
        (r.map (mapHomotopyCategory ((rexFunctors κ S D.obj).ι ≫ evalAt s D.obj)))
  have : D.obj.HasCardinalSmallColimits κ := inferInstance
  let i : (compactPart D κ).obj ⟶ D.obj := (compactPartι D κ).hom
  have : PreservesCardinalSmallColimits i κ :=
    inferInstanceAs (PreservesCardinalSmallColimits (D.obj.compactObjects κ).ι κ)
  -- The two inclusions of `rexFunctors κ S D^κ` and `X.fullEnhancedSubcategory P` in `Fun(S, D)`.
  have hev (x : X _⦋0⦌) (s : S _⦋0⦌) : ((rexFunctors κ S D.obj).ι ≫ evalAt s D.obj).app _ x =
      (ihomObj₀Equiv S D.obj x.val).app _ s := by
    obtain ⟨f, hf⟩ := (ihomObj₀Equiv S D.obj).symm.surjective x.val
    rw [← hf, Equiv.apply_symm_apply]
    exact (congrArg _ hf.symm).trans (evalAt_app_ihomObj₀Equiv_symm s f)
  let j : (X.fullEnhancedSubcategory P : SSet) ⟶ (ihom S).obj D.obj :=
    (X.fullEnhancedSubcategory P).ι ≫ (rexFunctors κ S D.obj).ι
  have hj (k : (X.fullEnhancedSubcategory P : SSet) _⦋0⦌) (s : S _⦋0⦌) :
      IsCardinalCompact ((ihomObj₀Equiv S D.obj (j.app _ k)).app _ s) κ :=
    hev k.val s ▸ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 k.property s
  let r₀ := liftToCompact (D := D) (κ := κ) j hj
  have hr₀ : r₀ ≫ (ihom S).map i = j := liftToCompact_map_ι j hj
  let r : (X.fullEnhancedSubcategory P : SSet) ⟶ rexFunctors κ S (compactPart D κ).obj :=
    Subcomplex.lift r₀ ((range_le_fullEnhancedSubcategory_iff _ _).2 fun k ↦ by
      refine (IsCardinalAccessible.preservesCardinalSmallColimits_comp_compactObjects_ι_iff _).1 ?_
      have h := ihomObj₀Equiv_ihom_map_app S i (r₀.app _ k)
      have h' : ((ihom S).map i).app _ (r₀.app _ k) = j.app _ k := congr($(hr₀).app _ k)
      rw [h'] at h
      exact h ▸ rexFunctors.preserves k.val)
  let t : (rexFunctors κ S (compactPart D κ).obj : SSet) ⟶ X.fullEnhancedSubcategory P :=
    Subcomplex.lift (rexFunctors.postcomp S i)
      ((range_le_fullEnhancedSubcategory_iff _ _).2 fun k s ↦ by
        have h : rexFunctors.postcomp (κ := κ) S i ≫ (rexFunctors κ S D.obj).ι ≫ evalAt s D.obj =
            ((rexFunctors κ S (compactPart D κ).obj).ι ≫ evalAt s _) ≫ i := by
          rw [rexFunctors.postcomp_ι_assoc, ihom_map_evalAt, Category.assoc]
        have h' := congr($(h).app _ k)
        exact h' ▸ (mem_compactObjects_obj_zero_iff _).1
          (((rexFunctors κ S (compactPart D κ).obj).ι ≫ evalAt s _).app _ k).property)
  have htr : t ≫ r = 𝟙 _ := by
    rw [← cancel_mono (Subcomplex.ι _), ← cancel_mono ((ihom S).map i), Category.assoc,
      Category.assoc, Subcomplex.lift_ι_assoc, hr₀, Subcomplex.lift_ι_assoc,
      rexFunctors.postcomp_ι, Category.id_comp]
  exact isIdempotentComplete_of_iso_id
    (X := ⟨X.fullEnhancedSubcategory P, inferInstance⟩)
    (Y := ⟨rexFunctors κ S (compactPart D κ).obj, inferInstance⟩)
    (ObjectProperty.homMk t) (ObjectProperty.homMk r) (eqToIso (by ext1; exact htr))

/-- **The internal Hom of `RexCardinal κ`.** Let `A` and `B` be essentially small idempotent
complete quasicategories with `κ`-small colimits, for a regular cardinal `κ`. Then so is the
quasicategory of functors `A ⟶ B` that preserve `κ`-small colimits. -/
theorem IsRexObject.rexFunctors {κ : Cardinal.{w}} (hκ : κ.IsRegular) {A B : QCat.{w + 1}}
    (hA : IsRexObject κ A) (hB : IsRexObject κ B) :
    IsRexObject κ ⟨SSet.rexFunctors κ A.obj B.obj, inferInstance⟩ := by
  have := hA.isLocallySmall
  have := hA.essentiallySmall
  have := hB.isLocallySmall
  have := hB.essentiallySmall
  have := hB.hasCardinalSmallColimits
  have := isLocallySmall_ihom_of_essentiallySmall.{w, w + 1} A.obj B.obj
  have := essentiallySmall_homotopyCategory_ihom.{w, w + 1} A.obj B.obj
  obtain ⟨D, hD, f, hf⟩ := hB.exists_isCategoricalEquivalence_compactPart hκ
  have := hD.1
  have := hD.2
  have : PreservesCardinalSmallColimits f.hom κ := hf.preservesCardinalSmallColimits
  exact ⟨isLocallySmall_fullEnhancedSubcategory _ _,
    essentiallySmall_of_fully_faithful (mapHomotopyCategory (SSet.rexFunctors κ A.obj B.obj).ι),
    (hf.rexFunctors_postcomp A.obj).isIdempotentComplete_iff.2
      (isIdempotentComplete_rexFunctors_compactPart.{w, w + 1} A.obj),
    inferInstance⟩

end SSet
