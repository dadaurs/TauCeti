/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.CardinalPresentable
public import TauCeti.CategoryTheory.SmallObject.Replacement
import TauCeti.CategoryTheory.SmallObject.LocallyPresentable

/-!
# Functorial replacements of simplicial sets with marked maps

Let `f z` be a small family of morphisms between `κ`-small objects of the category
`SSet.ShapeMarked T'` of simplicial sets with marked maps, where the shapes and the objects are
small with respect to a smaller universe. The small object argument gives functorial factorizations
and functorial replacements on the category `SSet.ShapeMarked T` for the smaller universe. These
functors preserve `κ`-filtered colimits.

## Main results

* `SSet.ShapeMarked.exists_functorial_replacement`: functorial replacements by objects with the
  extension property for the `f z`.
* `SSet.ShapeMarked.exists_functorial_factorization`: functorial factorizations.
-/

public section

open CategoryTheory Limits Simplicial

universe w u

namespace SSet.ShapeMarked

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {T : ι → SSet.{w}}
  [∀ i, IsCardinalPresentable (T i) κ] {T' : ι → SSet.{max w u}}
  (e : ∀ i, T' i ≅ SSet.uliftFunctor.{u}.obj (T i))

/-- A `κ`-small object is isomorphic to the universe lift of a `κ`-presentable object. -/
private lemma exists_iso_of_hasCardinalLT (hκ : Cardinal.aleph0 < κ) (B : ShapeMarked T')
    [Small.{w} (Σ n : ℕ, B.right _⦋n⦌)] [∀ i, Small.{w} (B.Label i)]
    (h : HasCardinalLT B.right.N κ) (h' : HasCardinalLT (Σ i, B.Label i) κ) :
    ∃ A : ShapeMarked T, IsCardinalPresentable A κ ∧
      Nonempty ((uliftFunctor.{w, u} e).obj A ≅ B) := by
  obtain ⟨A, ⟨a⟩⟩ := exists_iso_uliftFunctor_obj e B
  refine ⟨A, isCardinalPresentable_of_hasCardinalLT hκ A ?_ ?_, ⟨a⟩⟩
  · rw [← hasCardinalLT_N_uliftFunctor_iff.{w, w, u} hκ]
    exact (hasCardinalLT_N_iff_of_iso ((Comma.snd _ _).mapIso a)).2 h
  · refine h'.of_injective (fun x ↦ ⟨x.1, a.hom.left.app ⟨x.1⟩
      ((uliftLabelEquiv e A x.1).symm x.2)⟩) ?_
    rintro ⟨i, m⟩ ⟨i', m'⟩ hm
    obtain rfl : i = i' := congrArg Sigma.fst hm
    have hm' := congrArg (a.inv.left.app ⟨i⟩) (eq_of_heq (Sigma.mk.inj hm).2)
    have ha (x : ((uliftFunctor.{w, u} e).obj A).Label i) :
        a.inv.left.app ⟨i⟩ (a.hom.left.app ⟨i⟩ x) = x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.left) a.hom_inv_id) ⟨i⟩) x
    exact congrArg (Sigma.mk i) ((uliftLabelEquiv e A i).symm.injective
      ((ha _).symm.trans (hm'.trans (ha _))))

/-- A morphism between `κ`-small objects is isomorphic to the universe lift of a morphism between
`κ`-presentable objects. -/
theorem exists_arrow_iso_of_hasCardinalLT (hκ : Cardinal.aleph0 < κ) {A B : ShapeMarked T'}
    (f : A ⟶ B) [Small.{w} (Σ n : ℕ, A.right _⦋n⦌)] [Small.{w} (Σ n : ℕ, B.right _⦋n⦌)]
    [∀ i, Small.{w} (A.Label i)] [∀ i, Small.{w} (B.Label i)]
    (hA : HasCardinalLT A.right.N κ) (hA' : HasCardinalLT (Σ i, A.Label i) κ)
    (hB : HasCardinalLT B.right.N κ) (hB' : HasCardinalLT (Σ i, B.Label i) κ) :
    ∃ (A₀ B₀ : ShapeMarked T) (g : A₀ ⟶ B₀), IsCardinalPresentable A₀ κ ∧
      IsCardinalPresentable B₀ κ ∧
        Nonempty (Arrow.mk ((uliftFunctor.{w, u} e).map g) ≅ Arrow.mk f) := by
  obtain ⟨A₀, hA₀, ⟨a⟩⟩ := exists_iso_of_hasCardinalLT e hκ A hA hA'
  obtain ⟨B₀, hB₀, ⟨b⟩⟩ := exists_iso_of_hasCardinalLT e hκ B hB hB'
  refine ⟨A₀, B₀, (uliftFunctor.{w, u} e).preimage (a.hom ≫ f ≫ b.inv), hA₀, hB₀,
    ⟨Arrow.isoMk a b ?_⟩⟩
  simp

variable {Z : Type w} {X Y : Z → ShapeMarked T'} (f : ∀ z, X z ⟶ Y z)

/-- The descent of a family of morphisms to the smaller universe. -/
private lemma exists_small_family (hκ : Cardinal.aleph0 < κ)
    [∀ z, Small.{w} (Σ n : ℕ, (X z).right _⦋n⦌)] [∀ z, Small.{w} (Σ n : ℕ, (Y z).right _⦋n⦌)]
    [∀ z i, Small.{w} ((X z).Label i)] [∀ z i, Small.{w} ((Y z).Label i)]
    (hX : ∀ z, HasCardinalLT (X z).right.N κ) (hX' : ∀ z, HasCardinalLT (Σ i, (X z).Label i) κ)
    (hY : ∀ z, HasCardinalLT (Y z).right.N κ) (hY' : ∀ z, HasCardinalLT (Σ i, (Y z).Label i) κ) :
    ∃ (I : MorphismProperty (ShapeMarked T)) (_ : MorphismProperty.IsSmall.{w} I),
      (∀ ⦃A B : ShapeMarked T⦄ (i : A ⟶ B), I i →
        IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ) ∧
      (∀ ⦃M N : ShapeMarked T'⦄ (p : M ⟶ N), (∀ z, HasLiftingProperty (f z) p) ↔
        ∀ ⦃A B : ShapeMarked T⦄ (i : A ⟶ B), I i →
          HasLiftingProperty ((uliftFunctor.{w, u} e).map i) p) ∧
      ∀ M : ShapeMarked T, (∀ ⦃A B : ShapeMarked T⦄ (i : A ⟶ B), I i → ∀ g : A ⟶ M,
        ∃ l, i ≫ l = g) → ∀ z (g : X z ⟶ (uliftFunctor.{w, u} e).obj M), ∃ l, f z ≫ l = g := by
  choose X' hX' eX using fun z ↦ exists_iso_of_hasCardinalLT e hκ (X z) (hX z) (hX' z)
  choose Y' hY' eY using fun z ↦ exists_iso_of_hasCardinalLT e hκ (Y z) (hY z) (hY' z)
  let eX z := (eX z).some
  let eY z := (eY z).some
  let f' z : X' z ⟶ Y' z := (uliftFunctor.{w, u} e).preimage ((eX z).hom ≫ f z ≫ (eY z).inv)
  have hf' z : (uliftFunctor.{w, u} e).map (f' z) = (eX z).hom ≫ f z ≫ (eY z).inv :=
    (uliftFunctor.{w, u} e).map_preimage _
  refine ⟨.ofHoms f', inferInstance, ?_, fun M N p ↦ ⟨fun h ↦ ?_, fun h z ↦ ?_⟩, fun M hM z g ↦ ?_⟩
  · rintro _ _ _ ⟨z⟩
    exact ⟨hX' z, hY' z⟩
  · rintro _ _ _ ⟨z⟩
    have := h z
    rw [hf']
    infer_instance
  · have := h _ (.mk z)
    have hz : f z = (eX z).inv ≫ (uliftFunctor.{w, u} e).map (f' z) ≫ (eY z).hom := by
      rw [hf']
      simp
    rw [hz]
    infer_instance
  · let g' : X' z ⟶ M := (uliftFunctor.{w, u} e).preimage ((eX z).hom ≫ g)
    have hg' : (uliftFunctor.{w, u} e).map g' = (eX z).hom ≫ g :=
      (uliftFunctor.{w, u} e).map_preimage _
    obtain ⟨l, hl⟩ := hM _ (.mk z) g'
    refine ⟨(eY z).inv ≫ (uliftFunctor.{w, u} e).map l, ?_⟩
    have h := congrArg (uliftFunctor.{w, u} e).map hl
    rw [Functor.map_comp, hf', hg', Category.assoc, Category.assoc, cancel_epi] at h
    exact h

/-- The universe lift preserves lifting properties. -/
lemma hasLiftingProperty_map_map {A B M N : ShapeMarked T} (i : A ⟶ B) (p : M ⟶ N)
    [HasLiftingProperty i p] : HasLiftingProperty ((uliftFunctor.{w, u} e).map i)
      ((uliftFunctor.{w, u} e).map p) := by
  let U := uliftFunctor.{w, u} e
  refine ⟨fun {t b} sq ↦ ?_⟩
  have sq' : CommSq (U.preimage t) i p (U.preimage b) := ⟨U.map_injective (by
    rw [U.map_comp, U.map_comp, U.map_preimage, U.map_preimage, sq.w])⟩
  exact ⟨⟨U.map sq'.lift, by rw [← U.map_comp, sq'.fac_left, U.map_preimage], by
    rw [← U.map_comp, sq'.fac_right, U.map_preimage]⟩⟩

/-- **Functorial replacements.** Let `f z` be a small family of morphisms between `κ`-small objects
of a larger universe. There is a functorial replacement `A ⟶ R.obj A` by objects with the extension
property for the `f z`, which lifts against the morphisms against which the `f z` lift, and which
preserves `κ`-filtered colimits. -/
theorem exists_functorial_replacement (hκ : Cardinal.aleph0 < κ)
    [∀ z, Small.{w} (Σ n : ℕ, (X z).right _⦋n⦌)] [∀ z, Small.{w} (Σ n : ℕ, (Y z).right _⦋n⦌)]
    [∀ z i, Small.{w} ((X z).Label i)] [∀ z i, Small.{w} ((Y z).Label i)]
    (hX : ∀ z, HasCardinalLT (X z).right.N κ) (hX' : ∀ z, HasCardinalLT (Σ i, (X z).Label i) κ)
    (hY : ∀ z, HasCardinalLT (Y z).right.N κ) (hY' : ∀ z, HasCardinalLT (Σ i, (Y z).Label i) κ) :
    ∃ (R : ShapeMarked T ⥤ ShapeMarked T) (η : 𝟭 _ ⟶ R),
      (∀ A z (g : X z ⟶ (uliftFunctor.{w, u} e).obj (R.obj A)), ∃ l, f z ≫ l = g) ∧
      (∀ A ⦃M N : ShapeMarked T'⦄ (p : M ⟶ N), (∀ z, HasLiftingProperty (f z) p) →
        HasLiftingProperty ((uliftFunctor.{w, u} e).map (η.app A)) p) ∧
      ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
        PreservesColimitsOfShape J R := by
  obtain ⟨I, _, hI, hI', hI''⟩ := exists_small_family e f hκ hX hX' hY hY'
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType (Fact.out : κ.IsRegular).ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  have := MorphismProperty.isCardinalForSmallObjectArgument_of_isCardinalPresentable I κ
    fun A B i hi ↦ (hI i hi).1
  exact ⟨SmallObject.replacement I κ, SmallObject.toReplacement I κ,
    fun A ↦ hI'' _ fun _ _ ↦ SmallObject.exists_extension_replacement I κ A,
    fun A M N p hp ↦ hasLiftingProperty_uliftFunctor_map e I p ((hI' p).1 hp)
      (SmallObject.llp_rlp_toReplacement_app I κ A),
    fun J _ _ ↦ SmallObject.preservesColimitsOfShape_replacement I κ J hI⟩

/-- **Functorial factorizations.** Let `f z` be a small family of morphisms between `κ`-small
objects of a larger universe. There is a functorial factorization of morphisms into a morphism that
lifts against all morphisms against which the `f z` lift, followed by a morphism against which the
`f z` lift. The functor preserves `κ`-filtered colimits. -/
theorem exists_functorial_factorization (hκ : Cardinal.aleph0 < κ)
    [∀ z, Small.{w} (Σ n : ℕ, (X z).right _⦋n⦌)] [∀ z, Small.{w} (Σ n : ℕ, (Y z).right _⦋n⦌)]
    [∀ z i, Small.{w} ((X z).Label i)] [∀ z i, Small.{w} ((Y z).Label i)]
    (hX : ∀ z, HasCardinalLT (X z).right.N κ) (hX' : ∀ z, HasCardinalLT (Σ i, (X z).Label i) κ)
    (hY : ∀ z, HasCardinalLT (Y z).right.N κ) (hY' : ∀ z, HasCardinalLT (Σ i, (Y z).Label i) κ) :
    ∃ (F : Arrow (ShapeMarked T) ⥤ ShapeMarked T) (i : Arrow.leftFunc ⟶ F)
      (p : F ⟶ Arrow.rightFunc), i ≫ p = Arrow.leftToRight ∧
      (∀ φ z, HasLiftingProperty (f z) ((uliftFunctor.{w, u} e).map (p.app φ))) ∧
      (∀ φ ⦃M N : ShapeMarked T'⦄ (q : M ⟶ N), (∀ z, HasLiftingProperty (f z) q) →
        HasLiftingProperty ((uliftFunctor.{w, u} e).map (i.app φ)) q) ∧
      ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
        PreservesColimitsOfShape J F := by
  obtain ⟨I, _, hI, hI', _⟩ := exists_small_family e f hκ hX hX' hY hY'
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType (Fact.out : κ.IsRegular).ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  have := MorphismProperty.isCardinalForSmallObjectArgument_of_isCardinalPresentable I κ
    fun A B i hi ↦ (hI i hi).1
  refine ⟨SmallObject.iteration I κ ⋙ Arrow.leftFunc,
    Functor.whiskerRight (SmallObject.ιIteration I κ) Arrow.leftFunc,
    { app φ := SmallObject.πObj I κ φ.hom
      naturality _ _ φ := SmallObject.πObj_naturality I κ φ },
    ?_, fun φ ↦ (hI' _).2 fun A B i hi ↦ ?_, fun φ M N q hq ↦ ?_, fun J _ _ ↦ ?_⟩
  · ext1
    ext1 φ
    exact SmallObject.ιObj_πObj I κ φ.hom
  · have : HasLiftingProperty i (SmallObject.πObj I κ φ.hom) := SmallObject.rlp_πObj I κ φ.hom i hi
    exact hasLiftingProperty_map_map e i (SmallObject.πObj I κ φ.hom)
  · exact hasLiftingProperty_uliftFunctor_map e I q ((hI' q).1 hq)
      (SmallObject.llp_rlp_ιObj I κ φ.hom)
  · have := SmallObject.preservesColimitsOfShape_iteration I κ J hI
    have : PreservesColimitsOfShape J (Arrow.leftFunc : Arrow (ShapeMarked T) ⥤ _) :=
      inferInstanceAs (PreservesColimitsOfShape J (Comma.fst _ _))
    infer_instance

end SSet.ShapeMarked
