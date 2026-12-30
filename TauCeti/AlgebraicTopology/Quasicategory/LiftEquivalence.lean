/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.LiftCategory

/-!
# Fibrewise equivalences and categories of lifts

Let `F : X ⟶ Y` be a functor of coCartesian fibrations over `B` which is an equivalence on fibres.
Then composition with `F` is an equivalence between the homotopy categories of lifts of a map
`r : K ⟶ B` to `X` and to `Y`.

## Main results

* `SSet.LiftCategory.isEquivalence_functorOfMap`
* `SSet.CoCartesianFunctor.IsFiberwiseEquivalence.isEquivalence_push`

## References

* J. Lurie, *Higher Topos Theory*, Propositions 3.1.3.5 and 3.3.1.5.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

open HomotopyCategory

/-- Simplicial sets of lifts preserve trivial fibrations over the base. -/
lemma ihomOver.rlp_map {X Y B K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {F : X ⟶ Y} (hF : F ≫ q = p)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp F) (r : K ⟶ B) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (ihomOver.map F hF r) := by
  intro A A' i hi
  have : Mono i := hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have w : (homEquiv f).val ≫ F = K ◁ i ≫ (homEquiv g).val := by
    rw [← homEquiv_comp_map_coe _ hF, sq.w, homEquiv_comp_coe]
  have : Mono (K ◁ i) := by
    have (n : SimplexCategoryᵒᵖ) : Mono ((K ◁ i).app n) := by
      rw [mono_iff_injective]
      intro x y (h : ((x.1, i.app n x.2) : K.obj n × A'.obj n) = (y.1, i.app n y.2))
      exact Prod.ext (Prod.mk.inj h).1
        ((mono_iff_injective (i.app n)).1 inferInstance (Prod.mk.inj h).2)
    exact NatTrans.mono_of_mono_app _
  have := h (K ◁ i) (.infer_property _)
  have sq' : CommSq (homEquiv f).val (K ◁ i) F (homEquiv g).val := ⟨w⟩
  refine ⟨⟨⟨homEquiv.symm ⟨sq'.lift, ?_⟩, hom_ext ?_, hom_ext ?_⟩⟩⟩
  · rw [show sq'.lift ≫ p = sq'.lift ≫ F ≫ q by rw [hF], sq'.fac_right_assoc,
      (homEquiv g).property]
  · rw [homEquiv_comp_coe, Equiv.apply_symm_apply, sq'.fac_left]
  · rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, sq'.fac_right]

namespace LiftCategory

variable {X Y B K K' : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : K ⟶ B}

instance isEquivalence_inducedFunctor : (inducedFunctor fun a : {a : K ⟶ X // a ≫ p = r} ↦
    HomotopyCategory.mk (X := (ihomOver p r : SSet))
      (ihomOver.obj₀Equiv.symm a)).IsEquivalence where
  essSurj := ⟨fun x ↦ by
    obtain ⟨x, rfl⟩ : ∃ y, HomotopyCategory.mk y = x := ⟨_, rfl⟩
    exact ⟨ihomOver.obj₀Equiv x, ⟨eqToIso (congrArg HomotopyCategory.mk
      (ihomOver.obj₀Equiv.symm_apply_apply x))⟩⟩⟩

/-- The functor given by an equivalence of simplicial sets of lifts is an equivalence. -/
theorem isEquivalence_functorOfMap {B' : SSet.{u}} {q : Y ⟶ B'} {r' : K' ⟶ B'}
    (Ξ : (ihomOver p r : SSet) ⟶ ihomOver q r')
    (o : LiftCategory p r → LiftCategory q r')
    (h : ∀ a, Ξ.app _ (ihomOver.obj₀Equiv.symm a) = ihomOver.obj₀Equiv.symm (o a))
    [(mapHomotopyCategory Ξ).IsEquivalence] : (functorOfMap Ξ o h).IsEquivalence := by
  let I : LiftCategory p r ⥤ _ := inducedFunctor _
  let I' : LiftCategory q r' ⥤ _ := inducedFunctor _
  let e : I ⋙ mapHomotopyCategory Ξ ≅ functorOfMap Ξ o h ⋙ I' :=
    NatIso.ofComponents (fun a ↦ eqToIso (congrArg HomotopyCategory.mk (h a))) fun φ ↦ by
      simp [I, I', functorOfMap]
  have : I.IsEquivalence := isEquivalence_inducedFunctor
  have : I'.IsEquivalence := isEquivalence_inducedFunctor
  have := Functor.isEquivalence_of_iso e
  exact Functor.isEquivalence_of_comp_right _ I'

/-- Composition with a trivial fibration over the base is an equivalence. -/
lemma isEquivalence_push_of_rlp [InnerFibration p] [InnerFibration q] {F : X ⟶ Y} (hF : F ≫ q = p)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp F) (r : K ⟶ B) :
    (push F hF r).IsEquivalence := by
  have h' := QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨(ihomOver p r : SSet), inferInstance⟩) (Y := ⟨(ihomOver q r : SSet), inferInstance⟩)
      (p := ObjectProperty.homMk (ihomOver.map F hF r)) (ihomOver.rlp_map hF h r)
  have : (mapHomotopyCategory (ihomOver.map F hF r)).IsEquivalence :=
    h'.isEquivalence_mapHomotopyCategory
  exact isEquivalence_functorOfMap _ _ _

/-- The functors of lifts given by equal maps are isomorphic. -/
noncomputable def pushCongr {F F' : X ⟶ Y} (h : F = F') (hF : F ≫ q = p) (r : K ⟶ B) :
    push F hF r ≅ push F' (h ▸ hF) r :=
  NatIso.ofComponents (fun a ↦ eqToIso (Subtype.ext (congrArg (a.val ≫ ·) h))) (by
    subst h
    simp)

/-- The functors of lifts are compatible with composition. -/
noncomputable def pushComp [InnerFibration p] {Z : SSet.{u}} {t : Z ⟶ B} (F : X ⟶ Y)
    (hF : F ≫ q = p) (G : Y ⟶ Z) (hG : G ≫ t = q) (r : K ⟶ B) :
    push F hF r ⋙ push G hG r ≅ push (F ≫ G) (by rw [Category.assoc, hG, hF]) r :=
  NatIso.ofComponents (fun a ↦ Iso.refl ((push (F ≫ G) (by rw [Category.assoc, hG, hF]) r).obj a))
    fun φ ↦ (Category.comp_id _).trans ((push_map_push_map F hF G hG φ).trans
      (Category.id_comp _).symm)

/-- The identity acts as the identity. -/
noncomputable def pushId [InnerFibration p] (r : K ⟶ B) :
    push (𝟙 X) (Category.id_comp p) r ≅ 𝟭 (LiftCategory p r) :=
  NatIso.ofComponents (fun a ↦ Iso.refl a) fun φ ↦ (Category.comp_id _).trans
    ((push_id_map φ).trans (Category.id_comp _).symm)

end LiftCategory

open LiftCategory

/-- **Fibrewise equivalences induce equivalences of the homotopy categories of lifts.** -/
theorem CoCartesianFunctor.IsFiberwiseEquivalence.isEquivalence_push {X Y B K : SSet.{u}}
    {p : X ⟶ B} {q : Y ⟶ B} [B.Quasicategory] [CoCartesianFibration p] [CoCartesianFibration q]
    {F : CoCartesianFunctor p q} (hF : F.IsFiberwiseEquivalence) (r : K ⟶ B) :
    (push F.hom F.hom_comp r).IsEquivalence := by
  obtain ⟨P, ρ, u, c, hρ, hu, hcρ, hcu, hw⟩ := F.exists_factorization hF
  have := (CategoricalFibration.of_rlp_monomorphisms hρ).toInnerFibration
  have : InnerFibration (ρ ≫ p) :=
    ⟨innerFibrations.comp_mem _ _ (mem_innerFibrations ρ) (mem_innerFibrations p)⟩
  have hc : c ≫ ρ ≫ p = p := by rw [reassoc_of% hcρ]
  have h₁ : (push ρ rfl r).IsEquivalence := isEquivalence_push_of_rlp (p := ρ ≫ p) (q := p) rfl hρ r
  have h₂ : (push u hw r).IsEquivalence := isEquivalence_push_of_rlp hw hu r
  have h₃ : (push c hc r).IsEquivalence := by
    have := Functor.isEquivalence_of_iso ((pushComp c hc ρ rfl r).trans
      ((pushCongr hcρ _ r).trans (pushId r))).symm
    exact Functor.isEquivalence_of_comp_right _ (push ρ rfl r)
  exact Functor.isEquivalence_of_iso ((pushComp c hc u hw r).trans (pushCongr hcu _ r))

end SSet
