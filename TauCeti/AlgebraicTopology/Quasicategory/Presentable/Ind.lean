/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.IdempotentCompletion
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.RetractClosure
import TauCeti.AlgebraicTopology.Quasicategory.Localization.IndCompletion
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RaiseCardinal

/-!
# Categories with small colimits as compact objects

Let `A` be an essentially small idempotent complete quasicategory with `κ`-small colimits. We show
that `A` is the quasicategory of `κ`-compact objects of a `κ`-presentable quasicategory, as soon as
there is a fully faithful functor `j` from `A` to some locally small quasicategory `C` with small
colimits, whose values are `κ`-compact and generate `C` under small colimits
(`SSet.exists_isCategoricalEquivalence_compactPart`). The functor `j` need not preserve colimits.
The basic example for `C` is the quasicategory of presheaves of spaces on `A`.

The `κ`-presentable quasicategory is the accessible localization of `C` which is constructed in
`TauCeti.AlgebraicTopology.Quasicategory.Localization.IndCompletion`.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 5.5.1.1 and Proposition 5.5.7.10.
-/

public section

open CategoryTheory Opposite Simplicial

universe w u

namespace SSet

open HomotopyCategory QCat

variable {κ : Cardinal.{w}}

private lemma isWeakHomotopyEquivalence_map_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b f))
    (hg : ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b g)) (a b : X _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map a b (f ≫ g)) := by
  have := hf a b
  have := hg (f.app _ a) (f.app _ b)
  rw [rightMappingSpace.map_comp]
  infer_instance

/-- A functor whose composite with a fully faithful functor `i` is fully faithful and has the same
essential image as `i` is a categorical equivalence. -/
private lemma isCategoricalEquivalence_of_comp {X Y Z : QCat.{u}} (f : X ⟶ Y) (i : Y ⟶ Z)
    [IsFullyFaithful i.hom]
    (hi : ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b i.hom))
    (hfi : ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b (f.hom ≫ i.hom)))
    (hs : ∀ y, ∃ x, Nonempty (mk (i.hom.app _ (f.hom.app _ x)) ≅ mk (i.hom.app _ y))) :
    IsCategoricalEquivalence f := by
  refine (isCategoricalEquivalence_iff f).2 ⟨fun a b ↦ ?_, fun y ↦ ?_⟩
  · have := hi (f.hom.app _ a) (f.hom.app _ b)
    have h := hfi a b
    rw [rightMappingSpace.map_comp] at h
    exact .of_postcomp _ (rightMappingSpace.map (f.hom.app _ a) (f.hom.app _ b) i.hom)
  · obtain ⟨x, ⟨e⟩⟩ := hs y
    exact ⟨x, nonempty_iso_mk_iff.1 ⟨(mapHomotopyCategory i.hom).preimageIso e⟩⟩

/-- **Realization by compact objects.** Let `A` be an essentially small idempotent complete
quasicategory with `κ`-small colimits, and let `j : A ⟶ C` be a fully faithful functor to a
locally small quasicategory with small colimits whose values are `κ`-compact and generate `C` under
small colimits.
Then `A` is equivalent to the quasicategory of `κ`-compact objects of a `κ`-presentable
quasicategory. -/
theorem exists_isCategoricalEquivalence_compactPart {A C : QCat.{max w u}}
    (hκ : κ.IsRegular) (hA : IsRexObject κ A) [IsLocallySmall.{w} C.obj]
    [HasColimitsOfSize.{w, u} C.obj] (j : A ⟶ C)
    (hj : ∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b j.hom))
    (hc : ∀ a, IsCardinalCompact (j.hom.app _ a) κ)
    (hgen : ∀ x : C.obj _⦋0⦌, ∃ K : SSet.{max w u}, Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧
      ∃ p : K ⟶ C.obj, (∀ k : K _⦋0⦌, ∃ a, j.hom.app _ a = p.app _ k) ∧ ∃ c, coslice.IsColimit p c ∧
        Nonempty (mk x ≅ mk ((coslice.π p).app _ c))) :
    ∃ D : QCat.{max w u}, cardinalPresentableObjects.{w, u} κ D ∧
      ∃ f : A ⟶ compactPart D κ, IsCategoricalEquivalence f := by
  let P (x : C.obj _⦋0⦌) : Prop := ∃ a, j.hom.app _ a = x
  have hP (x) (hx : P x) : IsCardinalCompact x κ := by
    obtain ⟨a, rfl⟩ := hx
    exact hc a
  -- The full subcategory on the image of `j` is equivalent to `A`.
  let S : QCat.{max w u} := ⟨C.obj.fullEnhancedSubcategory P, inferInstance⟩
  let g : A ⟶ S := ObjectProperty.homMk (Subcomplex.lift j.hom
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ ⟨a, rfl⟩))
  have hι {X : SSet.{max w u}} [X.Quasicategory] (Q : X _⦋0⦌ → Prop) (a b) :
      IsWeakHomotopyEquivalence (rightMappingSpace.map a b (X.fullEnhancedSubcategory Q).ι) := by
    have := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι Q a b
    infer_instance
  have hg : IsCategoricalEquivalence g := by
    let i : S ⟶ C := ObjectProperty.homMk (C.obj.fullEnhancedSubcategory P).ι
    have : IsFullyFaithful i.hom :=
      inferInstanceAs (IsFullyFaithful (C.obj.fullEnhancedSubcategory P).ι)
    refine isCategoricalEquivalence_of_comp g i (hι P) (fun a b ↦ ?_) fun y ↦ ?_
    · exact hj a b
    · obtain ⟨a, ha⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 y.property
      exact ⟨a, ⟨eqToIso (congrArg mk ha)⟩⟩
  have : HasCardinalSmallColimits (C.obj.fullEnhancedSubcategory P : SSet) κ := by
    have := hA.hasCardinalSmallColimits
    obtain ⟨e, _⟩ := (isCategoricalEquivalence_iff_exists_equivalence g).1 hg
    exact ((isCategoricalEquivalence_iff_exists_equivalence _).2
      ⟨e.symm, rfl⟩).hasCardinalSmallColimits
  have : IsIdempotentComplete (C.obj.fullEnhancedSubcategory P : SSet) :=
    hg.isIdempotentComplete_iff.1 hA.isIdempotentComplete
  have : EssentiallySmall.{w} (C.obj.fullEnhancedSubcategory P : SSet).HomotopyCategory := by
    have := hg.isEquivalence_mapHomotopyCategory
    exact (essentiallySmall_congr (mapHomotopyCategory g.hom).asEquivalence).1 hA.essentiallySmall
  have := isCardinalAccessible_of_isCardinalCompact.{w, u} C.obj hκ P hP hgen
  let W := compactLocalEquivalences P κ
  obtain ⟨h₁, h₂, h₃⟩ := isCardinalAccessible_localObjects_compactLocalEquivalences hP hgen
  have h₄ := (hasCompactEndpoints_compactLocalEquivalences P κ).isPresentable_localObjects
  let l : A.obj ⟶ (localObjects W : SSet) := Subcomplex.lift j.hom
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦
      isLocalObject_compactLocalEquivalences κ ⟨a, rfl⟩)
  let f : A ⟶ compactPart (locals W) κ := ObjectProperty.homMk (Subcomplex.lift l (by
    rw [compactObjects_eq]
    exact (range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ h₂ _ ⟨a, rfl⟩))
  refine ⟨locals W, ⟨h₁, h₄.toHasColimitsOfSize⟩, f, ?_⟩
  have hι' (K : (localObjects W : SSet).Subcomplex) (Q) (hK : K = fullEnhancedSubcategory _ Q)
      (a b) : IsWeakHomotopyEquivalence (rightMappingSpace.map a b K.ι) := by
    subst hK
    exact hι Q a b
  have : IsFullyFaithful (compactPartι (locals W) κ).hom := by
    change IsFullyFaithful ((localObjects W : SSet).compactObjects κ).ι
    rw [compactObjects_eq]
    infer_instance
  have hi : IsFullyFaithful (localObjects W).ι := inferInstance
  have : IsFullyFaithful (compactPartι (locals W) κ ≫ localIncl W).hom :=
    IsFullyFaithful.comp (compactPartι (locals W) κ).hom (localObjects W).ι
  refine isCategoricalEquivalence_of_comp f (compactPartι (locals W) κ ≫ localIncl W)
    (fun a b ↦ ?_) (fun a b ↦ hj a b) fun y ↦ ?_
  · exact isWeakHomotopyEquivalence_map_comp _ _ (hι' _ _ (compactObjects_eq _ κ))
      (hι (IsLocalObject W)) a b
  -- A compact object of the localization is a retract of a value of `j`, hence such a value.
  obtain ⟨z, hz, ⟨r⟩⟩ := (h₃.isCardinalCompact_iff h₂ _).1
    ((mem_compactObjects_obj_zero_iff _).1 y.property)
  obtain ⟨_, ⟨a, rfl⟩, ⟨e⟩⟩ := (retractClosure_iff_exists_iso (P := P) _).1
    ((retractClosure_iff _ _).2 ⟨_, hz, ⟨r.map (mapHomotopyCategory (localObjects W).ι)⟩⟩)
  exact ⟨a, ⟨e.symm⟩⟩

/-- An object of `RexCardinal κ` is equivalent to a value of `compactObjectsFunctor κ`, if it is
categorically equivalent to the quasicategory of `κ`-compact objects of a `κ`-presentable
quasicategory. -/
theorem exists_isEquivalence_compactObjectsFunctor {A D : QCat.{max w u}}
    (hA : IsRexObject κ A) (hD : cardinalPresentableObjects.{w, u} κ D) (f : A ⟶ compactPart D κ)
    (hf : IsCategoricalEquivalence f) :
    ∃ (x : PrLCardinal.{w, u} κ _⦋0⦌) (e : Edge ((compactObjectsFunctor.{w, u} κ).app _ x)
      (CatInftyΔ.vertex _ _ A hA)), e.IsEquivalence := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  have hW {X Y : QCat.{max w u}} (G : X ⟶ Y) (hG : IsCategoricalEquivalence G) :
      preservesCardinalSmallColimits.{w} κ G := by
    obtain ⟨_, _, ⟨a⟩, _⟩ := hG.exists_mutual_adjunction
    refine ⟨fun K _ p q h c hc ↦ ?_⟩
    rw [Category.id_comp] at h
    subst h
    exact a.leftAdjoint_isColimit_map hc
  have he : IsCategoricalEquivalence e.inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  exact ⟨CatInftyΔ.vertex _ _ D hD, .ofEq _ (compactObjectsFunctor_app_vertex κ hD).symm rfl,
    (Edge.isEquivalence_ofEq_iff _ _).2 (CatInftyΔ.isEquivalence_edgeEquiv_symm _ _
      hD.isRexObject_compactPart hA he (hW _ he) hW)⟩

/-- **Gabriel–Ulmer duality, reduced to the existence of presheaves.** Suppose that every object `A`
of `RexCardinal κ` has a fully faithful functor to a locally small quasicategory with small
colimits, whose values are `κ`-compact and generate under small colimits, such as the Yoneda
embedding. Then `C ↦ C^κ` is a categorical equivalence from `PrLCardinal κ` to `RexCardinal κ`. -/
theorem isCategoricalEquivalence_compactObjectsFunctor_of_exists (hκ : κ.IsRegular)
    (h : ∀ A : QCat.{max w u}, IsRexObject κ A → ∃ (C : QCat.{max w u})
      (_ : IsLocallySmall.{w} C.obj) (_ : HasColimitsOfSize.{w, u} C.obj) (j : A ⟶ C),
      (∀ a b, IsWeakHomotopyEquivalence (rightMappingSpace.map a b j.hom)) ∧
      (∀ a, IsCardinalCompact (j.hom.app _ a) κ) ∧
      ∀ x : C.obj _⦋0⦌, ∃ K : SSet.{max w u}, Small.{w} (Σ n : ℕ, K _⦋n⦌) ∧
        ∃ p : K ⟶ C.obj, (∀ k : K _⦋0⦌, ∃ a, j.hom.app _ a = p.app _ k) ∧
          ∃ c, coslice.IsColimit p c ∧ Nonempty (mk x ≅ mk ((coslice.π p).app _ c))) :
    IsCategoricalEquivalence (X := ⟨PrLCardinal.{w, u} κ, inferInstance⟩)
      (Y := ⟨RexCardinal.{w, max w u} κ, inferInstance⟩)
      (ObjectProperty.homMk (compactObjectsFunctor.{w, u} κ)) := by
  refine (isCategoricalEquivalence_iff _).2
    ⟨isWeakHomotopyEquivalence_rightMappingSpace_map_compactObjectsFunctor κ, fun y ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ : ∃ (A : QCat.{max w u}) (hA : IsRexObject.{w} κ A),
      CatInftyΔ.vertex _ _ A hA = y := by
    let E := CatInftyΔ.objEquiv (IsRexObject.{w, max w u} κ) (preservesCardinalSmallColimits.{w} κ)
    exact ⟨(E y).val, (E y).property, E.injective (CatInftyΔ.objEquiv_vertex _ _ _ _)⟩
  obtain ⟨C, _, _, j, hj, hc, hgen⟩ := h A hA
  obtain ⟨D, hD, f, hf⟩ := exists_isCategoricalEquivalence_compactPart hκ hA j hj hc hgen
  exact exists_isEquivalence_compactObjectsFunctor hA hD f hf

end SSet
