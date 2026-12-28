/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Opposite
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Universal
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Spectra
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.CocompleteStable
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Point
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConePreservationCurrying
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ConePreservationSmall
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.ConePresentation
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumSketch
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.SmallInner

/-!
# Sheaves of spectra as a quasicategory given by generators and relations

Let `K` be an essentially small simplicial set and let `Fun(K, Sp)` be the quasicategory of functors
from `K` to spectra. We show that there is a map `m` from `K.op` to `Fun(K, Sp)` with the following
property. Let `W` be a class of small cones in `K`, and let `L ⊣ G` be a reflection of `Fun(K, Sp)`
whose local objects are the functors which take the cones in `W` to limit cones. Then the
composite of `m` and `L` is universal among the maps from `K.op` to locally small stable
quasicategories with small colimits which take the opposites of the cones in `W` to colimit cocones.
In other words, sheaves of spectra are generated under small colimits by the objects of `K`, subject
to the relations given by `W`. Since `m` does not depend on `W`, the universal maps for different
classes of cones are compatible with localization.

For the proof, spectra are the functors from `Δ[1] ⊗ staircase` to spaces which preserve the cones
that define spectrum objects. So `Fun(K, Sp)` is a reflective subcategory of the functors from
`(Δ[1] ⊗ staircase) ⊗ K` to spaces, and its universal property follows from that of presheaves of
spaces. For stable targets the first factor can be omitted, since a functor which satisfies its
relations is determined by one value.

## Main results

* `SSet.spectra.exists_forall_isUniversal`: the universal property.

## References

* J. Lurie, *Higher Algebra*, Corollary 1.4.4.5 and §4.8.2.
* J. Lurie, *Higher Topos Theory*, Propositions 5.3.6.2 and 5.5.4.20.
-/

public section

universe w

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  MorphismProperty

namespace SSet.spectra

open QCat ColimitSketch conePreserving

/-- The cones in the second factor preserve those which are given by the first factor only. -/
private lemma preservesCones_prod_bot {K L C : SSet.{w}} {W₁ : ConeClass K} {W₂ : ConeClass L}
    {g : K ⊗ L ⟶ C} (h : PreservesCones (W₁.prod W₂) g) : PreservesCones (W₁.prod (L := L) ⊥) g :=
  (preservesCones_prod_iff g).2 ⟨((preservesCones_prod_iff g).1 h).1,
    fun _ ↦ (preservesCones_iff _ _).2 fun _ _ _ h ↦ False.elim h⟩

/-- The essential image of a composite. -/
private lemma mem_essImage_comp {X Y Z : QCat.{w}} (G : Z ⟶ Y) (E : Y ⟶ X) {y : Y.obj _⦋0⦌}
    (h : (mapHomotopyCategory G.hom).essImage (HomotopyCategory.mk y)) :
    (mapHomotopyCategory (G ≫ E).hom).essImage (HomotopyCategory.mk (E.hom.app _ y)) := by
  obtain ⟨z, ⟨i⟩⟩ := h
  exact ⟨z, ⟨eqToIso (congrArg (·.obj z) (mapHomotopyCategory_comp G.hom E.hom)) ≪≫
    (mapHomotopyCategory E.hom).mapIso i⟩⟩

variable (K : SSet.{w + 1})

/-- Spectra as functors to spaces which preserve cones. -/
private lemma exists_iso_spectra :
    Nonempty (spectra.{w} ≅ (conePreserving spectrumCones smallSpaces.{w} : SSet)) := by
  obtain ⟨x, hx⟩ := HasLimitsOfSize.exists_isTerminalVertex.{w, w + 1} (C := smallSpaces.{w})
  obtain ⟨e, -⟩ := spectrumObjects.exists_iso_spectrumCones hx fun p ↦
    HasLimitsOfSize.exists_isLimit_of_small.{w, w + 1} p
  exact ⟨e⟩

/-- Functors to spectra as functors of two variables to spaces. -/
private noncomputable def embedding :
    (⟨(ihom K).obj spectra.{w}, inferInstance⟩ : QCat.{w + 1}) ⟶
      ⟨(ihom ((Δ[1] ⊗ staircase) ⊗ K)).obj smallSpaces.{w}, inferInstance⟩ :=
  ObjectProperty.homMk ((ihom K).map exists_iso_spectra.some.hom ≫
    uncurryι K smallSpaces.{w} spectrumCones)

private instance : IsFullyFaithful (embedding K).hom :=
  have : IsIso ((ihom K).map exists_iso_spectra.{w}.some.hom) := inferInstance
  inferInstanceAs (IsFullyFaithful (_ ≫ _))

variable {K}

private lemma exists_shapes : ∃ (J : Bool → SSet.{w + 1})
    (_ : ∀ i, (J i).Quasicategory) (_ : ∀ i, Small.{w} (Σ n : ℕ, (J i) _⦋n⦌)),
      ∀ ⦃T : SSet.{w + 1}⦄ (q : T ⟶ (Δ[1] ⊗ staircase) ⊗ K),
        ∀ e ∈ spectrumCones.prod (L := K) ⊥ q, ∃ i, Nonempty (T ≅ J i) := by
  refine ⟨Bool.rec emptyShape Λ[2, 2], ?_, ?_, ?_⟩
  · rintro (_ | _) <;> dsimp <;> infer_instance
  · rintro (_ | _) <;> dsimp <;> infer_instance
  · rintro T q e (⟨q', e', he, -⟩ | ⟨q', e', he, -⟩)
    · obtain h | h := nonempty_iso_of_mem_spectrumCones q' e' he
      exacts [⟨false, h⟩, ⟨true, h⟩]
    · exact False.elim he

private lemma preservesCones_embedding_iff {W : ConeClass K}
    (hW : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), (W q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))
    (F : ((ihom K).obj spectra.{w}) _⦋0⦌) :
    PreservesCones (spectrumCones.prod W) (ihomObj₀Equiv _ _ ((embedding K).hom.app _ F)) ↔
      PreservesCones W (ihomObj₀Equiv _ _ F) := by
  refine (preservesCones_uncurryι_iff (fun J q hq p ↦ ?_) _).trans ?_
  · have := hW q hq
    exact HasLimitsOfSize.exists_isLimit_of_small.{w, w + 1} p
  · refine (Iff.of_eq (congrArg (PreservesCones W) (ihomObj₀Equiv_ihom_map_app _ _ F))).trans ?_
    exact PreservesCones.comp_iff_of_rlp (rlp_of_isIso _ _)

/-- The image of the embedding consists of the functors which are spectra in the first variable. -/
private lemma exists_embedding_app_eq
    {F : ((ihom ((Δ[1] ⊗ staircase) ⊗ K)).obj smallSpaces.{w}) _⦋0⦌}
    (h : PreservesCones (spectrumCones.prod (L := K) ⊥) (ihomObj₀Equiv _ _ F)) :
    ∃ F', (embedding K).hom.app _ F' = F := by
  obtain ⟨e, he⟩ := exists_iso_uncurryι K smallSpaces.{w} spectrumCones
  let e' := (ihom K).mapIso exists_iso_spectra.{w}.some ≪≫ e
  have h' : e'.inv ≫ (embedding K).hom = Subcomplex.ι _ := by
    refine (Iso.inv_comp_eq _).2 ?_
    exact (congrArg (_ ≫ ·) he.symm).trans (Category.assoc _ _ _).symm
  refine ⟨e'.inv.app _ ⟨F, (mem_iff _).2 h⟩, ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h' _) _

variable {A : SSet.{w + 1}} [A.Quasicategory] [Small.{w} (Σ n : ℕ, A _⦋n⦌)] {k : K ⟶ A}
  (hk : IsWeakCategoricalEquivalence k)
include hk

omit [A.Quasicategory] in
private lemma exists_small : ∃ (A : SSet.{w + 1}) (_ : A.Quasicategory)
    (_ : Small.{w} (Σ n : ℕ, A _⦋n⦌)) (k : (Δ[1] ⊗ staircase) ⊗ K ⟶ A),
      IsWeakCategoricalEquivalence k := by
  have : Small.{w} (Σ n : ℕ, ((Δ[1] ⊗ staircase) ⊗ A : SSet.{w + 1}) _⦋n⦌) := by
    have := small_sigma_stdSimplex.{w, w + 1} 1
    have := small_sigma_tensorObj.{w} (X := (Δ[1] : SSet.{w + 1})) (Y := staircase)
    exact small_sigma_tensorObj.{w}
  obtain ⟨B, _, _, i, hi⟩ := exists_small_innerAnodyneExtensions.{w, w + 1}
    ((Δ[1] ⊗ staircase) ⊗ A : SSet.{w + 1})
  exact ⟨B, inferInstance, inferInstance, _,
    (hk.whiskerLeft _).comp (isWeakCategoricalEquivalence_of_innerAnodyneExtensions hi)⟩

/-- **The sketch of spectrum objects can be omitted for stable targets.** -/
private lemma isUniversal_opInclusion_comp {W : ConeClass K}
    (hW : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), (W q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))
    {Z : QCat.{w + 1}} (hZ : cocompleteStable.{w} Z) {n : ((Δ[1] ⊗ staircase) ⊗ K).op ⟶ Z.obj}
    (hn : IsUniversal (X := ofCones.{w} (spectrumCones.prod W)) cocompleteStable.{w} n) :
    IsUniversal (X := ofCones.{w} W) cocompleteStable.{w}
      (opInclusion (opObjEquiv.symm spectrumVertex) ≫ n) := by
  have hi (D : QCat.{w + 1}) (hD : cocompleteStable.{w} D) := by
    have hX : cocompleteStable.{w} ⟨(ofCones.{w} W).functors D.obj, inferInstance⟩ :=
      cocompleteStable_functors_ofCones hk hW hD
    have := hX.1
    exact isRestrictionEquivalence_opInclusion small_of_nonempty_spectrumCones.{w}
      hW (hasColimitsOfShapes_smallShape_iff.2 hD.2.1) _
      (rlp_evalAt_ofCones_spectrumCones ((ofCones.{w} W).functors D.obj))
  exact .of_isRestrictionEquivalence ((hi _ hZ).choose _ hn.isContinuous) fun D hD ↦
    (hi D hD).comp (hn.isRestrictionEquivalence hD)

omit [A.Quasicategory] in
/-- Functors to spectra form a reflective subcategory. -/
private lemma exists_adjunction_embedding :
    ∃ L, Nonempty (Bicategory.Adjunction L (embedding K)) := by
  obtain ⟨B, _, _, l, hl⟩ := exists_small hk
  obtain ⟨J, _, _, hJ⟩ := exists_shapes.{w} (K := K)
  have := isPresentable_ihom_of_isWeakCategoricalEquivalence hl smallSpaces.{w}
  let C : QCat.{w + 1} := ⟨(ihom ((Δ[1] ⊗ staircase) ⊗ K)).obj smallSpaces.{w}, inferInstance⟩
  have : IsPresentable.{w, w + 1} C.obj := this
  obtain ⟨L, adj, -⟩ := (isSmallLocalClass_of_isWeakCategoricalEquivalence hl smallSpaces.{w} J
    hJ).exists_adjunction (C := C)
  obtain ⟨e, he⟩ := exists_iso_uncurryι K smallSpaces.{w} spectrumCones
  let e' := equivalenceOfIso (C := ⟨(ihom K).obj spectra.{w}, inferInstance⟩)
    (D := ⟨conePreserving _ _, inferInstance⟩) ((ihom K).mapIso exists_iso_spectra.some ≪≫ e)
  have h : e'.hom ≫ ObjectProperty.homMk (Subcomplex.ι _) = embedding K := by
    refine (congrArg (· ≫ _) (equivalenceOfIso_hom _)).trans ?_
    ext1
    exact (Category.assoc _ _ _).trans (congrArg ((ihom K).map _ ≫ ·) he)
  exact ⟨L ≫ e'.inv, ⟨h ▸ adj.comp e'.symm.adj⟩⟩

/-- **Generators and relations for sheaves of spectra.** Let `k : K ⟶ A` be a categorical
equivalence to a small quasicategory. There is a map `m` from `K.op` to the functors from `K` to
spectra with the following property. Let `W` be a class of small cones in `K`, and let `L ⊣ G` be a
reflection of the functors from `K` to spectra, such that the essential image of `G` consists of the
functors which take the cones in `W` to limit cones. Then the composite of `m` and `L` is universal
among the maps from `K.op` to locally small stable quasicategories with small colimits which take
the opposites of the cones in `W` to colimit cocones. -/
theorem exists_forall_isUniversal :
    ∃ m : K.op ⟶ (ihom K).obj spectra.{w}, ∀ (W : ConeClass K)
      (_ : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), (W q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))
      (Z : QCat.{w + 1}) (_ : cocompleteStable.{w} Z)
      (L : (⟨(ihom K).obj spectra.{w}, inferInstance⟩ : QCat.{w + 1}) ⟶ Z)
      (G : Z ⟶ (⟨(ihom K).obj spectra.{w}, inferInstance⟩ : QCat.{w + 1}))
      (_ : Bicategory.Adjunction L G) [IsFullyFaithful G.hom],
      (∀ F : ((ihom K).obj spectra.{w}) _⦋0⦌, PreservesCones W (ihomObj₀Equiv _ _ F) ↔
        (mapHomotopyCategory G.hom).essImage (HomotopyCategory.mk F)) →
      IsUniversal (X := ofCones.{w} W) cocompleteStable.{w} (m ≫ L.hom) := by
  obtain ⟨B, _, _, l, hl⟩ := exists_small hk
  obtain ⟨L₀, ⟨adj₀⟩⟩ := exists_adjunction_embedding hk
  obtain ⟨m, hm⟩ := conePreserving.exists_forall_isUniversal hl (Q := cocompleteStable.{w})
    (fun D hD ↦ hD.2.1) fun D hD ↦ hD.2.2
  refine ⟨opInclusion (opObjEquiv.symm spectrumVertex) ≫ m ≫ L₀.hom,
    fun W hW Z hZ L G adj _ hG ↦ ?_⟩
  have := hZ.2.2
  have : IsFullyFaithful (G ≫ embedding K).hom :=
    inferInstanceAs (IsFullyFaithful (G.hom ≫ (embedding K).hom))
  have hm' := hm (spectrumCones.prod W)
    (ConeClass.small_of_prod small_of_nonempty_spectrumCones.{w} hW) Z (L₀ ≫ L)
      (G ≫ embedding K) (adj₀.comp adj) ?_
  · have h := isUniversal_opInclusion_comp hk hW hZ hm'
    have e' : opInclusion (opObjEquiv.symm spectrumVertex) ≫ m ≫ (L₀ ≫ L).hom =
        (opInclusion (opObjEquiv.symm spectrumVertex) ≫ m ≫ L₀.hom) ≫ L.hom := by
      rw [Category.assoc, Category.assoc]
      rfl
    exact (congrArg (IsUniversal (X := ofCones.{w} W) cocompleteStable.{w}) e').mp h
  · intro F
    constructor
    · intro h
      obtain ⟨F, rfl⟩ := exists_embedding_app_eq (preservesCones_prod_bot h)
      exact mem_essImage_comp G (embedding K) ((hG F).1 ((preservesCones_embedding_iff hW F).1 h))
    · rintro ⟨z, ⟨i⟩⟩
      obtain ⟨z, rfl⟩ := z.mk_surjective
      have i' : HomotopyCategory.mk ((embedding K).hom.app _ (G.hom.app _ z)) ≅
          HomotopyCategory.mk F := i
      obtain ⟨a, ha⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨i'⟩
      exact .of_isEquivalence a ha ((preservesCones_embedding_iff hW _).2
        ((hG _).2 ⟨.mk z, ⟨Iso.refl _⟩⟩))

end SSet.spectra
