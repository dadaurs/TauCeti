/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pushforward
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.SketchUniversal
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Spectra

/-!
# Sheaves of spaces as a quasicategory given by generators and relations

Let `K` be an essentially small simplicial set with a class `W` of small cones, and let
`Fun^W(K, 𝒮)` be the quasicategory of functors from `K` to spaces which take the cones in `W` to
limit cones. We show that `Fun^W(K, 𝒮)` is generated under small colimits by `K.op`, subject to
the relations that the opposites of the cones in `W` become colimit cocones.

More precisely, there is one map `m` from `K.op` to the quasicategory `Fun(K, 𝒮)` of all functors
such that for every class `W` and every reflection `L ⊣ G` whose local objects are the functors
which take the cones in `W` to limit cones, the composite of `m` and `L` is the universal map. So the
universal maps for different classes of cones are compatible with localization.

If `K` is a small quasicategory, then this is the universal property of localizations of presheaves
of spaces on `K.op`. In general, `K` is replaced by a small quasicategory with the images of the
cones in `W`.

## Main results

* `SSet.conePreserving.mem_essImage_ι_iff`: the essential image of `Fun^W(K, D)` in `Fun(K, D)`.
* `SSet.conePreserving.exists_forall_isUniversal`: the universal property.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.6.2 and 5.5.4.20.
-/

public section

universe w

open CategoryTheory MonoidalClosed Opposite Simplicial

namespace SSet.conePreserving

open QCat ColimitSketch

variable {K A : SSet.{w + 1}} {k : K ⟶ A} {W : ConeClass K}

variable (hW : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), (W q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))

include hW in
/-- A presheaf on `A.op` takes the images of the opposites of the cones in `W` to limit cones
exactly when the corresponding functor on `A` takes the images of the cones in `W` to limit
cones. -/
private lemma isContinuous_toOp_iff (φ : (presheaves A.op) _⦋0⦌) :
    ((ofCones W).map (opFunctor.map k)).IsContinuous (presheaves.toOp φ) ↔
      PreservesCones (W.map (k ≫ (opFunctorCompOpFunctorIso.app A).inv))
        (ihomObj₀Equiv A.op.op smallSpaces.{w} φ) := by
  rw [preservesCones_map_iff, ← isContinuous_ofCones_map_iff hW]
  exact isContinuous_map_iff (X := ofCones W) _

/-- The essential image of the inclusion of `Fun^W(K, D)`. -/
lemma mem_essImage_ι_iff {D : SSet.{w + 1}} [D.Quasicategory] (F : ((ihom K).obj D) _⦋0⦌) :
    (mapHomotopyCategory (conePreserving W D).ι).essImage (HomotopyCategory.mk F) ↔
      PreservesCones W (ihomObj₀Equiv _ _ F) := by
  constructor
  · rintro ⟨G, ⟨i⟩⟩
    obtain ⟨G, rfl⟩ := G.mk_surjective
    obtain ⟨e, he⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨i⟩
    exact .of_isEquivalence e he ((mem_iff _).1 G.property)
  · exact fun h ↦ ⟨.mk ⟨F, (mem_iff _).2 h⟩, ⟨Iso.refl _⟩⟩

/-- An object `φ` lies in the essential image of `G ≫ e⁻¹`, for an equivalence `e`, exactly when
`e φ` lies in the essential image of `G`. -/
private lemma mem_essImage_comp_inv_iff {X Y Z : QCat.{w + 1}} (e : Bicategory.Equivalence X Y)
    (G : Z ⟶ Y) (φ : X.obj _⦋0⦌) :
    (mapHomotopyCategory (G ≫ e.inv).hom).essImage (HomotopyCategory.mk φ) ↔
      (mapHomotopyCategory G.hom).essImage (HomotopyCategory.mk (e.hom.hom.app _ φ)) := by
  have : (mapHomotopyCategory e.hom.hom).IsEquivalence :=
    ((isCategoricalEquivalence_iff_exists_equivalence _).2
      ⟨e, rfl⟩).isEquivalence_mapHomotopyCategory
  let a := e.adj.mapHomotopyCategory
  let e' := a.toEquivalence
  let c (z : Z.obj.HomotopyCategory) : (mapHomotopyCategory (G ≫ e.inv).hom).obj z ≅
      (mapHomotopyCategory e.inv.hom).obj ((mapHomotopyCategory G.hom).obj z) :=
    eqToIso (congrArg (·.obj z) (mapHomotopyCategory_comp G.hom e.inv.hom))
  constructor
  · rintro ⟨z, ⟨i⟩⟩
    let i' := (mapHomotopyCategory e.hom.hom).mapIso ((c z).symm ≪≫ i)
    exact ⟨z, ⟨(e'.counitIso.app ((mapHomotopyCategory G.hom).obj z)).symm ≪≫ i'⟩⟩
  · rintro ⟨z, ⟨i⟩⟩
    let i' := (mapHomotopyCategory e.inv.hom).mapIso i
    exact ⟨z, ⟨c z ≪≫ i' ≪≫ (e'.unitIso.app (HomotopyCategory.mk φ)).symm⟩⟩

/-- Universal maps can be restricted along categorical equivalences. -/
private lemma isUniversal_comp_of_map {X : ColimitSketch smallShape.{w, w + 1}} {A : SSet.{w + 1}}
    {k : X.carrier ⟶ A} (hk : IsWeakCategoricalEquivalence k) {Q : ObjectProperty QCat.{w + 1}}
    {B : SSet.{w + 1}} {m : A ⟶ B} (hm : IsUniversal (X := X.map k) Q m) :
    IsUniversal (X := X) Q (k ≫ m) :=
  .of_isRestrictionEquivalence ((isContinuous_map_iff _).1 hm.isContinuous) fun _ hD ↦
    (isRestrictionEquivalence_map X hk).comp (hm.isRestrictionEquivalence hD)

/-- The universal property of reflective subcategories of a quasicategory which is equivalent to
presheaves. -/
private lemma isUniversal_comp_equivalence {X : ColimitSketch smallShape.{w, w + 1}}
    [Quasicategory X.carrier] [Small.{w} (Σ n : ℕ, X.carrier _⦋n⦌)] {Y Z : QCat.{w + 1}}
    [IsLocallySmall.{w} Z.obj]
    (e : Bicategory.Equivalence (⟨presheaves X.carrier, inferInstance⟩ : QCat.{w + 1}) Y)
    {L : Y ⟶ Z} {G : Z ⟶ Y} (adj : Bicategory.Adjunction L G) [IsFullyFaithful G.hom]
    (hG : ∀ φ : (presheaves X.carrier) _⦋0⦌, X.IsContinuous (presheaves.toOp φ) ↔
      (mapHomotopyCategory G.hom).essImage (HomotopyCategory.mk (e.hom.hom.app _ φ)))
    {Q : ObjectProperty QCat.{w + 1}} (hQ : ∀ D, Q D → HasColimitsOfSize.{w, w + 1} D.obj)
    (hQ' : ∀ D, Q D → IsLocallySmall.{w} D.obj) :
    IsUniversal (X := X) Q (yonedaEmbedding X.carrier ≫ e.hom.hom ≫ L.hom) := by
  have he' : IsCategoricalEquivalence e.inv :=
    (isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩
  have := he'.isFullyFaithful
  have : IsFullyFaithful (G ≫ e.inv).hom := inferInstanceAs (IsFullyFaithful (G.hom ≫ e.inv.hom))
  exact presheaves.isUniversal_reflector (X := X) (e.adj.comp adj)
    (fun φ ↦ (hG φ).trans (mem_essImage_comp_inv_iff e G φ).symm) hQ hQ'

/-- **Generators and relations for reflective subcategories of functors to spaces.** Let
`k : K ⟶ A` be a categorical equivalence to a small quasicategory. There is a map `m` from `K.op` to
the functors from `K` to spaces with the following property. Let `W` be a class of small cones
in `K`, and let `L ⊣ G` be a reflection of the functors from `K` to spaces, such that the essential
image of `G` consists of the functors which take the cones in `W` to limit cones. Then the composite
of `m` and `L` is universal among the maps from `K.op` to locally small quasicategories with
small colimits which take the opposites of the cones in `W` to colimit cocones. -/
theorem exists_forall_isUniversal [A.Quasicategory] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]
    (hk : IsWeakCategoricalEquivalence k) {Q : ObjectProperty QCat.{w + 1}}
    (hQ : ∀ D, Q D → HasColimitsOfSize.{w, w + 1} D.obj)
    (hQ' : ∀ D, Q D → IsLocallySmall.{w} D.obj) :
    ∃ m : K.op ⟶ (ihom K).obj smallSpaces.{w}, ∀ (W : ConeClass K)
      (_ : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), (W q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))
      (Z : QCat.{w + 1}) [IsLocallySmall.{w} Z.obj]
      (L : (⟨(ihom K).obj smallSpaces.{w}, inferInstance⟩ : QCat.{w + 1}) ⟶ Z)
      (G : Z ⟶ (⟨(ihom K).obj smallSpaces.{w}, inferInstance⟩ : QCat.{w + 1}))
      (_ : Bicategory.Adjunction L G) [IsFullyFaithful G.hom],
      (∀ F : ((ihom K).obj smallSpaces.{w}) _⦋0⦌, PreservesCones W (ihomObj₀Equiv _ _ F) ↔
        (mapHomotopyCategory G.hom).essImage (HomotopyCategory.mk F)) →
      IsUniversal (X := ofCones W) Q (m ≫ L.hom) := by
  let k' : K ⟶ A.op.op := k ≫ (opFunctorCompOpFunctorIso.app A).inv
  have hk' : IsWeakCategoricalEquivalence k' := hk.comp (.of_isIso _)
  have : Small.{w} (Σ n : ℕ, A.op _⦋n⦌) := inferInstanceAs (Small.{w} (Σ n : ℕ, A _⦋n⦌))
  let E : (⟨presheaves A.op, inferInstance⟩ : QCat.{w + 1}) ⟶
    ⟨(ihom K).obj smallSpaces.{w}, inferInstance⟩ :=
      ObjectProperty.homMk ((pre k').app smallSpaces.{w})
  have hE : IsCategoricalEquivalence E := hk' smallSpaces.{w}
  obtain ⟨e, he⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hE
  refine ⟨opFunctor.map k ≫ yonedaEmbedding A.op ≫ e.hom.hom, fun W hW Z _ L G adj _ hG ↦ ?_⟩
  let X := (ofCones W).map (opFunctor.map k)
  have : Quasicategory X.carrier := inferInstanceAs (Quasicategory A.op)
  have : Small.{w} (Σ n : ℕ, X.carrier _⦋n⦌) := ‹Small.{w} (Σ n : ℕ, A.op _⦋n⦌)›
  have hu := isUniversal_comp_equivalence (X := X) e adj (fun φ ↦ ?_) hQ hQ'
  · have h := isUniversal_comp_of_map (X := ofCones W) hk.op hu
    exact (congrArg (IsUniversal (X := ofCones W) Q) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).mpr h
  · refine (isContinuous_toOp_iff hW φ).trans ?_
    refine (preservesCones_map_iff _).trans ((Iff.of_eq
      (congrArg (PreservesCones W) (ihomObj₀Equiv_pre_app_app k' φ).symm)).trans ?_)
    refine (hG _).trans (Iff.of_eq ?_)
    rw [he]
    rfl

end SSet.conePreserving
