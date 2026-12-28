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

If `K` is a small quasicategory, then `Fun^W(K, 𝒮)` is a reflective subcategory of the presheaves of
spaces on `K.op`, and this is the universal property of localizations of presheaves. In general, `K`
is replaced by a small quasicategory with the images of the cones in `W`.

## Main results

* `SSet.conePreserving.exists_isUniversal`: the universal property of `Fun^W(K, 𝒮)`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.6.2 and 5.5.4.20.
-/

public section

universe w v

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
private lemma mem_essImage_iff {D : SSet.{w + 1}} [D.Quasicategory] (F : ((ihom K).obj D) _⦋0⦌) :
    (mapHomotopyCategory (conePreserving W D).ι).essImage (HomotopyCategory.mk F) ↔
      PreservesCones W (ihomObj₀Equiv _ _ F) := by
  constructor
  · rintro ⟨G, ⟨i⟩⟩
    obtain ⟨G, rfl⟩ := G.mk_surjective
    obtain ⟨e, he⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨i⟩
    exact .of_isEquivalence e he ((mem_iff _).1 G.property)
  · exact fun h ↦ ⟨.mk ⟨F, (mem_iff _).2 h⟩, ⟨Iso.refl _⟩⟩

variable {ι : Type v} [Small.{w} ι] (J : ι → SSet.{w + 1}) [∀ i, (J i).Quasicategory]
  [∀ i, Small.{w} (Σ n : ℕ, (J i) _⦋n⦌)]
  (hJ : ∀ ⦃T : SSet.{w + 1}⦄ (q : T ⟶ K), ∀ e ∈ W q, ∃ i, Nonempty (T ≅ J i))

include hJ

/-- **Generators and relations for sheaves of spaces.** Let `k : K ⟶ A` be a categorical equivalence
to a small quasicategory, and let `W` be a class of cones in `K` whose shapes are small
quasicategories and form a small set up to isomorphism. Then there is a universal map from `K.op`,
with the opposites of the cones in `W`, to `Fun^W(K, 𝒮)`, among locally small quasicategories with
small colimits. -/
theorem exists_isUniversal [A.Quasicategory] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]
    (hk : IsWeakCategoricalEquivalence k) {Q : ObjectProperty QCat.{w + 1}}
    (hQ : ∀ D, Q D → HasColimitsOfSize.{w, w + 1} D.obj)
    (hQ' : ∀ D, Q D → IsLocallySmall.{w} D.obj) :
    ∃ m : K.op ⟶ conePreserving W smallSpaces.{w},
      IsUniversal (X := ofCones W) Q m := by
  have hW ⦃T : SSet.{w + 1}⦄ (q : T ⟶ K) (h : (W q).Nonempty) : Small.{w} (Σ n : ℕ, T _⦋n⦌) := by
    obtain ⟨e, he⟩ := h
    obtain ⟨i, ⟨t⟩⟩ := hJ q e he
    exact small_map (Equiv.sigmaCongrRight fun n ↦ (t.app (op ⦋n⦌)).toEquiv)
  let k' : K ⟶ A.op.op := k ≫ (opFunctorCompOpFunctorIso.app A).inv
  have hk' : IsWeakCategoricalEquivalence k' := hk.comp (.of_isIso _)
  have : Small.{w} (Σ n : ℕ, A.op.op _⦋n⦌) := inferInstanceAs (Small.{w} (Σ n : ℕ, A _⦋n⦌))
  have : Small.{w} (Σ n : ℕ, A.op _⦋n⦌) := inferInstanceAs (Small.{w} (Σ n : ℕ, A _⦋n⦌))
  let B : QCat.{w + 1} := ⟨A.op.op, inferInstance⟩
  have : Small.{w} (Σ n : ℕ, B.obj _⦋n⦌) := ‹_›
  have hJ' ⦃T : SSet.{w + 1}⦄ (q : T ⟶ B.obj) (e) (he : e ∈ W.map k' q) :
      ∃ i, Nonempty (T ≅ J i) := by
    obtain ⟨q, e, he, -⟩ := he
    exact hJ q e he
  obtain ⟨L, adj, -⟩ := exists_adjunction (K := B) (.id B) (W := W.map k') J hJ' smallSpaces.{w}
  have := conePreserving.isPresentable (K := B) (.id B) (W := W.map k') J hJ' smallSpaces.{w}
  have := IsAccessible.isLocallySmall.{w} (conePreserving (W.map k') smallSpaces.{w} : SSet)
  let X := (ofCones W).map (opFunctor.map k)
  have : Quasicategory X.carrier := inferInstanceAs (Quasicategory A.op)
  have : Small.{w} (Σ n : ℕ, X.carrier _⦋n⦌) := ‹Small.{w} (Σ n : ℕ, A.op _⦋n⦌)›
  have : IsFullyFaithful (conePreserving (W.map k') smallSpaces.{w}).ι := inferInstanceAs
    (IsFullyFaithful (((ihom A.op.op).obj smallSpaces.{w}).fullEnhancedSubcategory _).ι)
  let G : (⟨conePreserving (W.map k') smallSpaces.{w}, inferInstance⟩ : QCat.{w + 1}) ⟶
    ⟨presheaves X.carrier, inferInstance⟩ := ObjectProperty.homMk (Subcomplex.ι _)
  have : IsFullyFaithful G.hom := ‹_›
  have hu := presheaves.isUniversal_reflector (X := X) (L := L) (G := G) adj
    (fun φ ↦ (isContinuous_toOp_iff hW φ).trans (mem_essImage_iff φ).symm) hQ hQ'
  obtain ⟨g, -, hg⟩ := exists_isCatEquiv_map hk' W smallSpaces.{w}
  have hu' := hu.comp hg
  exact ⟨opFunctor.map k ≫ _, .of_isRestrictionEquivalence (X := ofCones W)
    ((isContinuous_map_iff (X := ofCones W) _).1 hu'.isContinuous) fun D hD ↦
      (isRestrictionEquivalence_map (ofCones W) hk.op).comp (hu'.isRestrictionEquivalence hD)⟩

end SSet.conePreserving
