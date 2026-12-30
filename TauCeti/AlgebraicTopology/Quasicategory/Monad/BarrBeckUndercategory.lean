/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.DiagonalUniversal
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLurie
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalTransformation
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Initial
import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckComparison
import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckLeftFibration

/-!
# Monadic functors and undercategories

Let `U : D ⟶ E` be a functor of quasicategories and `s` an initial object of `D`. Then `U` lifts to
a functor `D ⟶ E_{U s/}` which sends an object `d` to the image of the map `s ⟶ d`. Suppose that `U`
is monadic, that `E` has coproducts, and that the free object `d` on an object `B` of `E` is the
coproduct of `U s` and `B`, by the images of `s ⟶ d` and the unit. Then the monads of `D` and of
`E_{U s/}` over `E` agree, and `D ⟶ E_{U s/}` is a categorical equivalence.

## Main results

* `SSet.comma.exists_lift_of_isInitialVertex`: the functor to the undercategory.
* `SSet.comma.exists_isCategoricalEquivalence_of_isBarrBeck`: the criterion for equivalences.

## References

* J. Lurie, *Higher Algebra*, Corollaries 3.4.1.7 and 4.7.3.16.
-/

public section

universe u

open CategoryTheory MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  SSet.HomotopyCategory

namespace SSet.comma

variable {D E : SSet.{u}}

/-- **A functor lifts to the undercategory of the image of an initial object.** The object under
`U s` attached to `d` is the image of an edge from `s` to `d`. -/
theorem exists_lift_of_isInitialVertex (U : D ⟶ E) {s : D _⦋0⦌} (hs : D.IsInitialVertex s)
    {A : E _⦋0⦌} (hA : U.app _ s = A) : ∃ V : D ⟶ comma (𝟙 E) A, V ≫ π (𝟙 E) A = U ∧
      ∀ d : D _⦋0⦌, ∃ e : Edge s d, (leg (V.app _ d)).edge = (e.map U).edge := by
  subst hA
  have := isSplitEpi_of_rlp_monomorphisms (hs.rlp_comma_π (𝟙 D))
  let σ := section_ (π (𝟙 D) s)
  have hσ : σ ≫ π (𝟙 D) s = 𝟙 D := IsSplitEpi.id _
  let V : D ⟶ comma (𝟙 E) (U.app _ s) := lift U (join.map (𝟙 _) σ ≫ coneMap (𝟙 D) s ≫ U)
    (by rw [join.inl_map_assoc, Category.id_comp, inl_coneMap_assoc, const_comp])
    (by rw [join.inr_map_assoc, inr_coneMap_assoc, Category.id_comp, reassoc_of% hσ,
      Category.comp_id])
  refine ⟨V, lift_π _ _ _ _, fun d ↦ ?_⟩
  have hd : (π (𝟙 D) s).app _ (σ.app _ d) = d :=
    congrArg (fun g : D ⟶ D ↦ g.app _ d) hσ
  refine ⟨(leg (σ.app _ d)).ofEq rfl hd, ?_⟩
  refine Eq.trans ?_ (congrArg (U.app _) (Edge.ofEq_edge _ rfl hd)).symm
  rw [leg_edge, leg_edge, ← yonedaEquiv_comp, ← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp]
  refine congrArg yonedaEquiv ?_
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.id_comp (𝟙 Δ[0]), join.map_comp_assoc, join.map_comp_assoc, map_lift_coneMap]

variable [D.Quasicategory] [E.Quasicategory]

omit [D.Quasicategory] [E.Quasicategory] in
private lemma isUniversalArrow_of_comp {R : D ⟶ E} {c : E _⦋0⦌} {d d₁ : D _⦋0⦌}
    {m : Edge c (R.app _ d)} (hm : IsUniversalArrow R m) {m₁ : Edge c (R.app _ d₁)}
    (φ : HomotopyCategory.mk d₁ ⟶ HomotopyCategory.mk d) (hφ : IsIso φ)
    (h : homMk m₁ ≫ (mapHomotopyCategory R).map φ = homMk m) : IsUniversalArrow R m₁ := by
  refine hm.comp_isIso (inv φ) inferInstance ?_
  refine (congrArg (· ≫ (mapHomotopyCategory R).map (inv φ)) h.symm).trans
    ((Category.assoc _ _ _).trans (.trans (congrArg (homMk m₁ ≫ ·) ?_) (Category.comp_id _)))
  exact ((mapHomotopyCategory R).map_comp φ (inv φ)).symm.trans
    ((congrArg (mapHomotopyCategory R).map (IsIso.hom_inv_id φ)).trans
      (CategoryTheory.Functor.map_id _ _))

/-- **Monadic functors and undercategories.** Let `U : D ⟶ E` be a functor which satisfies the
Barr–Beck condition and has a left adjoint, and let `s` be an initial object of `D`. Suppose that
`E` has coproducts, and that for every `B` there is a free object `d` on `B` such that the image of
`s ⟶ d` and the unit `B ⟶ U d` exhibit `U d` as the coproduct of `U s` and `B`. Then the functor
from `D` to the undercategory of `U s` is a categorical equivalence. -/
theorem exists_isCategoricalEquivalence_of_isBarrBeck (U : D ⟶ E) (hU : IsBarrBeck U)
    {F : (⟨E, inferInstance⟩ : QCat.{u}) ⟶ ⟨D, inferInstance⟩}
    (adj : Bicategory.Adjunction F (ObjectProperty.homMk U)) {s : D _⦋0⦌}
    (hs : D.IsInitialVertex s) {A : E _⦋0⦌} (hA : U.app _ s = A)
    {L : (⟨E ⊗ E, inferInstance⟩ : QCat.{u}) ⟶ ⟨E, inferInstance⟩}
    (adj' : Bicategory.Adjunction L (ObjectProperty.homMk (diagonal E)))
    (h : ∀ B : E _⦋0⦌, ∃ (d : D _⦋0⦌) (e : Edge B (U.app _ d)), IsUniversalArrow U e ∧
      ∀ (t : Edge s d) (η : Edge ((A, B) : (E ⊗ E : SSet.{u}) _⦋0⦌)
          ((diagonal E).app _ (U.app _ d))),
        η.edge.1 = (t.map U).edge → η.edge.2 = e.edge → IsUniversalArrow (diagonal E) η) :
    ∃ V : D ⟶ comma (𝟙 E) A, V ≫ π (𝟙 E) A = U ∧ QCat.IsCategoricalEquivalence
      (X := ⟨D, inferInstance⟩) (Y := ⟨comma (𝟙 E) A, inferInstance⟩) (ObjectProperty.homMk V) := by
  obtain ⟨V, hV, hV'⟩ := exists_lift_of_isInitialVertex U hs hA
  refine ⟨V, hV, ?_⟩
  subst hV
  obtain ⟨G, ⟨aG⟩⟩ := exists_adjunction_π_of_diagonal adj' A
  refine QCat.isCategoricalEquivalence_of_isBarrBeck
    (V := (ObjectProperty.homMk V : (⟨D, inferInstance⟩ : QCat.{u}) ⟶
      ⟨comma (𝟙 E) A, inferInstance⟩))
    (W := (ObjectProperty.homMk (π (𝟙 E) A) : (⟨comma (𝟙 E) A, inferInstance⟩ : QCat.{u}) ⟶
      ⟨E, inferInstance⟩)) adj aG
    hU (isBarrBeck_of_leftFibration (π (𝟙 E) A)) fun B ↦ ?_
  obtain ⟨d, e, he, H⟩ := h B
  obtain ⟨t, ht⟩ := hV' d
  let l : Edge A ((π (𝟙 E) A).app _ (V.app _ d)) := leg (V.app _ d)
  let η : Edge ((A, B) : (E ⊗ E : SSet.{u}) _⦋0⦌)
      ((diagonal E).app _ ((V ≫ π (𝟙 E) A).app _ d)) :=
    Edge.mk (l.edge, e.edge) (Prod.ext l.src_eq e.src_eq) (Prod.ext l.tgt_eq e.tgt_eq)
  have h₁ : IsUniversalArrow (π (𝟙 E) A) (d := V.app _ d) e :=
    isUniversalArrow_π_of_diagonal adj' (r := V.app _ d) e η (H t η ht rfl) rfl rfl
  obtain ⟨u, hu⟩ : ∃ u : Edge B ((V ≫ π (𝟙 E) A).app _ (F.hom.app _ B)),
    homMk u = adj.mapHomotopyCategory.unit.app (HomotopyCategory.mk B) := homMk_surjective _
  obtain ⟨θ, hθ, hθ'⟩ := adj.exists_isEquivalence_of_isUniversalArrow he hu.symm
  refine ⟨u, adj.isUniversalArrow_unit hu.symm, ?_⟩
  have h₂ : IsIso (homMk (θ.map V)) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hθ.map V)
  exact isUniversalArrow_of_comp h₁ _ h₂ hθ'

end SSet.comma
