/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Recognition
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexDetection
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexFamilyDecomposition
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexLocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSpanDecomposition
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexStrictification
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SaturatedReplacement
import TauCeti.AlgebraicTopology.SimplicialSet.Join.ULift
import TauCeti.AlgebraicTopology.SimplicialSet.Shrink
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# The quasicategory of presentable quasicategories is presentable

Let `κ` be an uncountable regular cardinal. The quasicategory `RexCardinal κ` of small
idempotent complete quasicategories with `κ`-small colimits is `κ`-accessible and has small
colimits. By Gabriel–Ulmer duality the same holds for the quasicategory `PrLCardinal κ` of
`κ`-accessible quasicategories with small colimits and functors that preserve small colimits and
`κ`-compact objects.

The `κ`-compact generators are the quasicategories presented, under `κ`-small colimits, by
`κ`-presentable simplicial sets with marked cocones. They detect equivalences, and pushouts and
coproducts in `RexCardinal κ` are colimits of pushouts and coproducts of generators.

This is not the statement that `PrLCardinal κ` is a `κ`-compact object of a quasicategory of
presentable quasicategories.

## Main results

* `SSet.isCardinalAccessible_rexCardinal`, `SSet.isPresentable_rexCardinal`.
* `SSet.isCardinalAccessible_prLCardinal`, `SSet.isPresentable_prLCardinal`.

## References

* P. Scholze, G. Stefanich, *Geometry and higher category theory*, Theorem 2.9.
* J. Lurie, *Higher Topos Theory*, §5.4.7 and §5.5.7.
-/

public section

open CategoryTheory Limits Simplicial SimplicialNerve

universe w u

namespace SSet

open HomotopyCategory

/-- The cone over a small simplicial set is the universe lift of a small simplicial set. -/
private lemma exists_iso_uliftFunctor_obj_join (K : SSet.{max w u})
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] :
    ∃ T : SSet.{w}, Nonempty (join K Δ[0] ≅ uliftFunctor.{u}.obj T) := by
  have := small_sigma_stdSimplex.{w, max w u} 0
  obtain ⟨L, ⟨a⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} K
  obtain ⟨D, ⟨b⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} (Δ[0] : SSet.{max w u})
  exact ⟨join L D, ⟨{
    hom := join.map a.inv b.inv ≫ (join.uliftIso L D).inv
    inv := (join.uliftIso L D).hom ≫ join.map a.hom b.hom
    hom_inv_id := by simp [← join.map_comp]
    inv_hom_id := by simp [← join.map_comp_assoc] }⟩⟩

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- **Accessibility of `Rex_κ`.** For an uncountable regular cardinal `κ`, the quasicategory of
small idempotent complete quasicategories with `κ`-small colimits is `κ`-accessible. -/
theorem isCardinalAccessible_rexCardinal (hκ : Cardinal.aleph0 < κ) :
    IsCardinalAccessible (RexCardinal.{w, max w u} κ : SSet.{max w u + 1}) κ := by
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, u} κ
  have := hK.small
  choose T e' using fun i ↦ exists_iso_uliftFunctor_obj_join.{w, u} (K i)
  let e i : join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i) := (e' i).some
  obtain ⟨R, η, hR, hη, hR'⟩ := exists_saturated_replacement e hκ hK
  obtain ⟨F, i, p, hip, hF, hp, hi, hF'⟩ := exists_saturated_factorization e hκ hK
  obtain ⟨P, S, hS, hSP, hPS, hPiso, hPcolim, hP, hP'⟩ := exists_rexGenerators e hκ hK η hR hη
  have := hasColimitsOfSize_rexCardinal.{w, u} hκ
  have := isLocallySmall_rexCardinal.{w, max w u} (κ := κ)
  refine (isCardinalAccessible_of_isColimitOfCocones.{w, u + 1} (Fact.out : κ.IsRegular) hκ S hSP
    hPS hPcolim (fun y z E hE ↦ isEquivalence_of_isWeakHomotopyEquivalence_postcomp_generators
      e hκ hK η hR hη hPiso hP E hE) (fun r hr ↦ ?_) fun I _ r hr ↦ ?_).1
  · obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_horn₂₀_span.{w, u}
    obtain ⟨s, a, ha⟩ := exists_isEquivalence_strictCocone_span e hκ hK η hR hη i p hip hF hp hi
      hρ₁ hρ₂ hr
    exact exists_isColimitOfCocones_span e hκ hK η hR hη i p hF hp hi hρ₁ hρ₂ hR' hF' hPiso
      hPcolim hP hP' s ⟨a, ha⟩
  · let b := equivShrink.{w} I
    let ρ : (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) ⟶
        nerve (AsSmall.{max w u + 1} (Discrete (Shrink.{w} I))) :=
      Sigma.desc fun i ↦ const (nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩))
    have hρ i : Sigma.ι _ i ≫ ρ = const (nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩)) :=
      Sigma.ι_comp_desc _ _
    obtain ⟨X, a, ha⟩ := exists_isEquivalence_strictCocone_family e hκ hK η hR hη b hρ hr
    exact exists_isColimitOfCocones_family e hκ hK η hR hη b hρ hR' hPiso hP hP' X
      ⟨a, ha⟩

/-- For an uncountable regular cardinal `κ`, the quasicategory of small idempotent complete
quasicategories with `κ`-small colimits is presentable. -/
theorem isPresentable_rexCardinal (hκ : Cardinal.aleph0 < κ) :
    IsPresentable.{w, max w u + 1} (RexCardinal.{w, max w u} κ : SSet.{max w u + 1}) :=
  { hasColimitsOfSize_rexCardinal.{w, u} hκ with
    exists_cardinal := ⟨κ, isCardinalAccessible_rexCardinal.{w, u} hκ⟩ }

/-- **Accessibility of `Pr^L_κ`.** For an uncountable regular cardinal `κ`, the quasicategory
`PrLCardinal κ` of `κ`-accessible quasicategories with small colimits, and functors that preserve
small colimits and `κ`-compact objects, is itself `κ`-accessible. -/
theorem isCardinalAccessible_prLCardinal (hκ : Cardinal.aleph0 < κ) :
    IsCardinalAccessible (PrLCardinal.{w, w + 1} κ : SSet.{w + 2}) κ :=
  have h := isCategoricalEquivalence_compactObjectsFunctor.{w} (Fact.out : κ.IsRegular)
  (h.isCardinalAccessible_iff κ).2 (isCardinalAccessible_rexCardinal.{w, w + 1} hκ)

/-- **Presentability of `Pr^L_κ`.** For an uncountable regular cardinal `κ`, the quasicategory
`PrLCardinal κ` is `κ`-accessible and has small colimits; in particular it is presentable. -/
theorem isPresentable_prLCardinal (hκ : Cardinal.aleph0 < κ) :
    IsPresentable.{w, w + 2} (PrLCardinal.{w, w + 1} κ : SSet.{w + 2}) :=
  { hasColimitsOfSize_prLCardinal.{w} (Fact.out : κ.IsRegular) hκ with
    exists_cardinal := ⟨κ, isCardinalAccessible_prLCardinal hκ⟩ }

end SSet
