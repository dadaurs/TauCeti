/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare
public import TauCeti.AlgebraicGeometry.Sites.VTopology
public import TauCeti.CategoryTheory.Sites.Descent.Square

/-!
# Abstract blowup squares and the v-topology

Let `C_p` be the category of quasi-compact quasi-separated schemes over `𝔽_p`
(`AlgebraicGeometry.QCQSCharPScheme`) with its v-topology. An abstract blowup square
```
E --e--> X
|        |
q        f
v        v
Z --i--> Y
```
of objects of `C_p` gives two coverings for the v-topology. The pair `{f, i}` covers `Y`: the
morphism `f` is proper, `i` is a closed immersion, and they are jointly surjective. The fibre
product `X ×_Y X` is covered by the diagonal and by its part lying over `Z`: both are closed
immersions, and they are jointly surjective because `f` is an isomorphism away from `Z`. In
particular `X ×_Y X` is covered by the arrows which equalise the two projections or lie over `Z`
(`CategoryTheory.Sieve.eqOrFactorsThru`).

The second covering is the hypothesis under which descent data for `{f, i}`, for a prestack on
`C_p`, are the same as gluing triples along the square
(`CategoryTheory.Pseudofunctor.DescentData.isoOfSquare`).

## Main results

* `AlgebraicGeometry.IsAbstractBlowupSquare.ofArrows_pairArrows_mem_vTopology`: the pair
  `{f, i}` of an abstract blowup square is a v-covering.
* `AlgebraicGeometry.IsAbstractBlowupSquare.eqOrFactorsThru_mem_vTopology`: the covering of
  `X ×_Y X`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Section 2 for the v-topology and abstract blowup squares.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

open QCQSCharPScheme

variable {p : ℕ}

/-- Two universally closed morphisms of quasi-compact quasi-separated schemes over `𝔽_p` whose
images cover the target form a covering for the v-topology. -/
private theorem ofArrows_pairArrows_mem_vTopology_of_universallyClosed
    {S U V : QCQSCharPScheme.{u} p} (f : U ⟶ S) (g : V ⟶ S) [UniversallyClosed f.hom]
    [UniversallyClosed g.hom] (hs : ∀ y : S.obj, y ∈ Set.range f.hom ∨ y ∈ Set.range g.hom) :
    Sieve.ofArrows _ (pairArrows f g) ∈ vTopology p S := by
  refine ofArrows_mem_vTopology _ (.of_universallyClosed ?_ fun y ↦ ?_)
  · rintro (_ | _)
    exacts [inferInstanceAs (UniversallyClosed f.hom), inferInstanceAs (UniversallyClosed g.hom)]
  · obtain hy | hy := hs y
    exacts [⟨.left, hy⟩, ⟨.right, hy⟩]

namespace IsAbstractBlowupSquare

variable {E X Z Y : QCQSCharPScheme.{u} p} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

/-- The pair `{f, i}` of an abstract blowup square of quasi-compact quasi-separated schemes over
`𝔽_p` is a covering for the v-topology. -/
theorem ofArrows_pairArrows_mem_vTopology (h : IsAbstractBlowupSquare e.hom q.hom f.hom i.hom) :
    Sieve.ofArrows _ (pairArrows f i) ∈ vTopology p Y :=
  have := h.isProper
  have := h.isClosedImmersion
  ofArrows_pairArrows_mem_vTopology_of_universallyClosed f i h.mem_range_or_mem_range

/-- For an abstract blowup square of quasi-compact quasi-separated schemes over `𝔽_p`, the fibre
product `X ×_Y X` is covered, for the v-topology, by the arrows that equalise the two projections
or lie over the centre `Z`. -/
theorem eqOrFactorsThru_mem_vTopology (h : IsAbstractBlowupSquare e.hom q.hom f.hom i.hom)
    {P : QCQSCharPScheme.{u} p} {p₁ p₂ : P ⟶ X} (hP : IsPullback p₁ p₂ f f) :
    Sieve.eqOrFactorsThru p₁ p₂ (p₁ ≫ f) i ∈ vTopology p P := by
  have hP' := hP.map (Scheme.isQCQSCharP p).ι
  have hW := (IsPullback.of_hasPullback (p₁ ≫ f) i).map (Scheme.isQCQSCharP p).ι
  have hδ : (hP.lift (𝟙 X) (𝟙 X) rfl).hom ≫ p₁.hom = 𝟙 X.obj :=
    congrArg InducedCategory.Hom.hom (hP.lift_fst _ _ _)
  have : IsClosedImmersion (hP.lift (𝟙 X) (𝟙 X) rfl).hom :=
    h.isClosedImmersion_of_comp_eq_id hP' hδ
  have : IsClosedImmersion (pullback.fst (p₁ ≫ f) i).hom := h.isClosedImmersion_of_isPullback hW
  exact Sieve.eqOrFactorsThru_mem_of_ofArrows_mem (hP.lift (𝟙 X) (𝟙 X) rfl)
    (by rw [hP.lift_fst, hP.lift_snd]) (pullback.fst (p₁ ≫ f) i) (pullback.snd (p₁ ≫ f) i)
    pullback.condition.symm (ofArrows_pairArrows_mem_vTopology_of_universallyClosed _ _
      (h.mem_range_or_mem_range_of_isPullback hP' hδ hW))

end IsAbstractBlowupSquare

end AlgebraicGeometry
