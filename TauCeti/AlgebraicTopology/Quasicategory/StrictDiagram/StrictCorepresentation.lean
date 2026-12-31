/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CorepresentableDiagram
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection
import TauCeti.AlgebraicTopology.SimplicialNerve.NatTrans
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge

/-!
# Strict diagrams of corepresenting objects

Let `Θ` be a contravariant diagram of simplicial copresheaves on `D`, in which each `Θ(l)` is
corepresented by an element `r l` of `Θ(l)(a l)`. Suppose that a strict functor `G : I ⥤ D` has the
values `a (E i)`, and that the elements `r (E i)` are strictly compatible with the morphisms of `I`.
Then the functor of `∞`-categories given by `G` corepresents the restriction of `Θ` along `E`.

## Main results

* `CategoryTheory.CopresheafDiagram.Cograph.corepresents_of_strict`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.2.4.2.
-/

public section

open CategoryTheory EnrichedCategory SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite Simplicial SimplicialNerve SSet HomotopyCategory

universe v u

namespace CategoryTheory.CopresheafDiagram.Cograph

variable {L : Type u} [Category.{v} L] {D : Type u} [Category.{v} D] [SimplicialCategory D]
  {Θ : CopresheafDiagram L D} {a : L → D}
  {r : ∀ l, ((Θ.obj l).obj (a l)) _⦋0⦌}

/-- **Strict diagrams of corepresenting objects.** -/
theorem corepresents_of_strict {I : Type (max u v)} [SmallCategory I] (E : I ⥤ L)
    (g : ∀ {i j : I}, (i ⟶ j) → (a (E.obj i) ⟶ a (E.obj j)))
    (g_id : ∀ i, g (𝟙 i) = 𝟙 _)
    (g_comp : ∀ {i j k : I} (f : i ⟶ j) (f' : j ⟶ k), g (f ≫ f') = g f ≫ g f')
    (h : ∀ {i j : I} (f : i ⟶ j), (corepMap Θ (r (E.obj i)) _).app _ (homEquiv' _ _ (g f)) =
      ((Θ.map (E.map f)).app _).app _ (r (E.obj j))) :
    Corepresents Θ r E (nerveToSimplicialNerve
      { obj i := a (E.obj i), map := g, map_id := g_id, map_comp := g_comp }) := by
  let G : I ⥤ D := { obj i := a (E.obj i), map := g, map_id := g_id, map_comp := g_comp }
  let θ : E ⋙ inl Θ ⟶ G ⋙ underlyingFunctor (inr Θ) :=
    { app i := homOfElement (r (E.obj i))
      naturality i j f := by
        refine Eq.trans (h f).symm ((corepMap_app_homEquiv' _ _).trans ?_)
        refine congrArg (homOfElement (r (E.obj i)) ≫ ·) ?_
        refine (homEquiv'_symm_apply (Θ := Θ) (x := right (a (E.obj i)))
          (y := right (a (E.obj j))) _).symm.trans ((Equiv.symm_apply_eq _).2 ?_)
        exact (congrArg (unitHomEquiv _)
          (eHomEquiv_underlyingFunctor_map (inr Θ) (g f))).symm }
  obtain ⟨H, hH⟩ := exists_homotopy_nerveToSimplicialNerve θ
  obtain ⟨H', hH'⟩ : ∃ H' : Homotopy (nerveToSimplicialNerve (E ⋙ inl Θ))
      (nerveToSimplicialNerve G ≫ simplicialNerveMap (inr Θ)), ∀ i,
        (H'.component (nerveEquiv.symm i)).edge = (edgeMk (homOfElement (r (E.obj i)))).edge := by
    rw [nerveToSimplicialNerve_comp_simplicialNerveMap]
    exact ⟨H, hH⟩
  have hi (i : I) := nerveToSimplicialNerve_app_nerveEquiv_symm G i
  refine ⟨H', fun i ↦ (Edge.id _).ofEq rfl (hi i).symm, fun i ↦ ⟨?_, ?_⟩⟩
  · exact (Edge.isEquivalence_ofEq_iff _ _).2 (Edge.isEquivalence_id _)
  · refine homMk_comp_homMk_eq_of_edge_eq (e := (elementEdge (r (E.obj i))).ofEq
      (nerveToSimplicialNerve_app_nerveEquiv_symm (E ⋙ inl Θ) i).symm rfl) (f := .id _) rfl ?_ ?_
      ((congrArg (_ ≫ ·) (homMk_id _)).trans (Category.comp_id _))
    · refine .trans ?_ (Edge.map_edge _ _).symm
      refine .trans ?_ (congrArg ((simplicialNerveMap (inr Θ)).app _)
        (Edge.ofEq_edge _ rfl (hi i).symm)).symm
      exact (NatTrans.naturality_apply (simplicialNerveMap (inr Θ)) _ _).symm
    · refine (Edge.ofEq_edge _ _ _).trans ((elementEdge_edge _).trans (hH' i).symm)

end CategoryTheory.CopresheafDiagram.Cograph

end
