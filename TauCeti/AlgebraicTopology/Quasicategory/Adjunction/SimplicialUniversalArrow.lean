/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CoCartesianTransformation
public import TauCeti.AlgebraicTopology.SimplicialNerve.Equivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory
import TauCeti.AlgebraicTopology.SimplicialNerve.HomotopicMorphisms
import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy

/-!
# Universal arrows in simplicial nerves

Let `G` be a simplicial functor and `m : c ⟶ G d` a morphism such that the maps
`Map(d, d') ⟶ Map(c, G d')` of mapping spaces given by `m` are trivial fibrations. Then `m` is a
universal arrow to the simplicial nerve of `G`, up to homotopy.

## Main results

* `SSet.isUniversalArrow_edgeMk`.
-/

public section

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MorphismProperty SimplicialCategory
  SimplicialNerve Opposite Simplicial

namespace SSet

open HomotopyCategory

private lemma homMk_ofEq_eq_iff {X : SSet.{u}} {x y y' : X _⦋0⦌} {e e' : Edge x y} (h : y = y') :
    homMk (e.ofEq rfl h) = homMk (e'.ofEq rfl h) ↔ homMk e = homMk e' := by
  subst h
  exact Iff.rfl

variable {D C : Type u} [Category.{v} D] [SimplicialCategory D] [Category.{v} C]
  [SimplicialCategory C] (G : EnrichedFunctor SSet.{v} D C)

/-- The edge of the simplicial nerve given by a morphism to a value of a simplicial functor. -/
@[expose]
noncomputable def arrowMk {c : C} {d : D} (m : c ⟶ G.obj d) :
    Edge ((vertexEquiv C).symm c) ((simplicialNerveMap G).app _ ((vertexEquiv D).symm d)) :=
  (edgeMk m).ofEq rfl (simplicialNerveMap_app_vertexEquiv_symm G d).symm

lemma arrowMk_edge {c : C} {d : D} (m : c ⟶ G.obj d) : (arrowMk G m).edge = (edgeMk m).edge :=
  Edge.ofEq_edge _ rfl (simplicialNerveMap_app_vertexEquiv_symm G d).symm

/-- The morphism induced by a simplicial functor. -/
private noncomputable abbrev mapHom {d d' : D} (f : d ⟶ d') : G.obj d ⟶ G.obj d' :=
  (eHomEquiv SSet).symm (eHomEquiv SSet f ≫ G.map d d')

private lemma homMk_arrowMk_comp {c : C} {d d' : D} (m : c ⟶ G.obj d) (f : d ⟶ d') :
    homMk (arrowMk G m) ≫ (mapHomotopyCategory (simplicialNerveMap G)).map (homMk (edgeMk f)) =
      homMk (arrowMk G (m ≫ mapHom G f)) := by
  obtain ⟨σ⟩ := nonempty_compStruct (f := m) (g := mapHom G f) (.id (homEquiv' _ _ (m ≫ _)))
  refine homMk_comp_homMk (.mk σ.simplex (σ.d₂.trans (arrowMk_edge G m).symm) (σ.d₀.trans ?_)
    (σ.d₁.trans (arrowMk_edge G _).symm))
  exact (Edge.ofEq_edge _ _ _).symm.trans
    (congrArg Edge.edge (edgeMk_map_simplicialNerveMap G f)).symm

private lemma whisker_app {c : C} {d d' : D} (m : c ⟶ G.obj d) (f : d ⟶ d') :
    (G.map d d' ≫ eHomWhiskerRight SSet m (G.obj d')).app _ (homEquiv' _ _ f) =
      homEquiv' _ _ (m ≫ mapHom G f) := by
  have h : homEquiv' _ _ (mapHom G f) = (G.map d d').app _ (homEquiv' _ _ f) :=
    congrArg (SSet.unitHomEquiv _) ((eHomEquiv SSet).apply_symm_apply _)
  rw [homEquiv'_comp, h]
  rfl

/-- **Universal arrows.** A morphism `m : c ⟶ G d` that induces trivial fibrations
`Map(d, d') ⟶ Map(c, G d')` is universal. -/
theorem isUniversalArrow_edgeMk [(SimplicialNerve C).Quasicategory]
    [(SimplicialNerve D).Quasicategory] {c : C} {d : D}
    (m : c ⟶ G.obj d) (hm : ∀ d', (monomorphisms SSet.{v}).rlp
      (G.map d d' ≫ eHomWhiskerRight SSet m (G.obj d'))) :
    IsUniversalArrow (simplicialNerveMap G) (arrowMk G m) := by
  intro d'
  obtain ⟨d', rfl⟩ := (vertexEquiv D).symm.surjective d'
  constructor
  · intro φ ψ h
    obtain ⟨f, rfl⟩ := homMk_surjective φ
    obtain ⟨f', rfl⟩ := homMk_surjective ψ
    obtain ⟨f, rfl⟩ := edgeMk_surjective f
    obtain ⟨f', rfl⟩ := edgeMk_surjective f'
    dsimp only at h
    rw [homMk_arrowMk_comp, homMk_arrowMk_comp] at h
    obtain ⟨e⟩ := homMk_edgeMk_eq_iff.1 ((homMk_ofEq_eq_iff _).1 h)
    obtain ⟨e', -⟩ := exists_edge_map_eq_of_rlp_monomorphisms (hm d')
      (e.ofEq (whisker_app G m f).symm (whisker_app G m f').symm)
    exact homMk_edgeMk_eq e'
  · intro φ
    obtain ⟨g, rfl⟩ := homMk_surjective φ
    have h := simplicialNerveMap_app_vertexEquiv_symm G d'
    obtain ⟨g', hg'⟩ := edgeMk_surjective (g.ofEq rfl h)
    obtain ⟨x, hx⟩ := app_surjective_of_rlp_monomorphisms (hm d') (op ⦋0⦌) (homEquiv' _ _ g')
    obtain ⟨f, rfl⟩ := (homEquiv' _ _).surjective x
    rw [whisker_app, EmbeddingLike.apply_eq_iff_eq] at hx
    refine ⟨homMk (edgeMk f), (homMk_arrowMk_comp G m f).trans (congrArg homMk (Edge.ext ?_))⟩
    exact (arrowMk_edge G _).trans ((congrArg (fun k ↦ (edgeMk k).edge) hx).trans
      ((congrArg Edge.edge hg').trans (Edge.ofEq_edge g rfl h)))

end SSet

end
