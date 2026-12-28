/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSimplex
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PrecompositionFiber
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.AlgebraicTopology.SimplicialNerve.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Slice.ConeBoundary
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Precomposition in the simplicial nerve

Let `C` be a locally Kan simplicial category, `f : X ⟶ Y` a morphism and `Z` an object of `C`. If
precomposition with `f`, as a map of mapping simplicial sets `C(Y, Z) ⟶ C(X, Z)`, is a trivial
fibration, then precomposition with the edge given by `f` is a weak homotopy equivalence of mapping
spaces to `Z` in the simplicial nerve of `C`.

The mapping spaces to `Z` are compared with the fibres over `Z` of the elements of the
corepresentable copresheaves of `Y` and `X`. A lifting problem of a boundary against the map of
fibres is one in the simplicial nerves of the collages, in which only the mapping simplicial set
from the cone point to `Z` matters.

## Main results

* `CategoryTheory.SimplicialCopresheaf.Hom.exists_lift_elementsMap`: lifting boundaries along the
  map of elements of a morphism of copresheaves which is a trivial fibration at the last vertex.
* `CategoryTheory.SimplicialNerve.isWeakHomotopyEquivalence_precomp_edgeMk`.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Simplicial Opposite SSet MorphismProperty
  Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

open SimplicialNerve

/-- Boundaries lift along the map of elements given by a morphism of copresheaves if the morphism is
a trivial fibration at the last vertex. -/
theorem SimplicialCopresheaf.Hom.exists_lift_elementsMap {M N : SimplicialCopresheaf C}
    (φ : Hom M N) {n : ℕ} (a : (∂Δ[n] : SSet.{max u v}) ⟶ M.elements) (b : Δ[n] ⟶ N.elements)
    (w : a ≫ φ.elementsMap = ∂Δ[n].ι ≫ b)
    (hφ : (monomorphisms SSet).rlp (φ.app (vertexEquiv C
      ((b ≫ N.elementsπ).app _ (stdSimplex.obj₀Equiv.symm (Fin.last n)))))) :
    ∃ l : Δ[n] ⟶ M.elements, ∂Δ[n].ι ≫ l = a ∧ l ≫ φ.elementsMap = b := by
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := coslice.exists_lift_boundary_of_endpoints
    (p := simplicialNerveMap φ.collageMap)
    ((b ≫ N.elementsπ) ≫ simplicialNerveMap M.collageι) (fun m τ β hτ h₀ h₁ ↦ by
      refine exists_lift_boundary_of_endpoints _ hτ ?_
      rw [h₀, h₁, coneMap_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        NatTrans.comp_app_apply, vertexEquiv_simplicialNerveMap_app]
      exact hφ) (by rw [Category.id_comp, coneMap_comp])
      (a ≫ M.elementsι) (b ≫ N.elementsι)
      (by rw [Category.assoc, M.isPullback_elements.w, ← φ.elementsMap_π, Category.assoc,
        reassoc_of% w, Category.assoc])
      (by rw [Category.assoc, N.isPullback_elements.w, Category.assoc, Category.assoc,
        collageι_comp_nerveMap])
      (by rw [Category.assoc, ← cosliceMap_eq, ← φ.elementsMap_ι, reassoc_of% w])
  refine ⟨M.isPullback_elements.lift l (b ≫ N.elementsπ) hl₂, ?_, ?_⟩
  · refine M.isPullback_elements.hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, hl₁]
    · rw [Category.assoc, IsPullback.lift_snd, ← φ.elementsMap_π, reassoc_of% w]
  · refine N.isPullback_elements.hom_ext ?_ ?_
    · rw [Category.assoc, elementsMap_ι, IsPullback.lift_fst_assoc]
      exact φ.cosliceMap_eq ▸ hl₃
    · rw [Category.assoc, elementsMap_π, IsPullback.lift_snd]

namespace SimplicialNerve

variable [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)]

/-- **Precomposition in the simplicial nerve.** If precomposition with `f : X ⟶ Y` is a trivial
fibration of mapping simplicial sets to `Z`, then precomposition with the edge given by `f` is a
weak homotopy equivalence of mapping spaces to `Z` in the simplicial nerve. -/
theorem isWeakHomotopyEquivalence_precomp_edgeMk {X Y : C} (f : X ⟶ Y) (Z : C)
    (hf : (monomorphisms SSet).rlp (eHomWhiskerRight SSet f Z)) :
    IsWeakHomotopyEquivalence
      (rightMappingSpace.precomp ((vertexEquiv C).symm Z) (edgeMk f)) := by
  open SimplicialCopresheaf in
  have h (X : C) : LeftFibration (corepresentable X).elementsπ :=
    leftFibration_elementsπ _ fun Y ↦ inferInstanceAs (SSet.KanComplex (X ⟶[SSet] Y))
  obtain ⟨e, he⟩ := exists_edge_elementsMap_corepresentableMap f
  refine (rightMappingSpace.isWeakHomotopyEquivalence_precomp_iff_fiber_map
    ((vertexEquiv C).symm Z) (corepresentableMap f).elementsMap
    (corepresentableMap f).elementsMap_π (elementsπ_app_elementsVertex _)
    (elementsπ_app_elementsVertex _) (isInitialVertex_elementsVertex_idHom X)
    (isInitialVertex_elementsVertex_idHom Y) e (edgeMk f) he).2 ?_
  have hz {n : ℕ} (b : Δ[n] ⟶ (fiber (corepresentable X).elementsπ ((vertexEquiv C).symm Z) :
      SSet.{max u v})) (x : (Δ[n] : SSet.{max u v}) _⦋0⦌) :
      ((b ≫ Subcomplex.ι _) ≫ (corepresentable X).elementsπ).app _ x = (vertexEquiv C).symm Z := by
    rw [Category.assoc, fiber.ι_comp, comp_const]
    simp
  refine isWeakHomotopyEquivalence_of_rlp_monomorphisms ?_
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hp := fiber.isPullback_map (corepresentableMap f).elementsMap
    (corepresentableMap f).elementsMap_π ((vertexEquiv C).symm Z)
  obtain ⟨l, hl₁, hl₂⟩ := (corepresentableMap f).exists_lift_elementsMap (a ≫ Subcomplex.ι _)
    (b ≫ Subcomplex.ι _) (by
      rw [Category.assoc, ← fiber.map_ι _ (corepresentableMap f).elementsMap_π, sq.w_assoc]) (by
      rw [hz, Equiv.apply_symm_apply]
      exact hf)
  exact ⟨⟨⟨hp.lift l b hl₂, by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hp.lift_fst, hl₁], hp.lift_snd _ _ _⟩⟩⟩

end SimplicialNerve

end CategoryTheory
