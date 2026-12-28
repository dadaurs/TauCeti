/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local

import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Composition of coCartesian transports

Transport along a composite of two edges is equivalent to the composite of the transports
(`SSet.CoCartesianTransport.exists_isEquivalence_comp`), and transport along an equivalence of the
base is a categorical equivalence of fibres
(`SSet.CoCartesianTransport.isCategoricalEquivalence_functor`).

## References

* J. Lurie, *Higher Topos Theory*, Section 2.1.1 (for left fibrations) and Section 3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet.CoCartesianTransport

variable {X S : SSet.{u}} {p : X ⟶ S}

private lemma δ_yonedaEquiv_curry_snd (K : SSet.{u}) (x : S _⦋2⦌) (j : Fin 3) :
    ((ihom K).obj S).δ j (yonedaEquiv (curry (snd K _ ≫ yonedaEquiv.symm x))) =
      yonedaEquiv (curry (snd K _ ≫ yonedaEquiv.symm (S.δ j x))) := by
  apply yonedaEquiv.symm.injective
  rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← stdSimplex.δ_comp_yonedaEquiv_symm, ← whiskerLeft_snd_assoc]
  exact (curry_natural_left _ _).symm

/-- **Transport along a composite.** For a `2`-simplex of the base with short edges `e` and `f` and
long edge `g`, transport along `e` followed by transport along `f` is equivalent to transport along
`g`. -/
theorem exists_isEquivalence_comp [CoCartesianFibration p] {r s t : S _⦋0⦌} {e : Edge r s}
    {f : Edge s t} {g : Edge r t} (c : Edge.CompStruct e f g) (T : CoCartesianTransport p e)
    (T' : CoCartesianTransport p f) (T'' : CoCartesianTransport p g) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (T.functor ≫ T'.functor))
      ((ihomObj₀Equiv _ _).symm T''.functor), α.IsEquivalence := by
  let H : Homotopy (fiber p r).ι (T.functor ≫ (fiber p s).ι) :=
    .mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy
  let H' : Homotopy (T.functor ≫ (fiber p s).ι) ((T.functor ≫ T'.functor) ≫ (fiber p t).ι) :=
    .mk' (T.functor ▷ _ ≫ T'.homotopy) (by rw [ι₀_comp_assoc, T'.ι₀_homotopy])
      (by rw [ι₁_comp_assoc, T'.ι₁_homotopy, Category.assoc])
  have hH : H.h = T.homotopy := Homotopy.mk'_h ..
  have hH' : H'.h = T.functor ▷ _ ≫ T'.homotopy := Homotopy.mk'_h ..
  -- Compose the two homotopies over the given triangle of the base.
  obtain ⟨G, d, hd⟩ := InnerFibration.exists_compStruct ((ihom (fiber p r : SSet)).map p)
    (yonedaEquiv (curry (snd _ _ ≫ yonedaEquiv.symm c.simplex)))
    ((ihomEdgeEquiv _ _).symm H) ((ihomEdgeEquiv _ _).symm H')
    (by rw [δ_yonedaEquiv_curry_snd, c.d₂, ihom_map_app_ihomEdgeEquiv_symm_edge, hH,
      T.homotopy_comp])
    (by
      rw [δ_yonedaEquiv_curry_snd, c.d₀, ihom_map_app_ihomEdgeEquiv_symm_edge, hH', Category.assoc,
        T'.homotopy_comp, whiskerRight_snd_assoc])
  obtain ⟨H'', rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective G
  refine H''.exists_isEquivalence_of_isCoCartesian (e := g)
    (.mk' T''.homotopy T''.ι₀_homotopy T''.ι₁_homotopy) ?_
    (by rw [Homotopy.mk'_h, T''.homotopy_comp]) (fun x ↦ ?_)
    (fun x ↦ by rw [Homotopy.mk'_h]; exact T''.isCoCartesian x)
  · have h := δ_naturality_apply ((ihom (fiber p r : SSet)).map p) 1 d.simplex
    rw [hd, d.d₁, δ_yonedaEquiv_curry_snd, c.d₁, ihom_map_app_ihomEdgeEquiv_symm_edge] at h
    exact curry_injective (yonedaEquiv.injective h)
  · have h₁ : (((ihomEdgeEquiv _ _).symm H).map (evalAt x X)).IsCoCartesian p :=
      (T.isCoCartesian x).of_edge_eq (by
        rw [ihomEdgeEquiv_symm_map_evalAt_edge, Edge.mk'_edge, hH])
    have h₂ : (((ihomEdgeEquiv _ _).symm H').map (evalAt x X)).IsCoCartesian p :=
      (T'.isCoCartesian (T.functor.app _ x)).of_edge_eq (by
        rw [ihomEdgeEquiv_symm_map_evalAt_edge, Edge.mk'_edge, hH', lift_whiskerRight_assoc,
          const_comp])
    exact (CoCartesianFibration.isCoCartesian_of_compStruct h₁ h₂ (d.map (evalAt x X))).of_edge_eq
      (by rw [ihomEdgeEquiv_symm_map_evalAt_edge, Edge.mk'_edge])

/-- The identity is a transport along a degenerate edge. -/
@[expose, simps functor]
def id [CoCartesianFibration p] (s : S _⦋0⦌) : CoCartesianTransport p (Edge.id s) where
  functor := 𝟙 _
  homotopy := fst _ _ ≫ (fiber p s).ι
  ι₀_homotopy := by simp
  ι₁_homotopy := by simp
  homotopy_comp := by
    rw [Category.assoc, fiber.ι_comp, comp_const, Edge.id_edge]
    exact ((congrArg (snd _ _ ≫ ·)
      (yonedaEquiv.symm_apply_eq.2 (yonedaEquiv_const_one s).symm)).trans
      (comp_const _ _)).symm
  isCoCartesian x := (Edge.isCoCartesian_id (p := p) x.val).of_edge_eq (by
    rw [Edge.mk'_edge, lift_fst_assoc, const_comp, yonedaEquiv_const_one]
    rfl)

/-- **Transport along an equivalence is a categorical equivalence.** -/
theorem isCategoricalEquivalence_functor [CoCartesianFibration p] {s t : S _⦋0⦌} {e : Edge s t}
    (he : e.IsEquivalence) (T : CoCartesianTransport p e) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := ⟨fiber p t, inferInstance⟩)
      (ObjectProperty.homMk T.functor) := by
  let I := he.invStruct
  obtain ⟨T'⟩ := CoCartesianFibration.exists_transport p I.inv
  obtain ⟨α, hα⟩ := exists_isEquivalence_comp I.homInvId T T' (.id s)
  obtain ⟨β, hβ⟩ := exists_isEquivalence_comp I.invHomId T' T (.id t)
  obtain ⟨η⟩ := QCat.nonempty_iso_of_isEquivalence
    (f := ObjectProperty.homMk (T.functor ≫ T'.functor))
    (g := 𝟙 (⟨fiber p s, inferInstance⟩ : QCat.{u})) hα
  obtain ⟨ε⟩ := QCat.nonempty_iso_of_isEquivalence
    (f := ObjectProperty.homMk (T'.functor ≫ T.functor))
    (g := 𝟙 (⟨fiber p t, inferInstance⟩ : QCat.{u})) hβ
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit (g := ObjectProperty.homMk T'.functor) η.symm ε, rfl⟩

end SSet.CoCartesianTransport
