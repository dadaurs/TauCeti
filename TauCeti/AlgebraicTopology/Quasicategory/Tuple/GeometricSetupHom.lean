/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.GeometricSetup
import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.PreservesPullbacks

/-!
# Morphisms of geometric setups on tuples

A morphism `f : (C, E) ⟶ (D, F)` of geometric setups induces a morphism
`SSet.tuple.map f : (tuple C, edges E) ⟶ (tuple D, edges F)` between the geometric setups on tuples
(`SSet.tuple.isGeometricSetupHom_map`). The pullbacks along a map of tuples are preserved by
induction on the map (`SSet.tuple.edges_induction`): if the target has at most one component, the
pullback is computed by pullbacks in `C` along the maps in `E`, which `f` preserves.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.5.
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet.tuple

open finPointedOp

variable {C D : SSet.{u}} {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)} {f : C ⟶ D}

/-- The map of tuples induced by `f` sends maps with components in `E` to maps with components in
`F` if `f` sends `E` to `F`. -/
lemma mapsTo_map_edges (hf : Set.MapsTo (f.app (op ⦋1⦌)) E F) :
    Set.MapsTo ((map f).app (op ⦋1⦌)) (edges E) (edges F) :=
  fun _ he ↦ ⟨he.1, fun a h ↦ hf (he.2 a h)⟩

/-- **Functoriality of the geometric setup on tuples**: a morphism of geometric setups induces a
morphism between the geometric setups on tuples. -/
theorem isGeometricSetupHom_map [Quasicategory C] [Quasicategory D] (hE : IsGeometricSetup C E)
    (hf : IsGeometricSetupHom E F f) : IsGeometricSetupHom (edges E) (edges F) (map f) := by
  have hE' := isGeometricSetup_edges hE
  refine isGeometricSetupHom_iff.2 ⟨mapsTo_map_edges hf.mapsTo, fun e he ↦ ?_⟩
  refine edges_induction hE (P := PreservesPullbacksAlong (map f))
    (fun _ ↦ .of_isEquivalence) (fun t h₁ h₂ ↦ .of_compStruct hE' t h₁ h₂)
    (fun hs _ ↦ .of_isPullbackSquare hs) (fun f₀ hf₀ hz ↦ .of_exists fun g hg ↦ ?_) he
  obtain ⟨s, h₁, h₂, -, hs, -, -, hs'⟩ := exists_isPullbackSquare_of_edge hE
    (Edge.mk g rfl (hg.trans f₀.tgt_eq)) f₀ hf₀ (eq_of_forall_eq_one hz _)
  exact ⟨s, h₁, h₂, hs, hs' f hf⟩

end SSet.tuple
