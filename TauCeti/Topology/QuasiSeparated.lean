/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Constructible

/-!
# Disjoint unions of quasi-separated spaces

A topological space is quasi-separated if the intersection of any two compact open subsets is
compact. This file shows that the disjoint union of a family of quasi-separated spaces, indexed
by an arbitrary type, is quasi-separated.
-/

public section

/-- A disjoint union of quasi-separated spaces is quasi-separated. -/
instance Sigma.quasiSeparatedSpace {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, QuasiSeparatedSpace (X i)] :
    QuasiSeparatedSpace (Σ i, X i) :=
  .of_isOpenCover (U := fun i ↦ ⟨Set.range (Sigma.mk i), isOpen_range_sigmaMk⟩)
    (.mk <| TopologicalSpace.Opens.ext <| Set.eq_univ_of_forall fun x ↦ by simp)
    (fun i U hU _ ↦ hU.inter_left isClosed_range_sigmaMk)
    fun i ↦ by
      simpa using (isQuasiSeparated_univ (α := X i)).image_of_isEmbedding
        Topology.IsEmbedding.sigmaMk
