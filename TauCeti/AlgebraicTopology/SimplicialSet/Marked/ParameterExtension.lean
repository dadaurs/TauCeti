/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterBoundary
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.ParameterRegion

/-!
# Restricting sharp mapping spaces to a parameter region

A finite family of anodyne parameter inclusions over an inner anodyne subcomplex
induces a trivial fibration on sharp mapping spaces into every quasicategory
marked at its equivalences. The result also holds relative to a subcomplex in
an auxiliary diagram variable.
-/

open CategoryTheory MonoidalCategory MorphismProperty SSet Simplicial

universe u

namespace TauCeti.MarkedSSet

variable {X Y B : SSet.{u}} {F : ParameterFamily X Y} {K : X.Subcomplex}

/-- Include the full diagram above `A`, retaining the specified region elsewhere. -/
@[expose]
public def boundaryRegion (A : B.Subcomplex) (L : (Y ⊗ X).Subcomplex) :
    (Y ⊗ (B ⊗ X)).Subcomplex where
  obj n := {s | s.2.1 ∈ A.obj n ∨ (s.1, s.2.2) ∈ L.obj n}
  map θ _ h := h.imp (A.map θ ·) (L.map θ ·)

public lemma relativeRegion_boundaryRegion {R : SSet.{u}} (T : R.Subcomplex)
    (A : B.Subcomplex) (L : (Y ⊗ X).Subcomplex) :
    relativeRegion T (boundaryRegion A L) = L.withBoundaries A T := by
  ext n s
  exact (mem_relativeRegion_iff T _ s.1.1 s.1.2 s.2).trans or_comm

/-- Any marking at equivalences is the specified marking on the underlying shape. -/
public lemma MarkedAtEquivalences.eq_markEquivalences {Z : MarkedSSet.{u}}
    (h : Z.MarkedAtEquivalences) : Z = markEquivalences Z.toSSet := by
  cases Z with
  | mk z m hm =>
    have e : m = (markEquivalences z).marked := Set.ext fun a => h.mem_iff (Edge.mk' a)
    cases e
    rfl

variable (hk : innerAnodyneExtensions K.ι)
    (hv : ∀ x : X _⦋0⦌, x ∈ K.obj _) (hfin : (F.fibers K).Finite)
    (ha : ∀ {n} (x : X.obj n), x ∈ K.obj n → anodyneExtensions (F.fiber x).ι)

include hk hv hfin ha

/-- Restriction along a family of anodyne parameters is a trivial fibration
on sharp mapping spaces. -/
public theorem rlp_monomorphisms_precomp_parameterRegion
    (Z : MarkedSSet.{u}) [Z.toSSet.Quasicategory] (hz : Z.MarkedAtEquivalences) :
    (monomorphisms SSet.{u}).rlp (mapSharp.precomp (parameterRegionι (F.region K ⊥)) Z) := by
  rw [hz.eq_markEquivalences, mapSharp.rlp_monomorphisms_precomp_iff]
  intro R T
  exact exists_lift_parameterRegion T _ fun _ hf =>
    ParameterFamily.exists_extension_parameter hk hv hfin ha T hf

/-- Relative restriction with a prescribed diagram above `A` in a further factor. -/
public theorem rlp_monomorphisms_precomp_boundaryRegion
    (A : B.Subcomplex) (Z : MarkedSSet.{u}) [Z.toSSet.Quasicategory]
    (hz : Z.MarkedAtEquivalences) :
    (monomorphisms SSet.{u}).rlp
      (mapSharp.precomp (parameterRegionι (boundaryRegion A (F.region K ⊥))) Z) := by
  rw [hz.eq_markEquivalences, mapSharp.rlp_monomorphisms_precomp_iff]
  intro R T
  apply exists_lift_parameterRegion
  rw [relativeRegion_boundaryRegion]
  exact fun _ hf => ParameterFamily.exists_extension_withBoundaries hk hv hfin ha A T hf

end TauCeti.MarkedSSet
