/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseInverse
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.RetractionSpan
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Invariance

/-!
# Equivalent transformations of strict diagrams

Let `m : V ⟶ X` and `m' : V ⟶ Y` be natural transformations between diagrams of quasicategories. We
say that they are equivalent under `V` if there is a span of levelwise equivalences between `X` and
`Y` which is compatible with `m` and `m'` along a span from `V` to `V` whose legs agree up to a
levelwise equivalence. The weighted nerves of `X` and `Y` are then equivalent under the weighted
nerve of `V`.

## Main definitions

* `SSet.EquivalentUnder m m'`

## Main results

* `SSet.EquivalentUnder.exists_coCartesianFunctor`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.4.4.
-/

public section

universe u v u'

open CategoryTheory

namespace SSet

open LiftCategory CategoryTheory.Functor.weightedNerve

/-- Two natural transformations `m : V ⟶ X` and `m' : V ⟶ Y` are *equivalent under `V`* if there are
levelwise equivalences `a : P ⟶ X` and `b : P ⟶ Y`, a diagram `V'` with a map to `P`, and maps
`a₀, b₀ : V' ⟶ V` over which `a` and `b` lie, such that `a₀` and `b₀` agree on a diagram which is
levelwise equivalent to `V` by `b₀`. -/
@[expose]
def EquivalentUnder {B : Type u} [Category.{v} B] {V X Y : B ⥤ SSet.{v}} (m : V ⟶ X)
    (m' : V ⟶ Y) : Prop :=
  ∃ (P V' D : B ⥤ SSet.{v}) (a : P ⟶ X) (b : P ⟶ Y) (a₀ : V' ⟶ V) (b₀ : V' ⟶ V) (t : V' ⟶ P)
    (d : D ⟶ V'), IsLevelwiseEquivalence a ∧ IsLevelwiseEquivalence b ∧
      IsLevelwiseEquivalence (d ≫ b₀) ∧ d ≫ a₀ = d ≫ b₀ ∧ t ≫ a = a₀ ≫ m ∧ t ≫ b = b₀ ≫ m'

section

variable {B : Type u} [Category.{v} B] {V X Y : B ⥤ SSet.{v}} {m : V ⟶ X} {m' : V ⟶ Y}

/-- The targets of equivalent transformations are connected by a span of levelwise equivalences. -/
lemma EquivalentUnder.exists_span (h : EquivalentUnder m m') :
    ∃ (P : B ⥤ SSet.{v}) (a : P ⟶ X) (b : P ⟶ Y),
      IsLevelwiseEquivalence a ∧ IsLevelwiseEquivalence b := by
  obtain ⟨P, _, _, a, b, _, _, _, _, ha, hb, _⟩ := h
  exact ⟨P, a, b, ha, hb⟩

/-- Restrictions of equivalent transformations are equivalent. -/
lemma EquivalentUnder.whiskerLeft (h : EquivalentUnder m m') {B' : Type u'} [Category.{v} B']
    (J : B' ⥤ B) : EquivalentUnder (J.whiskerLeft m) (J.whiskerLeft m') := by
  obtain ⟨P, V', D, a, b, a₀, b₀, t, d, ha, hb, hd, h₀, h₁, h₂⟩ := h
  refine ⟨_, _, _, J.whiskerLeft a, J.whiskerLeft b, J.whiskerLeft a₀, J.whiskerLeft b₀,
    J.whiskerLeft t, J.whiskerLeft d, ha.whiskerLeft J, hb.whiskerLeft J, ?_, ?_, ?_, ?_⟩
  · exact hd.whiskerLeft J
  · exact congrArg J.whiskerLeft h₀
  · exact congrArg J.whiskerLeft h₁
  · exact congrArg J.whiskerLeft h₂

end

section

variable {C : Type u} [SmallCategory C] {V X Y : C ⥤ SSet.{u}} {m : V ⟶ X} {m' : V ⟶ Y}

/-- **Weighted nerves of equivalent transformations.** If `m : V ⟶ X` and `m' : V ⟶ Y` are
equivalent under `V`, then there is a fibrewise equivalence from the weighted nerve of `Y` to that
of `X`, under the weighted nerve of `V`. -/
theorem EquivalentUnder.exists_coCartesianFunctor [∀ c, Quasicategory (X.obj c)]
    [∀ c, Quasicategory (Y.obj c)] (h : EquivalentUnder m m') :
    ∃ E : CoCartesianFunctor (π Y) (π X), E.IsFiberwiseEquivalence ∧
      Nonempty (of (p := π X) (r := π V) (map m' ≫ E.hom)
        (by rw [Category.assoc, E.hom_comp, map_π]) ≅ of (map m) (map_π m)) := by
  obtain ⟨P, V', D, a, b, a₀, b₀, t, d, ha, hb, hd, h₀, h₁, h₂⟩ := h
  have := ha.1
  have := hd.1
  have := hd.2.1
  have hd' := hd.isFiberwiseEquivalence
  obtain ⟨s, -, ⟨σ⟩, -⟩ := hd'.exists_inverse_iso
  obtain ⟨g, hg, -, ⟨γ⟩⟩ := hb.isFiberwiseEquivalence.exists_inverse_iso
  let A := mapCoCartesianFunctor a
  let j {f f' : V.weightedNerve ⟶ X.weightedNerve} (hf : f ≫ π X = π V) (h : f = f') :
      of (p := π X) f hf ≅ of f' (h ▸ hf) := eqToIso (Subtype.ext h)
  let i₁ := (push (map m' ≫ g.hom ≫ map a) (by
    rw [Category.assoc, Category.assoc, map_π, g.hom_comp, map_π]) (π V)).mapIso σ
  let i₂ := (precomp (s.hom ≫ map (d ≫ t)) (π X)
    (by rw [Category.assoc, map_π, s.hom_comp])).mapIso ((push (map a) (map_π a) _).mapIso γ)
  let i₃ := (push (map m) (map_π m) (π V)).mapIso σ
  have e₁ : s.hom ≫ map (d ≫ b₀) ≫ map m' = s.hom ≫ map (d ≫ t) ≫ map b := by
    refine congrArg (s.hom ≫ ·) ?_
    rw [← map_comp, ← map_comp, Category.assoc, Category.assoc, h₂]
  have e₂ : s.hom ≫ map (d ≫ b₀) ≫ map m = s.hom ≫ map (d ≫ t) ≫ map a := by
    refine congrArg (s.hom ≫ ·) ?_
    rw [← map_comp, ← map_comp, Category.assoc d t, h₁, ← Category.assoc, h₀]
  refine ⟨g.comp A, hg.comp ha.isFiberwiseEquivalence, ⟨?_⟩⟩
  refine (j _ ?_).trans (i₁.symm.trans ((j _ ?_).trans (i₂.trans ((j _ ?_).trans i₃))))
  · refine (congrArg (map m' ≫ ·) (CoCartesianFunctor.comp_hom g A)).trans ?_
    exact congrArg (fun z ↦ map m' ≫ g.hom ≫ z) (mapCoCartesianFunctor_hom a)
  · exact (congrArg (fun z ↦ s.hom ≫ z ≫ map m' ≫ g.hom ≫ map a)
      (mapCoCartesianFunctor_hom _)).trans ((congrArg (· ≫ g.hom ≫ map a) e₁).trans
        (congrArg (fun z ↦ s.hom ≫ map (d ≫ t) ≫ z ≫ g.hom ≫ map a)
          (mapCoCartesianFunctor_hom b).symm))
  · exact e₂.symm.trans (congrArg (fun z ↦ s.hom ≫ z ≫ map m) (mapCoCartesianFunctor_hom _).symm)

end

end SSet

end
