/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Comma
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Fiber
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.CategoryTheory.SmallObject.Replacement

/-!
# Weak homotopy equivalences are stable under filtered colimits

A filtered colimit of weak homotopy equivalences of simplicial sets is a weak homotopy equivalence
(`SSet.isWeakHomotopyEquivalence_of_isColimit`). The proof does not use geometric realization. The
small object argument for the horn inclusions gives functorial replacements by Kan complexes and
functorial factorizations into an anodyne extension followed by a Kan fibration, and both preserve
filtered colimits. In this way one is reduced to the fact that a filtered colimit of trivial
fibrations is a trivial fibration.

## References

* J. Lurie, *Higher Topos Theory*, Proposition A.1.2.5 and Remark A.1.2.6.
-/

public section

open CategoryTheory Limits Simplicial HomotopicalAlgebra MorphismProperty

universe u

namespace SSet

open modelCategoryQuillen

variable {J : Type u} [SmallCategory J] [IsFiltered J]

/-- A filtered colimit of trivial fibrations is a trivial fibration. -/
theorem rlp_monomorphisms_of_isColimit {X Y : J ⥤ SSet.{u}} {c : Cocone X} {d : Cocone Y}
    (hc : IsColimit c) (hd : IsColimit d) (α : X ⟶ Y)
    (hα : ∀ j, (monomorphisms SSet.{u}).rlp (α.app j)) {φ : c.pt ⟶ d.pt}
    (w : ∀ j, c.ι.app j ≫ φ = α.app j ≫ d.ι.app j) : (monomorphisms SSet.{u}).rlp φ := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  have := (CategoryTheory.isCardinalFiltered_aleph0_iff.{u} J).2 inferInstance
  obtain ⟨j, t', b', rfl, rfl, sq'⟩ :=
    IsCardinalPresentable.exists_commSq_of_isColimit Cardinal.aleph0.{u} α hc hd φ w sq.flip
  have := hα j ∂Δ[n].ι (.infer_property _)
  have sq' := sq'.flip
  exact ⟨⟨sq'.lift ≫ c.ι.app j, by rw [sq'.fac_left_assoc], by
    rw [Category.assoc, w, sq'.fac_right_assoc]⟩⟩

private lemma presentable_of_J ⦃A B : SSet.{u}⦄ (i : A ⟶ B) (hi : modelCategoryQuillen.J i) :
    IsCardinalPresentable A Cardinal.aleph0.{u} ∧
      IsCardinalPresentable B Cardinal.aleph0.{u} := by
  have := finite_source_of_J hi
  simp only [modelCategoryQuillen.J, iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  exact ⟨inferInstance, inferInstance⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

private lemma of_kanComplex {X Y : J ⥤ SSet.{u}} {c : Cocone X} {d : Cocone Y}
    (hc : IsColimit c) (hd : IsColimit d) (α : X ⟶ Y) [∀ j, KanComplex (Y.obj j)]
    [∀ j, IsWeakHomotopyEquivalence (α.app j)] {φ : c.pt ⟶ d.pt}
    (w : ∀ j, c.ι.app j ≫ φ = α.app j ≫ d.ι.app j) : IsWeakHomotopyEquivalence φ := by
  let I := modelCategoryQuillen.J.{u}
  let κ := Cardinal.aleph0.{u}
  let F : J ⥤ Arrow SSet.{u} :=
    { obj j := Arrow.mk (α.app j)
      map f := Arrow.homMk (X.map f) (Y.map f) (α.naturality f)
      map_id j := Arrow.hom_ext _ _ (X.map_id j) (Y.map_id j)
      map_comp f g := Arrow.hom_ext _ _ (X.map_comp f g) (Y.map_comp f g) }
  let a : Cocone F :=
    { pt := Arrow.mk φ
      ι := { app j := Arrow.homMk (c.ι.app j) (d.ι.app j) (w j)
             naturality i j f := by
              refine Arrow.hom_ext _ _ ?_ ?_
              · exact (c.w f).trans (Category.comp_id _).symm
              · exact (d.w f).trans (Category.comp_id _).symm } }
  have ha : IsColimit a := Comma.fstSndJointlyReflectColimit (c := a) hc hd
  have := (CategoryTheory.isCardinalFiltered_aleph0_iff.{u} J).2 inferInstance
  have := SmallObject.preservesColimitsOfShape_iteration I κ J presentable_of_J
  have hF := isColimitOfPreserves (SmallObject.iteration I κ ⋙ Arrow.leftFunc) ha
  have hi (f : Arrow SSet.{u}) : IsWeakHomotopyEquivalence (SmallObject.ιObj I κ f.hom) :=
    anodyneExtensions.isWeakHomotopyEquivalence (SmallObject.llp_rlp_ιObj I κ f.hom)
  have hβ (j : J) : (monomorphisms SSet.{u}).rlp (SmallObject.πObj I κ (α.app j)) := by
    have : Fibration (SmallObject.πObj I κ (α.app j)) :=
      (fibration_iff _).2 (SmallObject.rlp_πObj I κ (α.app j))
    exact rlp_monomorphisms_of_isWeakHomotopyEquivalence_comp (hi (Arrow.mk (α.app j)))
      (SmallObject.ιObj_πObj I κ (α.app j))
  have h : (monomorphisms SSet.{u}).rlp (SmallObject.πObj I κ φ) :=
    rlp_monomorphisms_of_isColimit hF hd
      { app j := SmallObject.πObj I κ (α.app j)
        naturality i j f := SmallObject.πObj_naturality I κ (F.map f) }
      hβ fun j ↦ SmallObject.πObj_naturality I κ (a.ι.app j)
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms h
  have : IsWeakHomotopyEquivalence (SmallObject.ιObj I κ φ) := hi (Arrow.mk φ)
  rw [← SmallObject.ιObj_πObj I κ φ]
  exact .comp _ _

/-- **A filtered colimit of weak homotopy equivalences is a weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_of_isColimit {X Y : J ⥤ SSet.{u}} {c : Cocone X} {d : Cocone Y}
    (hc : IsColimit c) (hd : IsColimit d) (α : X ⟶ Y)
    [∀ j, IsWeakHomotopyEquivalence (α.app j)] {φ : c.pt ⟶ d.pt}
    (w : ∀ j, c.ι.app j ≫ φ = α.app j ≫ d.ι.app j) : IsWeakHomotopyEquivalence φ := by
  let I := modelCategoryQuillen.J.{u}
  let κ := Cardinal.aleph0.{u}
  let R := SmallObject.replacement I κ
  let η : 𝟭 _ ⟶ R := SmallObject.toReplacement I κ
  have hη (A : SSet.{u}) : IsWeakHomotopyEquivalence (η.app A) :=
    anodyneExtensions.isWeakHomotopyEquivalence (SmallObject.llp_rlp_toReplacement_app I κ A)
  have hR (A : SSet.{u}) : KanComplex (R.obj A) :=
    (isFibrant_iff_of_isTerminal _ terminalIsTerminal).2
      ((fibration_iff _).2 (SmallObject.rlp_πObj I κ (terminal.from A)))
  have hmap {A B : SSet.{u}} (f : A ⟶ B) :
      IsWeakHomotopyEquivalence (R.map f) ↔ IsWeakHomotopyEquivalence f := by
    have h : f ≫ η.app B = η.app A ≫ R.map f := η.naturality f
    constructor
    · intro _
      have : IsWeakHomotopyEquivalence (f ≫ η.app B) := by
        rw [h]
        infer_instance
      exact .of_postcomp f (η.app B)
    · intro _
      have : IsWeakHomotopyEquivalence (η.app A ≫ R.map f) := by
        rw [← h]
        infer_instance
      exact .of_precomp (η.app A) _
  have := (CategoryTheory.isCardinalFiltered_aleph0_iff.{u} J).2 inferInstance
  have := SmallObject.preservesColimitsOfShape_replacement I κ J presentable_of_J
  have (j : J) : IsWeakHomotopyEquivalence ((Functor.whiskerRight α R).app j) :=
    (hmap (α.app j)).2 inferInstance
  have (j : J) : KanComplex ((Y ⋙ R).obj j) := hR _
  exact (hmap φ).1 (of_kanComplex (isColimitOfPreserves R hc) (isColimitOfPreserves R hd)
    (Functor.whiskerRight α R) fun j ↦ (R.map_comp _ _).symm.trans
      ((congrArg R.map (w j)).trans (R.map_comp _ _)))

end SSet
