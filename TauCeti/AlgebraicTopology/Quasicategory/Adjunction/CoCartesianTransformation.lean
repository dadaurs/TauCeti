/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyComposition
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

/-!
# CoCartesian transformations from adjunctions

Let `L ⊣ R` be an adjunction of quasicategories, `p : X ⟶ B` an inner fibration, `S` and `I`
functors to `X` from the source and the target of `L`, and `ε : S (R d) ⟶ I d` a natural
transformation over an edge of `B`. The composite of the unit with `ε` is a natural transformation
`S c ⟶ I (L c)`. Its components are coCartesian if for each `c` there is some universal arrow
`c ⟶ R d` whose composite with `ε` is coCartesian.

We apply this to the category of functors of several variables, where `S c` is the pair `(a, c)`,
the functor `R` is the internal hom out of `a` and `ε` is evaluation, to show that the left adjoint
of the internal hom is the tensor product.

## Main results

* `SSet.exists_homotopy_isCoCartesian_of_adjunction`.

## References

* J. Lurie, *Higher Algebra*, §4.2.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

open QCat HomotopyCategory

/-- An arrow `m : c ⟶ R d` in a quasicategory is universal up to homotopy: in the homotopy
categories, every arrow from `c` to a value of `R` factors uniquely through `m`. -/
@[expose]
def IsUniversalArrow {C D : SSet.{u}} (R : D ⟶ C) {c : C _⦋0⦌} {d : D _⦋0⦌}
    (m : Edge c (R.app _ d)) : Prop :=
  ∀ d' : D _⦋0⦌, Function.Bijective fun φ : HomotopyCategory.mk d ⟶ HomotopyCategory.mk d' ↦
    homMk m ≫ (mapHomotopyCategory R).map φ

/-- Universal arrows with the same source are related by an isomorphism. -/
private lemma exists_isIso {C D : Type*} [Category* C] [Category* D] {R : D ⥤ C} {c : C}
    {d₁ d₂ : D} {m₁ : c ⟶ R.obj d₁} {m₂ : c ⟶ R.obj d₂}
    (h₁₁ : Function.Bijective fun φ : d₁ ⟶ d₁ ↦ m₁ ≫ R.map φ)
    (h₁₂ : Function.Bijective fun φ : d₁ ⟶ d₂ ↦ m₁ ≫ R.map φ)
    (h₂₁ : Function.Bijective fun φ : d₂ ⟶ d₁ ↦ m₂ ≫ R.map φ)
    (h₂₂ : Function.Bijective fun φ : d₂ ⟶ d₂ ↦ m₂ ≫ R.map φ) :
    ∃ φ : d₁ ⟶ d₂, IsIso φ ∧ m₁ ≫ R.map φ = m₂ := by
  obtain ⟨φ, hφ⟩ := h₁₂.2 m₂
  obtain ⟨ψ, hψ⟩ := h₂₁.2 m₁
  dsimp at hφ hψ
  refine ⟨φ, ⟨ψ, h₁₁.1 ?_, h₂₂.1 ?_⟩, hφ⟩
  · simp [reassoc_of% hφ, hψ]
  · simp [reassoc_of% hψ, hφ]

/-- Equivalences are coCartesian. -/
lemma Edge.IsEquivalence.isCoCartesian {X B : SSet.{u}} [Quasicategory X] [Quasicategory B]
    {x y : X _⦋0⦌} {f : Edge x y} (hf : f.IsEquivalence) (p : X ⟶ B) [InnerFibration p] :
    f.IsCoCartesian p :=
  .of_comp (r := stdSimplex.isTerminalObj₀.from B)
    ((Edge.isEquivalence_iff_isCoCartesian _ _ stdSimplex.isTerminalObj₀).1 hf)
    ((Edge.isEquivalence_iff_isCoCartesian _ _ stdSimplex.isTerminalObj₀).1 (hf.map p))

/-- An edge is coCartesian if its composite with an equivalence is coCartesian. -/
lemma Edge.IsCoCartesian.of_comp_isEquivalence {X B : SSet.{u}} [Quasicategory X] [Quasicategory B]
    {p : X ⟶ B} [InnerFibration p] {x y z : X _⦋0⦌} {f : Edge x y} {θ : Edge y z} {g : Edge x z}
    (hg : g.IsCoCartesian p) (hθ : θ.IsEquivalence) (h : homMk f ≫ homMk θ = homMk g) :
    f.IsCoCartesian p := by
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hθ
  obtain ⟨ψ, hψ⟩ := homMk_surjective (inv (homMk θ))
  have hψ' : ψ.IsEquivalence := by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, hψ]
    infer_instance
  obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff g ψ f).1 (by
    rw [hψ, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  exact hg.of_compStruct (hψ'.isCoCartesian p) σ

variable {C D : QCat.{u}} {L : C ⟶ D} {R : D ⟶ C} (adj : Bicategory.Adjunction L R)
  {X B : SSet.{u}} (p : X ⟶ B) [Quasicategory B] [InnerFibration p] {s t : B _⦋0⦌} (e : Edge s t)
  {S : C.obj ⟶ X} {I : D.obj ⟶ X} (ε : Homotopy (R.hom ≫ S) I)

include adj in
/-- The composite of the unit of an adjunction with a natural transformation `S (R d) ⟶ I d` is
coCartesian if this holds for one universal arrow out of each object. -/
theorem exists_homotopy_isCoCartesian_of_adjunction (hS : S ≫ p = const s)
    (hε : ε.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge)
    (h : ∀ c, ∃ (d : D.obj _⦋0⦌) (m : Edge c (R.hom.app _ d)), IsUniversalArrow R.hom m ∧
      ∃ g : Edge (S.app _ c) (I.app _ d), g.IsCoCartesian p ∧
        homMk (m.map S) ≫ homMk (ε.component d) = homMk g) :
    ∃ H : Homotopy S (L.hom ≫ I), H.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
      ∀ c, (H.component c).IsCoCartesian p := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨η, hη⟩ := adj.exists_homotopy_unit
  obtain ⟨γ, hγ, hc⟩ := InnerFibration.exists_homotopy_comp p e (η.postcomp S)
    (ε.precomp L.hom) (by
      rw [Homotopy.postcomp_h, Category.assoc, hS, comp_const]) (by
      rw [Homotopy.precomp_h, Category.assoc, hε, whiskerRight_snd_assoc])
  refine ⟨γ, hγ, fun c ↦ ?_⟩
  obtain ⟨e', he', hu⟩ := hη c
  obtain ⟨d, m, hm, g, hg, hmg⟩ := h c
  have hu' (y : D.obj.HomotopyCategory) : Function.Bijective
      fun φ : (mapHomotopyCategory L.hom).obj (mk c) ⟶ y ↦
        homMk e' ≫ (mapHomotopyCategory R.hom).map φ := by
    refine (congrArg Function.Bijective (funext fun φ ↦ ?_)).mp
      (adj.mapHomotopyCategory.homEquiv (mk c) y).bijective
    rw [Adjunction.homEquiv_unit, hu]
    rfl
  obtain ⟨φ, hφ, hφ'⟩ := exists_isIso (R := mapHomotopyCategory R.hom) (hu' (mk (L.hom.app _ c)))
    (hu' (mk d)) (hm _) (hm d)
  obtain ⟨θ, rfl⟩ := homMk_surjective φ
  have hθ : (θ.map I).IsEquivalence :=
    ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 hφ).map _
  -- The composite of the component with the equivalence `I θ` is the coCartesian edge `g`.
  have h₁ : homMk (γ.component c) ≫ homMk (θ.map I) = homMk g := by
    have hγ' : homMk (γ.component c) =
        homMk (e'.map S) ≫ homMk (ε.component (L.hom.app _ c)) := by
      obtain ⟨σ⟩ := hc c
      refine (homMk_comp_homMk σ).symm.trans (congrArg₂ (· ≫ ·) ?_ ?_)
      · refine congrArg homMk (Edge.ext ?_)
        rw [Homotopy.component_postcomp, Edge.map_edge, Edge.map_edge, he', Homotopy.component_edge]
      · exact congrArg homMk (Homotopy.component_precomp ε L.hom c)
    have hS' : homMk (e'.map S) ≫ homMk (θ.map (R.hom ≫ S)) = homMk (m.map S) := by
      exact ((mapHomotopyCategory S).map_comp _ _).symm.trans
        (congrArg (mapHomotopyCategory S).map hφ')
    rw [hγ', Category.assoc]
    refine (congrArg (_ ≫ ·) (Homotopy.homMk_component_naturality ε θ).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hS').trans hmg)
  exact hg.of_comp_isEquivalence hθ h₁

end SSet

end
