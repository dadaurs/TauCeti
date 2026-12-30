/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Map
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Product
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FinitePower
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits

/-!
# Colimits and adjoints for strict Segal diagrams

Let `f : M ⟶ N` be a natural transformation of functors from finite pointed sets to quasicategories
which satisfy the Segal condition. If the functor `M⟨1⟩ ⟶ N⟨1⟩` preserves colimits of some shapes,
then so do the functors `M⟨n⟩ ⟶ N⟨n⟩`. If `M⟨1⟩` is presentable, then so is `M⟨n⟩`. So the adjoint
functor theorem gives universal arrows from the functors `M⟨n⟩ ⟶ N⟨n⟩`.

## Main results

* `SSet.IsSegalDiagram.preservesColimitsOfShapes_app`
* `SSet.IsSegalDiagram.isPresentable`
* `SSet.IsSegalDiagram.exists_isTerminalVertex_leftComma`

## References

* J. Lurie, *Higher Topos Theory*, Corollary 5.5.2.9.
-/

public section

universe w u w'

open CategoryTheory Limits Simplicial TauCeti

namespace SSet.IsSegalDiagram

section Colimits

variable {M N : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (M.obj n)]
  [∀ n, Quasicategory (N.obj n)] {ι : Type w'} {K : ι → SSet.{u}}

/-- A transformation of Segal diagrams preserves colimits if it does so on the underlying
quasicategories. -/
theorem preservesColimitsOfShapes_app (hM : IsSegalDiagram M) (hN : IsSegalDiagram N) (f : M ⟶ N)
    (hK : HasColimitsOfShapes K (M.obj (.mk 1)))
    (hf : PreservesColimitsOfShapes K (f.app (.mk 1))) (n : FinPointed.{u}) :
    PreservesColimitsOfShapes K (f.app n) := by
  intro i φ hφ
  refine ((hN n).isColimitCocone_comp_iff (φ ≫ f.app n)).1
    (isColimitCocone_of_forall_proj fun j ↦ ?_)
  have h₁ : IsColimitCocone (φ ≫ M.map (FinPointed.ρ j)) :=
    (((hM n).isColimitCocone_comp_iff φ).2 hφ).comp_proj (fun _ ↦ hK i) j
  have h₂ : ((φ ≫ f.app n) ≫ piObj.lift fun i ↦ N.map (FinPointed.ρ i)) ≫ piObj.proj _ j =
      (φ ≫ M.map (FinPointed.ρ j)) ≫ f.app (.mk 1) := by
    simp only [Category.assoc, piObj.lift_proj, NatTrans.naturality]
  exact (congrArg IsColimitCocone h₂).mpr (hf i _ h₁)

end Colimits

section Presentable

/-- Finite elementwise powers are products. -/
private noncomputable def piObjIso (C : SSet.{u}) (n : ℕ) :
    piObj (fun _ : Fin n ↦ C) ≅ ∏ᶜ fun _ : Fin n ↦ C :=
  (Fan.IsLimit.mk (Fan.mk (piObj fun _ : Fin n ↦ C) (piObj.proj _)) (fun s ↦ piObj.lift s.proj)
    (fun _ _ ↦ rfl) fun _ _ h ↦ piObj.hom_ext h).conePointUniqueUpToIso (limit.isLimit _)

variable {κ : Cardinal.{w}} {M N : FinPointed.{w + 1} ⥤ SSet.{w + 1}}
  [∀ n, Quasicategory (M.obj n)] [∀ n, Quasicategory (N.obj n)]

/-- The quasicategories of a Segal diagram are presentable if the underlying quasicategory is. -/
theorem isPresentable (hM : IsSegalDiagram M) (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    [IsCardinalAccessible (M.obj (.mk 1)) κ] [HasColimitsOfSize.{w, w + 1} (M.obj (.mk 1))]
    (n : FinPointed.{w + 1}) : IsPresentable.{w, w + 1} (M.obj n) := by
  let C : SSet.{w + 1} := M.obj (.mk 1)
  let c := piObjIso C n.len
  have : IsCardinalAccessible (∏ᶜ fun _ : Fin n.len ↦ C) κ := isCardinalAccessible_pi _ hκ hκ'
  have : IsPresentable.{w, w + 1} (∏ᶜ fun _ : Fin n.len ↦ C) :=
    { exists_cardinal := ⟨κ, inferInstance⟩
      exists_isColimit := (inferInstance : HasColimitsOfSize.{w, w + 1} _).exists_isColimit }
  have h := (hM n).comp (@QCat.IsCategoricalEquivalence.of_isIso
    ⟨piObj fun _ : Fin n.len ↦ C, inferInstance⟩ ⟨∏ᶜ fun _ : Fin n.len ↦ C, inferInstance⟩
    (ObjectProperty.homMk c.hom) ⟨ObjectProperty.homMk c.inv,
      ObjectProperty.hom_ext _ c.hom_inv_id, ObjectProperty.hom_ext _ c.inv_hom_id⟩)
  exact h.isPresentable_iff.{w, w + 1}.2 this

/-- **Universal arrows for Segal diagrams.** If `M⟨1⟩` and `N⟨1⟩` are presentable and
`M⟨1⟩ ⟶ N⟨1⟩` preserves small colimits, then the functors `M⟨n⟩ ⟶ N⟨n⟩` have universal arrows to
every object. -/
theorem exists_isTerminalVertex_leftComma (hM : IsSegalDiagram M) (hN : IsSegalDiagram N)
    (f : M ⟶ N) (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    [IsCardinalAccessible (M.obj (.mk 1)) κ] [HasColimitsOfSize.{w, w + 1} (M.obj (.mk 1))]
    [IsCardinalAccessible (N.obj (.mk 1)) κ] [HasColimitsOfSize.{w, w + 1} (N.obj (.mk 1))]
    (hf : PreservesColimitsOfShapes smallShape.{w, w + 1} (f.app (.mk 1)))
    (n : FinPointed.{w + 1}) (d : (N.obj n) _⦋0⦌) :
    ∃ z, (leftComma (f.app n) d).IsTerminalVertex z := by
  have := hM.isPresentable hκ hκ' n
  have := hN.isPresentable hκ hκ' n
  have : IsLocallySmall.{w} (N.obj n) := IsAccessible.isLocallySmall _
  let F : (⟨M.obj n, inferInstance⟩ : QCat.{w + 1}) ⟶ ⟨N.obj n, inferInstance⟩ :=
    ObjectProperty.homMk (f.app n)
  have : PreservesColimitsOfSize.{w, w + 1} F.hom :=
    (preservesColimitsOfShapes_smallShape_iff _).1 (hM.preservesColimitsOfShapes_app hN f
      (hasColimitsOfShapes_smallShape_iff.2 inferInstance) hf n)
  obtain ⟨G, ⟨adj⟩⟩ := QCat.exists_adjunction_of_preservesColimitsOfSize.{w, w + 1} F
  obtain ⟨z, hz, -⟩ := QCat.exists_isTerminalVertex_leftComma_of_adjunction adj d
  exact ⟨z, hz⟩

end Presentable

end SSet.IsSegalDiagram

end
