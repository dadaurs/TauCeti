/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerveColimit
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
public import TauCeti.AlgebraicTopology.Quasicategory.Sifted
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Constant
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationPushforward
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Sifted
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer

/-!
# Sifted colimits in families of commutative monoids

Let `M` be a strict family of symmetric monoidal quasicategories, given by a functor on
`Fin_* × T` with the Segal condition, whose tensor products and transition functors preserve
colimits of a sifted and weakly contractible shape. Then the values of `M` have colimits of this
shape, and all functors of the diagram `M` preserve them.

## Main results

* `SSet.IsMultilinearFamily.hasStrictColimits`
* `SSet.isColimitCocone_comp_app_of_isSegalDiagram`: transformations which preserve colimits of the
  underlying quasicategories preserve colimits.

## References

* J. Lurie, *Higher Algebra*, Proposition 3.2.3.1.
-/

public section

universe w' u

open CategoryTheory Limits MonoidalCategory Simplicial TauCeti

open scoped Prod

namespace CategoryTheory.Functor.weightedNerve

open SSet

variable {B : Type u} [SmallCategory B] {K : SSet.{u}}

/-- Restriction of diagrams with colimits. -/
lemma HasStrictColimits.comp {B' : Type u} [SmallCategory B'] {Φ : B ⥤ SSet.{u}}
    (h : HasStrictColimits Φ K) (G : B' ⥤ B) : HasStrictColimits (G ⋙ Φ) K :=
  ⟨fun b d ↦ h.exists_isColimitCocone (G.obj b) d, fun f ↦ h.isColimitCocone_comp_map (G.map f)⟩

/-- If a transformation induces a functor of weighted nerves which preserves fibrewise colimits,
then its components preserve colimits. -/
lemma HasStrictColimits.isColimitCocone_comp_app {Φ Ψ : B ⥤ SSet.{u}}
    [∀ b, Quasicategory (Φ.obj b)] [∀ b, Quasicategory (Ψ.obj b)] [K.IsConnected]
    [IsWeaklyContractible K] (hΦ : HasStrictColimits Φ K) (g : Φ ⟶ Ψ) {b : B}
    (h : ∀ c : join K Δ[0] ⟶ Φ.weightedNerve, c ≫ π Φ = SSet.const (nerveEquiv.symm b) →
      IsColimitCocone c → IsColimitCocone (c ≫ weightedNerve.map g))
    {φ : join K Δ[0] ⟶ Φ.obj b} (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ g.app b) := by
  have h₁ := h (φ ≫ ι Φ b) (by rw [Category.assoc, ι_π]; exact comp_const _ _)
    (isColimitCocone_comp_ι fun f ↦ hΦ.isColimitCocone_comp_map f hφ)
  rw [Category.assoc, ι_map, ← fiberIso_inv_ι, ← Category.assoc, ← Category.assoc] at h₁
  exact (isColimitCocone_comp_iff_of_isIso _ (fiberIso Ψ b).inv).1
    (isColimitCocone_of_comp_fiber_ι h₁)

end CategoryTheory.Functor.weightedNerve

namespace SSet

/-- **Transformations of commutative monoids.** Let `f` be a transformation of functors with the
Segal condition, such that the functor of the underlying quasicategories preserves colimits of a
shape, which exist in the source. Then all components of `f` preserve them. -/
theorem isColimitCocone_comp_app_of_isSegalDiagram {M N : FinPointed.{u} ⥤ SSet.{u}}
    [∀ n, Quasicategory (M.obj n)] [∀ n, Quasicategory (N.obj n)] (hM : IsSegalDiagram M)
    (hN : IsSegalDiagram N) (f : M ⟶ N) {K : SSet.{u}}
    (hC : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ K) (M.obj (.mk 1)))
    (hf : PreservesColimitsOfShapes (fun _ : PUnit.{1} ↦ K) (f.app (.mk 1))) {n : FinPointed.{u}}
    {φ : join K Δ[0] ⟶ M.obj n} (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ f.app n) := by
  refine ((hN n).isColimitCocone_comp_iff _).1 (isColimitCocone_of_forall_proj fun j ↦ ?_)
  have h : IsColimitCocone (φ ≫ M.map (FinPointed.ρ j)) :=
    (((hM n).isColimitCocone_comp_iff φ).2 hφ).comp_proj (fun _ ↦ hC ⟨⟩) j
  have h' := hf ⟨⟩ _ h
  rw [Category.assoc, f.naturality] at h'
  exact (congrArg IsColimitCocone (Category.assoc _ _ _)).mpr h'

variable {ι : Type w'} {S : ι → SSet.{u}} {T : Type u} [SmallCategory T]
  {M : FinPointed.{u} × T ⥤ SSet.{u}} [∀ l, Quasicategory (M.obj l)]

/-- **Sifted colimits in families of commutative monoids.** -/
theorem IsMultilinearFamily.hasStrictColimits (hM : IsMultilinearFamily S M)
    (hS : ∀ t, IsSegalDiagram (monoidFamily.member M t))
    (hC : ∀ t, HasColimitsOfShapes S (M.obj (.mk 1, t))) {i : ι} {K : SSet.{u}} (e : S i ≅ K)
    [(S i).Quasicategory] [K.Quasicategory] [IsSifted K] [IsWeaklyContractible K] :
    Functor.weightedNerve.HasStrictColimits M K := by
  have : IsSifted (S i) := .of_iso e.symm
  have : IsWeaklyContractible (S i) := .of_iso e.symm
  have hS' (t) (n : FinPointed.{u}) : QCat.IsCategoricalEquivalence
      (X := ⟨M.obj (n, t), inferInstance⟩)
        (Y := ⟨piObj fun _ : Fin n.len ↦ M.obj (.mk 1, t), inferInstance⟩)
          (ObjectProperty.homMk (piObj.lift fun i ↦ M.map (FinPointed.ρ i ×ₘ 𝟙 t))) := hS t n
  -- The components of a colimit cocone are colimit cocones.
  have hp {n : FinPointed.{u}} {t : T} {ψ : join (S i) Δ[0] ⟶ M.obj (n, t)} :
      IsColimitCocone ψ ↔ ∀ j, IsColimitCocone (ψ ≫ M.map (FinPointed.ρ j ×ₘ 𝟙 t)) := by
    refine ((hS' t n).isColimitCocone_comp_iff ψ).symm.trans ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
    · exact h.comp_proj (fun _ ↦ hC t i) j
    · exact isColimitCocone_of_forall_proj h
  refine ⟨fun ⟨n, t⟩ d ↦ ?_, fun {l l'} f φ hφ ↦ ?_⟩
  · choose φ hφ hφ' using fun j : Fin n.len ↦
      hC t i ((e.hom ≫ d) ≫ M.map (FinPointed.ρ j ×ₘ 𝟙 t))
    obtain ⟨c, hc, -⟩ := (hS' t n).exists_isColimit (e.hom ≫ d)
      ⟨_, (isColimitCocone_iff_of_eq (φ := piObj.lift φ)
        (f := (e.hom ≫ d) ≫ piObj.lift fun j ↦ M.map (FinPointed.ρ j ×ₘ 𝟙 t))
        (piObj.hom_ext fun j ↦ hφ j)).1 (isColimitCocone_of_forall_proj hφ')⟩
    refine ⟨join.map e.inv (𝟙 _) ≫ (coslice.objEquiv c).val, ?_,
      (isColimitCocone_map_comp_iff e.inv _).2 ((isColimitCocone_iff c).2 hc)⟩
    rw [join.inl_map_assoc, (coslice.objEquiv c).property, e.inv_hom_id_assoc]
  · obtain ⟨m, t⟩ := l
    obtain ⟨n, t'⟩ := l'
    refine (isColimitCocone_map_comp_iff e.hom _).1 (hp.2 fun j ↦ ?_)
    obtain ⟨g, hg, hg'⟩ := hM.isMultilinear f j
    replace hg' : EquivalentFunctors (M.map f ≫ M.map (FinPointed.ρ j ×ₘ 𝟙 t'))
      (piObj.lift ((monoidFamily M).fiberProjections f.1 j) ≫ g) := hg'
    refine (hg'.comp_left (join.map e.hom (𝟙 _) ≫ φ)).isColimitCocone_iff.2 ?_
    refine (congrArg IsColimitCocone (Category.assoc _ _ _)).mp
      (isColimitCocone_comp_of_isContinuous_pi (D := M.obj (.mk 1, t'))
        (fun d ↦ isColimitCocone_const_of_isWeaklyContractible d) hg fun k ↦ ?_)
    exact hp.1 ((isColimitCocone_map_comp_iff e.hom φ).2 hφ) k.val

end SSet

end
