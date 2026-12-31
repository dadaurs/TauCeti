/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SpanTransformation
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.ExtensionProperty
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.ConservativeRightAdjoint
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.StrictColimits
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.StrictExtension
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Presentable

/-!
# Transformations given by the extension property

Let `c` be a vertex of the base of the universal family of `κ`-presentable symmetric monoidal
quasicategories, with member `V`, and let `X` be a family of objects under `c` indexed by `T`,
together with a transformation `α` from a commutative algebra `A` of `V` to the endomorphism
algebras of the units of `X`. Suppose that at a vertex `t₀` the map from the image of `A` in `X t₀`
to the unit has the extension property, as is the case for `X t₀ = Mod_A(V)`. We show that there is
a transformation from the constant functor `X t₀` to `X` in the undercategory of `c` which is
compatible with `α`.

The extension property gives a span `X t₀ ← P → X` of strict families. The functors `P t ⟶ X t`
preserve realizations. They preserve small colimits and `κ`-compact objects, since `V ⟶ X t₀` has a
conservative right adjoint which preserves small colimits.

## Main results

* `SSet.UniversalPresentableFamily.exists_transformation_of_hasExtensionProperty`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe u w

open CategoryTheory Limits Opposite Simplicial TauCeti CartesianMonoidalCategory
  MonoidalCategory SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators SimplexIndex
open commAlgebras (toSection toSection_const transpose)
open Functor.weightedNerve (π HasStrictColimits)
open SectionCategory (act restrict)

section

variable {T : Type (w + 1)} [SmallCategory T] {Y : FinPointed.{w + 1} × T ⥤ SSet.{w + 1}}
  [∀ l, Quasicategory (Y.obj l)]

private lemma hasColimitsOfShapes_simplicialShape' {Y : SSet.{w + 1}}
    (_ : HasColimitsOfSize.{w, w + 1} Y) :
    HasColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{w + 1}) Y :=
  HasColimitsOfSize.hasColimitsOfShapes_simplicialShape.{w, w + 1}

/-- Strict families of presentable symmetric monoidal quasicategories have strict realizations. -/
private lemma hasStrictColimits_of_presentable
    (hY : ∀ t, IsSegalDiagram (monoidFamily.member Y t))
    (hP : ∀ t, HasColimitsOfSize.{w, w + 1} (Y.obj (.mk 1, t)))
    (hm : IsMultilinearFamily smallShape.{w, w + 1} Y) :
    HasStrictColimits Y simplicialShape.{w + 1} := by
  let e : smallShape.{w, w + 1} (SSet.uliftFunctor.{w}.obj (nerve SimplexCategoryᵒᵖ)) ≅
      simplicialShape.{w + 1} := SSet.uliftFunctorCompIso.{0, w, w + 1}.app _
  have : IsSifted simplicialShape.{w + 1} := isSifted_uliftFunctor_nerve_simplexCategory_op
  exact hm.hasStrictColimits hY (fun t ↦ hasColimitsOfShapes_smallShape_iff.{w, w + 1}.2 (hP t)) e

variable {κ : Cardinal.{w}} (hκ' : Cardinal.aleph0 < κ) {K E : SSet.{w + 1}}
  (H : PresentableFamily κ K) (j : SimplexIndex E ⥤ SimplexIndex K) (t₀ : SimplexIndex E)
  {V : FinPointed.{w + 1} ⥤ SSet.{w + 1}} [∀ n, Quasicategory (V.obj n)]

include hκ' in
/-- The span given by the extension property. -/
private lemma exists_span (hVs : IsSegalDiagram V)
    (hVc : HasColimitsOfSize.{w, w + 1} (V.obj (.mk 1)))
    (hVa : IsCardinalAccessible (V.obj (.mk 1)) κ)
    (hV : HasStrictColimits V simplicialShape.{w + 1})
    (f : CategoryTheory.Prod.fst FinPointed.{w + 1} _ ⋙ V ⟶ coneFamily H.functor j)
    (hf₁ : ∀ t, PreservesColimitsOfShapes smallShape.{w, w + 1} (f.app (.mk 1, t)))
    (hfκ : ∀ t (x : (V.obj (.mk 1)) _⦋0⦌), IsCardinalCompact x κ →
      IsCardinalCompact ((f.app (.mk 1, t)).app _ x) κ)
    {m : V ⟶ monoidFamily.member (coneFamily H.functor j) t₀}
    (hm' : HasConservativeRightAdjoint.{w} (C := ⟨V.obj (.mk 1), inferInstance⟩)
      (D := ⟨(monoidFamily.member (coneFamily H.functor j) t₀).obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk (m.app (.mk 1))))
    {F : CoCartesianFunctor (π V) (π (monoidFamily.member (coneFamily H.functor j) t₀))}
    (hF : F.hom = Functor.weightedNerve.map m) {a : SectionCategory V}
    {b : SectionCategory (monoidFamily.member (coneFamily H.functor j) t₀)}
    {φ : (LiftCategory.push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.HasExtensionProperty φ)
    (hb : IsCoCartesianLift (π _) b.val) {b' : SectionCategory (coneFamily H.functor j)}
    (hb' : IsCoCartesianLift (π _) b'.val) (φ' : (SectionCategory.map f).obj
      ((restrict (CategoryTheory.Prod.fst FinPointed.{w + 1} _) V).obj a) ⟶ b') :
    ∃ (P : FinPointed.{w + 1} × SimplexIndex E ⥤ SSet.{w + 1})
      (v : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ P)
      (p : P ⟶ CategoryTheory.Prod.fst _ _ ⋙ monoidFamily.member (coneFamily H.functor j) t₀)
      (g : P ⟶ coneFamily H.functor j) (d : SectionCategory P)
      (ψ : (act.{w + 1} (CategoryTheory.Prod.fst _ _) v).obj a ⟶ d),
      IsLevelwiseEquivalence p ∧
      v ≫ p = (CategoryTheory.Prod.fst _ (SimplexIndex E)).whiskerLeft m ∧ v ≫ g = f ∧
      (∀ t, PreservesColimitsOfShapes smallShape.{w, w + 1} (g.app (.mk 1, t))) ∧
      (∀ t (x : (P.obj (.mk 1, t)) _⦋0⦌), IsCardinalCompact x κ →
        IsCardinalCompact ((g.app (.mk 1, t)).app _ x) κ) ∧ IsCoCartesianLift (π P) d.val ∧
      AgreeUpToTarget ((SectionCategory.map p).map ψ)
        ((restrict (CategoryTheory.Prod.fst FinPointed.{w + 1} _) _).map φ) ∧
      AgreeUpToTarget ((SectionCategory.map g).map ψ) φ' := by
  have hXs (t) : IsSegalDiagram (CategoryTheory.Prod.sectL FinPointed.{w + 1} t ⋙
      coneFamily H.functor j) := isSegalDiagram_coneFamily H.isSegalDiagram j t
  have hS (t) : HasColimitsOfSize.{w, w + 1} (H.functor.obj (.mk 1, t)) :=
    (H.presentable t).choose_spec.2
  have hX : HasStrictColimits (coneFamily H.functor j) simplicialShape.{w + 1} :=
    hasStrictColimits_of_presentable hXs (fun t ↦ hS (j.obj t))
      spanFamily.isMultilinearFamily_coneFamily
  have hf (l : FinPointed.{w + 1} × SimplexIndex E)
      {φ : join simplicialShape.{w + 1} Δ[0] ⟶ V.obj l.1} (hφ : IsColimitCocone φ) :
      IsColimitCocone (φ ≫ f.app l) :=
    isColimitCocone_comp_app_of_isSegalDiagram hVs (hXs l.2)
      ((CategoryTheory.Prod.sectL FinPointed.{w + 1} l.2).whiskerLeft f)
      (hasColimitsOfShapes_simplicialShape' hVc)
      ((preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).1
        (hf₁ l.2)).preservesColimitsOfShapes_simplicialShape hφ
  obtain ⟨P, v, p, g, hp, hvp, hvg, hg, d, ψ, hd, hψM, hψ⟩ :=
    h.exists_strict hF hb hV (hX.comp (CategoryTheory.Prod.sectL FinPointed.{w + 1} t₀)) hXs hX f
      hf hb' φ'
  have hP := hp.1
  let P' : PresentableFamily κ E := (H.constant j t₀).ofIsLevelwiseEquivalence (θ := p) hp
  have hPc (t) : HasColimitsOfSize.{w, w + 1} (P.obj (.mk 1, t)) := (P'.presentable t).choose_spec.2
  have hPa (t) : IsCardinalAccessible (P.obj (.mk 1, t)) κ := (P'.presentable t).choose_spec.1
  have hP' : HasStrictColimits P simplicialShape.{w + 1} :=
    hasStrictColimits_of_presentable P'.isSegalDiagram hPc P'.isMultilinearFamily
  have := simplicialShape.isConnected.{w + 1}
  have hg₁ (t) : PreservesColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{w + 1})
      (g.app (.mk 1, t)) := fun _ _ hφ ↦ hP'.isColimitCocone_comp_app g (hg (.mk 1, t)) hφ
  have hv (t) : HasConservativeRightAdjoint.{w} (C := ⟨V.obj (.mk 1), inferInstance⟩)
      (D := ⟨P.obj (.mk 1, t), inferInstance⟩) (ObjectProperty.homMk (v.app (.mk 1, t))) :=
    .of_comp (p := ObjectProperty.homMk (p.app (.mk 1, t)))
      ((congrArg HasConservativeRightAdjoint.{w} (ObjectProperty.hom_ext _
        (congrArg (fun r ↦ r.app (.mk 1, t)) hvp))).mpr hm') (hp.2.2 (.mk 1, t))
  have hvg' (t) : v.app (.mk 1, t) ≫ g.app (.mk 1, t) = f.app (.mk 1, t) :=
    congrArg (fun r ↦ r.app (.mk 1, t)) hvg
  have hg₂ (t) : PreservesColimitsOfSize.{w, w + 1} (g.app (.mk 1, t)) :=
    (hv t).preservesColimitsOfSize (hg₁ t)
      ((congrArg PreservesColimitsOfSize.{w, w + 1} (hvg' t)).mpr
        ((preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).1 (hf₁ t)))
  refine ⟨P, v, p, g, d, ψ, hp, hvp, hvg,
    fun t ↦ (preservesColimitsOfShapes_smallShape_iff.{w, w + 1} _).2 (hg₂ t),
    fun t x hx ↦ ?_, hd, hψM, hψ⟩
  have : HasColimitsOfSize.{w, w + 1} ((coneFamily H.functor j).obj (.mk 1, t)) := hS (j.obj t)
  refine (hv t).isCardinalCompact_app hκ' (g.app (.mk 1, t)) (fun y hy ↦ ?_) x hx
  exact (congrArg (fun r ↦ IsCardinalCompact (r.app (op ⦋0⦌) y) κ) (hvg' t)).mpr (hfκ t y hy)

end

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌} {E : SSet.{w + 1}}

/-- **Transformations given by the extension property.** Let `X` be the family of objects under `c`
given by `k`, and let `α` be a transformation from `A` to the endomorphism algebras of `X`. Suppose
that the map of algebras corresponding to `α t₀` has the extension property, and that the functor
from the member at `c` to `X t₀` has a conservative right adjoint which preserves small colimits.
Then there is a transformation from the constant functor with value `X t₀` to `X` which is
compatible with `α`. -/
theorem exists_transformation_of_hasExtensionProperty
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {R' : nerve (SimplexIndex (cosliceModel S.base c : SSet.{w + 1})) ⟶
      commAlgebras (π (S.member c))}
    (ρ : Homotopy R' (lastVertex _ ≫ R))
    {u : SectionCategory (coneFamily S.family.functor (cone c))}
    {ε : (SectionCategory.map (coneMap S.family.functor (coneVertex c))).obj (toSection R') ⟶ u}
    (hu : IsCoCartesianLift (π _) u.val) (hε : SectionCategory.IsUniversal ε)
    (k : SimplexIndex E ⥤ SimplexIndex (cosliceModel S.base c : SSet.{w + 1}))
    (t₀ : SimplexIndex E)
    {m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t₀}
    (hm : ∀ n, m.app n = (coneMap S.family.functor (coneVertices k)).app (n, t₀))
    (hm' : HasConservativeRightAdjoint.{w} (C := ⟨(S.member c).obj (.mk 1), inferInstance⟩)
      (D := ⟨(monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t₀).obj (.mk 1),
        inferInstance⟩) (ObjectProperty.homMk (m.app (.mk 1))))
    {F : CoCartesianFunctor (π (S.member c))
      (π (monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t₀))}
    (hF : F.hom = Functor.weightedNerve.map m)
    {A : (commAlgebras (π (S.member c)) : SSet) _⦋0⦌} {a : SectionCategory (S.member c)}
    (hA : (ihomOver.obj₀Equiv A.val).val = a.val)
    {b : SectionCategory (monoidFamily.member (coneFamily S.family.functor (k ⋙ cone c)) t₀)}
    {φ : (LiftCategory.push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.HasExtensionProperty φ)
    (hb : IsCoCartesianLift (π _) b.val) (α : Homotopy (const A) (nerveMap k ≫ R'))
    (hα : AgreeUpToTarget φ ((restrict (CategoryTheory.Prod.sectL FinPointed.{w + 1} t₀)
      (coneFamily S.family.functor (k ⋙ cone c))).map (transpose ε k α))) :
    ∃ t : Homotopy (nerveMap ((Functor.const (SimplexIndex E)).obj t₀ ⋙ k) ≫ lastVertex _)
        (nerveMap k ≫ lastVertex _),
      (MapCategory.cls (α.precomp (nerveMap ((Functor.const (SimplexIndex E)).obj t₀)) :
        Homotopy (const A) (nerveMap ((Functor.const (SimplexIndex E)).obj t₀ ⋙ k) ≫ R')) ≫
          MapCategory.cls (ρ.precomp (nerveMap ((Functor.const (SimplexIndex E)).obj t₀ ⋙ k)))) ≫
            MapCategory.cls (t.postcomp R) =
              MapCategory.cls α ≫ MapCategory.cls (ρ.precomp (nerveMap k)) := by
  have hS (t) := (S.family.presentable t).choose_spec
  have h₀ : (SectionCategory.map (coneMap S.family.functor (coneVertices k))).obj
      (toSection (const A)) = (SectionCategory.map (coneMap S.family.functor
        (coneVertices k))).obj
          ((restrict (CategoryTheory.Prod.fst FinPointed.{w + 1} _) _).obj a) :=
    congrArg _ (toSection_const a A hA)
  have hV := (hasStrictColimits_of_presentable S.family.isSegalDiagram (fun t ↦ (hS t).2)
    S.family.isMultilinearFamily).comp (CategoryTheory.Prod.sectL FinPointed.{w + 1}
      (SimplexIndex.vertex c))
  have hf (t) : PreservesColimitsOfShapes smallShape.{w, w + 1}
      ((coneMap S.family.functor (coneVertices k)).app (.mk 1, t)) :=
    S.family.isMultilinearFamily.preservesColimitsOfShapes ((coneVertices k).app t)
  have hfκ (t) (x : ((S.member c).obj (.mk 1)) _⦋0⦌) (hx : IsCardinalCompact x κ) :
      IsCardinalCompact (((coneMap S.family.functor (coneVertices k)).app (.mk 1, t)).app _ x) κ :=
    S.preservesCompactObjects.isCardinalCompact_transition ((coneVertices k).app t) x hx
  obtain ⟨P, v, p, g, d, ψ, hp, hvp, hvg, hg, hgκ, hd, hψM, hψ⟩ :=
    exists_span hκ' S.family (k ⋙ cone c) t₀ (V := S.member c) (S.family.isSegalDiagram _) (hS _).2
      (hS _).1 hV (coneMap S.family.functor (coneVertices k)) hf hfκ (m := m) hm' (F := F) hF
      (a := a) (b := b) (φ := φ) h hb (b' := (restrict ((𝟭 _).prod k) _).obj u) (hu.restrict _)
      (eqToHom h₀.symm ≫ transpose ε k α)
  refine S.exists_transformation_of_span ρ hu hε k t₀ hp hm hvp hvg hg hgκ hA hd ψ α
    (hψM.trans ((hα.map (restrict (CategoryTheory.Prod.fst FinPointed.{w + 1} _) _)).trans
      (.of_arrow_eq ?_))) (hψ.trans ⟨h₀.symm, Iso.refl _, Category.comp_id _⟩)
  exact SectionCategory.arrow_restrict_restrict (CategoryTheory.Prod.sectL FinPointed.{w + 1} t₀)
    (CategoryTheory.Prod.fst FinPointed.{w + 1} (SimplexIndex E)) (transpose ε k α)

end UniversalPresentableFamily

end SSet

end
