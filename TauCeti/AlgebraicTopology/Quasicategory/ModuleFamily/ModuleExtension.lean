/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FunctorialityOver
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UnitModules
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeBarrBeck
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.BaseChangeTransport
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardMap
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RealizationBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.FunctorFamily
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeFunctoriality
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfSection
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Symmetric monoidal functors out of categories of modules

Let `T : C ⟶ D` be a symmetric monoidal functor which preserves realizations, let `A` be a
commutative algebra in `C`, and let `φ : T A ⟶ u` be a map to a unit algebra of `D`. The composite
of `Mod_A(C) ⟶ Mod_{T A}(D)`, of base change along `φ` and of the equivalence `Mod_u(D) ≃ D` is a
symmetric monoidal functor `G : Mod_A(C) ⟶ D`. It comes with a natural transformation `T M ⟶ G M`
of functors of `M` in `Mod_A(C)`, which is `φ` for `M = A`, and which induces equivalences
`T c ≃ G (A ⊗ c)`. In particular, `G` is a functor under `C`. It preserves realizations.

## Main results

* `SSet.CoCartesianFunctor.exists_moduleExtension`

## References

* J. Lurie, *Higher Algebra*, Section 4.8.5.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet.CoCartesianFunctor

open HomotopyCategory moduleFamily
open modulesOver (bare bareEval bareι)

variable {X X' : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {q' : X' ⟶ nerve FinPointed.{u}}
  [SymmetricMonoidal q] [SymmetricMonoidal q']

attribute [local instance high] modulesOver.coCartesianFibration

/-- **Symmetric monoidal functors out of `Mod_A(C)`.** -/
theorem exists_moduleExtension {T : CoCartesianFunctor q q'}
    (hT : T.PreservesFiberwiseRealizations) (hq : HasFiberwiseRealizations q)
    (hq' : HasFiberwiseRealizations q') (A : (commAlgebras q : SSet) _⦋0⦌)
    {u : (commAlgebras q' : SSet) _⦋0⦌} (hu : modulesOver.IsUnit u)
    (φ : Edge (T.mapAlgebras.app _ A) u) :
    ∃ (G : CoCartesianFunctor (modulesOver.π A) q')
      (H : Homotopy (modulesOver.forgetTensor A ≫ T.hom) G.hom),
      G.PreservesFiberwiseRealizations ∧
      H.h ≫ q' = fst _ _ ≫ modulesOver.π A ∧
      modulesOver.self A ▷ _ ≫ H.h =
        CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ yonedaEquiv.symm φ.edge) ≫
          univAlgebra q' ∧
      ∀ (c : UnitalCleavage q) (x : (bare A) _⦋0⦌)
        (η : Edge ((bareEval A).app _ x) ((modulesOver.forgetTensor A).app _
          ((modulesOver.freeTensorAdjunction A c).left.app _ x))),
        η.edge = (bareEval A).app _
          ((modulesOver.freeTensorAdjunction A c).unit.component x).edge →
        IsIso (homMk (η.map T.hom) ≫ homMk (H.component _)) := by
  have hc : CoCartesianFibration q' := SymmetricMonoidal.toCoCartesianFibration
  have := hc.toInnerFibration
  have hπ := modules.coCartesianFibration_π hq'
  have : (commAlgebras q' : SSet).Quasicategory := inferInstance
  let B := T.mapAlgebras.app _ A
  let J : Homotopy (CartesianMonoidalCategory.lift (const B) (𝟙 (nerve FinPointed.{u})))
      (CartesianMonoidalCategory.lift (const u) (𝟙 (nerve FinPointed.{u}))) :=
    .mk' (CartesianMonoidalCategory.lift (snd _ _ ≫ yonedaEquiv.symm φ.edge) (fst _ _))
      (by
        rw [comp_lift, Edge.ι₀_snd_yonedaEquiv_symm_edge φ, ι₀_fst])
      (by
        rw [comp_lift, Edge.ι₁_snd_yonedaEquiv_symm_edge φ, ι₁_fst])
  have hm : Mono (modulesOver.self B) := by
    have : IsSplitMono (modulesOver.self B) := ⟨⟨⟨modulesOver.π B, modulesOver.self_π B⟩⟩⟩
    infer_instance
  let H₀ : Homotopy (modulesOver.self B ≫ modulesOver.ι B) (modulesOver.self u ≫ modulesOver.ι u) :=
    .mk' (J.h ≫ modules.self q') (by rw [← Category.assoc, J.h₀, modulesOver.self_ι])
      (by rw [← Category.assoc, J.h₁, modulesOver.self_ι])
  obtain ⟨F, H, -, hFH, hHp, hHc⟩ := CoCartesianFibration.exists_transport_baseChange
    J (modulesOver.isPullback_ι B) (modulesOver.isPullback_ι u) (modulesOver.self B)
    (modulesOver.self u) (by rw [modulesOver.self_π, modulesOver.self_π]) H₀ (by
      rw [modulesOver.self_π, id_whiskerRight, Category.id_comp, Homotopy.mk'_h, Category.assoc,
        modules.self_π, Category.comp_id]) (fun n ↦ by
      refine (modules.isCoCartesian_map_self hq' φ n).of_edge_eq ?_
      rw [H₀.component_edge, Homotopy.mk'_h, ← Category.assoc, yonedaEquiv_comp, Homotopy.mk'_h,
        comp_lift, lift_snd_assoc, lift_fst, Category.id_comp]
      refine congrArg ((modules.self q').app _) (Prod.ext ?_ ?_)
      · exact (yonedaEquiv.apply_symm_apply _).symm
      · exact (σ_zero_eq_yonedaEquiv_const n))
  let P := T.mapModulesOver A hT hq hq'
  let G := P.comp (F.comp (modulesOver.forgetUnit u hu hq'))
  have hPf : P.hom ≫ modulesOver.ι B ≫ modules.forget q' = modulesOver.forgetTensor A ≫ T.hom := by
    rw [modules.ι_forget]
    exact T.mapModulesOverHom_forgetTensor A
  let Λ : Homotopy (modulesOver.forgetTensor A ≫ T.hom) G.hom :=
    .mk' (P.hom ▷ _ ≫ H.h ≫ modules.forget q')
      (by rw [ι₀_comp_assoc, H.h₀_assoc, hPf])
      (by
        rw [ι₁_comp_assoc, H.h₁_assoc, Category.assoc, modules.ι_forget]
        exact (congrArg (P.hom ≫ ·) (comp_hom F (modulesOver.forgetUnit u hu hq')).symm).trans
          (comp_hom P _).symm)
  refine ⟨G, Λ, preservesFiberwiseRealizations_iff.2 fun n ψ hn hψ ↦ ?_, ?_, ?_, fun c x η hη ↦ ?_⟩
  · have hr : HasFiberwiseRealizations (modules.π q') :=
      .of_isPullback (modules.isPullback q') (markedFamily.hasFiberwiseColimits_restr hq' _ _ _)
    have h₁ := preservesFiberwiseRealizations_iff.1
      (preservesFiberwiseRealizations_mapModulesOver (A := A) hT hq hq') n ψ hn hψ
    have h₂ := hr.isColimitCocone_comp_of_transport (modulesOver.isPullback_ι B)
      (modulesOver.isPullback_ι u) F.hom_comp hHp hHc (z := n)
      (by rw [Category.assoc, hom_comp, hn]) h₁
    have h₃ := modulesOver.isColimitCocone_comp_forgetTensor u hq' (n := n)
      (by rw [Category.assoc, Category.assoc, hom_comp, hom_comp, hn]) h₂
    refine (congrArg IsColimitCocone ?_).mp h₃
    rw [comp_hom, comp_hom, Category.assoc, Category.assoc]
    rfl
  · rw [Homotopy.mk'_h, Category.assoc, Category.assoc, modules.forget_comp, reassoc_of% hHp,
      Homotopy.mk'_h, lift_snd, ← comp_whiskerRight_assoc, whiskerRight_fst, P.hom_comp]
  · rw [Homotopy.mk'_h, ← comp_whiskerRight_assoc]
    refine (congrArg (· ▷ _ ≫ H.h ≫ modules.forget q') (T.self_mapModulesOverHom A)).trans ?_
    rw [reassoc_of% hFH, Homotopy.mk'_h, Category.assoc, modules.self_forget, Homotopy.mk'_h,
      comp_lift_assoc, lift_snd, lift_fst]
  · have ht : CoCartesianFibration (toAlgebra q') := coCartesianFibration_toAlgebra hq'
    obtain ⟨c'⟩ := CoCartesianFibration.nonempty_unitalCleavage q'
    have : X'.Quasicategory := quasicategory_of_innerFibration q'
    have hi₁ : InnerFibration (moduleFamily.π q' (𝟭 MarkedFinPointed.{u})) :=
      markedFamily.innerFibration_ι_π q' _ _
    have hi₂ : InnerFibration (moduleFamily.π q' linear.{u}) :=
      markedFamily.innerFibration_ι_π q' _ _
    have := quasicategory_of_innerFibration (moduleFamily.π q' (𝟭 MarkedFinPointed.{u}))
    have := quasicategory_of_innerFibration (moduleFamily.π q' linear.{u})
    let L := freeAdjunction c'
    let M := (modulesOver.freeTensorAdjunction A c).left.app _ x
    let y := (T.mapModuleFamily linear).app _ ((bareι A).app _ x)
    let M₁ := (T.mapModuleFamily (𝟭 _)).app _ ((freeAdjunction c).left.app _ ((bareι A).app _ x))
    -- The image of the free module and its generators.
    have hR : (freeAdjunction c).right ≫ T.mapModuleFamily linear =
        T.mapModuleFamily (𝟭 _) ≫ L.right := by
      rw [freeAdjunction_right, freeAdjunction_right]
      exact (T.mapMarkedFamily_restr (nerveMap linear.{u}) (moduleShape_comp linear (𝟭 _))
        fun _ h ↦ h).symm
    let v := (freeAdjunction c).unit.component ((bareι A).app _ x)
    let η₁ : Edge y (L.right.app _ M₁) :=
      .mk ((T.mapModuleFamily linear).app _ v.edge) (v.map (T.mapModuleFamily linear)).src_eq
        ((v.map (T.mapModuleFamily linear)).tgt_eq.trans (congrArg (fun f ↦ f.app (op ⦋0⦌)
          ((freeAdjunction c).left.app _ ((bareι A).app _ x))) hR))
    obtain ⟨b, hb⟩ := homMk_surjective (homMk (η₁.map L.left) ≫ homMk (L.counit.component M₁))
    have hbe := T.isEquivalence_adjunct_mapModuleFamily c c' _ η₁ rfl b hb
    -- Base change along `φ`.
    let N := F.hom.app _ (P.hom.app _ M)
    let e := H.component (P.hom.app _ M)
    have hM : (modules.toFamily q').app _ ((modulesOver.ι B).app _ (P.hom.app _ M)) = M₁ :=
      (congrArg (fun f ↦ f.app (op ⦋0⦌) M) (T.mapModulesOverHom_toModuleFamily A)).trans
        (congrArg (fun f ↦ (T.mapModuleFamily (𝟭 _)).app (op ⦋0⦌) (f.app _ x))
          (modulesOver.freeTensorAdjunction_left_toModuleFamily A c))
    let h : Edge M₁ ((modulesOver.toModuleFamily u).app _ N) :=
      .mk ((modules.toFamily q').app _ e.edge) ((e.map (modules.toFamily q')).src_eq.trans hM)
        (e.map (modules.toFamily q')).tgt_eq
    have hπh : (h.map (moduleFamily.π q' (𝟭 MarkedFinPointed.{u}))).IsEquivalence := by
      refine (H.isEquivalence_map_component (g := modules.π q' ≫ snd _ _)
        (g' := modulesOver.π B) ?_ (P.hom.app _ M)).of_edge_eq ?_
      · rw [reassoc_of% hHp, Homotopy.mk'_h, lift_snd, whiskerRight_fst]
      · exact (congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) (modules.toFamily_π (q := q'))).symm
    obtain ⟨r, hr⟩ := homMk_surjective (homMk η₁ ≫ homMk (h.map L.right))
    have hre := isEquivalence_map_evalMod_of_free c' η₁ b hb hbe h
      (((Edge.isCoCartesian_iff_map_of_isPullback (modules.isPullback q') e).1
        (hHc _)).of_edge_eq rfl) hπh (fun G' hG' ↦
          modulesOver.isCoCartesian_evalHom_insertUnit_of_isUnit hu G' ((modulesOver.π u).app _ N)
            (hG'.trans (congrArg (fun f ↦ f.app (op ⦋0⦌) N) (modulesOver.isPullback u).w))) r hr
    have hre' : IsIso (homMk (η₁.map (evalMod q')) ≫ homMk ((h.map L.right).map (evalMod q'))) := by
      have h' : homMk (r.map (evalMod q')) = homMk (η₁.map (evalMod q')) ≫
          homMk ((h.map L.right).map (evalMod q')) :=
        (congrArg (mapHomotopyCategory (evalMod q')).map hr).trans (Functor.map_comp _ _ _)
      exact h' ▸ (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hre
    refine isIso_homMk_comp_homMk_of_edge_eq ?_ ?_ hre'
    · refine (congrArg (fun f ↦ f.app (op ⦋1⦌) v.edge) (T.mapMarkedFamily_evalAt _)).trans ?_
      refine congrArg (T.hom.app _) (.trans ?_ hη.symm)
      refine (congrArg ((evalMod q).app _)
        (modulesOver.bareι_unit_component_edge A c x).symm).trans ?_
      rw [modulesOver.bareEval_def]
      rfl
    · refine .trans ?_ (Λ.component_edge M).symm
      have h₁ : lift (const M) (𝟙 Δ[1]) ≫ Λ.h =
          (lift (const (P.hom.app _ M)) (𝟙 Δ[1]) ≫ H.h) ≫ modules.forget q' := by
        rw [Homotopy.mk'_h, lift_whiskerRight_assoc, const_comp, Category.assoc]
      rw [h₁, yonedaEquiv_comp, ← H.component_edge]
      have h₂ : modules.toFamily q' ≫ L.right ≫ evalMod q' = modules.forget q' := by
        rw [freeAdjunction_right, modules.toFamily_forgetAction_evalMod]
      exact congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) h₂

end SSet.CoCartesianFunctor
