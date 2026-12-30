/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfInitial
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LiftComparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalBase
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Initial
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying

/-!
# The unit objects of the categories of modules

Let `C` be a symmetric monoidal quasicategory whose tensor product preserves realizations in each
variable. Each commutative algebra `A` is the unit of `Mod_A(C)`. We show that these units give a
section of the family of the symmetric monoidal quasicategories `Mod_A(C)^⊗` over
`CAlg(C) × N(Fin_*)` which sends all edges to coCartesian edges. In other words, the base change
functor along `A ⟶ B` sends `A` to `B`.

## Main definitions

* `SSet.modules.forget`: the forgetful functor on the family of modules.
* `SSet.modules.self`: the section `A ↦ A`.

## Main results

* `SSet.modulesOver.isCoCartesian_map_self_of_symmetricMonoidal`: the case of a fixed algebra.
* `SSet.modules.isCoCartesian_map_self`: the preservation of coCartesian edges along maps of
  algebras.

## References

* J. Lurie, *Higher Algebra*, Section 4.5.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

/-- **All edges of the unit are coCartesian.** The section `n ↦ A(n)` of `Mod_A(C)^⊗` sends all maps
of finite pointed sets to coCartesian edges. -/
theorem modulesOver.isCoCartesian_map_self_of_symmetricMonoidal [SymmetricMonoidal q]
    (A : (commAlgebras q : SSet) _⦋0⦌) (hq : HasFiberwiseRealizations q)
    {m n : (nerve FinPointed.{u}) _⦋0⦌} (f : Edge m n) :
    (f.map (self A)).IsCoCartesian (π A) := by
  have hs' := symmetricMonoidal A hq
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hi' : InnerFibration (π A) := hπ.toInnerFibration
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  have : (algebraFunctors (π A)).Quasicategory := inferInstance
  obtain ⟨I, hI, hIm⟩ := algebraFunctors.exists_isInitialVertex (π A)
  obtain ⟨e⟩ := hI.nonempty_edge (selfAlgebra A hq)
  have he : e.IsEquivalence := by
    refine (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).2 ?_
    rw [hI.isInitialMk.hom_ext (homMk e)
      (hI.isInitialMk.uniqueUpToIso (isInitialVertex_selfAlgebra A hq).isInitialMk).hom]
    infer_instance
  let ψ := e.map (markedFamily.ι (π A) _ _)
  have hψ (k) : (ψ.map (ihomFamily.evalAt (π A) algebraShape k)).IsEquivalence :=
    (he.map _).map _
  have hG : (ihomFamily.mapEdge (π A) algebraShape ((markedFamily.ι (π A) _ _).app _ I)
      f).IsCoCartesian (π A) :=
    (ihomFamily.preservesMarked_iff.1 hIm f (Set.mem_univ _)).of_edge_eq
      (ihomFamily.mapEdge_edge _ _).symm
  have hsq := ihomFamily.homMk_map_evalAt_comp_mapEdge ψ f
  obtain ⟨d, hd⟩ := homMk_surjective (homMk (ihomFamily.mapEdge (π A) algebraShape _ f) ≫
    homMk (ψ.map (ihomFamily.evalAt (π A) algebraShape n)))
  have hdc : d.IsCoCartesian (π A) := hG.of_compStruct ((hψ n).isCoCartesian _)
    ((homMk_comp_homMk_eq_iff _ _ _).1 hd.symm).some
  refine (((hψ m).isCoCartesian (π A)).right_of_compStruct hdc
    ((homMk_comp_homMk_eq_iff _ _ _).1 (hsq.trans hd.symm)).some).of_edge_eq ?_
  refine (ihomFamily.mapEdge_edge _ _).trans ?_
  refine .trans ?_ (congrArg (fun g ↦ g.app (op ⦋1⦌) f.edge) (lift_selfAlgebra_ev A hq))
  exact congrArg (fun z ↦ (ihomFamily.ev (π A) algebraShape).app (op ⦋1⦌) (f.edge, z))
    (const_app_one _ f.edge).symm

namespace modules

variable (q) in
/-- The forgetful functor from the family of the quasicategories `Mod_A(C)^⊗` to `C^⊗`. -/
noncomputable def forget : modules q ⟶ X :=
  toFamily q ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ ((nerveMap linear).app _ modVertex)

@[reassoc (attr := simp)]
lemma ι_forget (A : (commAlgebras q : SSet) _⦋0⦌) :
    modulesOver.ι A ≫ forget q = modulesOver.forgetTensor A := by
  rw [modulesOver.forgetTensor_eq_evalAt, forget, modulesOver.toModuleFamily, Category.assoc]

variable (q) in
@[reassoc]
lemma toFamily_forgetAction_evalMod : toFamily q ≫ forgetAction q ≫ evalMod q = forget q := by
  rw [forget, ← forgetAction_evalAt]

@[reassoc]
lemma toFamily_π : toFamily q ≫ moduleFamily.π q (𝟭 MarkedFinPointed.{u}) = π q ≫ snd _ _ := by
  have h₁ : toAlgebra q ≫ moduleFamily.π q (nullShape ⋙ linear.{u}) = moduleFamily.π q (𝟭 _) :=
    (markedFamily.restr_ι_assoc _ _ (fun _ h ↦ h) _).trans (congrArg _ (ihomFamily.restr_π _ _))
  rw [← h₁, (isPullback q).w_assoc, moduleFamily.algebraFamily_π]

@[reassoc]
lemma forget_comp : forget q ≫ q = π q ≫ snd _ _ := by
  have h₂ : forgetAction q ≫ moduleFamily.π q linear.{u} = moduleFamily.π q (𝟭 _) :=
    (markedFamily.restr_ι_assoc _ _ (fun _ h ↦ h) _).trans (congrArg _ (ihomFamily.restr_π _ _))
  rw [forget, ← forgetAction_evalAt, Category.assoc, Category.assoc, evalMod_comp, h₂,
    toFamily_π]

variable (q) in
private lemma self_aux : moduleFamily.algebraFamilyOf q (𝟭 _) ≫ moduleFamily.toAlgebra q =
    𝟙 _ ≫ moduleFamily.algebraFamily q := by
  rw [Category.id_comp, ← cancel_mono (markedFamily.ι q _ _), Category.assoc,
    markedFamily.restr_ι _ _ fun _ h ↦ h]
  refine ihomFamily.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ihomFamily.restr_π]
    exact (moduleFamily.algebraFamilyOf_π q _).trans (moduleFamily.algebraFamilyOf_π q _).symm
  · rw [moduleFamily.algebraFamilyOf_ev, ← Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc, moduleFamily.algebraFamilyOf_ev]
    rfl

variable (q) in
/-- The section of the family of modules which sends `(A, n)` to `A(n)`. -/
noncomputable def self : (commAlgebras q : SSet) ⊗ nerve FinPointed.{u} ⟶ modules q :=
  (isPullback q).lift (moduleFamily.algebraFamilyOf q (𝟭 _)) (𝟙 _) (self_aux q)

@[reassoc (attr := simp)]
lemma self_π : self q ≫ π q = 𝟙 _ := (isPullback q).lift_snd _ _ _

@[reassoc (attr := simp)]
lemma self_toFamily : self q ≫ toFamily q = moduleFamily.algebraFamilyOf q (𝟭 _) :=
  (isPullback q).lift_fst _ _ _

@[reassoc]
lemma _root_.SSet.modulesOver.self_ι (A : (commAlgebras q : SSet) _⦋0⦌) :
    modulesOver.self A ≫ modulesOver.ι A =
      CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u})) ≫ self q := by
  refine (isPullback q).hom_ext ?_ ?_
  · rw [Category.assoc, modulesOver.self_toModuleFamily, Category.assoc, self_toFamily]
  · rw [Category.assoc, (modulesOver.isPullback_ι A).w, modulesOver.self_π_assoc, Category.assoc,
      self_π, Category.comp_id]

/-- The underlying object of the module `A`. -/
@[reassoc]
lemma self_forget : self q ≫ forget q =
    CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ univAlgebra q := by
  have h₀ := ihomFamily.comp_evalAt (moduleFamily.algebraFamilyOf q (𝟭 MarkedFinPointed.{u}) ≫
    markedFamily.ι q _ _) ((nerveMap linear.{u}).app _ modVertex)
  rw [forget, self_toFamily_assoc, ← Category.assoc]
  refine h₀.trans ?_
  have h : CartesianMonoidalCategory.lift
      (const ((nerveMap linear.{u}).app _ moduleFamily.modVertex)) (𝟙 (nerve FinPointed.{u})) ≫
        moduleShape (𝟭 _) = 𝟙 _ := by
    refine Eq.trans ?_ moduleFamily.lift_modVertex_moduleShape
    rw [show moduleShape linear.{u} = nerveMap linear ▷ _ ≫ moduleShape (𝟭 _) from
      moduleShape_comp linear (𝟭 _), lift_whiskerRight_assoc, const_comp]
  have h₁ := congrArg (snd (commAlgebras q : SSet) (nerve FinPointed.{u}) ≫ ·) h
  have h₂ : CartesianMonoidalCategory.lift (const ((nerveMap linear.{u}).app _ modVertex))
      (𝟙 ((commAlgebras q : SSet) ⊗ nerve FinPointed.{u})) ≫ CartesianMonoidalCategory.lift
        (fst _ _) (snd _ _ ≫ snd _ _) = snd _ _ ≫ CartesianMonoidalCategory.lift
          (const ((nerveMap linear.{u}).app _ moduleFamily.modVertex)) (𝟙 _) := by
    ext1
    · rw [Category.assoc, lift_fst, lift_fst, Category.assoc, lift_fst]
      rfl
    · rw [Category.assoc, lift_snd, lift_snd_assoc, Category.assoc, lift_snd, Category.id_comp,
        Category.comp_id]
  have h₃ := (moduleFamily.algebraFamilyOf_ev q (𝟭 MarkedFinPointed.{u}))
  refine .trans (b := CartesianMonoidalCategory.lift (const ((nerveMap linear.{u}).app _
    modVertex)) (𝟙 _) ≫ nerve MarkedFinPointed.{u} ◁ (moduleFamily.algebraFamilyOf q (𝟭 _) ≫
      markedFamily.ι q _ _) ≫ ihomFamily.ev q _) ?_ ?_
  · rw [lift_whiskerLeft_assoc, Category.id_comp]
  · rw [h₃, ← Category.assoc]
    refine congrArg (· ≫ univAlgebra q) ?_
    ext1
    · rw [Category.assoc, lift_fst, lift_fst, reassoc_of% h₂]
      exact h₁
    · rw [Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp, lift_snd]

/-- **Base change preserves the units.** The section `(A, n) ↦ A(n)` sends the edges given by maps
of algebras to coCartesian edges. -/
theorem isCoCartesian_map_self [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)
    {A B : (commAlgebras q : SSet) _⦋0⦌} (φ : Edge A B) (n : (nerve FinPointed.{u}) _⦋0⦌) :
    ((φ.tensor (Edge.id n)).map (self q)).IsCoCartesian (π q) := by
  have hc : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := hc.toInnerFibration
  have hπ := coCartesianFibration_π hq
  have : (commAlgebras q : SSet).Quasicategory := inferInstance
  have : (modules q).Quasicategory := quasicategory_of_innerFibration (π q)
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective n
  -- The case of a fixed algebra.
  have h₁ (A : (commAlgebras q : SSet) _⦋0⦌) {m n} (f : Edge m n) :
      (((Edge.id A).tensor f).map (self q)).IsCoCartesian (π q) := by
    refine ((Edge.isCoCartesian_iff_map_of_isPullback (modulesOver.isPullback_ι A) _).1
      (modulesOver.isCoCartesian_map_self_of_symmetricMonoidal A hq f)).of_edge_eq ?_
    refine (congrArg (fun g ↦ g.app (op ⦋1⦌) f.edge) (modulesOver.self_ι A)).trans ?_
    exact congrArg (fun z ↦ (self q).app (op ⦋1⦌) (z, f.edge)) (const_app_one A f.edge)
  -- The case `n = 0`.
  have h₂ : ((φ.tensor (Edge.id (FinPointed.mk.{u} 0).vertex)).map (self q)).IsCoCartesian
      (π q) := by
    let n₀ := (FinPointed.mk.{u} 0).vertex
    let S := (φ.tensor (Edge.id n₀)).map (self q)
    have hS : (S.map (π q)).edge = (φ.tensor (Edge.id n₀)).edge :=
      congrArg (fun g ↦ g.app (op ⦋1⦌) (φ.tensor (Edge.id n₀)).edge) (self_π (q := q))
    obtain ⟨y, l, hl, hle⟩ :=
      CoCartesianFibration.exists_isCoCartesian_lift (p := π q) (S.map (π q))
    obtain ⟨g, σ, hσ⟩ := hl.exists_compStruct S hle.symm
    -- The comparison map lies in the fibre over `(B, 0)`.
    have hg : (π q).app _ g.edge = (((Edge.id B).edge, (nerve FinPointed.{u}).σ 0 n₀) :
        ((commAlgebras q : SSet) ⊗ nerve FinPointed.{u} : SSet) _⦋1⦌) := by
      refine (congrArg ((π q).app _) σ.d₀).symm.trans ((δ_naturality_apply _ _ _).trans ?_)
      let Y : SSet.{u} := (commAlgebras q : SSet) ⊗ nerve FinPointed.{u}
      refine (congrArg (Y.δ 0) hσ).trans ?_
      refine (Y.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans ?_
      refine (congrArg (fun z ↦ Y.σ 0 (Y.δ 0 z)) (hle.trans hS)).trans ?_
      exact congrArg (Y.σ 0) (φ.tensor (Edge.id n₀)).tgt_eq
    have hw : yonedaEquiv.symm g.edge ≫ π q = yonedaEquiv.symm ((nerve FinPointed.{u}).σ 0 n₀) ≫
        CartesianMonoidalCategory.lift (const B) (𝟙 (nerve FinPointed.{u})) := by
      refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hg]
      exact congrArg (fun z ↦ (z, (nerve FinPointed.{u}).σ 0 n₀))
        (const_app_one B ((nerve FinPointed.{u}).σ 0 n₀)).symm
    let g' := Edge.mk' (yonedaEquiv ((modulesOver.isPullback_ι B).lift _ _ hw))
    have hg' : (g'.map (modulesOver.ι B)).edge = g.edge := by
      refine (yonedaEquiv_comp _ _).symm.trans ?_
      rw [(modulesOver.isPullback_ι B).lift_fst, Equiv.apply_symm_apply]
    have hge : g.IsEquivalence := by
      have hs := modulesOver.symmetricMonoidal B hq
      have hB : CoCartesianFibration (modulesOver.π B) := hs.toCoCartesianFibration
      refine (Edge.isEquivalence_iff_of_edge_eq hg').1 (Edge.IsEquivalence.map ?_ _)
      refine hs.isSegal.isEquivalence_of_map_eq_id g' ?_
      refine (yonedaEquiv_comp _ _).symm.trans ?_
      rw [(modulesOver.isPullback_ι B).lift_snd, Equiv.apply_symm_apply]
    exact hl.of_compStruct (hge.isCoCartesian _) σ
  let z : Edge (FinPointed.mk.{u} 0).vertex (nerveEquiv.symm n) :=
    nerve.edgeMk ⟨fun _ ↦ 0, rfl⟩
  obtain ⟨d, hd⟩ := homMk_surjective (homMk ((φ.tensor (Edge.id _)).map (self q)) ≫
    homMk (((Edge.id B).tensor z).map (self q)))
  have hdc := h₂.of_compStruct (h₁ B z) ((homMk_comp_homMk_eq_iff _ _ _).1 hd.symm).some
  refine (h₁ A z).right_of_compStruct hdc
    ((homMk_comp_homMk_eq_iff _ _ _).1 (.trans ?_ hd.symm)).some
  exact (homMk_comp_homMk (((Edge.CompStruct.idComp φ).tensor (.compId z)).map (self q))).trans
    (homMk_comp_homMk (((Edge.CompStruct.compId φ).tensor (.idComp z)).map (self q))).symm

end modules

end SSet
