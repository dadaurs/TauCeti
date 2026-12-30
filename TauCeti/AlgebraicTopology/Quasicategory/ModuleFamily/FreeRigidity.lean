/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeExtension
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Op
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RectificationHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.EndofunctorEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UnitLift
import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Equivalence

/-!
# Rigidity of categories of modules, for extensions of the free module functor

Let `G` be a symmetric monoidal endofunctor of `Mod_A(C)` which preserves realizations, with an
equivalence `L : A ⊗ x ≃ G(A ⊗ x)`. Suppose that the composite `A ⊗ A ⟶ G(A ⊗ A) ⟶ G(A) ≃ A` is the
canonical map of algebras. Then `G` is an equivalence.

## Main results

* `SSet.modulesOver.isFiberwiseEquivalence_of_freeExtension`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory LiftCategory moduleFamily

/-- Preservation of realizations is invariant under homotopy. -/
lemma CoCartesianFunctor.PreservesFiberwiseRealizations.of_homotopy {X Y S : SSet.{u}}
    [Y.Quasicategory] {p : X ⟶ S} {q : Y ⟶ S} {F G : CoCartesianFunctor p q}
    (hF : F.PreservesFiberwiseRealizations) (H : Homotopy F.hom G.hom)
    (hH : ∀ x, (H.component x).IsEquivalence) : G.PreservesFiberwiseRealizations :=
  preservesFiberwiseRealizations_iff.2 fun s φ hs hφ ↦
    ((EquivalentFunctors.of_homotopy H hH).comp_left φ).isColimitCocone_iff.1
      (preservesFiberwiseRealizations_iff.1 hF s φ hs hφ)

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]

namespace modulesOver

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) coCartesianFibration_of_symmetricMonoidal₅ :
    CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration

variable (A : (commAlgebras q : SSet) _⦋0⦌) (hq : HasFiberwiseRealizations q)
  (c : UnitalCleavage q) {s : X ⟶ bare A} (hs : s ≫ bareEval A = 𝟙 X)

include hq in
private lemma isCoCartesian_map_self' ⦃m n : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge m n) :
    (e.map (self A)).IsCoCartesian (π A) := by
  have h := isUnit_unitAlgebra A hq e
  rwa [algebraSection_unitAlgebra] at h

private lemma isUniversalArrow_freeUnitHomotopy (x : X _⦋0⦌) :
    IsUniversalArrow (forgetTensor A) (d := (freeFunctor A hq c hs).hom.app _ x)
      ((freeUnitHomotopy A hq c hs).component x) := by
  have key {V : modulesOver A ⟶ X} (hV : V = value A modShape)
      (e : Edge x (V.app _ ((s ≫ (freeTensorAdjunction A c).left).app _ x)))
      (he : e.edge = ((freeUnit c hs).component x).edge) : IsUniversalArrow V e := by
    subst hV
    obtain rfl : e = (freeUnit c hs).component x := Edge.ext he
    exact isUniversalArrow_freeUnit c hq hs x
  exact key (forgetTensor_eq_value A) _
    ((Homotopy.component_edge _ _).trans ((congrArg (fun h ↦ yonedaEquiv
      (CartesianMonoidalCategory.lift (const x) (𝟙 _) ≫ h)) (freeUnitHomotopy_h A hq c hs)).trans
        (Homotopy.component_edge _ _).symm))

private lemma homMk_comp_comp_eq_id {Y : SSet.{u}} {x y z x' y' z' : Y _⦋0⦌}
    {e : Edge x y} {f : Edge y z} {j : Edge x z} {e' : Edge x' y'} {f' : Edge y' z'}
    {g' : Edge z' x'} (h : homMk e ≫ homMk f = homMk j) (he : e.edge = e'.edge)
    (hf : f.edge = f'.edge) (hj : j.edge = (Edge.id x).edge) (hg : g'.edge = (Edge.id x').edge) :
    (homMk e' ≫ homMk f') ≫ homMk g' = 𝟙 _ := by
  obtain rfl : x = x' := by rw [← e.src_eq, he, e'.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  obtain rfl : z = z' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl : z = x := by rw [← j.tgt_eq, hj, (Edge.id x).tgt_eq]
  obtain rfl := Edge.ext he
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hj
  obtain rfl := Edge.ext hg
  rw [h, homMk_id, Category.comp_id]

/-- The triangle identity for free modules `A ⊗ x`. -/
private lemma isIso_push_freeUnitHom_comp [InnerFibration (π A)]
    (ε : of (p := π A) (r := π A) (forgetTensor A ≫ (freeFunctor A hq c hs).hom)
        (by rw [Category.assoc, CoCartesianFunctor.hom_comp, forgetTensor_comp]) ⟶
        of (𝟙 _) (Category.id_comp _))
    (hε : (precomp (forgetTensor A) q (forgetTensor_comp A)).map (freeUnitHom A hq c hs) ≫
        (push (forgetTensor A) (forgetTensor_comp A) (π A)).map ε =
          𝟙 (of (forgetTensor A) (forgetTensor_comp A))) :
    IsIso ((push (freeFunctor A hq c hs).hom (CoCartesianFunctor.hom_comp _) q).map
        (freeUnitHom A hq c hs) ≫
      (precomp (freeFunctor A hq c hs).hom (π A) (CoCartesianFunctor.hom_comp _)).map ε) := by
  have hi : InnerFibration q := inferInstance
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  let F := freeFunctor A hq c hs
  let z : of (p := π A) (r := q) F.hom F.hom_comp ⟶ of F.hom F.hom_comp :=
    (push F.hom F.hom_comp q).map (freeUnitHom A hq c hs) ≫
      (precomp F.hom (π A) F.hom_comp).map ε
  have hz := comp_push_map_zigzag F.hom_comp (forgetTensor_comp A) (freeUnitHom A hq c hs) ε hε
  obtain ⟨Z, hZ, hZz⟩ := exists_homClass_eq z
  change IsIso z
  rw [← hZz]
  refine isIso_homClass Z hZ fun x ↦ ?_
  let η := freeUnitHomotopy A hq c hs
  have h₁ : (push (forgetTensor A) (forgetTensor_comp A) q).map z =
      homClass (a := of (F.hom ≫ forgetTensor A) _) (b := of (F.hom ≫ forgetTensor A) _)
        (Z.postcomp (forgetTensor A)) _ :=
    (congrArg (push (forgetTensor A) (forgetTensor_comp A) q).map hZz).symm.trans
      (push_map_homClass _ _ _ _)
  have h₂ := homMk_component_comp_homMk_component
    ((congrArg (freeUnitHom A hq c hs ≫ ·) h₁).symm.trans hz) x
  have h₂' := (congrArg (fun e ↦ homMk (η.component x) ≫ homMk e)
    (Homotopy.component_postcomp Z (forgetTensor A) x)).symm.trans h₂
  have h₃ : homMk (Z.component x) = 𝟙 _ := by
    refine (isUniversalArrow_freeUnitHomotopy A hq c hs x _).1 ?_
    exact h₂'.trans ((congrArg (homMk (η.component x) ≫ ·)
      (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 (h₃ ▸ inferInstance)

/-- **Rigidity of `Mod_A(C)`**, for extensions of the free module functor. -/
theorem isFiberwiseEquivalence_of_freeExtension [InnerFibration (π A)]
    {G : CoCartesianFunctor (π A) (π A)} (hG : G.PreservesFiberwiseRealizations)
    {L : Homotopy (freeFunctor A hq c hs).hom ((freeFunctor A hq c hs).hom ≫ G.hom)}
    (hL : L.h ≫ π A = fst _ _ ≫ q) (hL' : ∀ x, (L.component x).IsEquivalence)
    {ε : of (p := π A) (r := π A) (forgetTensor A ≫ (freeFunctor A hq c hs).hom)
      (by rw [Category.assoc, CoCartesianFunctor.hom_comp, forgetTensor_comp]) ⟶
        of (𝟙 _) (Category.id_comp _)}
    (hε : (precomp (forgetTensor A) q (forgetTensor_comp A)).map (freeUnitHom A hq c hs) ≫
      (push (forgetTensor A) (forgetTensor_comp A) (π A)).map ε =
        𝟙 (of (forgetTensor A) (forgetTensor_comp A)))
    (θ : of (self A ≫ G.hom) (by rw [Category.assoc, G.hom_comp, self_π]) ⟶
      of (self A) (self_π A))
    (hθ : (precomp (self A) (π A) (self_π A)).map
        ((precomp (forgetTensor A) (π A) (forgetTensor_comp A)).map
          (homClass (a := of (freeFunctor A hq c hs).hom (freeFunctor A hq c hs).hom_comp)
            (b := of ((freeFunctor A hq c hs).hom ≫ G.hom)
              (by rw [Category.assoc, G.hom_comp, CoCartesianFunctor.hom_comp])) L hL) ≫
          (push G.hom G.hom_comp (π A)).map ε) ≫ θ =
      (precomp (self A) (π A) (self_π A)).map ε) :
    G.IsFiberwiseEquivalence := by
  have hi : InnerFibration q := inferInstance
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  have := symmetricMonoidal A hq
  let F := freeFunctor A hq c hs
  -- We may assume that `G` preserves the algebra `A` strictly.
  have hθi : IsIso θ := isIso_of_isUnit θ
    (fun _ _ e ↦ (G.isCoCartesian_map _ (isCoCartesian_map_self' A hq e)).of_edge_eq rfl)
    (isCoCartesian_map_self' A hq)
  obtain ⟨Θ, hΘ, hΘθ⟩ := exists_homClass_eq θ
  have : Mono (self A) := by
    have : IsSplitMono (self A) := ⟨⟨⟨π A, self_π A⟩⟩⟩
    infer_instance
  obtain ⟨G', χ, hG', hχ, hχe, hχs⟩ := G.exists_homotopy_extension (self A) Θ
    (by rw [hΘ, self_π]) (isEquivalence_component_of_isIso (hΘθ ▸ hθi))
  let χ' : of (p := π A) (r := π A) G.hom G.hom_comp ⟶ of G'.hom G'.hom_comp := homClass χ hχ
  have hχi : IsIso χ' :=
    isIso_homClass (a := of G.hom G.hom_comp) (b := of G'.hom G'.hom_comp) χ hχ hχe
  let l : of (p := π A) (r := q) F.hom F.hom_comp ⟶ of (F.hom ≫ G.hom)
    (by rw [Category.assoc, G.hom_comp, F.hom_comp]) := homClass L hL
  have hli : IsIso l := isIso_homClass (a := of F.hom F.hom_comp) (b := of (F.hom ≫ G.hom)
    (by rw [Category.assoc, G.hom_comp, F.hom_comp])) L hL hL'
  let k₀ : of (p := π A) (r := π A) (forgetTensor A ≫ F.hom)
      (by rw [Category.assoc, F.hom_comp, forgetTensor_comp]) ⟶ of G.hom G.hom_comp :=
    (precomp (forgetTensor A) (π A) (forgetTensor_comp A)).map l ≫
      (push G.hom G.hom_comp (π A)).map ε
  obtain ⟨K, hK, hKk⟩ := exists_homClass_eq (k₀ ≫ χ')
  obtain ⟨J, hJ, hJχ⟩ := exists_homClass_eq (inv χ')
  have hJi : IsIso (homClass (a := of G'.hom G'.hom_comp) (b := of G.hom G.hom_comp) J hJ) := by
    rw [hJχ]
    infer_instance
  refine CoCartesianFunctor.IsFiberwiseEquivalence.of_homotopy (F := G') ?_ J hJ
    (isEquivalence_component_of_isIso hJi)
  let h : Homotopy (value A modShape ≫ s ≫ (freeTensorAdjunction A c).left) G'.hom :=
    .mk' K.h (K.h₀.trans (congrArg₂ (· ≫ ·) (forgetTensor_eq_value A) (freeFunctor_hom A hq c hs)))
      K.h₁
  have hhc (M : (modulesOver A) _⦋0⦌) : (h.component M).edge = (K.component M).edge := by
    rw [h.component_edge, Homotopy.mk'_h, K.component_edge]
  let V := forgetTensor A
  have hV : V ≫ q = π A := forgetTensor_comp A
  let η := freeUnitHomotopy A hq c hs
  have hη := freeUnitHomotopy_h_comp A hq c hs
  let o₁ : LiftCategory q q := of (𝟙 X) (Category.id_comp q)
  let o₂ : LiftCategory q q := of (F.hom ≫ V) (by rw [Category.assoc, hV, F.hom_comp])
  let o₃ : LiftCategory (π A) (π A) := of (V ≫ F.hom) (by rw [Category.assoc, F.hom_comp, hV])
  let o₄ : LiftCategory (π A) (π A) := of G'.hom G'.hom_comp
  have hηc (x : X _⦋0⦌) : (η.component x).edge = ((freeUnit c hs).component x).edge :=
    (Homotopy.component_edge _ _).trans ((congrArg (fun h ↦ yonedaEquiv
      (CartesianMonoidalCategory.lift (const x) (𝟙 _) ≫ h)) (freeUnitHomotopy_h A hq c hs)).trans
        (Homotopy.component_edge _ _).symm)
  refine SymmetricMonoidalFunctor.isFiberwiseEquivalence_of_underlying G'
    (isCategoricalEquivalence_fiberMap c hq hs hG'
      (CoCartesianFunctor.preservesFiberwiseRealizations_iff.1 (hG.of_homotopy χ hχe) _) h hK
      (fun t ht ↦ ?_) fun x ↦ ?_)
  · let n : (nerve FinPointed.{u}) _⦋0⦌ := (FinPointed.mk 1).vertex
    have hGo : of (p := π A) (r := 𝟙 _) (self A) (self_π A) =
        of (self A ≫ G'.hom) (by rw [Category.assoc, G'.hom_comp, self_π]) :=
      Subtype.ext hG'.symm
    let P := precomp (self A) (π A) (self_π A)
    let P' := precomp (self A) q (self_π A)
    let κ : of (p := π A) (r := π A) (V ≫ F.hom) (by rw [Category.assoc, F.hom_comp, hV]) ⟶
      of G'.hom G'.hom_comp := homClass K hK
    have h₁ : P.map χ' = θ ≫ eqToHom hGo := by
      refine (precomp_map_homClass (a := of G.hom G.hom_comp) (b := of G'.hom G'.hom_comp)
        (self A) _ χ hχ).trans ?_
      refine (homClass_eq_eqToHom_comp rfl hGo (H' := Θ)
        ((Homotopy.precomp_h _ _).trans hχs) _).trans ((Category.id_comp _).trans ?_)
      exact congrArg (· ≫ eqToHom hGo) hΘθ
    have h₂ : P.map κ = P.map ε ≫ eqToHom hGo :=
      (congrArg P.map hKk).trans ((P.map_comp _ _).trans ((congrArg (P.map k₀ ≫ ·) h₁).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom hGo) hθ))))
    have hGo' : of (p := q) (r := 𝟙 _) (self A ≫ V) (by rw [Category.assoc, hV, self_π]) =
        of ((self A ≫ G'.hom) ≫ V) (by rw [Category.assoc, hV, Category.assoc, G'.hom_comp,
          self_π]) := congrArg (push V hV (𝟙 _)).obj hGo
    have h₃ : P'.map ((precomp V q hV).map (freeUnitHom A hq c hs)) ≫
        (push V hV (𝟙 _)).map (P.map κ) = eqToHom hGo' := by
      refine (congrArg (_ ≫ ·) ((congrArg (push V hV (𝟙 _)).map h₂).trans
        ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
          (push_map_precomp_map V hV (self A) (self_π A) ε) (eqToHom_map _ hGo))))).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom hGo')
        ((P'.map_comp _ _).symm.trans ((congrArg P'.map hε).trans (P'.map_id _)))).trans ?_)
      exact Category.id_comp _
    let R : Homotopy (self A ≫ V) ((self A ≫ G'.hom) ≫ V) :=
      .mk' (fst _ _ ≫ self A ≫ V) (by rw [ι₀_fst_assoc])
        (by rw [ι₁_fst_assoc, hG'])
    have hR : R.h ≫ q = fst _ _ ≫ 𝟙 _ := by
      rw [Homotopy.mk'_h, Category.assoc, Category.assoc, hV, self_π]
    have h₄ : homClass (a := of (self A ≫ V) (by rw [Category.assoc, hV, self_π]))
        (b := of ((self A ≫ G'.hom) ≫ V) (by rw [Category.assoc, hV, Category.assoc, G'.hom_comp,
          self_π])) R hR = eqToHom hGo' :=
      homClass_eq_eqToHom hGo' R hR (Homotopy.mk'_h _ _ _)
    have e₁ := (congrArg P'.map (precomp_map_homClass (a := o₁) (b := o₂) V hV η hη)).trans
      (precomp_map_homClass (a := (precomp V q hV).obj o₁) (b := (precomp V q hV).obj o₂)
        (self A) (self_π A) (η.precomp V) (by
          rw [Homotopy.precomp_h, Category.assoc, hη, whiskerRight_fst_assoc, hV]))
    have e₂ := (congrArg (push V hV (𝟙 _)).map
      (precomp_map_homClass (a := o₃) (b := o₄) (self A) (self_π A) K hK)).trans
        (push_map_homClass (a := P.obj o₃) (b := P.obj o₄) V hV (K.precomp (self A)) (by
          rw [Homotopy.precomp_h, Category.assoc, hK, whiskerRight_fst_assoc, self_π]))
    have h₅ := homMk_component_comp_homMk_component
      ((congrArg₂ (· ≫ ·) e₁ e₂).symm.trans (h₃.trans h₄.symm)) n
    have hVe : ∀ {x y} (e : Edge (X := modulesOver A) x y),
        (e.map V).edge = (e.map (value A modShape)).edge := fun e ↦
      congrArg (fun W : modulesOver A ⟶ X ↦ W.app _ e.edge) (forgetTensor_eq_value A)
    refine homMk_comp_comp_eq_id h₅ ?_ ?_ ?_ ht
    · refine (congrArg Edge.edge ((η.precomp V).component_precomp (self A) n)).trans
        ((congrArg Edge.edge (η.component_precomp V _)).trans ((hηc _).trans ?_))
      exact congrArg (fun W : modulesOver A ⟶ X ↦
        ((freeUnit c hs).component (W.app _ ((self A).app _ n))).edge) (forgetTensor_eq_value A)
    · refine (congrArg Edge.edge ((K.precomp (self A)).component_postcomp V n)).trans
        ((hVe _).trans (congrArg ((value A modShape).app _) ?_))
      exact (congrArg Edge.edge (K.component_precomp (self A) n)).trans (hhc _).symm
    · refine (R.component_edge n).trans ?_
      rw [Homotopy.mk'_h, lift_fst_assoc, const_comp, Edge.id_edge,
        σ_zero_eq_yonedaEquiv_const]
      rfl
  · have h₁ := push_map_comp_precomp_map_transpose F.hom_comp (forgetTensor_comp A)
      (freeUnitHom A hq c hs) ε F.hom_comp G.hom_comp l
    let l' : of (p := π A) (r := q) F.hom F.hom_comp ⟶ of (F.hom ≫ G'.hom)
        (by rw [Category.assoc, G'.hom_comp, F.hom_comp]) :=
      (push F.hom F.hom_comp q).map (freeUnitHom A hq c hs) ≫
        (precomp F.hom (π A) F.hom_comp).map (homClass K hK)
    have hz := isIso_push_freeUnitHom_comp A hq c hs ε hε
    have h₂ : l' = (l ≫ (push G.hom G.hom_comp q).map
        ((push F.hom F.hom_comp q).map (freeUnitHom A hq c hs) ≫
          (precomp F.hom (π A) F.hom_comp).map ε)) ≫
            (precomp F.hom (π A) F.hom_comp).map χ' :=
      (congrArg (_ ≫ ·) ((congrArg (precomp F.hom (π A) F.hom_comp).map hKk).trans
        (Functor.map_comp _ _ _))).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (precomp F.hom (π A) F.hom_comp).map χ') h₁))
    have h₃ : IsIso l' := by
      rw [h₂]
      have := Functor.map_isIso (push G.hom G.hom_comp q) ((push F.hom F.hom_comp q).map
        (freeUnitHom A hq c hs) ≫ (precomp F.hom (π A) F.hom_comp).map ε)
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ hli this)
        (Functor.map_isIso _ χ')
    obtain ⟨M, hM, hMl⟩ := exists_homClass_eq l'
    have e₁ := push_map_homClass (a := o₁) (b := o₂) F.hom F.hom_comp η hη
    have e₂ := precomp_map_homClass (a := o₃) (b := o₄) F.hom F.hom_comp K hK
    have h₄ := homMk_component_comp_homMk_component
      ((congrArg₂ (· ≫ ·) e₁ e₂).symm.trans hMl.symm) x
    have h₅ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
      (isEquivalence_component_of_isIso (hMl ▸ h₃) x)
    refine isIso_homMk_comp_homMk_of_edge_eq ?_ ?_ (h₄ ▸ h₅)
    · refine (congrArg Edge.edge (η.component_postcomp F.hom x)).trans
        ((congrArg (F.hom.app _) (hηc x)).trans ?_)
      exact congrArg (fun W : X ⟶ modulesOver A ↦ W.app _ ((freeUnit c hs).component x).edge)
        (freeFunctor_hom A hq c hs)
    · refine (congrArg Edge.edge (K.component_precomp F.hom x)).trans ((hhc _).symm.trans ?_)
      exact congrArg (fun W : X ⟶ modulesOver A ↦ (h.component (W.app _ x)).edge)
        (freeFunctor_hom A hq c hs)

end modulesOver

end SSet
