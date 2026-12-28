/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.RegularEpi
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Small simplicial sets are presentable

Let `κ` be an uncountable regular cardinal. A simplicial set has fewer than `κ` nondegenerate
simplices if and only if it has fewer than `κ` simplices. In this case it is a `κ`-presentable
object of the category of simplicial sets.

## Main results

* `SSet.hasCardinalLT_N_iff`: the comparison of the two conditions.
* `SSet.isCardinalPresentable_of_hasCardinalLT`, `SSet.isCardinalPresentable_iff`: the
  `κ`-presentable simplicial sets are the `κ`-small ones.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe w u v

namespace SSet

variable {κ : Cardinal.{w}}

private lemma hasCardinalLT_nat (hκ : Cardinal.aleph0 < κ) : HasCardinalLT ℕ κ := by
  rw [HasCardinalLT, Cardinal.mk_nat, Cardinal.lift_aleph0, ← Cardinal.lift_aleph0.{0, w},
    Cardinal.lift_lt]
  exact hκ

/-- For an uncountable regular cardinal `κ`, a simplicial set has fewer than `κ` nondegenerate
simplices if and only if it has fewer than `κ` simplices. -/
theorem hasCardinalLT_N_iff [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (X : SSet.{u}) :
    HasCardinalLT X.N κ ↔ HasCardinalLT (Σ n : ℕ, X _⦋n⦌) κ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_injective (fun x ↦ ⟨x.dim, x.simplex⟩) fun x y hxy ↦ ?_⟩
  · refine (hasCardinalLT_sigma (fun x : X.N ↦ Σ n : ℕ, (Δ[x.dim] : SSet.{u}) _⦋n⦌) κ h fun x ↦
      hasCardinalLT_sigma _ κ (hasCardinalLT_nat hκ) fun n ↦
        hasCardinalLT_of_finite _ κ hκ.le).of_surjective
      (fun x ↦ ⟨x.2.1, (yonedaEquiv.symm x.1.simplex).app _ x.2.2⟩) fun ⟨n, x⟩ ↦ ?_
    obtain ⟨m, σ, _, y, rfl⟩ := X.exists_nonDegenerate x
    exact ⟨⟨N.mk y.val y.property, n, stdSimplex.objEquiv.symm σ⟩, rfl⟩
  · obtain ⟨n, x, rfl⟩ := x.mk_surjective
    obtain ⟨m, y, rfl⟩ := y.mk_surjective
    obtain rfl : n = m := congrArg Sigma.fst hxy
    obtain rfl : x = y := Subtype.ext (eq_of_heq (Sigma.mk.inj hxy).2)
    rfl

/-- A universe lift of a simplicial set has fewer than `κ` nondegenerate simplices if and only if
the simplicial set does. -/
theorem hasCardinalLT_N_uliftFunctor_iff [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (X : SSet.{u}) : HasCardinalLT (uliftFunctor.{v}.obj X).N κ ↔ HasCardinalLT X.N κ := by
  rw [hasCardinalLT_N_iff hκ, hasCardinalLT_N_iff hκ]
  exact hasCardinalLT_iff_of_equiv (Equiv.sigmaCongrRight fun n ↦ Equiv.ulift) κ

private lemma exists_epi_of_hasCardinalLT {κ : Cardinal.{u}} [Fact κ.IsRegular] (X : SSet.{u})
    (hX : HasCardinalLT X.N κ) :
    ∃ (Y : SSet.{u}) (_ : HasCardinalLT Y.N κ) (_ : IsCardinalPresentable Y κ) (p : Y ⟶ X),
      Epi p := by
  have hκ : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  have hκ' : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  have (x : X.N) : IsCardinalPresentable (Δ[x.dim] : SSet.{u}) κ :=
    isCardinalPresentable_of_le _ hκ
  refine ⟨∐ fun x : X.N ↦ Δ[x.dim], ?_, ?_, Sigma.desc fun x ↦ yonedaEquiv.symm x.simplex, ?_⟩
  · refine hasCardinalLT_N_of_jointly_surjective hX (X := fun x ↦ Δ[x.dim])
      (fun x ↦ hasCardinalLT_of_finite _ κ hκ) (fun x ↦ Sigma.ι (fun x : X.N ↦ Δ[x.dim]) x)
      fun n y ↦ ?_
    have h : y ∈ (Subcomplex.range (𝟙 (∐ fun x : X.N ↦ Δ[x.dim]))).obj (op ⦋n⦌) := by simp
    rw [range_eq_iSup_sigma_ι] at h
    simpa using h
  · have (x : Discrete X.N) :
        IsCardinalPresentable ((Discrete.functor fun x : X.N ↦ (Δ[x.dim] : SSet.{u})).obj x) κ :=
      this x.as
    exact isCardinalPresentable_of_isColimit' _ (coproductIsCoproduct _) κ
      ((hasCardinalLT_iff_of_equiv (Arrow.discreteEquiv _) κ).2 hX)
  · simp only [← Subcomplex.range_eq_top_iff, range_eq_iSup_sigma_ι,
      colimit.ι_desc, Cofan.mk_ι_app, ← N.iSup_subcomplex_eq_top,
      Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]

/-- **Small simplicial sets are presentable.** Let `κ` be an uncountable regular cardinal. A
simplicial set with fewer than `κ` nondegenerate simplices is a `κ`-presentable object. -/
theorem isCardinalPresentable_of_hasCardinalLT {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (X : SSet.{u}) (hX : HasCardinalLT X.N κ) :
    IsCardinalPresentable X κ := by
  obtain ⟨Y, hY, _, p, _⟩ := exists_epi_of_hasCardinalLT X hX
  have hZ : HasCardinalLT (pullback p p).N κ := by
    rw [hasCardinalLT_N_iff hκ] at hY ⊢
    refine (hasCardinalLT_prod hκ.le hY hY).of_injective
      (fun x ↦ (⟨x.1, (pullback.fst p p).app _ x.2⟩, ⟨x.1, (pullback.snd p p).app _ x.2⟩)) ?_
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    obtain rfl : n = m := congrArg (fun z ↦ z.1.1) h
    have h₁ := eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2
    have h₂ := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2
    refine congrArg (Sigma.mk n) (yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_))
    · exact yonedaEquiv.injective (by simpa [yonedaEquiv_comp] using h₁)
    · exact yonedaEquiv.injective (by simpa [yonedaEquiv_comp] using h₂)
  obtain ⟨Z, _, _, q, _⟩ := exists_epi_of_hasCardinalLT (pullback p p) hZ
  have := IsRegularEpiCategory.regularEpiOfEpi p
  apply +allowSynthFailures isCardinalPresentable_of_isColimit' _
      (isCoequalizerEpiComp ((EffectiveEpi.getStruct p).isColimitCoforkOfIsPullback
        (IsPullback.of_hasPullback p p)) q) _
  · exact hasCardinalLT_of_finite _ _ hκ.le
  · rintro (_ | _) <;> dsimp <;> infer_instance

/-- The right adjoint of the evaluation of simplicial sets commutes with `κ`-filtered colimits. -/
private lemma isCardinalAccessible_evaluationRightAdjoint {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (n : SimplexCategoryᵒᵖ) :
    (evaluationRightAdjoint (Type w) n).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    refine preservesColimitsOfShape_of_evaluation _ _ fun m ↦ ?_
    have : IsCardinalPresentable (ULift.{w} (m ⟶ n)) κ :=
      have : Finite (ULift.{w} (m ⟶ n)) := .of_equiv (n.unop ⟶ m.unop)
        ((opEquiv m n).symm.trans Equiv.ulift.symm)
      (hasCardinalLT_of_finite _ _ (Fact.out : κ.IsRegular).aleph0_le).isCardinalPresentable
    have := preservesColimitsOfShape_of_isCardinalPresentable (ULift.{w} (m ⟶ n)) κ J
    let α : evaluationRightAdjoint (Type w) n ⋙ (evaluation _ _).obj m ⟶
        coyoneda.obj (op (ULift.{w} (m ⟶ n))) :=
      { app E := TypeCat.ofHom fun x ↦ TypeCat.ofHom fun i ↦ Pi.π (fun _ : (m ⟶ n) ↦ E) i.down x
        naturality E E' f := by
          refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
          refine ConcreteCategory.hom_ext (X := ULift.{w} (m ⟶ n)) (Y := E') _ _ fun i ↦ ?_
          exact ConcreteCategory.congr_hom (limit.lift_π (Fan.mk _
            (fun g : m ⟶ n ↦ Pi.π (fun _ : (m ⟶ n) ↦ E) g ≫ f)) ⟨i.down⟩) x }
    have (E : Type w) : IsIso (α.app E) := by
      rw [isIso_iff_bijective]
      let e := (Types.productIso.{0, w} fun _ : (m ⟶ n) ↦ E).toEquiv
      refine ⟨fun x y h ↦ e.injective (funext fun i ↦ ?_), fun f ↦ ⟨e.symm fun i ↦ f.hom ⟨i⟩, ?_⟩⟩
      · have h' := ConcreteCategory.congr_hom h ⟨i⟩
        exact h'
      · refine ConcreteCategory.hom_ext _ _ fun i ↦ ?_
        exact congrFun (e.apply_symm_apply fun i ↦ f.hom ⟨i⟩) i.down
    have := NatIso.isIso_of_isIso_app α
    exact preservesColimitsOfShape_of_natIso (asIso α).symm
/-- For an uncountable regular cardinal `κ`, a simplicial set is a `κ`-presentable object if and
only if it has fewer than `κ` nondegenerate simplices. -/
theorem isCardinalPresentable_iff {κ : Cardinal.{w}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (X : SSet.{w}) : IsCardinalPresentable X κ ↔ HasCardinalLT X.N κ := by
  refine ⟨fun _ ↦ ?_, isCardinalPresentable_of_hasCardinalLT hκ X⟩
  rw [hasCardinalLT_N_iff hκ]
  refine hasCardinalLT_sigma _ κ (hasCardinalLT_nat hκ) fun n ↦ ?_
  rw [← CategoryTheory.Types.isCardinalPresentable_iff]
  have := isCardinalAccessible_evaluationRightAdjoint (κ := κ) (op ⦋n⦌)
  exact (evaluationAdjunctionLeft (Type w) (op ⦋n⦌)).isCardinalPresentable_leftAdjoint_obj κ X

/-- The product with a standard simplex of a `κ`-small simplicial set is `κ`-small. -/
lemma hasCardinalLT_N_tensor_stdSimplex [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    {X : SSet.{u}} (hX : HasCardinalLT X.N κ) (n : ℕ) :
    HasCardinalLT (X ⊗ Δ[n] : SSet.{u}).N κ := by
  have hn : HasCardinalLT (Δ[n] : SSet.{u}).N κ := hasCardinalLT_of_finite _ κ hκ.le
  rw [hasCardinalLT_N_iff hκ] at hX hn ⊢
  refine (hasCardinalLT_prod hκ.le hX hn).of_injective
    (fun x : Σ m : ℕ, (X ⊗ Δ[n] : SSet.{u}) _⦋m⦌ ↦
      ((⟨x.1, x.2.1⟩, ⟨x.1, x.2.2⟩) : (Σ m : ℕ, X _⦋m⦌) × Σ m : ℕ, (Δ[n] : SSet.{u}) _⦋m⦌)) ?_
  rintro ⟨m, x, y⟩ ⟨m', x', y'⟩ h
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
  obtain ⟨⟨rfl, h₁⟩, -, h₂⟩ := h
  rw [eq_of_heq h₁, eq_of_heq h₂]

end SSet
