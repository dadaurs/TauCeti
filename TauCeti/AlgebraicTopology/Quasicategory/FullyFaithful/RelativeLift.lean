/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Categorical equivalences and lifts relative to a boundary

Let `f : X ⟶ Y` be a map of quasicategories and `i : K ⟶ L` a monomorphism. Suppose that every
square with sides `a : K ⟶ X` and `b : L ⟶ Y` has a filler `l : L ⟶ X` with `i ≫ l = a` and with
`l ≫ f` equivalent to `b` relative to `K`. Then the path fibration of `f` has the right lifting
property with respect to `i`. If this holds for the boundary inclusions `∂Δ[n] ⟶ Δ[n]`, then `f` is
a categorical equivalence.

## Main results

* `SSet.hasLiftingProperty_pathTarget`.
* `SSet.QCat.isCategoricalEquivalence_of_exists_relative_lift`.

## References

* J. Lurie, *Kerodon*, Sections 4.5.2 and 4.6.2.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Simplicial Opposite

universe u

namespace SSet

/-- **Lifts relative to a monomorphism.** The path fibration of `f : X ⟶ Y` has the right lifting
property with respect to a monomorphism `i : K ⟶ L` if every square from `i` to `f` has a filler
that commutes strictly on `K` and up to an equivalence relative to `K` on `L`. -/
theorem hasLiftingProperty_pathTarget {X Y K L : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (i : K ⟶ L) [Mono i]
    (H : ∀ (a : K ⟶ X) (b : L ⟶ Y), a ≫ f = i ≫ b →
      ∃ (l : L ⟶ X) (e : Edge ((ihomObj₀Equiv L Y).symm (l ≫ f)) ((ihomObj₀Equiv L Y).symm b)),
        e.IsEquivalence ∧ i ≫ l = a ∧
        ((pre i).app Y).app _ e.edge = ((ihom K).obj Y).σ 0 ((ihomObj₀Equiv K Y).symm (a ≫ f))) :
    HasLiftingProperty i (pathTarget f) := by
  refine ⟨fun {t b} sq ↦ ?_⟩
  let a : K ⟶ X := t ≫ pullback.fst _ _
  let u : K ⟶ (isom Y : SSet.{u}) := t ≫ pullback.snd _ _
  have hu₀ : (u ≫ (isom Y).ι) ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) Y = a ≫ f := by
    simp only [u, a, Category.assoc, pullback.condition]
  have hu₁ : (u ≫ (isom Y).ι) ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) Y = i ≫ b := by
    rw [← sq.w]
    simp only [u, Category.assoc]
  -- The equivalence on `K`, as an edge of `Fun(K, Y)`.
  let ε : Δ[1] ⟶ (ihom K).obj Y := (ihomSwapEquiv K Δ[1] Y).symm (u ≫ (isom Y).ι)
  have hε (j : Fin 2) : ε.app _ (stdSimplex.obj₀Equiv.symm j) = (ihomObj₀Equiv K Y).symm
      ((u ≫ (isom Y).ι) ≫ evalAt (stdSimplex.obj₀Equiv.symm j) Y) := by
    rw [Equiv.eq_symm_apply, ← ihomSwapEquiv_evalAt, Equiv.apply_symm_apply]
  let E : Edge ((ihomObj₀Equiv K Y).symm (a ≫ f))
      (((pre i).app Y).app _ ((ihomObj₀Equiv L Y).symm b)) :=
    Edge.mk (yonedaEquiv ε)
      (by
        rw [← hu₀, ← hε, ← (Edge.mk' (yonedaEquiv ε)).yonedaEquiv_symm_edge_app_zero,
          Edge.mk'_edge, Equiv.symm_apply_apply])
      (by
        rw [pre_app_app_ihomObj₀Equiv_symm, ← hu₁, ← hε,
          ← (Edge.mk' (yonedaEquiv ε)).yonedaEquiv_symm_edge_app_one,
          Edge.mk'_edge, Equiv.symm_apply_apply])
  have hE : E.IsEquivalence := by
    refine (Edge.isEquivalence_mk'_edge_iff E).1 ((range_ihomSwapEquiv_le_isom_iff ε).1 ?_)
    rw [Equiv.apply_symm_apply]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
  -- Transport `b` along the equivalence on `K`, and lift the resulting strict square.
  obtain ⟨y, e₁, he₁, hE₁⟩ := CategoricalFibration.exists_isEquivalence_lift_target
    ((pre i).app Y) _ E hE
  obtain ⟨b', rfl⟩ := (ihomObj₀Equiv L Y).symm.surjective y
  have hb₀ : ((ihom K).obj Y).δ 1 E.edge = ((pre i).app Y).app _ ((ihomObj₀Equiv L Y).symm b') := by
    rw [← hE₁]
    exact (δ_naturality_apply ((pre i).app Y) 1 _).symm.trans (congrArg _ e₁.src_eq)
  have hb' : a ≫ f = i ≫ b' := (ihomObj₀Equiv K Y).symm.injective
    (E.src_eq.symm.trans (hb₀.trans (pre_app_app_ihomObj₀Equiv_symm i b')))
  obtain ⟨l, e₀, he₀, hl, he₀'⟩ := H a b' hb'
  obtain ⟨e, c, hc⟩ := InnerFibration.exists_compStruct ((pre i).app Y)
    (Edge.CompStruct.idComp E).simplex e₀ e₁
    ((Edge.CompStruct.idComp E).d₂.trans ((Edge.id_edge _).trans he₀'.symm))
    ((Edge.CompStruct.idComp E).d₀.trans hE₁.symm)
  have he : e.IsEquivalence := c.isEquivalence₀₂ he₀ he₁
  have he' : ((pre i).app Y).app _ e.edge = yonedaEquiv ε := by
    rw [← c.d₁, δ_naturality_apply, hc, (Edge.CompStruct.idComp E).d₁]
    rfl
  let η : Δ[1] ⟶ (ihom L).obj Y := yonedaEquiv.symm e.edge
  have hη : Subcomplex.range (ihomSwapEquiv L Δ[1] Y η) ≤ isom Y := by
    rw [range_ihomSwapEquiv_le_isom_iff, Equiv.apply_symm_apply]
    exact (Edge.isEquivalence_mk'_edge_iff e).2 he
  let v : L ⟶ (isom Y : SSet.{u}) := Subcomplex.lift _ hη
  have hv₀ : v ≫ isomSource Y = l ≫ f := by
    rw [← Category.assoc, Subcomplex.lift_ι, ihomSwapEquiv_evalAt,
      e.yonedaEquiv_symm_edge_app_zero, Equiv.apply_symm_apply]
  have hv₁ : v ≫ isomTarget Y = b := by
    rw [← Category.assoc, Subcomplex.lift_ι, ihomSwapEquiv_evalAt,
      e.yonedaEquiv_symm_edge_app_one, Equiv.apply_symm_apply]
  have hiv : i ≫ v = u := by
    rw [← cancel_mono (isom Y).ι, Category.assoc, Subcomplex.lift_ι]
    refine (ihomSwapEquiv_comp_pre_app _ _).symm.trans ?_
    rw [← Equiv.eq_symm_apply]
    exact yonedaEquiv.injective 
      ((yonedaEquiv_comp _ _).trans (by rw [Equiv.apply_symm_apply, he']))
  exact ⟨⟨{
    l := pullback.lift l v hv₀.symm
    fac_left := pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hl])
      (by rw [Category.assoc, pullback.lift_snd, hiv])
    fac_right := by rw [← Category.assoc, pullback.lift_snd, hv₁] }⟩⟩

/-- **Categorical equivalences by relative lifts.** A map `f : X ⟶ Y` of quasicategories is a
categorical equivalence if every square from `∂Δ[n] ⟶ Δ[n]` to `f` has a filler that commutes
strictly on `∂Δ[n]` and up to an equivalence relative to `∂Δ[n]` on `Δ[n]`. -/
theorem QCat.isCategoricalEquivalence_of_exists_relative_lift {X Y : QCat.{u}} (f : X ⟶ Y)
    (H : ∀ (n : ℕ) (a : (∂Δ[n] : SSet.{u}) ⟶ X.obj) (b : Δ[n] ⟶ Y.obj),
      a ≫ f.hom = ∂Δ[n].ι ≫ b → ∃ (l : Δ[n] ⟶ X.obj) (e : Edge
        ((ihomObj₀Equiv _ Y.obj).symm (l ≫ f.hom)) ((ihomObj₀Equiv _ Y.obj).symm b)),
        e.IsEquivalence ∧ ∂Δ[n].ι ≫ l = a ∧ ((pre ∂Δ[n].ι).app Y.obj).app _ e.edge =
          ((ihom _).obj Y.obj).σ 0 ((ihomObj₀Equiv _ Y.obj).symm (a ≫ f.hom))) :
    IsCategoricalEquivalence f := by
  refine isCategoricalEquivalence_of_rlp_pathTarget f ?_
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_pathTarget f.hom _ (H n)

end SSet
