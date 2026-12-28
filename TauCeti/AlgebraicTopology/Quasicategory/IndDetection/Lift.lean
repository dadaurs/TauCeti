/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.HomotopyPresheaf
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Whitehead
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic

/-!
# Forward lifting of transformations through right fibrations

A right fibration lifts a transformation with a prescribed target. When every
component acts invertibly on the fibres, one can prescribe the source instead.
The argument lifts the target pullback of the fibration and applies the
fibrewise Whitehead theorem to the resulting comparison over the index.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

universe u

namespace SSet.RightFibration

variable {E S K : SSet.{u}}

private theorem replace_source {x y z : E _⦋0⦌} (p : E ⟶ S) [RightFibration p]
    (a : Edge x y) (b : Edge x z) (ha : p.app _ a.edge = S.σ 0 (p.app _ x)) :
    ∃ c : Edge y z, p.app _ c.edge = p.app _ b.edge := by
  have : HasLiftingProperty Λ[2, 2].ι p :=
    (rightFibration_iff_hasLiftingProperty _).1 inferInstance (2 : Fin 3) (by decide)
  have h : p.app _ y = p.app _ x := by
    rw [← a.tgt_eq, δ_naturality_apply, ha]
    exact (Edge.id _).tgt_eq
  let t := Edge.CompStruct.idComp (Edge.id (p.app _ x))
  obtain ⟨r, _, hr⟩ := Edge.exists_compStruct_of_hasLiftingProperty_horn₂₂ p a (Edge.id y)
    t.simplex (t.d₀.trans ha.symm) (by rw [t.d₁, Edge.id_edge, Edge.id_edge,
      σ_naturality_apply, h])
  let s := Edge.CompStruct.idComp (b.map p)
  obtain ⟨c, hc, hpc⟩ := InnerFibration.exists_compStruct p s.simplex r b
    (by rw [s.d₂, hr, t.d₂]) s.d₀
  exact ⟨c, by rw [← hc.d₁, δ_naturality_apply, hpc, s.d₁]; rfl⟩

private theorem change_source (p : E ⟶ S) [RightFibration p] {a b c : K ⟶ E}
    (A : Homotopy a b) (B : Homotopy a c) (ha : A.h ≫ p = fst K Δ[1] ≫ a ≫ p) :
    ∃ L : Homotopy b c, L.h ≫ p = B.h ≫ p := by
  obtain ⟨e, he⟩ := replace_source ((ihom K).map p) ((ihomEdgeEquiv _ _).symm A)
    ((ihomEdgeEquiv _ _).symm B) (by
      rw [ihom_map_app_ihomEdgeEquiv_symm_edge, ha,
        ← σ_zero_ihomObj₀Equiv_symm]
      congr 1
      apply (ihomObj₀Equiv K S).injective
      simp)
  refine ⟨ihomEdgeEquiv _ _ e, ?_⟩
  rw [ihomEdgeEquiv_apply_h, ← uncurry_natural_right, yonedaEquiv_symm_comp, he,
    ihom_map_app_ihomEdgeEquiv_symm_edge, Equiv.symm_apply_apply, uncurry_curry]

variable {f g : K ⟶ S} (p : E ⟶ S) [RightFibration p] (H : Homotopy f g)

/-- A pullback comparison realizing transport along a transformation is a
homotopy equivalence over the indexing simplicial set if its components act
by weak equivalences on fibres. -/
theorem isHomotopyEquivalenceOver_of_transport
    {A B : SSet.{u}} {i : A ⟶ E} {j : B ⟶ E} {s : A ⟶ K} {t : B ⟶ K}
    (ha : IsPullback i s p f) (hb : IsPullback j t p g)
    (u : B ⟶ A) (hu : u ≫ s = t) (L : Homotopy (u ≫ i) j)
    (hL : L.h ≫ p = t ▷ Δ[1] ≫ H.h)
    (h : ∀ k, IsWeakHomotopyEquivalence (transport p (H.component k))) :
    IsHomotopyEquivalenceOver t s u := by
  have : RightFibration s := .of_isPullback ha
  have : RightFibration t := .of_isPullback hb
  apply (forall_isWeakHomotopyEquivalence_fiber_map_iff hu).1
  intro k
  let a := (fiber.isoOfIsPullback ha k).hom
  let b := (fiber.isoOfIsPullback hb k).hom
  have lift : fiber.HasLiftOver p (H.component k) (fiber.map u hu k ≫ a) b := by
    rw [fiber.hasLiftOver_iff]
    let l := L.precomp (fiber t k).ι
    refine ⟨Homotopy.mk' l.h ?_ ?_, ?_⟩
    · rw [l.h₀]
      simp only [a, Category.assoc, fiber.isoOfIsPullback_hom_ι,
        fiber.map_ι_assoc]
    · rw [l.h₁]
      simp only [b, fiber.isoOfIsPullback_hom_ι]
    · rw [Homotopy.mk'_h, show l = _ from rfl, Homotopy.precomp_h, Category.assoc, hL,
        ← comp_whiskerRight_assoc, fiber.ι_comp, Homotopy.component_edge,
        Equiv.symm_apply_apply]
      rw [← Category.assoc]
      congr 1
  obtain ⟨T⟩ := homotopy_transport p lift
  have h₀ := (leftAnodyneExtensions_le_anodyneExtensions _
    (leftAnodyneExtensions_ι₀ (fiber t k : SSet))).isWeakHomotopyEquivalence
  have h₁ := (rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions_ι₁ (fiber t k : SSet))).isWeakHomotopyEquivalence
  have : IsWeakHomotopyEquivalence (ι₀ ≫ T.h) := by
    rw [T.h₀]
    have := h k
    infer_instance
  have := IsWeakHomotopyEquivalence.of_precomp ι₀ T.h
  have : IsWeakHomotopyEquivalence (fiber.map u hu k ≫ a) := by
    rw [← T.h₁]
    infer_instance
  exact .of_postcomp _ a

/-- A transformation acting by equivalences on the fibres of a right
fibration can be lifted with prescribed source, even for a diagram with
arbitrary simplicial indexing set. -/
theorem exists_lift_of_isWeakHomotopyEquivalence_transport
    (h : ∀ k, IsWeakHomotopyEquivalence (transport p (H.component k)))
    (a : K ⟶ E) (ha : a ≫ p = f) :
    ∃ (b : K ⟶ E) (L : Homotopy a b), b ≫ p = g ∧ L.h ≫ p = H.h := by
  let i := pullback.fst p f
  let j := pullback.fst p g
  let s := pullback.snd p f
  let t := pullback.snd p g
  have := (rightAnodyneExtensions_ι₁ (pullback p g)).hasLiftingProperty p
  have sq : CommSq j ι₁ p (t ▷ Δ[1] ≫ H.h) :=
    ⟨by rw [ι₁_comp_assoc, H.h₁]; exact pullback.condition⟩
  let u := pullback.lift (ι₀ ≫ sq.lift) t
    (by rw [Category.assoc, sq.fac_right, ι₀_comp_assoc, H.h₀] : (ι₀ ≫ sq.lift) ≫ p = t ≫ f)
  have hu : u ≫ s = t := pullback.lift_snd _ _ _
  let L : Homotopy (u ≫ i) j := Homotopy.mk' sq.lift (pullback.lift_fst _ _ _).symm sq.fac_left
  have he := isHomotopyEquivalenceOver_of_transport p H (IsPullback.of_hasPullback p f)
    (IsPullback.of_hasPullback p g) u hu L (by rw [show L = _ from rfl, Homotopy.mk'_h,
      sq.fac_right]) h
  obtain ⟨v, _, A, hv, _, hA⟩ := he.exists_inverse
  let a' := pullback.lift a (𝟙 K) (ha.trans (Category.id_comp f).symm)
  have ha' : a' ≫ i = a := pullback.lift_fst _ _ _
  have hs : a' ≫ s = 𝟙 K := pullback.lift_snd _ _ _
  let v' := a' ≫ v
  have ht : v' ≫ t = 𝟙 K := by rw [show v' = _ from rfl, Category.assoc, hv, hs]
  let M : Homotopy (v' ≫ u ≫ i) a :=
    Homotopy.mk' (a' ▷ Δ[1] ≫ A.h ≫ i) (by
      rw [ι₀_comp_assoc, A.h₀_assoc, Category.assoc, Category.assoc])
      (by rw [ι₁_comp_assoc, A.h₁_assoc, Category.id_comp, ha'])
  have hM : M.h ≫ p = fst K Δ[1] ≫ (v' ≫ u ≫ i) ≫ p := by
    have hi : i ≫ p = s ≫ f := pullback.condition
    change A.h ≫ s = fst _ _ ≫ s at hA
    rw [show M = _ from rfl, Homotopy.mk'_h, Category.assoc, Category.assoc, hi,
      ← Category.assoc A.h, hA, Category.assoc, whiskerRight_fst_assoc]
    simp only [Category.assoc, hi, reassoc_of% hu, reassoc_of% ht, reassoc_of% hs]
  obtain ⟨J, hJ⟩ := change_source p M (L.precomp v') hM
  refine ⟨_, J, ?_, ?_⟩
  · rw [Category.assoc, show j ≫ p = t ≫ g from pullback.condition, ← Category.assoc, ht,
      Category.id_comp]
  · rw [hJ, Homotopy.precomp_h, show L = _ from rfl, Homotopy.mk'_h, Category.assoc,
      sq.fac_right, ← comp_whiskerRight_assoc, ht, id_whiskerRight, Category.id_comp]

end SSet.RightFibration
