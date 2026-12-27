/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.SmallLocalClass
public import TauCeti.AlgebraicTopology.Quasicategory.ZeroVertex
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Isom
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SquareCone
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseZero
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects

/-!
# Pointed objects of a quasicategory

A pointed object of a quasicategory `C` is a map `x ⟶ y` of `C` whose source is a terminal object.
The pointed objects form a full subcategory `C_*` of `Fun(Δ[1], C)`. If `C` has a terminal object
`x`, then the identity of `x` is a zero object of `C_*`. The quasicategory `C_*` has the small limits
that `C` has, and it is presentable if `C` is.

For the initiality of the identity of `x`, let `a : ∂Δ[n + 1] ⟶ C_*` be a boundary whose first
vertex is this identity. The sources of the maps `a k` are terminal, so the boundary of sources
extends to a simplex of `C`. The extension of the targets is an extension problem along the prism
`Δ[1] ⊗ Δ[n + 1]` whose first vertical edge is an equivalence, which has a solution by Joyal's
theorem on special outer horns.

## Main definitions and results

* `SSet.pointedObjects C`: the quasicategory `C_*` of pointed objects of `C`.
* `SSet.pointedObjects.hasZeroVertex`: it has a zero vertex if `C` has a terminal vertex.
* `SSet.pointedObjects.hasLimitsOfSize`: it has the small limits that `C` has.
* `SSet.pointedObjects.isPresentable`: it is presentable if `C` is presentable.

## References

* J. Lurie, *Higher Topos Theory*, Definition 7.2.2.1.
* J. Lurie, *Higher Algebra*, Notation 1.4.2.5.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

/-- The quasicategory of *pointed objects* of `C`: the full subcategory of `Fun(Δ[1], C)` spanned by
the maps `x ⟶ y` with `x` terminal. -/
@[expose] noncomputable def pointedObjects (C : SSet.{u}) : ((ihom Δ[1]).obj C).Subcomplex :=
  fullEnhancedSubcategory _ fun F ↦
    C.IsTerminalVertex ((ihomObj₀Equiv _ C F).app _ (stdSimplex.obj₀Equiv.symm 0))

namespace pointedObjects

variable {C : SSet.{u}}

/-- The vertices of `SSet.pointedObjects` are the maps with terminal source. -/
lemma mem_iff (F : ((ihom Δ[1]).obj C) _⦋0⦌) : F ∈ (pointedObjects C).obj _ ↔
    C.IsTerminalVertex ((ihomObj₀Equiv _ C F).app _ (stdSimplex.obj₀Equiv.symm 0)) :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ _

instance [Quasicategory C] : Quasicategory (pointedObjects C : SSet) := by
  unfold pointedObjects
  infer_instance

/-- Let `a : ∂Δ[n + 1] ⟶ Fun(Δ[1], C)` be a boundary of arrows whose first vertex is an
equivalence. Every extension to `Δ[n + 1]` of the boundary of the sources is the source of an
extension of `a`. -/
private lemma exists_extension_of_isEquivalence [Quasicategory C] {n : ℕ}
    (a : (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C) (b : Δ[n + 1] ⟶ C)
    (hb : a ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) C = ∂Δ[n + 1].ι ≫ b)
    (y : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) (hy : y.val = stdSimplex.const (n + 1) 0 _)
    (ha : (Edge.mk' ((ihomObj₀Equiv _ C (a.app _ y)).app _
      (stdSimplex.edge 1 0 1 (Fin.zero_le _)))).IsEquivalence) :
    ∃ L : Δ[n + 1] ⟶ (ihom Δ[1]).obj C, a = ∂Δ[n + 1].ι ≫ L := by
  obtain ⟨y, hy'⟩ := y
  obtain rfl : y = stdSimplex.const (n + 1) 0 _ := hy
  let y : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨_, hy'⟩
  let e : Δ[0] ⟶ (Λ[1, 0] : SSet.{u}) := horn.ι 0 1 (by decide)
  have he : e ≫ Λ[1, 0].ι = stdSimplex.δ 1 := horn.ι_ι _ _ _
  have := horn.isIso_ι_one.{u} 0 1 (by decide)
  have hw : Λ[1, 0].ι ▷ _ ≫ uncurry a =
      (Λ[1, 0] : SSet.{u}) ◁ ∂Δ[n + 1].ι ≫ snd _ _ ≫ b := by
    rw [← cancel_epi (e ▷ _), ← comp_whiskerRight_assoc, he, stdSimplex.δ_one_eq_const,
      ← yonedaEquiv_symm_zero, yonedaEquiv_symm_whiskerRight_uncurry,
      ← whisker_exchange_assoc, whiskerRight_snd_assoc, whiskerLeft_snd_assoc, hb]
  let c := (Subcomplex.unionProd.isPushout Λ[1, 0] ∂Δ[n + 1]).desc (uncurry a) (snd _ _ ≫ b) hw
  obtain ⟨L, hL⟩ := prodStdSimplex.exists_ext_unionProd_horn_zero c
    (prodStdSimplex.const_mem_unionProd_boundary _ 0 _) (by
      have h₁ := congr($((Subcomplex.unionProd.isPushout Λ[1, 0] ∂Δ[n + 1]).inl_desc
        (uncurry a) (snd _ _ ≫ b) hw).app _
          (stdSimplex.edge 1 0 1 (Fin.zero_le _), (const y : Δ[1] ⟶ _).app _
            (stdSimplex.edge 1 0 1 (Fin.zero_le _))))
      have h₂ := congr($(ihomObj₀Equiv_app a y).app _
        (stdSimplex.edge 1 0 1 (Fin.zero_le _)))
      have key : c.app _ ⟨(stdSimplex.edge 1 0 1 (Fin.zero_le _), stdSimplex.const (n + 1) 0 _),
          prodStdSimplex.const_mem_unionProd_boundary _ 0 _⟩ =
          (ihomObj₀Equiv _ C (a.app _ y)).app _
            (stdSimplex.edge 1 0 1 (Fin.zero_le _)) := h₁.trans h₂.symm
      rwa [key])
  refine ⟨curry L, ?_⟩
  rw [← curry_natural_left, ← Subcomplex.unionProd.ι₁_ι, Category.assoc, hL, IsPushout.inl_desc,
    curry_uncurry]

/-- The quasicategory of pointed objects has a zero vertex, the identity of a terminal vertex. -/
theorem hasZeroVertex [Quasicategory C] {x : C _⦋0⦌} (hx : C.IsTerminalVertex x) :
    (pointedObjects C : SSet).HasZeroVertex := by
  have hP : (constMaps Δ[1] C).app _ x ∈ (pointedObjects C).obj _ := (mem_iff _).2 (by
    rw [ihomObj₀Equiv_constMaps_app]
    simpa using hx)
  refine hasZeroVertex_iff.2 ⟨⟨_, hP⟩, (isZeroVertex_iff _).2 ⟨?_,
    fullEnhancedSubcategory.isTerminalVertex_of_app _ _
      ((isTerminalVertex_constMaps_iff _ x).2 fun _ ↦ hx)⟩⟩
  rw [isInitialVertex_iff]
  intro n a ha
  let a' := a ≫ (pointedObjects C).ι
  -- The sources of the arrows are terminal.
  obtain ⟨b, hb⟩ := (isTerminalVertex_iff_last_vertex _).1
    ((mem_iff _).1 (a.app _ (boundary.vertex n (Fin.last _))).property)
    (a' ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) C) (by
      obtain ⟨F, hF⟩ := (ihomObj₀Equiv _ C).symm.surjective
        (a.app _ (boundary.vertex n (Fin.last _))).val
      change (evalAt _ C).app _ (a.app _ (boundary.vertex n (Fin.last _))).val = _
      rw [← hF, evalAt_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply])
  obtain ⟨L, hL⟩ := exists_extension_of_isEquivalence a' b hb _ (boundary.vertex_val n 0) (by
    have h : a'.app _ (boundary.vertex n 0) = (constMaps Δ[1] C).app _ x := congrArg Subtype.val ha
    rw [h, ihomObj₀Equiv_constMaps_app]
    exact Edge.isEquivalence_mk'_map_of_eq _ _ rfl)
  have := hasLiftingProperty_fullEnhancedSubcategory_ι
    (fun F : ((ihom Δ[1]).obj C) _⦋0⦌ ↦
      C.IsTerminalVertex ((ihomObj₀Equiv _ C F).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (∂Δ[n + 1]).ι (fun y ↦ ⟨⟨y, by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial⟩, rfl⟩)
  let sq : CommSq a (∂Δ[n + 1]).ι (pointedObjects C).ι L := ⟨hL⟩
  have : sq.HasLift := this.sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left.symm⟩

/-- The quasicategory of pointed objects has the small limits that `C` has. -/
instance hasLimitsOfSize {C : SSet.{max w u}} [Quasicategory C] [HasLimitsOfSize.{w, u} C] :
    HasLimitsOfSize.{w, u} (pointedObjects C : SSet) where
  exists_isLimit K q := by
    obtain ⟨c, hc⟩ := slice.exists_forall_isLimit_evalAt (p := q ≫ (pointedObjects C).ι)
      fun s ↦ HasLimitsOfSize.exists_isLimit _
    obtain ⟨d, hd, -⟩ := slice.exists_isLimit_map_fullEnhancedSubcategory_ι_eq _ q c
      (slice.isLimit_of_forall_evalAt c hc)
      (slice.isTerminalVertex_of_forall_isLimit c hc _ fun k ↦ (mem_iff _).1 (q.app _ k).property)
    exact ⟨d, hd⟩

section

variable {C : SSet.{w + 1}} [C.Quasicategory] [IsPresentable.{w, w + 1} C]

/-- The pointed objects of a presentable quasicategory `C` form a small local class of
`Fun(Δ[1], C)`. -/
theorem isSmallLocalClass : IsSmallLocalClass.{w} fun F : ((ihom Δ[1]).obj C) _⦋0⦌ ↦
    C.IsTerminalVertex ((ihomObj₀Equiv _ C F).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  have := small_sigma_stdSimplex.{w, w + 1} 1
  have h := isSmallLocalClass_forall_isLimitCone (D := C) (fun _ : Unit ↦ emptyShape.{w + 1})
    fun _ ↦ pointCone (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{w + 1}) _⦋0⦌)
  simpa only [isLimitCone_pointCone_comp_iff, forall_const] using h

/-- **The quasicategory of pointed objects of a presentable quasicategory is presentable.** -/
instance isPresentable : IsPresentable.{w, w + 1} (pointedObjects C : SSet) := by
  have := small_sigma_stdSimplex.{w, w + 1} 1
  let E : QCat.{w + 1} := ⟨(ihom Δ[1]).obj C, inferInstance⟩
  have : IsPresentable.{w, w + 1} E.obj := isPresentable_ihom Δ[1] C
  exact isSmallLocalClass.isPresentable (C := E)

end

end pointedObjects

end SSet
