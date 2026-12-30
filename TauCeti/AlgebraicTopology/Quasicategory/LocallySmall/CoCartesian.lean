/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.OverSimplex
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Fiber
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SmallFiber
import TauCeti.AlgebraicTopology.SimplicialSet.SmallModelEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition

/-!
# Local smallness of coCartesian fibrations

Let `p : E ⟶ B` be a coCartesian fibration over a locally small quasicategory. If the fibres of `p`
are locally small then `E` is locally small (`SSet.IsLocallySmall.of_coCartesianFibration`). Indeed
the fibre of `Map_E(x, y) ⟶ Map_B(p x, p y)` over an edge `e` is the mapping space from `x` to `y`
in the pullback of `p` along `e : Δ[1] ⟶ B`, and equivalent to the mapping space `e_! x ⟶ y` in the
fibre over `p y`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.4.2 and §5.4.1.
-/

public section

universe w u

open CategoryTheory Simplicial HomotopicalAlgebra TauCeti Opposite Limits
open scoped SSet.modelCategoryQuillen

namespace SSet

variable {E B : SSet.{u}}

namespace rightMappingSpace

/-- The mapping spaces of a simplex have at most one simplex in each dimension. -/
private lemma subsingleton_stdSimplex {k : ℕ} (a b : (Δ[k] : SSet.{u}) _⦋0⦌)
    (m : SimplexCategory) :
    Subsingleton (((Δ[k] : SSet.{u}).rightMappingSpace a b : SSet.{u}).obj (op m)) := by
  refine ⟨fun s t ↦ Subtype.ext ?_⟩
  obtain ⟨n⟩ := m
  obtain ⟨h₁, h₂⟩ := (mem_rightMappingSpace_iff _).1 s.property
  obtain ⟨h₁', h₂'⟩ := (mem_rightMappingSpace_iff _).1 t.property
  refine stdSimplex.ext _ _ fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => exact congrArg (fun z : (Δ[k] : SSet.{u}) _⦋0⦌ ↦ z 0) (h₂.trans h₂'.symm)
  | cast i =>
    have h := congrArg (fun z : (Δ[k] : SSet.{u}) _⦋n⦌ ↦ z i) (h₁.trans h₁'.symm)
    have key (z : (Δ[k] : SSet.{u}) _⦋n + 1⦌) :
        ((Δ[k] : SSet.{u}).δ (Fin.last (n + 1)) z) i = z i.castSucc :=
      (rfl : _ = z ((Fin.last (n + 1)).succAbove i)).trans (by rw [Fin.succAbove_last])
    exact (key _).symm.trans (h.trans (key _))

/-- The edge of `Δ[1]` from `0` to `1`. -/
private def stdEdge : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (stdSimplex.objEquiv.symm (𝟙 _)) (by ext a; fin_cases a; rfl)
    (by ext a; fin_cases a; rfl)

/-- The simplices of the mapping space of `Δ[1]`. -/
private lemma mem_stdSimplex_one (m : SimplexCategory) :
    (stdSimplex.objEquiv.symm (SimplexCategory.joinVertex.map (m.const ⦋0⦌ 0)) :
      (Δ[1] : SSet.{u}).obj (op (SimplexCategory.joinVertex.obj m))) ∈
      ((Δ[1] : SSet.{u}).rightMappingSpace (stdSimplex.obj₀Equiv.symm 0)
        (stdSimplex.obj₀Equiv.symm 1)).obj (op m) := by
  have h := (((Δ[1] : SSet.{u}).rightMappingSpace _ _ : SSet.{u}).map (m.const ⦋0⦌ 0).op
    (obj₀Equiv.symm stdEdge)).property
  change (Δ[1] : SSet.{u}).map _ (obj₀Equiv.symm stdEdge).val ∈ _ at h
  rw [obj₀Equiv_symm_apply_coe] at h
  exact h

/-- The mapping space of the pullback of `p` along an edge `e` between vertices over the two
vertices of `Δ[1]` is the space of maps over `e`. -/
private noncomputable def pullbackEdgeIso (p : E ⟶ B) {x y : E _⦋0⦌}
    (e : Edge (p.app _ x) (p.app _ y))
    {V : SSet.{u}} {f : V ⟶ E} {r : V ⟶ Δ[1]} (hV : IsPullback f r p (yonedaEquiv.symm e.edge))
    {x' y' : V _⦋0⦌} (hx : f.app _ x' = x) (hy : f.app _ y' = y)
    (hx' : r.app _ x' = stdSimplex.obj₀Equiv.symm 0)
    (hy' : r.app _ y' = stdSimplex.obj₀Equiv.symm 1) :
    (V.rightMappingSpace x' y' : SSet.{u}) ≅ (fiber (map x y p) (obj₀Equiv.symm e) : SSet.{u}) := by
  subst hx hy
  have hV' (n) := hV.map ((evaluation _ _).obj n)
  have hr {m : SimplexCategory} (v : (V.rightMappingSpace x' y' : SSet.{u}).obj (op m)) :
      r.app _ v.val =
        stdSimplex.objEquiv.symm (SimplexCategory.joinVertex.map (m.const ⦋0⦌ 0)) := by
    have h : r.app _ v.val ∈ ((Δ[1] : SSet.{u}).rightMappingSpace (stdSimplex.obj₀Equiv.symm 0)
        (stdSimplex.obj₀Equiv.symm 1)).obj (op m) := by
      rw [← hx', ← hy']
      have h := ((map x' y' r).app _ v).property
      rwa [map_app_coe] at h
    have := subsingleton_stdSimplex.{u} (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
      (stdSimplex.obj₀Equiv.symm 1) m
    exact congrArg Subtype.val (this.elim ⟨_, h⟩ ⟨_, mem_stdSimplex_one m⟩)
  have hb (m : SimplexCategory) : (yonedaEquiv.symm e.edge).app _ (stdSimplex.objEquiv.symm
      (SimplexCategory.joinVertex.map (m.const ⦋0⦌ 0))) =
        B.map (SimplexCategory.joinVertex.map (m.const ⦋0⦌ 0)).op e.edge :=
    yonedaEquiv_symm_app_objEquiv_symm _ _
  have hmem {m : SimplexCategory} (s : (E.rightMappingSpace (f.app _ x') (f.app _ y') :
      SSet.{u}).obj (op m)) : s ∈ (fiber (map (f.app _ x') (f.app _ y') p)
        (obj₀Equiv.symm e)).obj (op m) ↔ p.app _ s.val = (yonedaEquiv.symm e.edge).app _
          (stdSimplex.objEquiv.symm (SimplexCategory.joinVertex.map (m.const ⦋0⦌ 0))) := by
    rw [mem_fiber_iff, ← Subtype.val_inj, map_app_coe, hb]
    refine Eq.congr_right ?_
    change B.map _ (obj₀Equiv.symm e).val = _
    rw [obj₀Equiv_symm_apply_coe]
    rfl
  have : Mono (map x' y' f) := by
    refine (NatTrans.mono_iff_mono_app _).2 fun ⟨m⟩ ↦ (mono_iff_injective _).2 fun v v' h ↦ ?_
    refine Subtype.ext (Types.ext_of_isPullback (hV' _) ?_ ((hr v).trans (hr v').symm))
    exact (map_app_coe f v).symm.trans ((congrArg Subtype.val h).trans (map_app_coe f v'))
  have h : Subcomplex.range (map x' y' f) = fiber (map (f.app _ x') (f.app _ y') p)
      (obj₀Equiv.symm e) := by
    ext ⟨m⟩ s
    rw [hmem]
    constructor
    · rintro ⟨v, rfl⟩
      rw [map_app_coe]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hV.w _) v.val).trans
        (congrArg ((yonedaEquiv.symm e.edge).app _) (hr v))
    · intro hs
      obtain ⟨v, hv, hv'⟩ := Types.exists_of_isPullback (hV' _) _ _ hs
      obtain ⟨h₁, h₂⟩ := (mem_rightMappingSpace_obj_iff _).1 s.property
      obtain ⟨h₁', h₂'⟩ := (mem_rightMappingSpace_obj_iff _).1 (mem_stdSimplex_one.{u} m)
      refine ⟨⟨v, (mem_rightMappingSpace_obj_iff _).2 ⟨?_, ?_⟩⟩,
        Subtype.ext ((map_app_coe f _).trans hv)⟩
      · refine Types.ext_of_isPullback (hV' _) ?_ ?_
        · exact (NatTrans.naturality_apply f _ v).trans ((congrArg _ hv).trans
            (h₁.trans (NatTrans.naturality_apply f _ x').symm))
        · exact (NatTrans.naturality_apply r _ v).trans ((congrArg _ hv').trans
            (h₁'.trans ((congrArg _ hx'.symm).trans (NatTrans.naturality_apply r _ x').symm)))
      · refine Types.ext_of_isPullback (hV' _) ?_ ?_
        · exact (NatTrans.naturality_apply f _ v).trans ((congrArg _ hv).trans h₂)
        · exact (NatTrans.naturality_apply r _ v).trans ((congrArg _ hv').trans
            (h₂'.trans hy'.symm))
  exact asIso (Subcomplex.toRange (map x' y' f)) ≪≫ eqToIso (congrArg Subfunctor.toFunctor h)

end rightMappingSpace

/-- Local smallness is invariant under categorical equivalences. -/
theorem QCat.IsCategoricalEquivalence.isLocallySmall {X Y : QCat.{u}} {f : X ⟶ Y}
    (hf : QCat.IsCategoricalEquivalence f) [IsLocallySmall.{w} Y.obj] : IsLocallySmall.{w} X.obj :=
  ⟨fun a b ↦
    have := ((QCat.isCategoricalEquivalence_iff f).1 hf).1 a b
    (hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence
      (rightMappingSpace.map a b f.hom)).2 (IsLocallySmall.hasSmallSpaceModel _ _)⟩

/-- **The source of a coCartesian fibration with locally small fibres over a locally small
quasicategory is locally small.** -/
theorem IsLocallySmall.of_coCartesianFibration (p : E ⟶ B) [CoCartesianFibration p]
    [B.Quasicategory] [IsLocallySmall.{w} B]
    (h : ∀ b, IsLocallySmall.{w} (SSet.fiber p b : SSet.{u})) : IsLocallySmall.{w} E := by
  have : E.Quasicategory := quasicategory_of_innerFibration p
  refine ⟨fun x y ↦ ?_⟩
  have : Fibration (rightMappingSpace.map x y p) := RightFibration.fibration_of_kanComplex _
  refine .of_fiber (p := rightMappingSpace.map x y p) (IsLocallySmall.hasSmallSpaceModel _ _)
    fun e ↦ ?_
  obtain ⟨e, rfl⟩ := rightMappingSpace.obj₀Equiv.symm.surjective e
  let b : Δ[1] ⟶ B := yonedaEquiv.symm e.edge
  have hb₀ : p.app _ x = b.app _ (stdSimplex.obj₀Equiv.symm 0) :=
    ((yonedaEquiv_symm_app_objEquiv_symm _ (SimplexCategory.δ 1)).trans e.src_eq).symm.trans
      (congrArg (b.app _) (by ext a; fin_cases a; rfl))
  have hb₁ : p.app _ y = b.app _ (stdSimplex.obj₀Equiv.symm 1) :=
    ((yonedaEquiv_symm_app_objEquiv_symm _ (SimplexCategory.δ 0)).trans e.tgt_eq).symm.trans
      (congrArg (b.app _) (by ext a; fin_cases a; rfl))
  have hV := IsPullback.of_hasPullback p b
  have : CoCartesianFibration (pullback.snd p b) := .of_isPullback hV
  have : (pullback p b).Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
  have hV' := hV.map ((evaluation _ _).obj (op ⦋0⦌))
  obtain ⟨x', hx, hx'⟩ := Types.exists_of_isPullback hV' x (stdSimplex.obj₀Equiv.symm 0) hb₀
  obtain ⟨y', hy, hy'⟩ := Types.exists_of_isPullback hV' y (stdSimplex.obj₀Equiv.symm 1) hb₁
  rw [← hasSmallSpaceModel_iff_of_iso (rightMappingSpace.pullbackEdgeIso p e hV hx hy hx' hy')]
  obtain ⟨z, ε, hε, hz⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := pullback.snd p b)
    (x := x') (rightMappingSpace.stdEdge.ofEq hx'.symm hy'.symm)
  have hz' : (pullback.snd p b).app _ z = (pullback.snd p b).app _ y' :=
    (congrArg _ ε.tgt_eq.symm).trans (((δ_naturality_apply _ _ _).trans
      (congrArg _ hz)).trans (rightMappingSpace.stdEdge.ofEq hx'.symm hy'.symm).tgt_eq)
  have := hε.isWeakHomotopyEquivalence_precomp y' (by rw [hz'])
  refine (hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence
    (rightMappingSpace.precomp y' ε)).1 ?_
  let F := SSet.fiber (pullback.snd p b) ((pullback.snd p b).app _ y')
  obtain ⟨z₀, rfl⟩ : ∃ z₀ : (F : SSet) _⦋0⦌, F.ι.app _ z₀ = z :=
    ⟨SSet.fiber.basePoint _ hz', SSet.fiber.ι_app_basePoint _ hz'⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : (F : SSet) _⦋0⦌, F.ι.app _ y₀ = y' :=
    ⟨SSet.fiber.basePoint _ rfl, SSet.fiber.ι_app_basePoint _ rfl⟩
  have := isIso_rightMappingSpace_map_fiber_ι (pullback.snd p b) _ z₀ y₀
  have := (isLocallySmall_iff_of_iso (SSet.fiber.isoOfIsPullback hV
    ((pullback.snd p b).app _ y'))).2 (h _)
  have h' := (hasSmallSpaceModel_iff_of_iso (asIso (rightMappingSpace.map z₀ y₀
    (SSet.fiber (pullback.snd p b) ((pullback.snd p b).app _ y')).ι))).1
      (IsLocallySmall.hasSmallSpaceModel z₀ y₀)
  rwa [hy₀] at h'

end SSet
