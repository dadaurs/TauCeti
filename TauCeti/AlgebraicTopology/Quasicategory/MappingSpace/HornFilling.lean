/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Bifunctor
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PrecompositionFiber
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Outer horns whose first edge is seen as an equivalence by the last vertex

Let `C` be a quasicategory. A horn `Λ[n + 2, 0] ⟶ C` has a filler when its first edge is an
equivalence (Joyal). It suffices that the first edge `e : x ⟶ y` looks like an equivalence from the
last vertex `z` of the horn, that is, that precomposition with `e` is a weak homotopy equivalence
`Hom(y, z) ⟶ Hom(x, z)` (`SSet.exists_extension_horn_zero_of_precomp`). For `z` a local object this
applies to the edges at which one localizes.

The proof writes the horn as `(Λ[1, 0] ⋆ Δ[m]) ∪ (Δ[1] ⋆ ∂Δ[m])`. A filler is a lift of `∂Δ[m]`
along the restriction of cocones `C_{e/} ⟶ C_{x/}`, a left fibration. By hypothesis its fibre over
the last vertex of `Δ[m]` is contractible, which is all that lifting a boundary along a left
fibration requires.

## Main results

* `SSet.coslice.isWeakHomotopyEquivalence_fiber_map_iff_precomp`: restriction of cocones between
  shapes with terminal vertices is precomposition with an edge.
* `SSet.coslice.isWeakHomotopyEquivalence_fiber_map_horn_one_zero_iff`: the case of an edge.
* `SSet.exists_extension_horn_zero_of_precomp`: the horn filling theorem.
* `SSet.rightMappingSpace.isWeakHomotopyEquivalence_precomp_iff_of_iso`: whether precomposition is a
  weak homotopy equivalence depends only on the arrow of the homotopy category up to isomorphism.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.4.3 and §5.5.4.
-/

public section

open CategoryTheory MorphismProperty Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}} [C.Quasicategory]

namespace rightMappingSpace

/-- Whether precomposition with an edge is a weak homotopy equivalence of mapping spaces to `z` only
depends on the class of the edge in the homotopy category, up to isomorphism of arrows. -/
theorem isWeakHomotopyEquivalence_precomp_iff_of_iso {x y x' y' : C _⦋0⦌} (z : C _⦋0⦌)
    {e : C.Edge x y} {e' : C.Edge x' y'} (α : mk x ⟶ mk x') (β : mk y ⟶ mk y') [IsIso α] [IsIso β]
    (h : homMk e ≫ β = α ≫ homMk e') :
    IsWeakHomotopyEquivalence (precomp z e) ↔ IsWeakHomotopyEquivalence (precomp z e') := by
  rw [← isIso_precompClass_iff, ← isIso_precompClass_iff]
  have h' := congrArg (precompClass z) h
  rw [precompClass_comp, precompClass_comp] at h'
  constructor
  · intro _
    have : IsIso (precompClass z (homMk e') ≫ precompClass z α) := by rw [← h']; infer_instance
    exact IsIso.of_isIso_comp_right _ (precompClass z α)
  · intro _
    have : IsIso (precompClass z β ≫ precompClass z (homMk e)) := by rw [h']; infer_instance
    exact IsIso.of_isIso_comp_left (precompClass z β) _

end rightMappingSpace

namespace coslice

omit [C.Quasicategory] in
private lemma edge_edge_eq_leg_edge {K : SSet.{u}} {p : K ⟶ C} (c : (coslice p) _⦋0⦌)
    (k : K _⦋0⦌) : (edge c k).edge = (leg c k).edge := by
  rw [edge_edge, leg_edge, yonedaEquiv_symm_zero]

/-- **Restriction of cocones and precomposition.** Let `K` and `L` be simplicial sets with terminal
vertices `k` and `l`, let `θ : L ⟶ K` be a map and `m` an edge of `K` from `θ l` to `k`. For a
diagram `p : K ⟶ C`, the restriction of cocones along `θ` is a weak homotopy equivalence on the
cocones with apex `z` exactly when precomposition with the edge `p m` is a weak homotopy equivalence
on mapping spaces to `z`. -/
theorem isWeakHomotopyEquivalence_fiber_map_iff_precomp {K L : SSet.{u}} (θ : L ⟶ K) {k : K _⦋0⦌}
    {l : L _⦋0⦌} (hk : K.IsTerminalVertex k) (hl : L.IsTerminalVertex l) (m : K.Edge (θ.app _ l) k)
    (p : K ⟶ C) (z : C _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map (q := π p) (q' := π (θ ≫ p))
      (coslice.map θ (𝟙 C) (by simp) :
        coslice p ⟶ coslice (θ ≫ p)) (by rw [map_π, Category.comp_id]) z) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.precomp z (m.map p)) := by
  let q : coslice p ⟶ coslice (θ ≫ p) := coslice.map θ (𝟙 C) (by simp)
  have hq : q ≫ π (θ ≫ p) = π p := by rw [map_π, Category.comp_id]
  obtain ⟨c, hc⟩ := hk.exists_isColimit p
  obtain ⟨d, hd⟩ := hl.exists_isColimit (θ ≫ p)
  have hlc := (Edge.isEquivalence_iff_of_edge_eq (edge_edge_eq_leg_edge c k)).1
    ((hk.isColimit_iff_isEquivalence_edge c).1 hc)
  have hld := (Edge.isEquivalence_iff_of_edge_eq (edge_edge_eq_leg_edge d l)).1
    ((hl.isColimit_iff_isEquivalence_edge d).1 hd)
  have := hlc.isIso_homotopyCategoryHomMk
  have := hld.isIso_homotopyCategoryHomMk
  rw [isColimit_iff] at hc hd
  obtain ⟨f⟩ := hd.nonempty_edge (q.app _ c)
  have hap : (π (θ ≫ p)).app _ (q.app _ c) = (π p).app _ c := by
    rw [← NatTrans.comp_app_apply, hq]
  let e := (f.map (π (θ ≫ p))).ofEq rfl hap
  have he : (f.map (π (θ ≫ p))).edge = e.edge := (Edge.ofEq_edge _ rfl hap).symm
  rw [show IsWeakHomotopyEquivalence (fiber.map q hq z) ↔ _ from
    (rightMappingSpace.isWeakHomotopyEquivalence_precomp_iff_fiber_map z q hq rfl rfl hd hc f e
      (by rw [← he, Edge.map_edge])).symm]
  refine (rightMappingSpace.isWeakHomotopyEquivalence_precomp_iff_of_iso z
    (homMk (leg d l)) (homMk (leg c k)) ?_).symm
  have h₁ := homMk_comp_homMk (legCompStruct f l)
  have h₂ := homMk_comp_homMk (legMapCompStruct c m)
  have hqc : (leg (q.app _ c) l).edge = (leg c (θ.app _ l)).edge := by
    rw [← edge_edge_eq_leg_edge, ← edge_edge_eq_leg_edge]
    simpa using edge_map_app θ (𝟙 C) (by simp) c l
  rw [h₂]
  exact (homMk_comp_homMk_eq_of_edge_eq rfl he hqc h₁).symm

end coslice

/-- The vertex of the horn `Λ[1, 0]` is terminal. -/
lemma isTerminalVertex_horn_one_zero (l : (Λ[1, 0] : SSet.{u}) _⦋0⦌) :
    (Λ[1, 0] : SSet.{u}).IsTerminalVertex l :=
  (isTerminalVertex_iff _).2 fun _ _ _ ↦ ⟨const l, (cancel_mono Λ[1, 0].ι).1 (by
    rw [horn_one_ι_eq_const, Category.assoc, comp_const, comp_const, comp_const])⟩

/-- Restriction of cocones on an edge `e : x ⟶ y` along `Λ[1, 0] ⟶ Δ[1]`, that is, to cocones on its
source, is a weak homotopy equivalence on the cocones with apex `z` exactly when precomposition with
`e` is a weak homotopy equivalence on mapping spaces to `z`. -/
theorem coslice.isWeakHomotopyEquivalence_fiber_map_horn_one_zero_iff (p : Δ[1] ⟶ C) (z : C _⦋0⦌)
    {x y : C _⦋0⦌} (e : C.Edge x y) (he : yonedaEquiv p = e.edge) :
    IsWeakHomotopyEquivalence (fiber.map (q := π p) (q' := π (Λ[1, 0].ι ≫ p))
      (coslice.map Λ[1, 0].ι (𝟙 C) (by simp) :
        coslice p ⟶ coslice (Λ[1, 0].ι ≫ p)) (by rw [map_π, Category.comp_id]) z) ↔
      IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e) := by
  let l : (Λ[1, 0] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 0, by
    rw [mem_horn_iff_notMem_range]
    exact ⟨1, by decide, by rintro ⟨i, hi⟩; exact absurd hi (by simp [stdSimplex.const])⟩⟩
  let m : (Δ[1] : SSet.{u}).Edge (Λ[1, 0].ι.app _ l) (stdSimplex.obj₀Equiv.symm (Fin.last 1)) :=
    Edge.mk (stdSimplex.edge 1 0 1 (Fin.zero_le _))
      (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
      (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  refine (coslice.isWeakHomotopyEquivalence_fiber_map_iff_precomp Λ[1, 0].ι
    (stdSimplex.isTerminalVertex_last 1) (isTerminalVertex_horn_one_zero l) m p z).trans ?_
  have hm : (m.map p).edge = e.edge := by
    rw [← he, Edge.map_edge]
    conv_rhs => rw [← Category.id_comp p, yonedaEquiv_comp]
    exact congrArg _ (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
  obtain rfl := (m.map p).src_eq.symm.trans ((congrArg (C.δ 1) hm).trans e.src_eq)
  obtain rfl := (m.map p).tgt_eq.symm.trans ((congrArg (C.δ 0) hm).trans e.tgt_eq)
  obtain rfl : m.map p = e := Edge.ext hm
  exact Iff.rfl

/-- The restriction of cocones along `Λ[1, 0] ⟶ Δ[1]` has contractible fibres over the cocones with
apex `z`, if precomposition with the diagram is a weak homotopy equivalence on mapping spaces to
`z`. -/
private lemma isWeaklyContractible_fiber_map_horn_one_zero (p : Δ[1] ⟶ C)
    (c : (coslice (Λ[1, 0].ι ≫ p)) _⦋0⦌) {x y : C _⦋0⦌} (e : C.Edge x y)
    (he : yonedaEquiv p = e.edge)
    (h : IsWeakHomotopyEquivalence (rightMappingSpace.precomp ((coslice.π _).app _ c) e)) :
    IsWeaklyContractible
      (fiber (coslice.map Λ[1, 0].ι (𝟙 C) (by simp) : coslice p ⟶ coslice (Λ[1, 0].ι ≫ p)) c :
        SSet.{u}) := by
  let q : coslice p ⟶ coslice (Λ[1, 0].ι ≫ p) := coslice.map Λ[1, 0].ι (𝟙 C) (by simp)
  have hq : q ≫ coslice.π _ = coslice.π p := by rw [coslice.map_π, Category.comp_id]
  let z := (coslice.π (Λ[1, 0].ι ≫ p)).app _ c
  refine fiber.isWeaklyContractible_of_rlp_monomorphisms_map q _ hq c ?_
  have : LeftFibration (fiber.map q hq z) :=
    LeftFibration.of_isPullback (fiber.isPullback_map q hq z)
  have := LeftFibration.fibration_of_kanComplex (fiber.map q hq z)
  rw [rlp_monomorphisms_iff_isWeakHomotopyEquivalence]
  exact (coslice.isWeakHomotopyEquivalence_fiber_map_horn_one_zero_iff p z e he).2 h

/-- `SSet.exists_extension_horn_zero_of_precomp` in terms of joins: the horn is the pushout-join
`(Λ[1, 0] ⋆ Δ[m]) ∪ (Δ[1] ⋆ ∂Δ[m])`, and filling it is lifting a boundary along the restriction of
cocones from `Δ[1]` to `Λ[1, 0]`, a left fibration whose fibre over the last vertex is
contractible. -/
private lemma exists_extension_unionJoin (m : ℕ)
    (t : (Subcomplex.unionJoin Λ[1, 0] ∂Δ[m] : SSet.{u}) ⟶ C) {x y z : C _⦋0⦌} (e : C.Edge x y)
    (he : yonedaEquiv (join.inl _ _ ≫ Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[m] ≫ t) = e.edge)
    (hz : (join.inr _ _ ≫ Subcomplex.unionJoin.ι₁ Λ[1, 0] ∂Δ[m] ≫ t).app _
      (stdSimplex.obj₀Equiv.symm (Fin.last m)) = z)
    (h : IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e)) :
    ∃ T : Δ[1].join Δ[m] ⟶ C, (Subcomplex.unionJoin Λ[1, 0] ∂Δ[m]).ι ≫ T = t := by
  have hpush := Subcomplex.unionJoin.isPushout Λ[1, 0] ∂Δ[m]
  let a := Subcomplex.unionJoin.ι₁ Λ[1, 0] ∂Δ[m] ≫ t
  let b := Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[m] ≫ t
  let p : Δ[1] ⟶ C := join.inl _ _ ≫ b
  have hw : join.map (𝟙 _) ∂Δ[m].ι ≫ a = join.map Λ[1, 0].ι (𝟙 _) ≫ b := hpush.w_assoc _
  have ha : join.inl _ _ ≫ a = Λ[1, 0].ι ≫ p := by
    simpa [p] using (join.inl _ _ ≫= hw)
  let A : Δ[m] ⟶ coslice (Λ[1, 0].ι ≫ p) := coslice.homEquiv.symm ⟨a, ha⟩
  let B : (∂Δ[m] : SSet.{u}) ⟶ coslice p := coslice.homEquiv.symm ⟨b, rfl⟩
  let q : coslice p ⟶ coslice (Λ[1, 0].ι ≫ p) := coslice.map Λ[1, 0].ι (𝟙 C) (by simp)
  have sq : CommSq B ∂Δ[m].ι q A := ⟨coslice.hom_ext (by
    rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.comp_id, hw])⟩
  have hA : (coslice.π _).app _ (A.app _ (stdSimplex.obj₀Equiv.symm (Fin.last m))) = z := by
    rw [← NatTrans.comp_app_apply, coslice.comp_π, Equiv.apply_symm_apply, ← hz]
  have := LeftFibration.hasLift_boundary_of_isWeaklyContractible_fiber q sq
    (isWeaklyContractible_fiber_map_horn_one_zero p _ e he (hA ▸ h))
  have h₁ := congrArg (fun F ↦ (coslice.homEquiv F).val) sq.fac_left
  have h₂ := congrArg (fun F ↦ (coslice.homEquiv F).val) sq.fac_right
  beta_reduce at h₁ h₂
  rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h₁
  rw [coslice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply] at h₂
  exact ⟨(coslice.homEquiv sq.lift).val, hpush.hom_ext
    (by rw [Subcomplex.unionJoin.ι₁_ι_assoc, h₂]) (by rw [Subcomplex.unionJoin.ι₂_ι_assoc, h₁])⟩

/-- `SSet.exists_extension_horn_zero_of_precomp` for a horn `Λ[N, 0]` with `2 ≤ N`. -/
private lemma exists_extension_horn_zero_of_precomp_aux (N : ℕ) (hN : 2 ≤ N)
    (σ₀ : (Λ[N, 0] : SSet.{u}) ⟶ C) {x y z : C _⦋0⦌} (e : C.Edge x y)
    (H : Finset.card {(0 : Fin (N + 1)), 0, 1} ≤ N)
    (he : σ₀.app _ (horn.edge N 0 0 1 (Fin.zero_le _) H) = e.edge)
    (hz : ∀ v : (Λ[N, 0] : SSet.{u}) _⦋0⦌, v.val = stdSimplex.obj₀Equiv.symm (Fin.last _) →
      σ₀.app _ v = z)
    (h : IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e)) :
    ∃ σ : Δ[N] ⟶ C, σ₀ = Λ[N, 0].ι ≫ σ := by
  obtain ⟨m, rfl⟩ : ∃ m, N = 1 + m + 1 := ⟨N - 2, by omega⟩
  let E := join.stdSimplexIso.{u} 1 m
  let U := Subcomplex.unionJoin Λ[1, 0] ∂Δ[m]
  have hU : U.preimage E.inv = Λ[1 + m + 1, 0] := by
    rw [join.preimage_unionJoin_horn_boundary m one_ne_zero 0, Fin.castLE_zero]
  let I := Subcomplex.isoOfPreimageEq E hU
  -- The edge `Δ[1] ⟶ Δ[1] ⋆ ∂Δ[m]` is the initial edge of the horn.
  have hedge : yonedaEquiv (join.inl _ _ ≫ Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[m] ≫ I.hom) =
      horn.edge (1 + m + 1) 0 0 1 (Fin.zero_le _) H := by
    refine injective_of_mono (Subcomplex.ι.{u} Λ[1 + m + 1, 0] |>.app _) ?_
    rw [← yonedaEquiv_comp, Category.assoc, Category.assoc, Subcomplex.isoOfPreimageEq_hom_ι E hU,
      Subcomplex.unionJoin.ι₂_ι_assoc, join.inl_map_assoc, Category.id_comp]
    exact join.yonedaEquiv_inl_comp_stdSimplexIso_hom_eq_edge m
  obtain ⟨T, hT⟩ := exists_extension_unionJoin m (I.hom ≫ σ₀) (z := z) e
    (by rw [← he, ← hedge, ← yonedaEquiv_comp, Category.assoc, Category.assoc])
    (by
      rw [← Category.assoc, ← Category.assoc, NatTrans.comp_app_apply]
      refine hz _ ?_
      change (((join.inr _ _ ≫ Subcomplex.unionJoin.ι₁ Λ[1, 0] ∂Δ[m]) ≫ I.hom) ≫
        Λ[1 + m + 1, 0].ι).app _ _ = _
      rw [Category.assoc, Subcomplex.isoOfPreimageEq_hom_ι E hU, Category.assoc,
        Subcomplex.unionJoin.ι₁_ι_assoc, join.inr_map_assoc, Category.id_comp]
      refine stdSimplex.ext _ _ fun j ↦ Fin.ext ?_
      have hj := join.val_yonedaEquiv_comp_inr_comp_stdSimplexIso_hom (n := 1)
        (yonedaEquiv.symm (stdSimplex.obj₀Equiv.{u}.symm (Fin.last m))) j
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at hj
      refine hj.trans ?_
      simp
      omega) h
  exact ⟨E.inv ≫ T, by
    rw [← Subcomplex.isoOfPreimageEq_inv_ι_assoc E hU, hT, I.inv_hom_id_assoc]⟩

/-- **Outer horns seen from their last vertex.** A horn `Λ[n + 2, 0] ⟶ C` in a quasicategory has a
filler as soon as precomposition with its first edge, from `0` to `1`, is a weak homotopy
equivalence on the mapping spaces to its last vertex. -/
theorem exists_extension_horn_zero_of_precomp {n : ℕ} (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ C)
    {x y z : C _⦋0⦌} (e : C.Edge x y)
    (he : σ₀.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) = e.edge)
    (hz : ∀ v : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌, v.val = stdSimplex.obj₀Equiv.symm (Fin.last _) →
      σ₀.app _ v = z)
    (h : IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e)) :
    ∃ σ : Δ[n + 2] ⟶ C, σ₀ = Λ[n + 2, 0].ι ≫ σ := by
  exact exists_extension_horn_zero_of_precomp_aux (n + 2) (by omega) σ₀ e _ he hz h

end SSet
