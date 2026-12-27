/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Left fibrations over equivalent cocones

Let `π : T ⟶ S` be a left fibration over a quasicategory and `p : K ⟶ S` a diagram. A cocone
`c : K ⋆ Δ[0] ⟶ S` under `p` gives a map `K ×_S T ⟶ (K ⋆ Δ[0]) ×_S T` of total spaces. We show that
whether this map is a weak homotopy equivalence depends only on the equivalence class of `c` in the
quasicategory of cocones under `p`. In particular it holds for one colimit cocone of `p` if and only
if it holds for all of them.

An equivalence of cocones is a map `K ⋆ J ⟶ S`, for `J` the nerve of the walking isomorphism. For
each vertex `x` of `J`, the total space over `K ⋆ {x}` is weakly equivalent to the one over `K ⋆ J`:
both are weakly equivalent to the part over `x`, since the inclusions of `{x}` in `K ⋆ {x}` and of
`J` in `K ⋆ J` are right anodyne and a left fibration over the Kan complex `J` is a Kan fibration.

## Main results

* `SSet.LeftFibration.isWeakHomotopyEquivalence_of_isPullback_join_map`: the comparison over
  `K ⋆ J` for any Kan complex `J` and any anodyne vertex of `J`.
* `SSet.coslice.IsColimit.isWeakHomotopyEquivalence_pullback_map`: independence of the colimit
  cocone.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.12.9 and Proposition 3.3.4.5.
-/

public section

universe u

open CategoryTheory Limits Simplicial MorphismProperty HomotopicalAlgebra

namespace SSet

variable {K S T : SSet.{u}}

/-- For a left fibration over `K ⋆ J`, where `J` is a Kan complex, the inclusion of the part over
`K ⋆ {x}` is a weak homotopy equivalence if the inclusion of the vertex `x` of `J` is anodyne. -/
theorem LeftFibration.isWeakHomotopyEquivalence_of_isPullback_join_map {J E G : SSet.{u}}
    [KanComplex J] {x : Δ[0] ⟶ J} (hx : anodyneExtensions x) (q : E ⟶ join K J) [LeftFibration q]
    {g : G ⟶ join K Δ[0]} {i : G ⟶ E} (sq : IsPullback g i (join.map (𝟙 K) x) q) :
    IsWeakHomotopyEquivalence i := by
  have hJ := IsPullback.of_hasPullback (join.inr K J) q
  have : LeftFibration (pullback.fst (join.inr K J) q) := .of_isPullback hJ.flip
  have := LeftFibration.fibration_of_kanComplex (pullback.fst (join.inr K J) q)
  have hX := IsPullback.of_hasPullback x (pullback.fst (join.inr K J) q)
  have : LeftFibration g := .of_isPullback sq.flip
  -- The inclusion of the part over `J` is right anodyne.
  have hinr : rightAnodyneExtensions (join.inr K J) := by
    have := join.isIso_inr (L := J) (Subcomplex.not_nonempty_bot (X := K))
    rw [← Category.id_comp (join.inr K J), ← join.inr_map (⊥ : K.Subcomplex).ι (𝟙 J)]
    rw [cancel_left_of_respectsIso rightAnodyneExtensions.{u}]
    exact join.rightAnodyneExtensions_map_id _ hx
  -- The part over `x`, as the fibre of `E` and as the fibre of `G`.
  have h₁ := hX.flip.paste_horiz hJ.flip
  rw [← join.inr_map (𝟙 K) x] at h₁
  let b := sq.flip.lift _ _ (h₁.w.trans (Category.assoc _ _ _).symm)
  have hb : b ≫ i = pullback.snd _ _ ≫ pullback.snd _ _ := sq.flip.lift_fst _ _ _
  have h₂ : IsPullback b (pullback.fst x (pullback.fst (join.inr K J) q)) g (join.inr K Δ[0]) :=
    .of_right (by rw [hb]; exact h₁) (sq.flip.lift_snd _ _ _) sq.flip
  have := (rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions.of_isPullback h₂.flip
      (join.rightAnodyneExtensions_inr K))).isWeakHomotopyEquivalence
  have := (anodyneExtensions.of_isPullback hX hx).isWeakHomotopyEquivalence
  have := (rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions.of_isPullback hJ hinr)).isWeakHomotopyEquivalence
  have : IsWeakHomotopyEquivalence (b ≫ i) := by rw [hb]; infer_instance
  exact .of_precomp b i

/-- For equivalent cocones `c` and `c'` under `p : K ⟶ S`, the inclusion of the part over `K` in the
total space over the cocone is a weak homotopy equivalence for `c` if it is one for `c'`. -/
theorem Edge.IsEquivalence.isWeakHomotopyEquivalence_pullback_map [Quasicategory S]
    (π : T ⟶ S) [LeftFibration π] {p : K ⟶ S} {c c' : (coslice p) _⦋0⦌} {e : Edge c c'}
    (he : e.IsEquivalence)
    (h : IsWeakHomotopyEquivalence (pullback.map p π (coslice.objEquiv c).val π
      (join.inl K Δ[0]) (𝟙 T) (𝟙 S) (by simp [(coslice.objEquiv c).property]) (by simp))) :
    IsWeakHomotopyEquivalence (pullback.map p π (coslice.objEquiv c').val π
      (join.inl K Δ[0]) (𝟙 T) (𝟙 S) (by simp [(coslice.objEquiv c').property]) (by simp)) := by
  obtain ⟨g, hg⟩ := (exists_extension_coherentIso_iff (yonedaEquiv.symm e.edge)).2 (by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 he
    simp)
  let ψ := (coslice.homEquiv g).val
  have hψ : join.inl K coherentIso ≫ ψ = p := (coslice.homEquiv g).property
  have key (i : Fin 2) (d : (coslice p) _⦋0⦌)
      (hd : stdSimplex.δ i ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm d)
      (hi : anodyneExtensions (stdSimplex.{u}.δ i)) :
      IsWeakHomotopyEquivalence (pullback.map p π (coslice.objEquiv d).val π
        (join.inl K Δ[0]) (𝟙 T) (𝟙 S) (by simp [(coslice.objEquiv d).property]) (by simp)) ↔
      IsWeakHomotopyEquivalence (pullback.map p π ψ π
        (join.inl K coherentIso) (𝟙 T) (𝟙 S) (by simp [hψ]) (by simp)) := by
    let x : Δ[0] ⟶ coherentIso.{u} := stdSimplex.δ i ≫ coherentIso.edgeInclusion
    have hx : anodyneExtensions x := comp_mem _ _ _ hi coherentIso.anodyneExtensions_edgeInclusion
    have hxd : join.map (𝟙 K) x ≫ ψ = (coslice.objEquiv d).val := by
      rw [coslice.objEquiv_apply, ← coslice.homEquiv_comp_coe]
      congr 2
      rw [Category.assoc, hg, hd]
    let m := pullback.map (coslice.objEquiv d).val π ψ π (join.map (𝟙 K) x) (𝟙 T) (𝟙 S)
      (by simp [hxd]) (by simp)
    have : LeftFibration (pullback.fst ψ π) := .of_isPullback (IsPullback.of_hasPullback ψ π).flip
    have sq : IsPullback (pullback.fst (coslice.objEquiv d).val π) m (join.map (𝟙 K) x)
        (pullback.fst ψ π) := by
      refine .flip (.of_right (h₁₂ := pullback.snd ψ π) (h₂₂ := ψ) (v₁₃ := π) ?_ (by simp [m])
        (IsPullback.of_hasPullback ψ π).flip)
      rw [hxd]
      simpa [m] using (IsPullback.of_hasPullback (coslice.objEquiv d).val π).flip
    have := LeftFibration.isWeakHomotopyEquivalence_of_isPullback_join_map hx _ sq
    have hm : pullback.map p π (coslice.objEquiv d).val π (join.inl K Δ[0]) (𝟙 T) (𝟙 S)
        (by simp [(coslice.objEquiv d).property]) (by simp) ≫ m =
        pullback.map p π ψ π (join.inl K coherentIso) (𝟙 T) (𝟙 S) (by simp [hψ]) (by simp) := by
      ext1 <;> simp [m]
    rw [← hm]
    exact ⟨fun _ ↦ inferInstance, fun _ ↦ .of_postcomp _ m⟩
  have h₀ : anodyneExtensions (stdSimplex.{u}.δ (1 : Fin 2)) := by
    rw [CosimplicialObject.δ, SimplexCategory.δ_one_eq_const]
    exact leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_zero 0)
  refine (key 0 c' ?_ (rightAnodyneExtensions_le_anodyneExtensions _
    rightAnodyneExtensions.δ_one_zero)).2 ((key 1 c ?_ h₀).1 h)
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]

/-- Let `π : T ⟶ S` be a left fibration. If the inclusion of the part over `K` in the total space
over a colimit cocone of `p : K ⟶ S` is a weak homotopy equivalence for one colimit cocone, then it
is one for every colimit cocone. -/
theorem coslice.IsColimit.isWeakHomotopyEquivalence_pullback_map [Quasicategory S]
    (π : T ⟶ S) [LeftFibration π] {p : K ⟶ S} {c c' : (coslice p) _⦋0⦌}
    (hc : coslice.IsColimit p c) (hc' : coslice.IsColimit p c')
    (h : IsWeakHomotopyEquivalence (pullback.map p π (coslice.objEquiv c).val π
      (join.inl K Δ[0]) (𝟙 T) (𝟙 S) (by simp [(coslice.objEquiv c).property]) (by simp))) :
    IsWeakHomotopyEquivalence (pullback.map p π (coslice.objEquiv c').val π
      (join.inl K Δ[0]) (𝟙 T) (𝟙 S) (by simp [(coslice.objEquiv c').property]) (by simp)) := by
  rw [coslice.isColimit_iff] at hc hc'
  obtain ⟨e⟩ := hc.nonempty_edge c'
  obtain ⟨s⟩ := hc.nonempty_invStruct hc' e
  exact s.isEquivalence.isWeakHomotopyEquivalence_pullback_map π h

end SSet
