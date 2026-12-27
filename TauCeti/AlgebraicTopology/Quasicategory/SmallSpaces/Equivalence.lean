/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Colimit
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# Equivalences in the quasicategory of spaces

An edge of `smallSpaces` classifies a left fibration `E` over `Δ[1]`. It is an equivalence if the
inclusion of the fibre `E₀` in `E` is a weak homotopy equivalence
(`SSet.smallSpaces.isEquivalence_of_isWeakHomotopyEquivalence`), and in particular if `E` is
isomorphic over `Δ[1]` to a product `F ⊗ Δ[1]` (`SSet.smallSpaces.isEquivalence_of_iso`).
-/

public section

universe w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

/-- The restriction of a small left fibration along `f` may be replaced by any pullback in deciding
whether its map to the total space is a weak homotopy equivalence. -/
lemma SmallLeftFibration.isWeakHomotopyEquivalence_pullbackMap_iff_of_isPullback
    {K L G : SSet.{w + 1}} (E : SmallLeftFibration.{w} L) (f : K ⟶ L) {a : G ⟶ E.total} {b : G ⟶ K}
    (sq : IsPullback a b E.proj f) :
    IsWeakHomotopyEquivalence (E.pullbackMap f) ↔ IsWeakHomotopyEquivalence a := by
  have h := sq.isoIsPullback_hom_fst _ _ (E.isPullback_pullbackMap f)
  rw [← h]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ .of_precomp (sq.isoIsPullback _ _
    (E.isPullback_pullbackMap f)).hom _⟩

namespace smallSpaces

/-- **Recognition of equivalences of spaces.** An edge of the quasicategory of spaces is an
equivalence if the inclusion of the fibre over `0` in the total space of the left fibration over
`Δ[1]` which it classifies is a weak homotopy equivalence. -/
theorem isEquivalence_of_isWeakHomotopyEquivalence (e : Δ[1] ⟶ smallSpaces.{w})
    (h : IsWeakHomotopyEquivalence ((fibration e).pullbackMap (stdSimplex.δ 1))) :
    (Edge.mk' (yonedaEquiv e)).IsEquivalence := by
  let ψ : join Δ[0] Δ[0] ⟶ smallSpaces.{w} := (join.stdSimplexIso 0 0).hom ≫ e
  let c : (coslice (join.inl _ _ ≫ ψ)) _⦋0⦌ := coslice.objEquiv.symm ⟨ψ, rfl⟩
  have hc : (coslice.objEquiv c).val = ψ := by rw [Equiv.apply_symm_apply]
  have := small_sigma_stdSimplex.{w, w + 1} 0
  have hcol : coslice.IsColimit _ c := by
    refine isColimit_of_isWeakHomotopyEquivalence c ?_
    rw [hc]
    have key (E : SmallLeftFibration.{w} (join Δ[0] Δ[0]))
        (hE : E = (fibration e).pullback (join.stdSimplexIso 0 0).hom) :
        IsWeakHomotopyEquivalence (E.pullbackMap (join.inl _ _)) := by
      subst hE
      have sq := (fibration e).isPullback_pullbackMap (join.stdSimplexIso 0 0).hom
      have := sq.isIso_fst_of_isIso
      have sq' := (((fibration e).pullback (join.stdSimplexIso 0 0).hom).isPullback_pullbackMap
        (join.inl _ _)).paste_horiz sq
      rw [join.inl_comp_stdSimplexIso_zero_zero_hom] at sq'
      have := ((fibration e).isWeakHomotopyEquivalence_pullbackMap_iff_of_isPullback _ sq').1 h
      exact .of_postcomp _ ((fibration e).pullbackMap (join.stdSimplexIso 0 0).hom)
    exact key _ (fibration_comp _ _)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    ((coslice.isColimit_iff_isEquivalence_edge c (stdSimplex.obj₀Equiv.symm 0)).1 hcol)
  rw [coslice.edge_edge, hc, stdSimplex.isTerminalObj₀.hom_ext (const _) (𝟙 Δ[0]), join.map_id]
  simp [ψ]

/-- An edge of the quasicategory of spaces is an equivalence if the left fibration over `Δ[1]` which
it classifies is isomorphic to the product with a simplicial set. -/
theorem isEquivalence_of_iso (e : Δ[1] ⟶ smallSpaces.{w}) {F : SSet.{w + 1}}
    (g : F ⊗ Δ[1] ≅ (fibration e).total) (hg : g.hom ≫ (fibration e).proj = snd _ _) :
    (Edge.mk' (yonedaEquiv e)).IsEquivalence := by
  refine isEquivalence_of_isWeakHomotopyEquivalence e ?_
  have sq : IsPullback (F ◁ stdSimplex.δ 1 ≫ g.hom) (snd F Δ[0]) (fibration e).proj
      (stdSimplex.δ 1) := by
    refine .of_isLimit' ⟨by simp [hg]⟩ (Limits.PullbackCone.IsLimit.mk _
      (fun c ↦ lift (c.fst ≫ g.inv ≫ fst _ _) c.snd) (fun c ↦ ?_) (fun c ↦ by simp)
      fun c m h₁ h₂ ↦ ?_)
    · rw [← cancel_mono g.inv]
      have h := c.condition
      have hg' : g.inv ≫ snd _ _ = (fibration e).proj := by rw [← hg, Iso.inv_hom_id_assoc]
      ext1 <;> simp [← h, hg']
    · ext1
      · simp [← h₁]
      · simp [← h₂]
  rw [(fibration e).isWeakHomotopyEquivalence_pullbackMap_iff_of_isPullback _ sq]
  have h₀ : leftAnodyneExtensions (stdSimplex.{w + 1}.δ (1 : Fin 2)) := by
    rw [CosimplicialObject.δ, SimplexCategory.δ_one_eq_const]
    exact leftAnodyneExtensions_zero 0
  have : IsWeakHomotopyEquivalence (F ◁ stdSimplex.δ (1 : Fin 2)) :=
    (leftAnodyneExtensions_le_anodyneExtensions _ (h₀.whiskerLeft F)).isWeakHomotopyEquivalence
  infer_instance

end smallSpaces

end SSet
