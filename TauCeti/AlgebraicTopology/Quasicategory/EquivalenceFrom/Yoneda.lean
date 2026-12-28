/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg

/-!
# The Yoneda lemma for equivalences

Let `e : y ⟶ z` be an edge of a quasicategory `C` which is an equivalence as seen from `x`. Then
composition with `e` is a bijection `[x, y] ⟶ [x, z]` in the homotopy category
(`SSet.Edge.IsEquivalenceFrom.bijective_comp_homMk`). Hence `e` is an equivalence if it is one as
seen from `y` and `z` (`SSet.Edge.isEquivalence_of_isEquivalenceFrom`).
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

open HomotopyCategory

variable {C : SSet.{u}}

/-- A diagram on a simplicial set with a terminal vertex has a cocone whose leg at that vertex is
an equivalence. -/
private lemma exists_isIso_homMk_leg [Quasicategory C] {A : SSet.{u}} {a : A _⦋0⦌}
    (ha : A.IsTerminalVertex a) (i : A ⟶ C) :
    ∃ d : (coslice i) _⦋0⦌, IsIso (homMk (coslice.leg d a)) := by
  obtain ⟨d, hd⟩ := ha.exists_isColimit i
  refine ⟨d, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 ?_⟩
  have h : (coslice.edge d a).edge = (coslice.leg d a).edge := by
    rw [coslice.edge_edge, coslice.leg_edge, yonedaEquiv_symm_zero]
  exact (Edge.isEquivalence_iff_of_edge_eq h).1 ((ha.isColimit_iff_isEquivalence_edge d).1 hd)

/-- Vertices of `A ×_C C_{x/}` over a terminal vertex of `A` in the same connected component have
homotopic legs. -/
private lemma homMk_eq_of_π₀_mk_eq [Quasicategory C] {A : SSet.{u}} {a : A _⦋0⦌}
    (ha : A.IsTerminalVertex a) {i : A ⟶ C} {x : C _⦋0⦌} {v w : (comma i x) _⦋0⦌}
    (hv : (comma.π i x).app _ v = a) (hw : (comma.π i x).app _ w = a) (h : π₀.mk v = π₀.mk w)
    {z : C _⦋0⦌} {f g : Edge x z} (hf : (comma.leg v).edge = f.edge)
    (hg : (comma.leg w).edge = g.edge) : homMk f = homMk g := by
  obtain ⟨d, hd⟩ := exists_isIso_homMk_leg ha i
  obtain rfl : i.app _ a = z := by
    rw [← f.tgt_eq, ← hf, (comma.leg v).tgt_eq, hv]
  rw [← cancel_mono (homMk (coslice.leg d a))]
  have h' := comma.homMk_leg_comp_homMk_leg_eq d h
  exact homMk_comp_homMk_eq_comp_of_edge_eq hf (by rw [hv]) hg (by rw [hw]) h'

namespace Edge

variable [Quasicategory C] {x y z : C _⦋0⦌}

/-- **Equivalences as seen from a vertex are bijective on homotopy classes.** If `e : y ⟶ z` is an
equivalence as seen from `x`, then composition with `e` is a bijection from the morphisms
`x ⟶ y` of the homotopy category to the morphisms `x ⟶ z`. -/
theorem IsEquivalenceFrom.bijective_comp_homMk {e : Edge y z} (he : e.IsEquivalenceFrom x) :
    Function.Bijective fun g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦ g ≫ homMk e := by
  let i : Δ[1] ⟶ C := yonedaEquiv.symm e.edge
  let v : Edge (yonedaEquiv (stdSimplex.δ 1) : (Δ[1] : SSet.{u}) _⦋0⦌)
      (yonedaEquiv (stdSimplex.δ 0)) := Edge.mk (yonedaEquiv (𝟙 _))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id])
  have hve : (v.map i).edge = e.edge := by
    have hv : v.edge = yonedaEquiv (𝟙 _) := rfl
    rw [Edge.map_edge, hv, ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hy : i.app _ (yonedaEquiv (stdSimplex.δ 1)) = y := by
    rw [← (v.map i).src_eq, hve, e.src_eq]
  have hz : i.app _ (yonedaEquiv (stdSimplex.δ 0)) = z := by
    rw [← (v.map i).tgt_eq, hve, e.tgt_eq]
  have ht : (Δ[1] : SSet.{u}).IsTerminalVertex (yonedaEquiv (stdSimplex.δ 0)) := by
    convert stdSimplex.isTerminalVertex_last.{u} 1
    ext i
    fin_cases i
    rfl
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  have hpt : (stdSimplex.δ (1 : Fin 2)).app _ pt = yonedaEquiv (stdSimplex.δ 1) := by
    rw [← yonedaEquiv_comp, Category.id_comp]
  have h₀ (a b : (Δ[0] : SSet.{u}) _⦋0⦌) : a = b :=
    yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hbij := he.bijective_mapπ₀
  -- The vertices of the fibre over `0`.
  have hs (g : Edge x y) : ∃ s : (comma (stdSimplex.δ (1 : Fin 2) ≫ i) x) _⦋0⦌,
      (comma.leg s).edge = g.edge := by
    obtain ⟨s, -, hs⟩ := comma.exists_leg_edge_eq (i := stdSimplex.δ (1 : Fin 2) ≫ i) pt
      (g.ofEq rfl (by rw [NatTrans.comp_app_apply, hpt, hy]))
    exact ⟨s, hs⟩
  -- The edge from a vertex over `0` to its composite with `e`.
  have hst (s : (comma (stdSimplex.δ (1 : Fin 2) ≫ i) x) _⦋0⦌) (g : Edge x y)
      (hs : (comma.leg s).edge = g.edge) {t : (comma i x) _⦋0⦌}
      (ht : (comma.π i x).app _ t = yonedaEquiv (stdSimplex.δ 0)) {f : Edge x z}
      (hf : (comma.leg t).edge = f.edge) (h : homMk g ≫ homMk e = homMk f) :
      Nonempty (Edge ((comma.map (stdSimplex.δ (1 : Fin 2)) rfl).app _ s) t) := by
    have hπ : (comma.π i x).app _ ((comma.map (stdSimplex.δ (1 : Fin 2)) rfl).app _ s) =
        yonedaEquiv (stdSimplex.δ 1) := by
      rw [← NatTrans.comp_app_apply, comma.map_π, NatTrans.comp_app_apply, ← hpt]
      exact congrArg _ (h₀ _ _)
    exact comma.nonempty_edge_of_leg_edge_eq hπ (u := g.ofEq rfl hy.symm)
      ((comma.leg_map_edge _ _ _).trans hs) (v.ofEq rfl ht.symm)
      (homMk_comp_homMk_eq_of_edge_eq (e := g) (f := e) (g := f) rfl hve.symm hf.symm h)
  constructor
  · intro g g' h
    obtain ⟨g, rfl⟩ := homMk_surjective g
    obtain ⟨g', rfl⟩ := homMk_surjective g'
    obtain ⟨f, hf⟩ := homMk_surjective (homMk g ≫ homMk e)
    obtain ⟨s, hs₁⟩ := hs g
    obtain ⟨s', hs₁'⟩ := hs g'
    obtain ⟨t, ht₁, ht₂⟩ := comma.exists_leg_edge_eq (i := i) _ (f.ofEq rfl hz.symm)
    obtain ⟨a⟩ := hst s g hs₁ ht₁ ht₂ hf.symm
    obtain ⟨a'⟩ := hst s' g' hs₁' ht₁ ht₂ (h.symm.trans hf.symm)
    refine homMk_eq_of_π₀_mk_eq (isTerminalVertex_of_isTerminal stdSimplex.isTerminalObj₀ pt)
      (h₀ _ _)
      (h₀ _ _) (hbij.1 ?_) hs₁ hs₁'
    rw [mapπ₀_mk, mapπ₀_mk]
    exact (π₀.sound a).trans (π₀.sound a').symm
  · intro f
    obtain ⟨f, rfl⟩ := homMk_surjective f
    obtain ⟨t, ht₁, ht₂⟩ := comma.exists_leg_edge_eq (i := i) _ (f.ofEq rfl hz.symm)
    obtain ⟨c, hc⟩ := hbij.2 (π₀.mk t)
    induction c with | mk s => ?_
    have h₁ : i.app _ ((stdSimplex.δ (1 : Fin 2)).app _ ((comma.π _ x).app _ s)) = y := by
      rw [show (comma.π _ x).app _ s = pt from
        h₀ _ _, hpt, hy]
    let g : Edge x y := (comma.leg s).ofEq rfl (by rw [NatTrans.comp_app_apply, h₁])
    refine ⟨homMk g, ?_⟩
    obtain ⟨f', hf'⟩ := homMk_surjective (homMk g ≫ homMk e)
    obtain ⟨t', ht₁', ht₂'⟩ := comma.exists_leg_edge_eq (i := i) _ (f'.ofEq rfl hz.symm)
    obtain ⟨a⟩ := hst s g rfl ht₁' ht₂' hf'.symm
    refine hf'.symm.trans (homMk_eq_of_π₀_mk_eq ht ht₁' ht₁ ?_ ht₂' ht₂)
    rw [mapπ₀_mk] at hc
    exact (π₀.sound a).symm.trans hc

/-- **The Yoneda lemma for equivalences.** An edge `e : y ⟶ z` of a quasicategory is an equivalence
if it is one as seen from `y` and from `z`. -/
theorem isEquivalence_of_isEquivalenceFrom {e : Edge y z} (hy : e.IsEquivalenceFrom y)
    (hz : e.IsEquivalenceFrom z) : e.IsEquivalence := by
  obtain ⟨g, hg⟩ := hz.bijective_comp_homMk.2 (𝟙 _)
  refine (isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 ⟨g, ?_, hg⟩
  refine hy.bijective_comp_homMk.1 ?_
  dsimp only at hg ⊢
  rw [Category.assoc, hg, Category.comp_id, Category.id_comp]

end Edge

end SSet

end
