/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.ArrowFiber
public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Universal
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component

/-!
# Universal arrows from the category of arrows

Let `f : A ⟶ X` be a functor of quasicategories and `x` an object of `X`. We consider the comma
quasicategory of `f` over `x` whose objects are pairs of an object `c` of `A` and a vertex of
`Fun(Δ[1], X)` from `f c` to `x`. If it has a terminal object, given by an object `c₀` and an
arrow `ε : f c₀ ⟶ x`, then every arrow `f c ⟶ x` factors in the homotopy category as `ε ∘ f φ`
for a unique class `φ : c ⟶ c₀`.

## Main results

* `SSet.homMk_comp_homMk_of_edge_arrow`: an edge of `Fun(Δ[1], X)` gives a commutative square in
  the homotopy category.
* `SSet.leftComma.bijective_of_isTerminalVertex_arrow`: the universal property.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.1.5 and §5.2.4.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

namespace SSet

open HomotopyCategory

variable {A X Z : SSet.{u}}

/-- The vertex of `Fun(Δ[1], X)` given by an edge ends at the target of the edge. -/
lemma evalAt_one_app_arrow {a b : X _⦋0⦌} (e : Edge a b) :
    (evalAt (stdSimplex.obj₀Equiv.symm 1) X).app _
      ((ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e.edge)) = b := by
  have h : (yonedaEquiv.symm e.edge).app _ (yonedaEquiv (𝟙 Δ[1])) = e.edge := by
    rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rw [evalAt_app_ihomObj₀Equiv_symm]
  refine Eq.trans ?_ ((((yonedaEquiv.symm e.edge).naturality_apply (SimplexCategory.δ 0).op
    (yonedaEquiv (𝟙 Δ[1]))).trans (congrArg _ h)).trans e.tgt_eq)
  exact congrArg _ (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)

/-- An edge of `Fun(Δ[1], X)` between the vertices given by edges `e` and `e'` defines a
commutative square in the homotopy category. -/
theorem homMk_comp_homMk_of_edge_arrow [X.Quasicategory] {a b a' b' : X _⦋0⦌} {e : Edge a b}
    {e' : Edge a' b'} {k₀ : Edge a a'} {k₁ : Edge b b'} {v v' : ((ihom Δ[1]).obj X) _⦋0⦌}
    (E : Edge v v') (hv : v = (ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e.edge))
    (hv' : v' = (ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e'.edge))
    (h₀ : (evalAt (stdSimplex.obj₀Equiv.symm 0) X).app _ E.edge = k₀.edge)
    (h₁ : (evalAt (stdSimplex.obj₀Equiv.symm 1) X).app _ E.edge = k₁.edge) :
    homMk e ≫ homMk k₁ = homMk k₀ ≫ homMk e' := by
  subst hv hv'
  let H := ihomEdgeEquiv _ _ E
  let i : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.obj₀Equiv.symm 1) :=
      Edge.mk (yonedaEquiv (𝟙 Δ[1])) (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
        (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
  have hi {Y : SSet.{u}} (φ : Δ[1] ⟶ Y) : (i.map φ).edge = yonedaEquiv φ := by
    rw [Edge.map_edge]
    exact (yonedaEquiv_comp _ _).symm.trans (by rw [Category.id_comp])
  have hc (s : (Δ[1] : SSet.{u}) _⦋0⦌) : (H.component s).edge = (evalAt s X).app _ E.edge := by
    have h := ihomEdgeEquiv_symm_map_evalAt_edge _ H s
    rw [H.component_edge, ← h, Edge.map_edge, Equiv.symm_apply_apply]
  refine homMk_square_of_edge_eq (H.homMk_component_naturality i) ?_ ((hc _).trans h₁)
    ((hc _).trans h₀) ?_
  · rw [hi, Equiv.apply_symm_apply]
  · rw [hi, Equiv.apply_symm_apply]

private lemma homMk_eq_of_edge_eq {a b a' b' : X _⦋0⦌} {k l : Edge a b} {k' l' : Edge a' b'}
    (h : homMk k' = homMk l') (hk : k'.edge = k.edge) (hl : l'.edge = l.edge) :
    homMk k = homMk l := by
  obtain rfl : a' = a := by rw [← k.src_eq, ← hk, k'.src_eq]
  obtain rfl : b' = b := by rw [← k.tgt_eq, ← hk, k'.tgt_eq]
  rwa [Edge.ext hk, Edge.ext hl] at h

namespace leftComma

variable {f : A ⟶ X} {x : X _⦋0⦌} {P C : SSet.{u}} {a : P ⟶ (ihom Δ[1]).obj X} {t : P ⟶ Δ[0]}
  {p : C ⟶ A} {w : C ⟶ P}

/-- **The universal property of a terminal object of the category of arrows `f c ⟶ x`.** Let `P`
be the category of arrows of `X` with target `x`, and let `C` be the pullback of `P` along
`f : A ⟶ X`. If a terminal object of `C` is given by an arrow `ε : f c₀ ⟶ x`, then composition with
`ε` is a bijection from the classes of edges `c ⟶ c₀` to the classes of edges `f c ⟶ x`. -/
theorem bijective_of_isTerminalVertex_arrow [A.Quasicategory] [X.Quasicategory]
    (h : IsPullback a t (evalAt (stdSimplex.obj₀Equiv.symm 1) X) (const x))
    (h' : IsPullback w p (a ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X) f)
    {z : C _⦋0⦌} (hz : C.IsTerminalVertex z) {c₀ : A _⦋0⦌} (hc₀ : p.app _ z = c₀)
    (ε : Edge (f.app _ c₀) x)
    (hε : (w ≫ a).app _ z = (ihomObj₀Equiv _ _).symm (yonedaEquiv.symm ε.edge)) (c : A _⦋0⦌) :
    Function.Bijective fun φ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk c₀ ↦
      (mapHomotopyCategory f).map φ ≫ homMk ε := by
  let m : leftComma f x ⟶ P := h.lift (coconeArrow (coconeMap f x))
    (stdSimplex.isTerminalObj₀.from _) (by rw [coconeArrow_evalAt_one, inr_coconeMap])
  have hm : m ≫ a = coconeArrow (coconeMap f x) := h.lift_fst _ _ _
  let g : leftComma f x ⟶ C := h'.lift m (π f x) (by
    rw [reassoc_of% hm, coconeArrow_evalAt_zero, inl_coconeMap])
  have hg : g ≫ p = π f x := h'.lift_snd _ _ _
  have hg' : g ≫ w ≫ a = coconeArrow (coconeMap f x) := by
    rw [h'.lift_fst_assoc, hm]
  have hgv (v : (leftComma f x) _⦋0⦌) : (w ≫ a).app _ (g.app _ v) =
      (ihomObj₀Equiv _ _).symm (yonedaEquiv.symm (leg v).edge) :=
    (NatTrans.comp_app_apply _ _ _ _).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hg' (op ⦋0⦌)) v).trans
        (coconeArrow_app_of_comp_eq _ v _ (map_id_comp_coconeMap v)))
  have hgp (v : (leftComma f x) _⦋0⦌) : p.app _ (g.app _ v) = (π f x).app _ v := by
    rw [← NatTrans.comp_app_apply, hg]
  have hy {Y Y' : SSet.{u}} (q : Y ⟶ Y') {y y' : Y _⦋0⦌} (hq : q.app _ y = q.app _ y') :
      yonedaEquiv.symm y ≫ q = yonedaEquiv.symm y' ≫ q := by
    apply yonedaEquiv.injective
    rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨v₀, hv₀, hv₀'⟩ := exists_leg_edge_eq c₀ ε
  obtain rfl : g.app _ v₀ = z := yonedaEquiv.symm.injective <| h'.hom_ext
    (h.hom_ext (by
      rw [Category.assoc, Category.assoc]
      exact hy _ ((hgv v₀).trans (by rw [hv₀', hε]))) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (hy _ ((hgp v₀).trans (hv₀.trans hc₀.symm)))
  subst hv₀
  obtain rfl : leg v₀ = ε := Edge.ext hv₀'
  constructor
  · intro φ φ' hφ
    obtain ⟨k, rfl⟩ := homMk_surjective φ
    obtain ⟨k', rfl⟩ := homMk_surjective φ'
    obtain ⟨l, hl⟩ := homMk_surjective (homMk (k.map f) ≫ homMk (leg v₀))
    obtain ⟨v, rfl, hv⟩ := exists_leg_edge_eq c l
    obtain rfl : leg v = l := Edge.ext hv
    obtain ⟨e, he⟩ := exists_edge_of_comp_eq k hl.symm
    obtain ⟨e', he'⟩ := exists_edge_of_comp_eq k' (hφ.symm.trans hl.symm)
    have h₁ := congrArg (mapHomotopyCategory p).map
      (hz.isTerminalMk.hom_ext (homMk (e.map g)) (homMk (e'.map g)))
    have hk {k : Edge ((π f x).app _ v) ((π f x).app _ v₀)} {e : Edge v v₀}
        (he : (e.map (π f x)).edge = k.edge) : ((e.map g).map p).edge = k.edge := by
      rw [← he, Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, hg]
    exact homMk_eq_of_edge_eq h₁ (hk he) (hk he')
  · intro ψ
    obtain ⟨l, rfl⟩ := homMk_surjective ψ
    obtain ⟨v, rfl, hv⟩ := exists_leg_edge_eq c l
    obtain rfl : leg v = l := Edge.ext hv
    obtain ⟨E⟩ := hz.nonempty_edge (g.app _ v)
    let β : Edge ((π f x).app _ v) ((π f x).app _ v₀) := Edge.mk (p.app _ E.edge)
      ((E.map p).src_eq.trans (hgp _)) ((E.map p).tgt_eq.trans (hgp _))
    refine ⟨homMk β, ?_⟩
    have h₁ := homMk_comp_homMk_of_edge_arrow (E.map (w ≫ a)) (hgv v) (hgv v₀)
      (k₀ := β.map f) (k₁ := Edge.id x) ?_ ?_
    · rw [homMk_id, Category.comp_id] at h₁
      exact h₁.symm
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h'.w (op ⦋1⦌)) E.edge)
      simp only [Edge.map_edge, NatTrans.comp_app_apply]
    · refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app h.w (op ⦋1⦌))
        (w.app _ E.edge)).trans ?_)
      · simp only [Edge.map_edge, NatTrans.comp_app_apply]
      · rw [comp_const, Edge.id_edge, σ_zero_eq_yonedaEquiv_const,
          ← Equiv.apply_symm_apply yonedaEquiv (w.app _ E.edge), ← yonedaEquiv_comp, comp_const]

end leftComma

end SSet

end
