/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
public import TauCeti.AlgebraicTopology.Quasicategory.Localization
public import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseZero
public import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction

/-!
# Initial vertices of comma quasicategories from transformations

Let `q : E ⟶ B` be a left fibration with initial vertex `e` over `b`, so that `E` is equivalent to
the undercategory `B_{b/}`, and let `E₀` be its base change along `R : K ⟶ B`, with projection
`k : E₀ ⟶ K`. A vertex of `E₀` is up to equivalence a vertex `x` of `K` with an arrow `b ⟶ R x`.
These arrows form a tautological homotopy `τ` from the constant map at `b` to `k ≫ R`.

Let `w` be a vertex of `E₀` with arrow `η : b ⟶ R (k w)`. If there is a homotopy
`t : const (k w) ⟶ k` whose composite `R t ∘ η` is homotopic to `τ`, and if every endomorphism of
`w` in `E₀` is an equivalence, then `w` is initial
(`SSet.LeftFibration.exists_tautologicalHomotopy`). Indeed `t` lifts to a transformation from the
constant functor at `w` to the identity of `E₀`.

It is enough to have `t` after restriction to a simplicial set of which `E₀` is a localization
(`SSet.LeftFibration.exists_tautologicalHomotopy_of_isLocalization`).

## Main declarations

* `SSet.LeftFibration.exists_edge_of_homMk_comp_eq`: lifting edges along left fibrations.
* `SSet.LeftFibration.exists_tautologicalHomotopy`: the criterion.
* `SSet.LeftFibration.exists_tautologicalHomotopy_of_isLocalization`: the criterion after a
  localization.

## References

* J. Lurie, *Higher Topos Theory*, §§1.2.12, 2.1.2.
* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet.LeftFibration

open HomotopyCategory

variable {E B E₀ K : SSet.{u}}

/-- **Lifting edges along a left fibration.** Let `f : e ⟶ x` and `g : e ⟶ y` be edges of the source
of a left fibration `p`. An edge `t : p x ⟶ p y` lifts to an edge `x ⟶ y` if the composite of `p f`
with `t` is homotopic to `p g`. -/
lemma exists_edge_of_homMk_comp_eq [B.Quasicategory] (p : E ⟶ B) [LeftFibration p]
    {e x y : E _⦋0⦌} (f : Edge e x) (g : Edge e y) {b b₁ b₂ : B _⦋0⦌} {f' : Edge b b₁}
    {t : Edge b₁ b₂} {g' : Edge b b₂} (hf : f'.edge = p.app _ f.edge)
    (hg : g'.edge = p.app _ g.edge) (h : homMk f' ≫ homMk t = homMk g') :
    ∃ t' : Edge x y, p.app _ t'.edge = t.edge := by
  obtain ⟨c⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 h
  obtain ⟨t', c', hc⟩ := Edge.exists_compStruct_of_exists_lift_horn_zero p c.simplex f g
    (c.d₂.trans hf) (c.d₁.trans hg) fun σ₀ _ hσ ↦ by
      have := (leftAnodyneExtensions.horn_ι (n := 2) (i := 0) (by decide)).hasLiftingProperty p
      have sq : CommSq σ₀ Λ[2, 0].ι p (yonedaEquiv.symm c.simplex) := ⟨hσ⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine ⟨t', ?_⟩
  rw [← c'.d₀, ← c.d₀, ← hc]
  exact NatTrans.naturality_apply p _ c'.simplex

/-- Two composable classes of edges compose to a third if their images under a faithful functor
do. -/
private lemma homMk_comp_homMk_eq_of_map {X Y : SSet.{u}} (f : X ⟶ Y)
    [(mapHomotopyCategory f).Faithful] {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    {x' y' z' : Y _⦋0⦌} {a' : Edge x' y'} {b' : Edge y' z'} {c' : Edge x' z'}
    (ha : a'.edge = f.app _ a.edge) (hb : b'.edge = f.app _ b.edge) (hc : c'.edge = f.app _ c.edge)
    (h : homMk a' ≫ homMk b' = homMk c') : homMk a ≫ homMk b = homMk c := by
  apply (mapHomotopyCategory f).map_injective
  rw [CategoryTheory.Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk]
  exact HomotopyCategory.homMk_comp_homMk_eq_of_edge_eq ha hb hc h

/-- Every class of edges between images of vertices under a full functor is the class of the image
of an edge. -/
private lemma exists_homMk_map_eq {X Y : SSet.{u}} [X.Quasicategory] (f : X ⟶ Y)
    [(mapHomotopyCategory f).Full] {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌} (hx : f.app _ x = x')
    (hy : f.app _ y = y') (t : Edge x' y') :
    ∃ t₀ : Edge x y, homMk ((t₀.map f).ofEq hx hy) = homMk t := by
  subst hx hy
  obtain ⟨g, hg⟩ := (mapHomotopyCategory f).map_surjective
    (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y) (homMk t)
  obtain ⟨t₀, rfl⟩ := homMk_surjective g
  exact ⟨t₀, (mapHomotopyCategory_map_homMk f t₀).symm.trans hg⟩

/-- Homotopic homotopies remain so after composition with a map. -/
lemma homMk_postcomp_eq {X Y Z : SSet.{u}} {f g : X ⟶ Y} {H H' : Homotopy f g} (R : Y ⟶ Z)
    (h : homMk ((ihomEdgeEquiv _ _).symm H) = homMk ((ihomEdgeEquiv _ _).symm H')) :
    homMk ((ihomEdgeEquiv _ _).symm (H.postcomp R)) =
      homMk ((ihomEdgeEquiv _ _).symm (H'.postcomp R)) := by
  have h' := congrArg (mapHomotopyCategory ((ihom X).map R)).map h
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h'
  have key {x y x' y' : ((ihom X).obj Z) _⦋0⦌} {a a' : Edge x y} {b b' : Edge x' y'}
      (hab : a.edge = b.edge) (hab' : a'.edge = b'.edge) (haa : homMk a = homMk a') :
      homMk b = homMk b' := by
    obtain rfl : x = x' := by rw [← a.src_eq, ← b.src_eq, hab]
    obtain rfl : y = y' := by rw [← a.tgt_eq, ← b.tgt_eq, hab]
    obtain rfl : a = b := Edge.ext hab
    obtain rfl : a' = b' := Edge.ext hab'
    exact haa
  have he (H : Homotopy f g) : (((ihomEdgeEquiv _ _).symm H).map ((ihom X).map R)).edge =
      ((ihomEdgeEquiv _ _).symm (H.postcomp R)).edge := by
    rw [Edge.map_edge, ihom_map_app_ihomEdgeEquiv_symm_edge, ihomEdgeEquiv_symm_apply_edge,
      Homotopy.postcomp_h]
  exact key (he H) (he H') h'

/-- Two edges out of an initial vertex with the same target are homotopic. -/
private lemma homMk_eq_of_isInitialVertex [E.Quasicategory] {e x : E _⦋0⦌}
    (he : E.IsInitialVertex e) (f g : Edge e x) : homMk f = homMk g := by
  obtain ⟨c⟩ := he.nonempty_compStruct f (Edge.id x) g
  rw [← homMk_comp_homMk c, homMk_id, Category.comp_id]

section

variable [E.Quasicategory] [B.Quasicategory] [E₀.Quasicategory] {g : E₀ ⟶ E} {k : E₀ ⟶ K}
  {q : E ⟶ B} {R : K ⟶ B} [LeftFibration q] {e : E _⦋0⦌} {b : B _⦋0⦌}

/-- **Initial vertices of comma quasicategories.** Let `E₀` be the base change along `R : K ⟶ B` of
a left fibration `q : E ⟶ B` with an initial vertex over `b`, with projection `k` to `K`. There is a
homotopy `τ` from the constant map at `b` to `k ≫ R` with the following properties. Every arrow
from `b` to a value `R x` is homotopic to the component of `τ` at a vertex of `E₀` over `x`. If a
component of `τ` is an equivalence, then the vertex of `E₀` lies over an initial vertex of `E`. Let
`w` be a vertex of `E₀` all of whose endomorphisms are equivalences. If there is a homotopy `t` from
the constant map at `k w` to `k` such that the composite of the component of `τ` at `w` with the
image of `t` under `R` is homotopic to `τ`, then `w` is an initial vertex of `E₀`. -/
theorem exists_tautologicalHomotopy (sq : IsPullback g k q R) (he : E.IsInitialVertex e)
    (hb : q.app _ e = b) :
    ∃ τ : Homotopy (const b : E₀ ⟶ B) (k ≫ R),
      (∀ {x : K _⦋0⦌} (η : Edge b (R.app _ x)), ∃ (w : E₀ _⦋0⦌) (η' : Edge b (R.app _ x)),
        k.app _ w = x ∧ η'.edge = (τ.component w).edge ∧ homMk η' = homMk η) ∧
      (∀ w, (τ.component w).IsEquivalence → E.IsInitialVertex (g.app _ w)) ∧
      ∀ {w : E₀ _⦋0⦌} (_ : ∀ f : Edge w w, f.IsEquivalence)
        (c : Homotopy (const b : E₀ ⟶ B) (const (k.app _ w) ≫ R))
        (_ : c.h = (const w : E₀ ⟶ E₀) ▷ Δ[1] ≫ τ.h) (t : Homotopy (const (k.app _ w)) k),
        homMk ((ihomEdgeEquiv _ _).symm c) ≫ homMk ((ihomEdgeEquiv _ _).symm (t.postcomp R)) =
          homMk ((ihomEdgeEquiv _ _).symm τ) → E₀.IsInitialVertex w := by
  subst hb
  have hc : ((ihom E₀).obj E).IsInitialVertex ((ihomObj₀Equiv E₀ E).symm (const e)) := by
    have := (isInitialVertex_constMaps_iff E₀ e).2 fun _ ↦ he
    rwa [← ihomObj₀Equiv_constMaps_app, Equiv.symm_apply_apply]
  obtain ⟨s'⟩ := hc.nonempty_edge ((ihomObj₀Equiv E₀ E).symm g)
  obtain ⟨s, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective s'
  refine ⟨Homotopy.mk' (s.h ≫ q) (by rw [← Category.assoc, s.h₀, const_comp])
    (by rw [← Category.assoc, s.h₁, sq.w]), fun {x} η ↦ ?_, fun w hw ↦ ?_,
      fun {w} hw c hc t ht ↦ ?_⟩
  · obtain ⟨y, hy, ε, hε⟩ := exists_edge_lift q η
    let ω : Δ[0] ⟶ E₀ := sq.lift (const y) (const x) (by rw [const_comp, const_comp, hy])
    have hg : g.app _ (yonedaEquiv ω) = y := by
      rw [← yonedaEquiv_comp, sq.lift_fst, yonedaEquiv_const]
    have hk : k.app _ (yonedaEquiv ω) = x := by
      rw [← yonedaEquiv_comp, sq.lift_snd, yonedaEquiv_const]
    let σ : Edge e y := (s.component (yonedaEquiv ω)).ofEq (by simp) hg
    refine ⟨yonedaEquiv ω, (σ.map q).ofEq rfl hy, hk, ?_, ?_⟩
    · refine (congrArg (q.app _) (Homotopy.component_edge s _)).trans (Eq.trans ?_
        (Homotopy.component_edge (Homotopy.mk' (s.h ≫ q) _ _) _).symm)
      exact ((congrArg yonedaEquiv (Category.assoc _ _ _)).symm.trans (yonedaEquiv_comp _ _)).symm
    · have h := congrArg (mapHomotopyCategory q).map (homMk_eq_of_isInitialVertex he σ ε)
      rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at h
      have key {a a' : B _⦋0⦌} (ha : a = a') {f f' : Edge (q.app _ e) a} (hf : homMk f = homMk f') :
          homMk (f.ofEq rfl ha) = homMk (f'.ofEq rfl ha) := by
        subst ha
        exact hf
      exact (key hy h).trans (congrArg homMk (Edge.ext hε))
  · have hs : ((s.component w).map q).IsEquivalence := by
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 hw
      refine (Homotopy.component_edge (Homotopy.mk' (s.h ≫ q) _ _) _).trans ?_
      refine Eq.trans ?_ (Edge.map_edge _ _).symm
      refine Eq.trans ?_ (congrArg (q.app _) (Homotopy.component_edge s _)).symm
      exact (congrArg yonedaEquiv (Category.assoc _ _ _)).symm.trans (yonedaEquiv_comp _ _)
    refine (((Edge.isEquivalence_map_iff_of_leftFibration q _).1 hs).isInitialVertex_iff).1 ?_
    rwa [show (const e : E₀ ⟶ E).app _ w = e by simp]
  let s₀ : Homotopy (const e : E₀ ⟶ E) (const (g.app _ w)) :=
    Homotopy.mk' ((const w : E₀ ⟶ E₀) ▷ Δ[1] ≫ s.h)
      (by rw [ι₀_comp_assoc, s.h₀, comp_const]) (by rw [ι₁_comp_assoc, s.h₁, const_comp])
  obtain ⟨t₁, ht₁⟩ := exists_edge_of_homMk_comp_eq ((ihom E₀).map q)
    ((ihomEdgeEquiv _ _).symm s₀) ((ihomEdgeEquiv _ _).symm s)
    (by
      rw [ihom_map_app_ihomEdgeEquiv_symm_edge, ihomEdgeEquiv_symm_apply_edge, hc]
      rfl)
    (by
      rw [ihom_map_app_ihomEdgeEquiv_symm_edge, ihomEdgeEquiv_symm_apply_edge]
      rfl) ht
  obtain ⟨t₂, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective t₁
  have hqR : t₂.h ≫ q = t.h ≫ R := by
    rw [ihom_map_app_ihomEdgeEquiv_symm_edge, ihomEdgeEquiv_symm_apply_edge,
      Homotopy.postcomp_h] at ht₁
    exact curry_injective (yonedaEquiv.injective ht₁)
  have h₀ : ι₀ ≫ sq.lift t₂.h t.h hqR = const w := sq.hom_ext
    (by rw [Category.assoc, sq.lift_fst, t₂.h₀, const_comp])
    (by rw [Category.assoc, sq.lift_snd, t.h₀, const_comp])
  have h₁ : ι₁ ≫ sq.lift t₂.h t.h hqR = 𝟙 E₀ := sq.hom_ext
    (by rw [Category.assoc, sq.lift_fst, t₂.h₁, Category.id_comp])
    (by rw [Category.assoc, sq.lift_snd, t.h₁, Category.id_comp])
  refine isInitialVertex_of_contraction_of_isEquivalence w _ h₀ h₁ ?_
  have key {x y : E₀ _⦋0⦌} (hx : x = w) (hy : y = w) (f : Edge x y) : f.IsEquivalence := by
    subst hx
    subst hy
    exact hw f
  exact key (by simp) (by simp) _

/-- **Initial vertices of comma quasicategories, after a localization.** In the situation of
`SSet.LeftFibration.exists_tautologicalHomotopy` let `ℓ : T ⟶ E₀` be a localization. It is enough to
have the homotopy `t` and the relation between `t` and `τ` after restriction along `ℓ`. -/
theorem exists_tautologicalHomotopy_of_isLocalization [K.Quasicategory] (sq : IsPullback g k q R)
    (he : E.IsInitialVertex e) (hb : q.app _ e = b) :
    ∃ τ : Homotopy (const b : E₀ ⟶ B) (k ≫ R),
      (∀ {x : K _⦋0⦌} (η : Edge b (R.app _ x)), ∃ (w : E₀ _⦋0⦌) (η' : Edge b (R.app _ x)),
        k.app _ w = x ∧ η'.edge = (τ.component w).edge ∧ homMk η' = homMk η) ∧
      (∀ w, (τ.component w).IsEquivalence → E.IsInitialVertex (g.app _ w)) ∧
      ∀ {T : SSet.{u}} {ℓ : T ⟶ E₀} {W : Set (T _⦋1⦌)} (_ : IsLocalization ℓ W) {w : E₀ _⦋0⦌}
        (_ : ∀ f : Edge w w, f.IsEquivalence)
        (c : Homotopy (const b : T ⟶ B) (const (k.app _ w) ≫ R))
        (_ : c.h = (const w : T ⟶ E₀) ▷ Δ[1] ≫ τ.h) (t : Homotopy (const (k.app _ w)) (ℓ ≫ k)),
        homMk ((ihomEdgeEquiv _ _).symm c) ≫ homMk ((ihomEdgeEquiv _ _).symm (t.postcomp R)) =
          homMk ((ihomEdgeEquiv _ _).symm (τ.precomp ℓ)) → E₀.IsInitialVertex w := by
  obtain ⟨τ, hτ', hτ'', hτ⟩ := exists_tautologicalHomotopy sq he hb
  refine ⟨τ, hτ', hτ'', fun {T ℓ W} hℓ {w} hw c hc t ht ↦ ?_⟩
  have hf (Z : SSet.{u}) [Z.Quasicategory] := (hℓ.fullyFaithfulMapHomotopyCategoryPreApp Z).faithful
  have := (hℓ.fullyFaithfulMapHomotopyCategoryPreApp K).full
  have hpre {Z : SSet.{u}} {f g : E₀ ⟶ Z} (H : Homotopy f g) {f' g' : T ⟶ Z} (H' : Homotopy f' g')
      (h : H'.h = ℓ ▷ Δ[1] ≫ H.h) : ((ihomEdgeEquiv f' g').symm H').edge =
        ((pre ℓ).app Z).app _ ((ihomEdgeEquiv f g).symm H).edge := by
    rw [ihomEdgeEquiv_symm_apply_edge, ihomEdgeEquiv_symm_apply_edge, ← yonedaEquiv_comp,
      curry_pre_app, h]
  obtain ⟨t₀', ht₀⟩ := exists_homMk_map_eq ((pre ℓ).app K)
    ((pre_app_app_ihomObj₀Equiv_symm ℓ (const (k.app _ w))).trans
      (congrArg _ (comp_const ..))) (pre_app_app_ihomObj₀Equiv_symm ℓ k)
    ((ihomEdgeEquiv _ _).symm t)
  obtain ⟨t₀, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective t₀'
  let t₁ : Homotopy (const (k.app _ w) : T ⟶ K) (ℓ ≫ k) :=
    Homotopy.mk' (ℓ ▷ Δ[1] ≫ t₀.h) (by rw [ι₀_comp_assoc, t₀.h₀, comp_const])
      (by rw [ι₁_comp_assoc, t₀.h₁])
  let c₀ : Homotopy (const b : E₀ ⟶ B) (const (k.app _ w) ≫ R) :=
    Homotopy.mk' ((const w : E₀ ⟶ E₀) ▷ Δ[1] ≫ τ.h) (by rw [ι₀_comp_assoc, τ.h₀, comp_const])
      (by rw [ι₁_comp_assoc, τ.h₁, ← Category.assoc, const_comp])
  have ht₁ : homMk ((ihomEdgeEquiv _ _).symm t₁) = homMk ((ihomEdgeEquiv _ _).symm t) := by
    rw [← ht₀]
    exact congrArg homMk (Edge.ext (hpre t₀ t₁ rfl))
  rw [← homMk_postcomp_eq R ht₁] at ht
  refine hτ hw c₀ rfl t₀ (homMk_comp_homMk_eq_of_map ((pre ℓ).app B) ?_ ?_ ?_ ht)
  · refine hpre c₀ c (hc.trans ?_)
    exact ((comp_whiskerRight_assoc ..).symm.trans
      (congrArg (· ▷ Δ[1] ≫ τ.h) (comp_const ..))).symm
  · exact hpre _ _ (by rw [Homotopy.postcomp_h, Homotopy.postcomp_h]; exact Category.assoc _ _ _)
  · exact hpre _ _ (Homotopy.precomp_h _ _)

end

end SSet.LeftFibration

end
