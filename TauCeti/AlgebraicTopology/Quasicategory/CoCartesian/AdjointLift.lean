/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.QuasiInverse
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingSpace
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Lifting diagrams through a left adjoint, over a base

Let `i : N ⟶ J` be a functor of quasicategories with a left adjoint, and let `P : J ⟶ S` be a
functor whose restriction to `N` is a categorical fibration. Let `T : K ⟶ J` be a diagram with a
universal arrow `r x : T x ⟶ i (a x)` for every vertex `x` of `K`, whose image in `S` is an
equivalence. Then there is a diagram `s : K ⟶ N` over the same diagram of `S` as `T`, together with
equivalences `a x ≃ s x`, whose values on edges are determined up to homotopy by the universal
arrows. More precisely, there is a natural transformation from `T` to `s ≫ i` whose components are
the universal arrows `r x`.

The composite of `T` with the left adjoint is a diagram which lies over that of `T` up to natural
equivalence only. We transport it along this natural equivalence, by lifting homotopies whose
components are equivalences.

## Main results

* `SSet.Homotopy.exists_comp`: homotopies can be composed.
* `SSet.Homotopy.exists_inverse`: a homotopy whose components are equivalences has an inverse.
* `SSet.QCat.exists_diagram_of_universalArrows`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.4.1.8 and 5.2.4.2.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

open HomotopyCategory

/-- A homotopy of maps to a quasicategory whose components are equivalences has an inverse, up to
homotopy. -/
theorem Homotopy.exists_inverse {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (H : Homotopy f g) (h : ∀ x, (H.component x).IsEquivalence) :
    ∃ J : Homotopy g f, ∀ x, homMk (H.component x) ≫ homMk (J.component x) = 𝟙 _ ∧
      homMk (J.component x) ≫ homMk (H.component x) = 𝟙 _ := by
  have h' : ((ihomEdgeEquiv f g).symm H).IsEquivalence := by
    rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
    intro x
    have := h x
    rwa [component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] at this
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 h'
  obtain ⟨e, he⟩ := homMk_surjective (inv (homMk ((ihomEdgeEquiv f g).symm H)))
  refine ⟨ihomEdgeEquiv g f e, fun x ↦
    ⟨homMk_component_comp_homMk_component_eq_id _ _ ?_ x,
      homMk_component_comp_homMk_component_eq_id _ _ ?_ x⟩⟩
  · rw [Equiv.symm_apply_apply, he, IsIso.hom_inv_id]
  · rw [Equiv.symm_apply_apply, he, IsIso.inv_hom_id]

/-- Homotopies of maps to a quasicategory can be composed. -/
theorem Homotopy.exists_comp {A B : SSet.{u}} [B.Quasicategory] {f g h : A ⟶ B}
    (H : Homotopy f g) (J : Homotopy g h) : ∃ U : Homotopy f h, ∀ x,
      homMk (H.component x) ≫ homMk (J.component x) = homMk (U.component x) := by
  obtain ⟨e, he⟩ := homMk_surjective
    (homMk ((ihomEdgeEquiv f g).symm H) ≫ homMk ((ihomEdgeEquiv g h).symm J))
  exact ⟨ihomEdgeEquiv f h e, homMk_component_comp_homMk_component_eq H J _
    (by rw [Equiv.symm_apply_apply, he])⟩

private lemma homMk_comp_eq_of_edge_eq {X : SSet.{u}} {x y z z' : X _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {f' : Edge y z'} {g : Edge x z} {g' : Edge x z'} (hf : f.edge = f'.edge)
    (hg : g.edge = g'.edge) (h : homMk e ≫ homMk f = homMk g) :
    homMk e ≫ homMk f' = homMk g' := by
  obtain rfl : z = z' := by rw [← f.tgt_eq, ← f'.tgt_eq, hf]
  obtain rfl : f = f' := Edge.ext hf
  obtain rfl : g = g' := Edge.ext hg
  exact h

section

variable {A B : Type*} [Category* A] [Category* B] (G : A ⥤ B) {X X' : B} {a a' b b' : A}

private lemma exists_isIso_of_bijective (u : X ⟶ G.obj a) (u' : X ⟶ G.obj a')
    (h : ∀ y, Function.Bijective fun f : a ⟶ y ↦ u ≫ G.map f)
    (h' : ∀ y, Function.Bijective fun f : a' ⟶ y ↦ u' ≫ G.map f) :
    ∃ f : a ⟶ a', IsIso f ∧ u ≫ G.map f = u' := by
  obtain ⟨f, h₁⟩ := (h _).surjective u'
  obtain ⟨f', h₂⟩ := (h' _).surjective u
  dsimp only at h₁ h₂
  refine ⟨f, ⟨f', (h _).injective ?_, (h' _).injective ?_⟩, h₁⟩
  · simp only [Functor.map_comp, reassoc_of% h₁, h₂, CategoryTheory.Functor.map_id,
      Category.comp_id]
  · simp only [Functor.map_comp, reassoc_of% h₂, h₁, CategoryTheory.Functor.map_id,
      Category.comp_id]

private lemma comp_eq_of_bijective (u : X ⟶ G.obj a) (u' : X' ⟶ G.obj a') (v : X ⟶ G.obj b)
    (v' : X' ⟶ G.obj b') (h : ∀ y, Function.Bijective fun f : a ⟶ y ↦ u ≫ G.map f)
    {f : a ⟶ b} {f' : a' ⟶ b'} {g : a ⟶ a'} {k : b ⟶ b'} {t : X ⟶ X'} (h₁ : u ≫ G.map f = v)
    (h₂ : u' ≫ G.map f' = v') (h₃ : u ≫ G.map g = t ≫ u') (h₄ : t ≫ v' = v ≫ G.map k) :
    f ≫ k = g ≫ f' := by
  refine (h _).injective ?_
  simp only [Functor.map_comp, reassoc_of% h₁, reassoc_of% h₃, h₂, h₄]

end

namespace QCat

variable {N J : QCat.{u}} {F : J ⟶ N} {G : N ⟶ J}

/-- **Lifting diagrams through a left adjoint, over a base.** -/
theorem exists_diagram_of_universalArrows (adj : Bicategory.Adjunction F G) {S K : SSet.{u}}
    [S.Quasicategory] (P : J.obj ⟶ S) [CategoricalFibration (G.hom ≫ P)] (T : K ⟶ J.obj)
    (a : K _⦋0⦌ → N.obj _⦋0⦌) (r : ∀ x, Edge (T.app _ x) (G.hom.app _ (a x)))
    (hr : ∀ x y, Function.Bijective fun f : HomotopyCategory.mk (a x) ⟶ HomotopyCategory.mk y ↦
      homMk (r x) ≫ (mapHomotopyCategory G.hom).map f)
    (hP : ∀ x, ((r x).map P).IsEquivalence) :
    ∃ (s : K ⟶ N.obj) (e : ∀ x, Edge (a x) (s.app _ x)), s ≫ G.hom ≫ P = T ≫ P ∧
      (∀ x, (e x).IsEquivalence) ∧
      (∀ x, ∃ c : Edge (P.app _ (T.app _ x)) (P.app _ (G.hom.app _ (s.app _ x))),
        c.edge = S.σ 0 (P.app _ (T.app _ x)) ∧
          homMk ((r x).map P) ≫ homMk (((e x).map G.hom).map P) = homMk c) ∧
      (∀ ⦃x y : K _⦋0⦌⦄ (f : Edge x y)
          (g : HomotopyCategory.mk (a x) ⟶ HomotopyCategory.mk (a y)),
        homMk (r x) ≫ (mapHomotopyCategory G.hom).map g = homMk (f.map T) ≫ homMk (r y) →
          homMk (e x) ≫ homMk (f.map s) = g ≫ homMk (e y)) ∧
      ∃ U : Homotopy T (s ≫ G.hom), ∀ x,
        homMk (r x) ≫ homMk ((e x).map G.hom) = homMk (U.component x) := by
  obtain ⟨H, hH⟩ := adj.exists_homotopy_unit
  -- The unit is a universal arrow.
  have hu (c : J.obj _⦋0⦌) (y : N.obj _⦋0⦌) : Function.Bijective
      fun f : HomotopyCategory.mk (F.hom.app _ c) ⟶ HomotopyCategory.mk y ↦
        homMk (H.component c) ≫ (mapHomotopyCategory G.hom).map f := by
    obtain ⟨e, he, he'⟩ := hH c
    have : H.component c = e := Edge.ext ((H.component_edge c).trans he.symm)
    rw [this]
    have h := (adj.mapHomotopyCategory.homEquiv (HomotopyCategory.mk c)
      (HomotopyCategory.mk y)).bijective
    refine (congrArg Function.Bijective (funext fun f ↦ ?_)).mp h
    erw [CategoryTheory.Adjunction.homEquiv_unit, he']
    rfl
  have hr' (x) (y : N.obj.HomotopyCategory) : Function.Bijective
      fun f : HomotopyCategory.mk (a x) ⟶ y ↦
        homMk (r x) ≫ (mapHomotopyCategory G.hom).map f := by
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact hr x y
  have hu' (c) (y : N.obj.HomotopyCategory) : Function.Bijective
      fun f : HomotopyCategory.mk (F.hom.app _ c) ⟶ y ↦
        homMk (H.component c) ≫ (mapHomotopyCategory G.hom).map f := by
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact hu c y
  let G' := mapHomotopyCategory G.hom
  let P' := mapHomotopyCategory P
  -- Compare the universal arrow `r x` with the unit.
  have hf (x) : ∃ f : HomotopyCategory.mk (a x) ⟶ HomotopyCategory.mk (F.hom.app _ (T.app _ x)),
      IsIso f ∧ homMk (r x) ≫ G'.map f = homMk (H.component (T.app _ x)) :=
    exists_isIso_of_bijective G' _ _ (hr' x) (hu' _)
  choose f₀ hf₀ hf₀' using hf
  let s₀ : K ⟶ N.obj := T ≫ F.hom
  let HS : Homotopy (T ≫ P) (s₀ ≫ G.hom ≫ P) := (H.precomp T).postcomp P
  have hS (x) : homMk (HS.component x) = P'.map (homMk (H.component (T.app _ x))) := by
    rw [Homotopy.component_postcomp]
    change P'.map (homMk ((H.precomp T).component x)) = _
    rw [Homotopy.component_precomp]
  have hS' (x) : homMk (HS.component x) = homMk ((r x).map P) ≫ P'.map (G'.map (f₀ x)) :=
    (hS x).trans ((congrArg P'.map (hf₀' x)).symm.trans (P'.map_comp _ _))
  have hPf (x) : IsIso (P'.map (G'.map (f₀ x))) := by
    have := hf₀ x
    infer_instance
  obtain ⟨J', hJ'⟩ := HS.exists_inverse fun x ↦ by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, hS']
    exact IsIso.comp_isIso' ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hP x))
      (hPf x)
  have hJe (x) : (J'.component x).IsEquivalence := by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    exact ⟨_, (hJ' x).2, (hJ' x).1⟩
  obtain ⟨L, hL₀, hLP, hL⟩ := exists_lift_homotopy_of_forall_vertex (G.hom ≫ P) s₀ J'.h J'.h₀
    (fun _ ↦ True) fun x ↦ by
      obtain ⟨y, g, hg, hg'⟩ := CategoricalFibration.exists_isEquivalence_lift
        (p := G.hom ≫ P) (s₀.app _ x) (J'.component x) (hJe x)
      exact ⟨y, g, hg.isCoCartesian _, trivial, hg'.trans (Homotopy.component_edge _ _)⟩
  let s : K ⟶ N.obj := ι₁ ≫ L
  have hs : s ≫ G.hom ≫ P = T ≫ P := by
    rw [Category.assoc, hLP, J'.h₁]
  let L' : Homotopy s₀ s := .mk' L hL₀ rfl
  have hL' (x) : ((L'.component x).map (G.hom ≫ P)).edge = (J'.component x).edge := by
    rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
      Category.assoc, Homotopy.mk'_h, hLP]
  have hLe (x) : (L'.component x).IsEquivalence := by
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ (G.hom ≫ P)).2 ⟨?_, ?_⟩
    · refine (hL x).1.of_edge_eq ?_
      rw [Edge.mk'_edge, Homotopy.component_edge, Homotopy.mk'_h]
    · exact (Edge.isEquivalence_iff_of_edge_eq (hL' x)).2 (hJe x)
  have hLi (x) : IsIso (homMk (L'.component x)) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hLe x)
  choose e he using fun x ↦ homMk_surjective (f₀ x ≫ homMk (L'.component x))
  refine ⟨s, e, hs, fun x ↦ ?_, fun x ↦ ?_, fun x y f g hg ↦ ?_, ?_⟩
  · rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, he]
    infer_instance
  · have h₁ : P.app _ (G.hom.app _ (s.app _ x)) = P.app _ (T.app _ x) :=
      congrArg (fun t ↦ t.app _ x) hs
    refine ⟨(Edge.id (P.app _ (T.app _ x))).ofEq rfl h₁.symm,
      (Edge.ofEq_edge _ _ _).trans (Edge.id_edge _), ?_⟩
    have h₂ : homMk ((r x).map P) ≫ homMk (((e x).map G.hom).map P) =
        homMk (HS.component x) ≫ homMk ((L'.component x).map (G.hom ≫ P)) := by
      change P'.map (homMk (r x)) ≫ P'.map (G'.map (homMk (e x))) = _
      rw [he]
      refine Eq.trans (Eq.trans ?_ (Category.assoc _ _ _).symm) (congrArg
        (· ≫ homMk ((L'.component x).map (G.hom ≫ P))) (hS' x)).symm
      exact congrArg (homMk ((r x).map P) ≫ ·)
        ((congrArg P'.map (G'.map_comp _ _)).trans (P'.map_comp _ _))
    exact h₂.trans (homMk_comp_eq_of_edge_eq (hL' x).symm (Edge.ofEq_edge _ _ _).symm
      ((hJ' x).1.trans (homMk_id _).symm))
  · rw [he, he, Category.assoc, ← L'.homMk_component_naturality, ← Category.assoc,
      ← Category.assoc]
    congr 1
    exact comp_eq_of_bijective G' _ _ _ _ (hr' x) (hf₀' x) (hf₀' y) hg
      (H.homMk_component_naturality (f.map T))
  · obtain ⟨U, hU⟩ := Homotopy.exists_comp (H.precomp T) (L'.postcomp G.hom)
    refine ⟨U, fun x ↦ ?_⟩
    rw [← hU, Homotopy.component_postcomp, Homotopy.component_precomp]
    change _ ≫ G'.map (homMk (e x)) = _ ≫ G'.map (homMk (L'.component x))
    rw [he]
    refine (congrArg (homMk (r x) ≫ ·) (G'.map_comp _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G'.map (homMk (L'.component x)))
      (hf₀' x))

end QCat

end SSet
