/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder

/-!
# Colimits in a split coequalizer of quasicategories

Let `d₀, d₁ : X₁ ⟶ X₀` and `q : X₀ ⟶ Y` be functors of quasicategories which form a split
coequalizer in the homotopy category of quasicategories: there are functors `s : Y ⟶ X₀` and
`t : X₀ ⟶ X₁` and natural equivalences `s ≫ q ≃ 𝟙`, `t ≫ d₀ ≃ 𝟙`, `t ≫ d₁ ≃ q ≫ s` and
`d₀ ≫ q ≃ d₁ ≫ q`. If `X₀` and `X₁` have colimits of some shape `K` that `d₀` and `d₁` preserve,
then `Y` has colimits of shape `K` and `q` preserves them.

This is the main step in the proof that the forgetful functor from quasicategories with `κ`-small
colimits to quasicategories satisfies the conditions of the Barr–Beck–Lurie theorem.

## Strategy of the proof

We may assume that `s ≫ q = 𝟙` and `t ≫ d₁ = q ≫ s`. The colimit of `g : K ⟶ Y` is `φ ≫ q`, where
`φ` is a colimit cocone of `g ≫ s`. The maps from `φ` to other cocones give a natural transformation
from the constant functor with value `φ ≫ q` to the identity functor of the coslice `Y_{g/}`. So
`φ ≫ q` is initial if the component at `φ ≫ q` is an equivalence. This component is the image under
`q` of the comparison from a colimit cocone to `φ ≫ q ≫ s = φ ≫ t ≫ d₁`. It is the image under
`d₁ ≫ q`, and hence up to equivalence under `d₀ ≫ q`, of the comparison `c` from a colimit cocone in
`X₁` to `φ ≫ t`. As `φ ≫ t ≫ d₀` is a colimit cocone, `d₀` sends `c` to an equivalence.

## Main definitions

* `SSet.IsSplitCoequalizer`: split coequalizers up to natural equivalence.

## Main results

* `SSet.IsSplitCoequalizer.hasColimitsOfShapes`, `SSet.IsSplitCoequalizer.preservesColimitsOfShapes`
  and `SSet.IsSplitCoequalizer.preservesColimitsOfShapes_comp_iff`.

## References

* P. Scholze, G. Stefanich, *Geometry and higher category theory*, Theorem 2.9.
* J. Lurie, *Higher Algebra*, §4.7.3.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SSet.HomotopyCategory MonoidalClosed

namespace SSet

variable {K X₁ X₀ Y : SSet.{u}} [Quasicategory X₁] [Quasicategory X₀] [Quasicategory Y]

/-- An initial vertex is the source of a natural transformation to the identity. -/
private lemma IsInitialVertex.exists_contraction {X : SSet.{u}} {x : X _⦋0⦌}
    (hx : X.IsInitialVertex x) : Nonempty (Homotopy (const x) (𝟙 X)) := by
  have sq : CommSq (initial.to _) (initial.to X) (coslice.π (yonedaEquiv.symm x)) (𝟙 X) :=
    ⟨initial.hom_ext _ _⟩
  have : Mono (initial.to X) := inferInstance
  have := (isInitialVertex_iff_rlp_monomorphisms_π x).1 hx _
    (MorphismProperty.monomorphisms.infer_property (initial.to X))
  let θ := (coslice.homEquiv sq.lift)
  refine ⟨.mk' (join.cylinderToCone X ≫ θ.val) ?_ ?_⟩
  · rw [join.ι₀_cylinderToCone_assoc, θ.property, yonedaEquiv_symm_zero, comp_const]
  · rw [join.ι₁_cylinderToCone_assoc, ← coslice.comp_π, sq.fac_right]

/-- Edges out of initial vertices to a fixed vertex are inverted together by a functor. -/
private lemma isEquivalence_map_of_isInitialVertex {X : SSet.{u}}
    {x x' y : X _⦋0⦌}
    (hx : X.IsInitialVertex x) (hx' : X.IsInitialVertex x') (e : Edge x y) (e' : Edge x' y)
    (f : X ⟶ Y) (he : (e.map f).IsEquivalence) : (e'.map f).IsEquivalence := by
  let i := hx'.isInitialMk.uniqueUpToIso hx.isInitialMk
  have h : homMk e' = i.hom ≫ homMk e := hx'.isInitialMk.hom_ext _ _
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at he ⊢
  change IsIso ((mapHomotopyCategory f).map (homMk e)) at he
  change IsIso ((mapHomotopyCategory f).map (homMk e'))
  rw [h, Functor.map_comp]
  infer_instance

/-- A natural equivalence is given by a homotopy whose components are equivalences. -/
lemma EquivalentFunctors.exists_homotopy {X : SSet.{u}} {f g : X ⟶ Y}
    (h : EquivalentFunctors f g) : ∃ H : Homotopy f g, ∀ x, (H.component x).IsEquivalence := by
  obtain ⟨e, he⟩ := iff_exists_edge.1 h
  exact ⟨ihomEdgeEquiv _ _ e, fun x ↦ by
    rw [Homotopy.component_eq_ofEq_map_evalAt, Equiv.symm_apply_apply]
    exact (Edge.isEquivalence_ofEq_iff _ _).2 (he.map _)⟩

/-- Equivalent functors invert the same edges. -/
lemma EquivalentFunctors.isEquivalence_map_iff {X : SSet.{u}} {f g : X ⟶ Y}
    (h : EquivalentFunctors f g) [Quasicategory X] {x y : X _⦋0⦌} (e : Edge x y) :
    (e.map f).IsEquivalence ↔ (e.map g).IsEquivalence := by
  obtain ⟨α, hα⟩ := iff_exists_edge.1 h
  let F : (⟨X, inferInstance⟩ : QCat.{u}) ⟶ ⟨Y, inferInstance⟩ := ObjectProperty.homMk f
  let G : (⟨X, inferInstance⟩ : QCat.{u}) ⟶ ⟨Y, inferInstance⟩ := ObjectProperty.homMk g
  let i : F ≅ G := (QCat.nonempty_iso_of_isEquivalence hα).some
  let i' : mapHomotopyCategory F.hom ≅ mapHomotopyCategory G.hom :=
    eqToIso (QCat.homotopyCategoryFunctor_obj F).symm ≪≫
      (QCat.homotopyCategoryFunctor _ _).mapIso i ≪≫ eqToIso (QCat.homotopyCategoryFunctor_obj G)
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
    Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  exact NatIso.isIso_map_iff i' (homMk e)

/-- Equivalent cocones are colimit cocones simultaneously. -/
lemma EquivalentFunctors.isColimitCocone_iff {φ ψ : join K Δ[0] ⟶ Y}
    (h : EquivalentFunctors φ ψ) : IsColimitCocone φ ↔ IsColimitCocone ψ :=
  have ⟨H, hH⟩ := h.exists_homotopy
  isColimitCocone_iff_of_homotopy H hH

/-- Colimit cocones under the same diagram are equivalent. -/
lemma IsColimitCocone.equivalentFunctors {Y : SSet.{u}} [Y.Quasicategory]
    {φ ψ : join K Δ[0] ⟶ Y} (hφ : IsColimitCocone φ) (hψ : IsColimitCocone ψ)
    (h : join.inl _ _ ≫ φ = join.inl _ _ ≫ ψ) : EquivalentFunctors φ ψ := by
  obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 (EquivalentFunctors.of_eq h)
  exact EquivalentFunctors.iff_exists_edge.2 (hφ.exists_isEquivalence hψ he)

section Strict

variable {s : Y ⟶ X₀} {q : X₀ ⟶ Y} {t : X₀ ⟶ X₁} {d₀ d₁ : X₁ ⟶ X₀}

/-- The cocone `φ ≫ f`, as a vertex of the coslice. -/
private noncomputable abbrev coconeVertex {X : SSet.{u}} (φ : join K Δ[0] ⟶ X) :
    (coslice (join.inl _ _ ≫ φ)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, rfl⟩

/-- The functor `q` inverts the comparison from a colimit cocone to `φ ≫ q ≫ s`. -/
private lemma isEquivalence_map_comparison (ht : t ≫ d₁ = q ≫ s)
    (H₀ : EquivalentFunctors (t ≫ d₀) (𝟙 X₀)) (H : EquivalentFunctors (d₀ ≫ q) (d₁ ≫ q))
    (h₁ : ∀ f : K ⟶ X₁, ∃ φ : join K Δ[0] ⟶ X₁, join.inl _ _ ≫ φ = f ∧ IsColimitCocone φ)
    (hd₀ : ∀ φ : join K Δ[0] ⟶ X₁, IsColimitCocone φ → IsColimitCocone (φ ≫ d₀))
    (hd₁ : ∀ φ : join K Δ[0] ⟶ X₁, IsColimitCocone φ → IsColimitCocone (φ ≫ d₁))
    {φ : join K Δ[0] ⟶ X₀} (hφ : IsColimitCocone φ)
    {c : (coslice (join.inl _ _ ≫ φ ≫ q ≫ s)) _⦋0⦌} (hc : coslice.IsColimit _ c)
    (e : Edge c (coconeVertex (φ ≫ q ≫ s))) :
    ((e.map (coslice.π _)).map q).IsEquivalence := by
  obtain ⟨c₁, hc₁⟩ := (exists_isColimitCocone_iff (join.inl _ _ ≫ φ ≫ t)).1 (h₁ _)
  obtain ⟨e₁⟩ := hc₁.nonempty_edge (coconeVertex (φ ≫ t))
  have hψ := (isColimitCocone_iff c₁).2 hc₁
  -- The comparison edge becomes an equivalence under `d₀`.
  have he₀ : ((e₁.map (coslice.π _)).map d₀).IsEquivalence := by
    let m := coslice.map (p := join.inl _ _ ≫ φ ≫ t) (𝟙 K) d₀ rfl
    have h : (e₁.map m).IsEquivalence := by
      refine coslice.IsColimit.isEquivalence ((isColimitCocone_comp_iff _ _ rfl).1 (hd₀ _ hψ))
        ((isColimitCocone_comp_iff _ _ rfl).1 ?_) _
      rw [Equiv.apply_symm_apply, Category.assoc,
        (H₀.comp_left φ).isColimitCocone_iff, Category.comp_id]
      exact hφ
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (h.map (coslice.π _))
    simp only [Edge.map_edge, ← NatTrans.comp_app_apply, m, coslice.map_π]
  have he₁ : ((e₁.map (coslice.π _)).map (d₁ ≫ q)).IsEquivalence :=
    (H.isEquivalence_map_iff _).1
      ((Edge.isEquivalence_iff_of_edge_eq (by simp)).1 (he₀.map q))
  let m := coslice.map (p := join.inl _ _ ≫ φ ≫ t) (q := join.inl _ _ ≫ φ ≫ q ≫ s) (𝟙 K) d₁
    (by rw [Category.id_comp, Category.assoc, Category.assoc, ht])
  have hm : m.app _ (coconeVertex (φ ≫ t)) = coconeVertex (φ ≫ q ≫ s) := by
    refine coslice.objEquiv.injective (Subtype.ext ?_)
    rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply, join.map_id,
      Category.id_comp, Category.assoc, ht]
  have hc₁' : coslice.IsColimit _ (m.app _ c₁) := (isColimitCocone_comp_iff _ _ _).1 (hd₁ _ hψ)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (isEquivalence_map_of_isInitialVertex
    ((coslice.isColimit_iff _).1 hc₁')
    ((coslice.isColimit_iff _).1 hc)
    ((e₁.map m).ofEq rfl hm) e (coslice.π _ ≫ q) ?_)
  · simp
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 he₁
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]
    refine Eq.trans ?_ (congrArg _ (Edge.ofEq_edge (e₁.map m) rfl hm).symm)
    rw [Edge.map_edge, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, coslice.map_π_assoc]

omit [Quasicategory X₀] in
/-- If `q` inverts the comparison to `φ ≫ q ≫ s`, then `φ ≫ q` is a colimit cocone. -/
private lemma isColimitCocone_comp_of_section (hs : s ≫ q = 𝟙 Y) {g : K ⟶ Y}
    {φ : join K Δ[0] ⟶ X₀} (hφ : IsColimitCocone φ) (hg : join.inl _ _ ≫ φ = g ≫ s)
    (h : ∀ {c : (coslice (join.inl _ _ ≫ φ ≫ q ≫ s)) _⦋0⦌} (_ : coslice.IsColimit _ c)
      (e : Edge c (coconeVertex (φ ≫ q ≫ s))), ((e.map (coslice.π _)).map q).IsEquivalence) :
    IsColimitCocone (φ ≫ q) := by
  have hg' : join.inl _ _ ≫ φ ≫ q = g := by
    rw [← Category.assoc, hg, Category.assoc, hs, Category.comp_id]
  have hg'' : join.inl _ _ ≫ φ = join.inl _ _ ≫ φ ≫ q ≫ s := by
    rw [hg, ← hg', Category.assoc, Category.assoc]
  let S : coslice g ⟶ coslice (join.inl _ _ ≫ φ ≫ q ≫ s) :=
    coslice.map (𝟙 K) s (by rw [Category.id_comp, ← hg', Category.assoc, Category.assoc])
  let T : coslice (join.inl _ _ ≫ φ ≫ q ≫ s) ⟶ coslice g :=
    coslice.map (𝟙 K) q (by rw [← hg'', hg, Category.assoc, hs, Category.comp_id,
      Category.id_comp])
  have hST : S ≫ T = 𝟙 _ := by
    have h (f : Y ⟶ Y) (hf : f = 𝟙 Y) (h : 𝟙 K ≫ g ≫ f = g) :
        coslice.map (p := g) (q := g) (𝟙 K) f h = 𝟙 _ := by
      subst hf
      exact coslice.map_id _
    exact (coslice.map_comp _ _ _ _ _ _).trans (h _ hs _)
  let a : (coslice g) _⦋0⦌ := coslice.objEquiv.symm ⟨φ ≫ q, hg'⟩
  let c : (coslice (join.inl _ _ ≫ φ ≫ q ≫ s)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, hg''⟩
  have hc : coslice.IsColimit _ c := (isColimitCocone_iff_of_eq hg'').1 hφ
  have hT : T.app _ c = a := by
    refine coslice.objEquiv.injective (Subtype.ext ?_)
    rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply, join.map_id,
      Category.id_comp]
  have hS : S.app _ a = coconeVertex (φ ≫ q ≫ s) := by
    refine coslice.objEquiv.injective (Subtype.ext ?_)
    rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply, join.map_id,
      Category.id_comp, Category.assoc]
  obtain ⟨H⟩ := ((coslice.isColimit_iff _).1 hc).exists_contraction
  rw [isColimitCocone_iff_of_eq hg', coslice.isColimit_iff]
  refine isInitialVertex_of_contraction_of_isEquivalence a (S ▷ Δ[1] ≫ H.h ≫ T) ?_ ?_ ?_
  · rw [ι₀_comp_assoc, H.h₀_assoc, const_comp, comp_const, hT]
  · rw [ι₁_comp_assoc, H.h₁_assoc, Category.id_comp, hST]
  · rw [← Edge.isEquivalence_map_iff_of_leftFibration (coslice.π g)]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (h hc ((H.component (S.app _ a)).ofEq
      (by simp [SimplexCategory.const_eq_id]) (by rw [NatTrans.id_app]; exact hS)))
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]
    refine (congrArg _ (congrArg _ (Edge.ofEq_edge _ _ _))).trans ?_
    rw [Homotopy.component_edge, Homotopy.component_edge]
    have h' : (Homotopy.mk' (S ▷ Δ[1] ≫ H.h ≫ T) (by
        rw [ι₀_comp_assoc, H.h₀_assoc, const_comp, comp_const, hT]) (by
        rw [ι₁_comp_assoc, H.h₁_assoc, Category.id_comp, hST])).h = S ▷ Δ[1] ≫ H.h ≫ T := rfl
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, ← yonedaEquiv_comp]
    refine congrArg yonedaEquiv ?_
    refine Eq.trans ?_ (congrArg (fun k ↦ (lift (const a) (𝟙 Δ[1]) ≫ k) ≫ coslice.π g) h').symm
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      lift_whiskerRight_assoc, const_comp, coslice.map_π]

private lemma isColimitCocone_comp_of_split (hs : s ≫ q = 𝟙 Y) (ht : t ≫ d₁ = q ≫ s)
    (H₀ : EquivalentFunctors (t ≫ d₀) (𝟙 X₀)) (H : EquivalentFunctors (d₀ ≫ q) (d₁ ≫ q))
    (h₁ : ∀ f : K ⟶ X₁, ∃ φ : join K Δ[0] ⟶ X₁, join.inl _ _ ≫ φ = f ∧ IsColimitCocone φ)
    (h₀ : ∀ f : K ⟶ X₀, ∃ φ : join K Δ[0] ⟶ X₀, join.inl _ _ ≫ φ = f ∧ IsColimitCocone φ)
    (hd₀ : ∀ φ : join K Δ[0] ⟶ X₁, IsColimitCocone φ → IsColimitCocone (φ ≫ d₀))
    (hd₁ : ∀ φ : join K Δ[0] ⟶ X₁, IsColimitCocone φ → IsColimitCocone (φ ≫ d₁))
    {φ : join K Δ[0] ⟶ X₀} (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ q) := by
  let g := join.inl _ _ ≫ φ ≫ q
  obtain ⟨ψ, hψ, hψ'⟩ := h₀ (g ≫ s)
  have hψq := isColimitCocone_comp_of_section hs hψ' hψ fun hc e ↦
    isEquivalence_map_comparison ht H₀ H h₁ hd₀ hd₁ hψ' hc e
  have hb : join.inl _ _ ≫ ψ = join.inl _ _ ≫ φ ≫ q ≫ s := by
    rw [hψ, Category.assoc, Category.assoc]
  let c : (coslice (join.inl _ _ ≫ φ ≫ q ≫ s)) _⦋0⦌ := coslice.objEquiv.symm ⟨ψ, hb⟩
  have hc : coslice.IsColimit _ c := (isColimitCocone_iff_of_eq hb).1 hψ'
  obtain ⟨e⟩ := hc.nonempty_edge (coconeVertex (φ ≫ q ≫ s))
  let T : coslice (join.inl _ _ ≫ φ ≫ q ≫ s) ⟶ coslice g :=
    coslice.map (𝟙 K) q (by simp only [Category.id_comp, Category.assoc, hs, Category.comp_id, g])
  have hT : T.app _ (coconeVertex (φ ≫ q ≫ s)) = coconeVertex (φ ≫ q) := by
    refine coslice.objEquiv.injective (Subtype.ext ?_)
    rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply, join.map_id,
      Category.id_comp, Category.assoc, Category.assoc, hs, Category.comp_id]
  have hTc : coslice.IsColimit g (T.app _ c) := by
    refine (isColimitCocone_comp_iff _ _ _).1 ?_
    rwa [Equiv.apply_symm_apply]
  rw [isColimitCocone_iff_of_eq rfl]
  have h := (hTc.isColimit_iff_isEquivalence_map_π (e.map T)).2
    ((Edge.isEquivalence_iff_of_edge_eq ?_).1
      (isEquivalence_map_comparison ht H₀ H h₁ hd₀ hd₁ hφ hc e))
  · rwa [hT] at h
  · rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, coslice.map_π]

end Strict

/-- The functors `d₀, d₁ : X₁ ⟶ X₀` and `q : X₀ ⟶ Y` form a *split coequalizer* up to natural
equivalence. -/
structure IsSplitCoequalizer {X₁ X₀ Y : SSet.{u}} (d₀ d₁ : X₁ ⟶ X₀) (q : X₀ ⟶ Y) : Prop where
  /-- The functor `q` coequalizes `d₀` and `d₁`. -/
  equivalentFunctors : EquivalentFunctors (d₀ ≫ q) (d₁ ≫ q)
  /-- There is a splitting. -/
  exists_splitting : ∃ (s : Y ⟶ X₀) (t : X₀ ⟶ X₁), EquivalentFunctors (s ≫ q) (𝟙 Y) ∧
    EquivalentFunctors (t ≫ d₀) (𝟙 X₀) ∧ EquivalentFunctors (t ≫ d₁) (q ≫ s)

namespace IsSplitCoequalizer

variable {ι : Type w'} {K : ι → SSet.{u}} {d₀ d₁ : X₁ ⟶ X₀} {q : X₀ ⟶ Y}

/-- Two functors which are equivalent on the source of a monomorphism. -/
private lemma exists_comp_eq {A B E : SSet.{u}} [Quasicategory E] (i : A ⟶ B) [Mono i] {f : B ⟶ E}
    {g : A ⟶ E} (h : EquivalentFunctors (i ≫ f) g) :
    ∃ f' : B ⟶ E, EquivalentFunctors f f' ∧ i ≫ f' = g := by
  obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 h
  obtain ⟨f', e', he', h'⟩ := exists_comp_eq_of_isEquivalence i f e he
  exact ⟨f', EquivalentFunctors.iff_exists_edge.2 ⟨e', he'⟩, h'⟩

/-- The case where the splittings are monomorphisms. -/
private lemma colimits_of_mono {s : Y ⟶ X₀} {t : X₀ ⟶ X₁} [Mono s] [Mono t]
    (hq : EquivalentFunctors (d₀ ≫ q) (d₁ ≫ q)) (hs : EquivalentFunctors (s ≫ q) (𝟙 Y))
    (ht₀ : EquivalentFunctors (t ≫ d₀) (𝟙 X₀)) (ht₁ : EquivalentFunctors (t ≫ d₁) (q ≫ s))
    (h₁ : HasColimitsOfShapes K X₁) (h₀ : HasColimitsOfShapes K X₀)
    (hd₀ : PreservesColimitsOfShapes K d₀) (hd₁ : PreservesColimitsOfShapes K d₁) :
    HasColimitsOfShapes K Y ∧ PreservesColimitsOfShapes K q := by
  obtain ⟨q', hq', hs'⟩ := exists_comp_eq s hs
  obtain ⟨d', hd', ht'⟩ := exists_comp_eq t (ht₁.trans (hq'.comp_right s))
  have hp : PreservesColimitsOfShapes K q' := fun i φ hφ ↦
    isColimitCocone_comp_of_split hs' ht' ht₀ ((hq'.symm.comp_left d₀).trans
      (hq.trans ((hd'.comp_right q).trans (hq'.comp_left d')))) (h₁ i) (h₀ i) (hd₀ i)
      ((hd'.preservesColimitsOfShapes_iff K).1 hd₁ i) hφ
  refine ⟨fun i g ↦ ?_, (hq'.preservesColimitsOfShapes_iff K).2 hp⟩
  obtain ⟨φ, hφ, hφ'⟩ := h₀ i (g ≫ s)
  exact ⟨φ ≫ q', by rw [← Category.assoc, hφ, Category.assoc, hs', Category.comp_id],
    hp i φ hφ'⟩

/-- A functor is, up to a categorical equivalence, a monomorphism. -/
private lemma exists_mono {A B : SSet.{u}} [Quasicategory B] (f : A ⟶ B) :
    ∃ (B' : SSet.{u}) (_ : Quasicategory B') (i : A ⟶ B') (p : B' ⟶ B) (σ : B ⟶ B'), Mono i ∧
      i ≫ p = f ∧ EquivalentFunctors (p ≫ σ) (𝟙 _) ∧ EquivalentFunctors (σ ≫ p) (𝟙 _) ∧
      ∀ {ι : Type w'} (K : ι → SSet.{u}), (HasColimitsOfShapes K B → HasColimitsOfShapes K B') ∧
        PreservesColimitsOfShapes K p ∧ PreservesColimitsOfShapes K σ := by
  let d := MorphismProperty.factorizationData (.monomorphisms SSet.{u})
    modelCategoryQuillen.I.rlp f
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp d.p := by
    rw [rlp_monomorphisms]
    exact d.hp
  have : InnerFibration d.p := (CategoricalFibration.of_rlp_monomorphisms hp).toInnerFibration
  have := quasicategory_of_innerFibration d.p
  let P : (⟨d.Z, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk d.p
  have hP : QCat.IsCategoricalEquivalence P := .of_rlp_monomorphisms hp
  obtain ⟨σ, hσ, hσ'⟩ := hP.exists_equivalentFunctors
  refine ⟨d.Z, inferInstance, d.i, d.p, σ, d.hi, d.fac, hσ, hσ', fun K ↦
    ⟨fun h i g ↦ ?_, hP.preservesColimitsOfShapes K, .of_comp_right hP
      ((hσ'.preservesColimitsOfShapes_iff K).2 fun i φ hφ ↦ by rwa [Category.comp_id])⟩⟩
  obtain ⟨c, hc, -⟩ := hP.exists_isColimit g ((exists_isColimitCocone_iff _).1 (h i _))
  exact (exists_isColimitCocone_iff _).2 ⟨c, hc⟩

private lemma colimits (h : IsSplitCoequalizer d₀ d₁ q)
    (h₁ : HasColimitsOfShapes K X₁) (h₀ : HasColimitsOfShapes K X₀)
    (hd₀ : PreservesColimitsOfShapes K d₀) (hd₁ : PreservesColimitsOfShapes K d₁) :
    HasColimitsOfShapes K Y ∧ PreservesColimitsOfShapes K q := by
  obtain ⟨hq, s, t, hs, ht₀, ht₁⟩ := h
  obtain ⟨X₀', _, s', p, σ, _, rfl, hp, hσ, hK⟩ := exists_mono.{w'} s
  obtain ⟨X₁', _, t', r, ρ, _, ht', -, -, hK'⟩ := exists_mono.{w'} (p ≫ t)
  have hq' : EquivalentFunctors (σ ≫ p ≫ q) q := by
    simpa using hσ.comp_right q
  have := colimits_of_mono (q := p ≫ q) (d₀ := r ≫ d₀ ≫ σ) (d₁ := r ≫ d₁ ≫ σ) (s := s') (t := t')
    (K := K)
    ?_ ?_ ?_ ?_ ((hK' K).1 h₁) ((hK K).1 h₀) ((hK' K).2.1.comp (hd₀.comp (hK K).2.2))
    ((hK' K).2.1.comp (hd₁.comp (hK K).2.2))
  · exact ⟨this.1, (hq'.preservesColimitsOfShapes_iff K).1 ((hK K).2.2.comp this.2)⟩
  · simpa using ((hq'.comp_left d₀).trans (hq.trans (hq'.symm.comp_left d₁))).comp_left r
  · simpa using hs
  · have := (ht₀.comp_right σ).comp_left p
    rw [reassoc_of% ht']
    simpa using this.trans (by simpa using hp)
  · have := (ht₁.comp_right σ).comp_left p
    rw [reassoc_of% ht']
    simpa using this.trans (by simpa using hp.comp_left (p ≫ q ≫ s'))

variable (h : IsSplitCoequalizer d₀ d₁ q)
include h

/-- **Colimits in a split coequalizer.** If `X₀` and `X₁` have colimits of shapes `K` that `d₀` and
`d₁` preserve, then their split coequalizer has colimits of shapes `K`. -/
theorem hasColimitsOfShapes (h₁ : HasColimitsOfShapes K X₁) (h₀ : HasColimitsOfShapes K X₀)
    (hd₀ : PreservesColimitsOfShapes K d₀) (hd₁ : PreservesColimitsOfShapes K d₁) :
    HasColimitsOfShapes K Y := (h.colimits h₁ h₀ hd₀ hd₁).1

/-- If `X₀` and `X₁` have colimits of shapes `K` that `d₀` and `d₁` preserve, then the projection to
the split coequalizer preserves them. -/
theorem preservesColimitsOfShapes (h₁ : HasColimitsOfShapes K X₁) (h₀ : HasColimitsOfShapes K X₀)
    (hd₀ : PreservesColimitsOfShapes K d₀) (hd₁ : PreservesColimitsOfShapes K d₁) :
    PreservesColimitsOfShapes K q := (h.colimits h₁ h₀ hd₀ hd₁).2

/-- A functor out of the split coequalizer preserves colimits of shapes `K` if and only if the
composite with the projection does. -/
theorem preservesColimitsOfShapes_comp_iff (h₁ : HasColimitsOfShapes K X₁)
    (h₀ : HasColimitsOfShapes K X₀) (hd₀ : PreservesColimitsOfShapes K d₀)
    (hd₁ : PreservesColimitsOfShapes K d₁) {W : SSet.{u}} [Quasicategory W] {F : Y ⟶ W} :
    PreservesColimitsOfShapes K (q ≫ F) ↔ PreservesColimitsOfShapes K F := by
  have hq := h.preservesColimitsOfShapes h₁ h₀ hd₀ hd₁
  refine ⟨fun hF i φ hφ ↦ ?_, hq.comp⟩
  obtain ⟨-, s, -, hs, -⟩ := h
  obtain ⟨ψ, hψ, hψ'⟩ := h₀ i (join.inl _ _ ≫ φ ≫ s)
  -- The diagrams of `ψ ≫ q` and `φ` are equivalent, and both are colimit cocones.
  have h₂ : EquivalentFunctors (join.inl _ _ ≫ ψ ≫ q) (join.inl _ _ ≫ φ) := by
    rw [reassoc_of% hψ]
    simpa using hs.comp_left (join.inl _ _ ≫ φ)
  obtain ⟨b, hb⟩ := (hq i ψ hψ').exists_isEquivalence_of_homotopy hφ h₂.exists_homotopy
  have h₃ : EquivalentFunctors (ψ ≫ q) φ := EquivalentFunctors.iff_exists_edge.2 ⟨b, hb⟩
  have h₄ := hF i ψ hψ'
  rw [← Category.assoc] at h₄
  exact (h₃.comp_right F).isColimitCocone_iff.1 h₄

end IsSplitCoequalizer

end SSet
