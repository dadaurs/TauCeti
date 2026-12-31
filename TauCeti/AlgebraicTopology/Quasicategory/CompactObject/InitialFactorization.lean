/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FilteredFactorization
import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Slice.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Slice.ToEdge
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join

/-!
# Factorization through filtered diagrams in undercategories

Let `r : Y ⟶ C` be a left fibration whose source has an initial object `y₀`, for example the
projection of an undercategory `C_{a/}`. Let `q` be a `κ`-filtered diagram in `Y` with a cocone
whose image in `C` is a colimit cocone. If `r y₀` and `r b` are `κ`-compact in `C`, then every map
from `b` to the vertex of the cocone factors in `Y` through an object of the diagram
(`SSet.IsCardinalCompact.exists_homMk_comp_homMk_leg_eq_of_leftFibration`).

For the undercategory `C_{a/}` this says that an extension along `a ⟶ b` of a map from `a` to a
filtered colimit exists at a stage of the colimit if it exists for the colimit. It is a consequence
of the commutation of filtered colimits with pullbacks of spaces.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.3.3 and 5.4.5.15.
-/

public section

universe w u

open CategoryTheory Simplicial

namespace SSet

open HomotopyCategory

variable {X S K : SSet.{u}}

/-- The functor induced by a left fibration on slices is a left fibration. -/
instance slice.leftFibration_map_id (p : X ⟶ S) [LeftFibration p] (σ : K ⟶ X) {τ : K ⟶ S}
    (h : 𝟙 K ≫ σ ≫ p = τ) : LeftFibration (slice.map (𝟙 K) p h) := by
  obtain rfl : σ ≫ p = τ := by simpa using h
  let j := (⊥ : K.Subcomplex).ι
  have := slice.isIso_π (p := j ≫ σ) Subcomplex.not_nonempty_bot
  have := slice.isIso_π (p := j ≫ σ ≫ p) Subcomplex.not_nonempty_bot
  have : LeftFibration (slice.map (q := j ≫ σ ≫ p) (𝟙 _) p (by simp) :
      slice (j ≫ σ) ⟶ slice (j ≫ σ ≫ p)) :=
    LeftFibration.of_isPullback (f := slice.π _) (g := slice.π _)
      (.of_horiz_isIso ⟨(slice.map_π _ _ _).symm⟩)
  have : LeftFibration (Limits.pullback.snd (slice.map (q := j ≫ σ ≫ p) (𝟙 _) p (by simp) :
      slice (j ≫ σ) ⟶ slice (j ≫ σ ≫ p)) (slice.map (p := σ ≫ p) j (𝟙 S) (by simp))) :=
    LeftFibration.of_isPullback (IsPullback.of_hasPullback _ _)
  have e : slice.restrictionMap j p σ ≫ Limits.pullback.snd _ _ = slice.map (𝟙 K) p h :=
    slice.restrictionMap_snd j p σ
  rw [← e]
  infer_instance

namespace slice

variable {x : X _⦋0⦌}

/-- An object of a slice is determined by its underlying edge. -/
private lemma eq_of_toEdge_edge_eq {v v' : (slice (const x : Δ[0] ⟶ X)) _⦋0⦌}
    (h : (toEdge v).edge = (toEdge v').edge) : v = v' := by
  rw [toEdge_edge, toEdge_edge] at h
  refine objEquiv.injective (Subtype.ext ?_)
  exact (cancel_epi (join.stdSimplexIso 0 0).inv).1 (yonedaEquiv.injective h)

/-- A triangle over `x` is an edge of the slice. -/
private lemma nonempty_edge {v v' : (slice (const x : Δ[0] ⟶ X)) _⦋0⦌} {a b : X _⦋0⦌}
    {e : Edge a b} {f : Edge b x} {g : Edge a x} (h : Edge.CompStruct e f g)
    (hv : (toEdge v).edge = g.edge) (hv' : (toEdge v').edge = f.edge) : Nonempty (Edge v v') := by
  obtain rfl : (slice.π _).app _ v = a := by rw [← (toEdge v).src_eq, hv, g.src_eq]
  obtain ⟨q, -, hq, hq'⟩ := exists_edge_of_compStruct v e f h (hv.symm.trans (toEdge_edge_eq_leg v))
  rwa [eq_of_toEdge_edge_eq ((toEdge_edge_eq_leg q).trans (hq.trans hv'.symm))] at hq'

end slice

variable {Y C J : SSet.{u}} [Quasicategory Y] [Quasicategory C]

/-- **Factorization through a stage of a filtered colimit in an undercategory.** Let `r : Y ⟶ C` be
a left fibration and `y₀` an initial object of `Y`. Let `c` be a cocone of a `κ`-filtered diagram
`p` in `Y` whose image in `C` is a colimit cocone. If `r y₀` and `r b` are `κ`-compact, then every
map from `b` to the vertex of `c` factors through a leg of `c`. -/
theorem IsCardinalCompact.exists_homMk_comp_homMk_leg_eq_of_leftFibration {κ : Cardinal.{w}}
    [Fact κ.IsRegular] [Small.{w} (Σ n : ℕ, J _⦋n⦌)] [J.IsCardinalFiltered κ] (r : Y ⟶ C)
    [LeftFibration r] {y₀ b : Y _⦋0⦌} (h₀ : Y.IsInitialVertex y₀)
    [IsCardinalCompact (r.app _ y₀) κ] [IsCardinalCompact (r.app _ b) κ] {p : J ⟶ Y}
    {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit (p ≫ r)
      ((coslice.map (𝟙 J) r (Category.id_comp _)).app _ c))
    (α : Edge b ((coslice.π p).app _ c)) :
    ∃ (j : J _⦋0⦌) (β : Edge b (p.app _ j)), homMk β ≫ homMk (coslice.leg c j) = homMk α := by
  let x : Y _⦋0⦌ := (coslice.π p).app _ c
  have hx : join.inr _ _ ≫ (coslice.objEquiv c).val = const x := by
    refine yonedaEquiv.injective ((coslice.π_app _).symm.trans ?_)
    exact (yonedaEquiv_const x).symm
  let T := slice.map (p := (const x : Δ[0] ⟶ Y)) (q := const (r.app _ x)) (𝟙 _) r
    (by rw [Category.id_comp, const_comp])
  let q : J ⟶ slice (const x : Δ[0] ⟶ Y) := slice.homEquiv.symm ⟨(coslice.objEquiv c).val, hx⟩
  have hq (j : J _⦋0⦌) : (slice.toEdge (q.app _ j)).edge = (coslice.leg c j).edge := by
    rw [slice.toEdge_edge, slice.objEquiv_app_coe, Equiv.apply_symm_apply, coslice.leg_edge]
  have hx₁ : join.inr _ _ ≫ (coslice.objEquiv ((coslice.map (𝟙 J) r (Category.id_comp _)).app _
      c)).val = const (r.app _ x) := by
    rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp, reassoc_of% hx, const_comp]
  have hqT : q ≫ T = slice.homEquiv.symm ⟨_, hx₁⟩ := by
    refine slice.hom_ext ?_
    rw [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp]
  -- The initial object and `b`, as objects of the slice over the vertex `x` of the cocone.
  obtain ⟨ε⟩ := h₀.nonempty_edge x
  obtain ⟨v₀, hv₀, hv₀'⟩ := slice.exists_toEdge_edge_eq ε
  obtain ⟨v, hv, hv'⟩ := slice.exists_toEdge_edge_eq α
  obtain ⟨u⟩ := h₀.nonempty_edge b
  obtain ⟨f⟩ := slice.nonempty_edge (h₀.nonempty_compStruct u α ε).some hv₀' hv'
  have hT (w : (slice (const x : Δ[0] ⟶ Y)) _⦋0⦌) :
      (slice.π _).app _ (T.app _ w) = r.app _ ((slice.π _).app _ w) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (slice.map_π _ _ _) (Opposite.op ⦋0⦌)) w
  have key (w : (slice (const x : Δ[0] ⟶ Y)) _⦋0⦌)
      [h : IsCardinalCompact (r.app _ ((slice.π _).app _ w)) κ] :
      IsWeaklyContractible (comma (q ≫ T) (T.app _ w)) := by
    rw [← hT w] at h
    rw [hqT]
    exact isWeaklyContractible_comma_homEquiv_symm (κ := κ) hc hx₁ (T.app _ w)
  have : IsCardinalCompact (r.app _ ((slice.π _).app _ v₀)) κ := by rwa [hv₀]
  have : IsCardinalCompact (r.app _ ((slice.π _).app _ v)) κ := by rwa [hv]
  have hne : (comma q v₀).Nonempty := by
    obtain ⟨j⟩ := IsCardinalFiltered.nonempty (K := J) (κ := κ) (Fact.out : κ.IsRegular).ne_zero
    obtain ⟨t⟩ := h₀.nonempty_edge (p.app _ j)
    exact comma.nonempty_iff.2 ⟨j, slice.nonempty_edge
      (h₀.nonempty_compStruct t (coslice.leg c j) ε).some hv₀' (hq j)⟩
  obtain ⟨j, e, g, ⟨hg⟩⟩ := exists_factorization_of_isCardinalFiltered (κ := κ) hne
    (key v).nonempty (key v₀) (f.map T)
  obtain ⟨g', -⟩ := LeftFibration.exists_edge_of_homMk_comp_eq T f e (f' := f.map T) (t := g)
    (g' := e.map T) (Edge.map_edge _ _) (Edge.map_edge _ _) (homMk_comp_homMk hg)
  have hj : (slice.π _).app _ (q.app _ j) = p.app _ j := by
    rw [← (slice.toEdge (q.app _ j)).src_eq, hq, (coslice.leg c j).src_eq]
  exact ⟨j, (g'.map (slice.π _)).ofEq hv hj, homMk_comp_homMk_eq_of_edge_eq
    (Edge.ofEq_edge _ hv hj).symm (hq j) hv' (slice.homMk_map_π_comp_homMk_toEdge g')⟩

end SSet

end
