/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.ConeExtension
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Join
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Quasicategory

/-!
# Limits of tuples are computed coordinate by coordinate

Let `c : Δ[0] ⋆ K ⟶ tuple C` be a cone whose projection to `N(Fin_*ᵒᵖ)` is a limit cone. For an
element `x` of the pointed set at the cone point, the elements over `K` which are sent to `x` form
a simplicial set `L` over `K`, and `c` gives a cone over `L` in `C`. If all of these are limit
cones, then so is `c`.

## References

* J. Lurie, *Higher Algebra*, §2.4.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

namespace tuple

variable {K C : SSet.{u}}

/-- The elements over the base of a cone which are sent to a given element `x` at the cone point,
presented by a map `map : shape ⟶ K` and a choice of elements at the vertices of `shape`. -/
structure Coordinate (c : join Δ[0] K ⟶ finPointedOp.{u}) (x : ℕ) where
  /-- The shape of the coordinate. -/
  shape : SSet.{u}
  /-- The projection of the shape to the diagram. -/
  map : shape ⟶ K
  /-- The elements chosen at the vertices of the shape. -/
  num : shape _⦋0⦌ → ℕ
  compatible : elements.JoinCompatible c (join.map (𝟙 _) map) (fun _ ↦ x) num
  existsUnique {Z : SSet.{u}} (r : Z ⟶ K) (z : Z _⦋0⦌ → ℕ)
    (hz : ∀ e : Z _⦋1⦌, finPointedOp.edgeAct ((r ≫ join.inr _ _ ≫ c).app _ e) (z (Z.δ 0 e)) =
      z (Z.δ 1 e) ∧ z (Z.δ 1 e) ≠ 0)
    (hx : ∀ (p : Δ[0] _⦋0⦌) (v : Z _⦋0⦌),
      finPointedOp.edgeAct (c.app _ (join.mixed p (r.app _ v))) (z v) = x) :
    ∃! r' : Z ⟶ shape, r' ≫ map = r ∧ ∀ v, num (r'.app _ v) = z v

/-- The number `x` is an element other than the basepoint of the pointed set at the cone point. -/
def IsElement (c : join Δ[0] K ⟶ finPointedOp.{u}) (x : ℕ) : Prop :=
  finPointedOp.edgeAct ((join.inl _ _ ≫ c).app _ (stdSimplex.edge 0 0 0 le_rfl)) x = x ∧ x ≠ 0

/-- The cone on a coordinate of a cone of tuples. -/
noncomputable def Coordinate.cone {b : join Δ[0] K ⟶ finPointedOp.{u}} {x : ℕ}
    (S : Coordinate b x) (c : join Δ[0] K ⟶ tuple C) (hc : c ≫ proj C = b) :
    join Δ[0] S.shape ⟶ C :=
  elements.joinLift _ _ _ S.compatible ≫ evalOver c hc

/-! ### Edges in a simplex -/

lemma edgeAct_eq_descend {n : ℕ} (b : Δ[n] ⟶ finPointedOp.{u}) (e : (Δ[n] : SSet.{u}) _⦋1⦌)
    (he : e 1 = Fin.last n) (a : ℕ) :
    finPointedOp.edgeAct (b.app _ e) a = finPointedOp.descend (yonedaEquiv b) a (e 0) := by
  obtain ⟨T, rfl⟩ := yonedaEquiv.symm.surjective b
  rw [Equiv.apply_symm_apply]
  exact finPointedOp.act_congr T _ _ rfl he a

section Limit

variable {n : ℕ} (b : join Δ[n] K ⟶ finPointedOp.{u})

/-- The simplex of pointed sets on the first factor of a join. -/
abbrev top : finPointedOp.{u} _⦋n⦌ := yonedaEquiv (join.inl _ _ ≫ b)

variable {c : join Δ[0] K ⟶ finPointedOp.{u}}
  (hc : join.map (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 K) ≫ b = c)

include hc in
lemma app_mixed_last (p : Δ[0] _⦋0⦌) (k : K _⦋0⦌) :
    c.app _ (join.mixed p k) =
      b.app _ (join.mixed (stdSimplex.obj₀Equiv.symm (Fin.last n)) k) := by
  rw [← hc, NatTrans.comp_app, ConcreteCategory.comp_apply, join.map_mixed]
  rfl

include hc in
lemma inr_comp_eq : join.inr _ K ≫ c = join.inr _ K ≫ b := by
  rw [← hc, join.inr_map_assoc, Category.id_comp]

include hc in
/-- The coordinates of a cone extend along a simplex ending at the cone point. -/
lemma Coordinate.joinCompatible {x : ℕ} (S : Coordinate c x)
    (hx : finPointedOp.descend (top b) x 0 ≠ 0) :
    elements.JoinCompatible b (join.map (𝟙 Δ[n]) S.map)
      (fun v ↦ finPointedOp.descend (top b) x (v 0)) S.num where
  left e := by
    have h := (finPointedOp.isSection_descend (top b) hx).map (stdSimplex.objEquiv e).op
      (i := 0) (j := 1) (Fin.zero_le _)
    have h' : (join.inl _ _ ≫ join.map (𝟙 Δ[n]) S.map ≫ b).app _ e =
        finPointedOp.map (stdSimplex.objEquiv e).op (top b) := by
      rw [join.inl_map_assoc, Category.id_comp]
      obtain ⟨T, hT⟩ := yonedaEquiv.symm.surjective (join.inl _ _ ≫ b)
      rw [top, ← hT, Equiv.apply_symm_apply]
      rfl
    rw [h']
    exact h
  right e := by
    have h := S.compatible.right e
    rwa [join.inr_map_assoc, inr_comp_eq b hc, ← join.inr_map_assoc (𝟙 Δ[n])] at h
  mixed v l := by
    have h := S.compatible.mixed (stdSimplex.obj₀Equiv.symm 0) l
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, join.map_mixed, app_mixed_last b hc] at h
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    obtain ⟨t, h₂, h₀, h₁⟩ := join.exists_triangle (stdSimplex.edge n i _ (Fin.le_last i))
      (S.map.app _ l)
    have H := finPointedOp.edgeAct_δ (b.app _ t) (S.num l)
    rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, h₂, h₀, h₁,
      stdSimplex.δ_zero_edge, stdSimplex.δ_one_edge, h] at H
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, join.map_mixed]
    refine H.symm.trans ?_
    exact edgeAct_eq_descend (join.inl _ _ ≫ b) _ rfl x

/-! ### Simplices outside the boundary -/

/-- Joining data over a simplex: the vertices. -/
private lemma left_edge {m : ℕ} (d : JoinData (Δ[m] : SSet.{u}) Δ[n] K) {i j : Fin (m + 1)}
    (h : i ≤ j) (hj : yonedaEquiv d.p j = 0) :
    stdSimplex.edge m i j h ∈ (joinFiber d.p 0).obj _ := by
  rw [mem_joinFiber_iff]
  have hi : yonedaEquiv d.p i ≤ yonedaEquiv d.p j := (yonedaEquiv d.p).down.toOrderHom.monotone h
  intro t
  rw [stdSimplex.hom_app_apply]
  fin_cases t
  · exact le_antisymm (hj ▸ hi) (Fin.zero_le _)
  · exact hj

/-- A simplex of the elements of a family over a join `Δ[n] ⋆ K` whose part in `Δ[n]` is all of
`Δ[n]`: it has a last vertex `j` over `Δ[n]`, which lies over the last vertex of `Δ[n]`, and the
elements chosen over `Δ[n]` are determined by the one at `j`. -/
private lemma exists_last {m : ℕ} (W : Δ[m] ⟶ elements b)
    (hW : yonedaEquiv (W ≫ elements.π b) ∉
      (Subcomplex.range (join.map ∂Δ[n].ι (𝟙 K))).obj _) :
    ∃ (j : Fin (m + 1)) (hj : yonedaEquiv (join.homEquiv (W ≫ elements.π b)).p j = 0),
      (join.homEquiv (W ≫ elements.π b)).left.app _ ⟨stdSimplex.obj₀Equiv.symm j,
        (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hj⟩ = stdSimplex.obj₀Equiv.symm (Fin.last n) ∧
      (∀ (i : Fin (m + 1)) (hi : yonedaEquiv (join.homEquiv (W ≫ elements.π b)).p i = 0),
        elements.num (W.app _ (stdSimplex.obj₀Equiv.symm i)) = finPointedOp.descend (top b)
          (elements.num (W.app _ (stdSimplex.obj₀Equiv.symm j)))
          ((join.homEquiv (W ≫ elements.π b)).left.app _ ⟨stdSimplex.obj₀Equiv.symm i,
            (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hi⟩ 0)) ∧
      finPointedOp.descend (top b) (elements.num (W.app _ (stdSimplex.obj₀Equiv.symm j))) 0 ≠ 0 :=
    by
  have hd : join.objEquiv (yonedaEquiv (W ≫ elements.π b)) =
      join.homEquiv (W ≫ elements.π b) := by
    rw [join.homEquiv_apply, ← join.univ_precomp_yonedaEquiv_symm, Equiv.symm_apply_apply]
  rw [join.mem_range_map_ι_id_iff, hd] at hW
  have hinl : (joinFiber (join.homEquiv (W ≫ elements.π b)).p 0).ι ≫ W ≫ elements.π b =
      (join.homEquiv (W ≫ elements.π b)).left ≫ join.inl _ _ := by
    rw [← join.joinFiber_zero_ι_comp_homEquiv_symm, Equiv.symm_apply_apply]
  generalize join.homEquiv (W ≫ elements.π b) = d at hW hinl ⊢
  push Not at hW
  obtain ⟨k, y, hy, hyb⟩ := hW
  induction k using Opposite.rec with | op k
  induction k using SimplexCategory.rec with | _ a
  -- Every vertex of `Δ[n]` is hit.
  have hsurj (i : Fin (n + 1)) : ∃ (t : Fin (m + 1)) (ht : yonedaEquiv d.p t = 0),
      d.left.app _ ⟨stdSimplex.obj₀Equiv.symm t,
        (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 ht⟩ 0 = i := by
    have : Function.Surjective (stdSimplex.asOrderHom (d.left.app _ ⟨y, hy⟩)) := by
      by_contra h
      exact hyb h
    obtain ⟨t, rfl⟩ := this i
    exact ⟨y t, yonedaEquiv_apply_of_mem_joinFiber hy t,
      (stdSimplex.subcomplex_hom_app_apply d.left y hy t _).symm⟩
  classical
  let F := Finset.univ.filter fun j ↦ yonedaEquiv d.p j = 0
  have hF : F.Nonempty := by
    obtain ⟨t, ht, -⟩ := hsurj 0
    exact ⟨t, by simpa [F] using ht⟩
  have hj : yonedaEquiv d.p (F.max' hF) = 0 := by simpa [F] using F.max'_mem hF
  have hmax (i) (hi : yonedaEquiv d.p i = 0) : i ≤ F.max' hF := F.le_max' _ (by simpa [F] using hi)
  generalize F.max' hF = j at hj hmax
  have hlast : d.left.app _ ⟨stdSimplex.obj₀Equiv.symm j,
      (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hj⟩ = stdSimplex.obj₀Equiv.symm (Fin.last n) := by
    obtain ⟨t, ht, ht'⟩ := hsurj (Fin.last n)
    refine stdSimplex.obj₀Equiv.injective (le_antisymm (Fin.le_last _) ?_)
    rw [Equiv.apply_symm_apply, ← ht']
    exact joinFiber_hom_vertex_le d.left (hmax t ht) ht hj
  have hnum (i : Fin (m + 1)) (hi : yonedaEquiv d.p i = 0) :
      elements.num (W.app _ (stdSimplex.obj₀Equiv.symm i)) = finPointedOp.descend (top b)
          (elements.num (W.app _ (stdSimplex.obj₀Equiv.symm j)))
          (d.left.app _ ⟨stdSimplex.obj₀Equiv.symm i,
            (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hi⟩ 0) ∧
        elements.num (W.app _ (stdSimplex.obj₀Equiv.symm i)) ≠ 0 := by
    have he := left_edge d (hmax i hi) hj
    have H := elements.num_edge (W.app _ (stdSimplex.edge m i j (hmax i hi)))
    rw [← δ_naturality_apply, ← δ_naturality_apply, stdSimplex.δ_zero_edge,
      stdSimplex.δ_one_edge] at H
    refine ⟨H.1.symm.trans ?_, H.2⟩
    have h₁ : (W.app _ (stdSimplex.edge m i j (hmax i hi))).val.fst =
        (join.inl _ _).app _ (d.left.app _ ⟨_, he⟩) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hinl (op ⦋1⦌))
        (⟨_, he⟩ : (joinFiber d.p 0).obj _)
      exact h
    rw [h₁]
    refine (edgeAct_eq_descend (join.inl _ _ ≫ b) _ ?_ _).trans ?_
    · rw [stdSimplex.subcomplex_hom_app_apply d.left _ he 1
        ((obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 (by simpa using hj))]
      refine .trans ?_ (congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ z 0) hlast)
      congr 5
    · congr 1
      rw [stdSimplex.subcomplex_hom_app_apply d.left _ he 0
        ((obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 (by simpa using hi))]
      congr 5
  refine ⟨j, hj, hlast, fun i hi ↦ (hnum i hi).1, ?_⟩
  obtain ⟨t, ht, ht'⟩ := hsurj 0
  have := hnum t ht
  rw [ht'] at this
  exact this.1 ▸ this.2

variable {b}

include hc in
/-- The value at the last vertex of the elements determined by a coordinate. -/
private lemma descend_last {x : ℕ} (S : Coordinate c x) :
    finPointedOp.descend (top b) x ((stdSimplex.obj₀Equiv.{u}.symm (Fin.last n) :
      (Δ[n] : SSet.{u}) _⦋0⦌) 0) = x := by
  have h := (S.compatible.left (stdSimplex.edge 0 0 0 le_rfl)).1
  rw [join.inl_map_assoc, Category.id_comp, ← hc, join.inl_map_assoc] at h
  refine .trans ?_ h
  exact (edgeAct_eq_descend (join.inl _ _ ≫ b)
    ((const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]).app _
      (stdSimplex.edge 0 0 0 le_rfl)) rfl x).symm

/-- The map from the join of `Δ[n]` with a coordinate to the elements of the family. -/
noncomputable def Coordinate.lift {x : ℕ} (S : Coordinate c x)
    (hx : finPointedOp.descend (top b) x 0 ≠ 0) : join Δ[n] S.shape ⟶ elements b :=
  elements.joinLift _ _ _ (S.joinCompatible b hc hx)

@[reassoc]
lemma Coordinate.lift_π {x : ℕ} (S : Coordinate c x)
    (hx : finPointedOp.descend (top b) x 0 ≠ 0) :
    S.lift hc hx ≫ elements.π b = join.map (𝟙 _) S.map :=
  elements.joinLift_π _

private lemma num_lift_left {x : ℕ} (S : Coordinate c x)
    (hx : finPointedOp.descend (top b) x 0 ≠ 0) {X : SSet.{u}} (d : JoinData X Δ[n] S.shape)
    (v : X _⦋0⦌) (hv : v ∈ (joinFiber d.p 0).obj _) :
    elements.num ((join.homEquiv.symm d ≫ S.lift hc hx).app _ v) =
      finPointedOp.descend (top b) x (d.left.app _ ⟨v, hv⟩ 0) := by
  have h : (join.homEquiv.symm d).app _ v = (join.inl _ _).app _ (d.left.app _ ⟨v, hv⟩) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (join.joinFiber_zero_ι_comp_homEquiv_symm d) (op ⦋0⦌)) ⟨v, hv⟩
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h]
  exact elements.num_joinLift_inl _ _

private lemma num_lift_right {x : ℕ} (S : Coordinate c x)
    (hx : finPointedOp.descend (top b) x 0 ≠ 0) {X : SSet.{u}} (d : JoinData X Δ[n] S.shape)
    (v : X _⦋0⦌) (hv : v ∈ (joinFiber d.p 1).obj _) :
    elements.num ((join.homEquiv.symm d ≫ S.lift hc hx).app _ v) =
      S.num (d.right.app _ ⟨v, hv⟩) := by
  have h : (join.homEquiv.symm d).app _ v = (join.inr _ _).app _ (d.right.app _ ⟨v, hv⟩) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (join.joinFiber_one_ι_comp_homEquiv_symm d) (op ⦋0⦌)) ⟨v, hv⟩
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h]
  exact elements.num_joinLift_inr _ _

private lemma homEquiv_lift {x : ℕ} (S : Coordinate c x)
    (hx : finPointedOp.descend (top b) x 0 ≠ 0) {X : SSet.{u}} (d : JoinData X Δ[n] S.shape) :
    join.homEquiv ((join.homEquiv.symm d ≫ S.lift hc hx) ≫ elements.π b) =
      d.postcomp (𝟙 _) S.map := by
  rw [Category.assoc, S.lift_π, join.homEquiv_comp_map, Equiv.apply_symm_apply]

/-- The value at the last vertex of an element. -/
private lemma num_lift_last {x : ℕ} (S : Coordinate c x)
    (hx : finPointedOp.descend (top b) x 0 ≠ 0) {X : SSet.{u}} (d : JoinData X Δ[n] S.shape)
    (W : X ⟶ elements b) (hW : join.homEquiv.symm d ≫ S.lift hc hx = W) (v : X _⦋0⦌)
    (hv : v ∈ (joinFiber (join.homEquiv (W ≫ elements.π b)).p 0).obj _)
    (hv' : (join.homEquiv (W ≫ elements.π b)).left.app _ ⟨v, hv⟩ =
      stdSimplex.obj₀Equiv.symm (Fin.last n)) :
    elements.num (W.app _ v) = x := by
  subst hW
  have e := homEquiv_lift hc S hx d
  have hv₁ : v ∈ (joinFiber d.p 0).obj _ := by rwa [e, JoinData.postcomp_p] at hv
  rw [num_lift_left hc S hx d v hv₁]
  have : d.left.app _ ⟨v, hv₁⟩ = stdSimplex.obj₀Equiv.symm (Fin.last n) := by
    have h := JoinData.congr_left_app e v hv (by rwa [JoinData.postcomp_p])
    rw [JoinData.postcomp_left_app] at h
    exact h.symm.trans hv'
  rw [this]
  exact descend_last hc S

private lemma lift_injective {x : ℕ} (S : Coordinate c x)
    (hx : finPointedOp.descend (top b) x 0 ≠ 0) {X : SSet.{u}} (d d' : JoinData X Δ[n] S.shape)
    (h : join.homEquiv.symm d ≫ S.lift hc hx = join.homEquiv.symm d' ≫ S.lift hc hx) :
    d = d' := by
  have e := (homEquiv_lift hc S hx d).symm.trans
    ((congrArg (fun W ↦ join.homEquiv (W ≫ elements.π b)) h).trans (homEquiv_lift hc S hx d'))
  have hn := num_lift_right hc S hx d
  have hn' := num_lift_right hc S hx d'
  rw [← h] at hn'
  obtain ⟨p, l, r⟩ := d
  obtain ⟨p', l', r'⟩ := d'
  rw [JoinData.postcomp_mk, JoinData.postcomp_mk, Category.comp_id, Category.comp_id] at e
  obtain rfl : p = p' := congrArg JoinData.p e
  obtain ⟨-, hl, hr⟩ := JoinData.mk.inj e
  obtain rfl := eq_of_heq hl
  have hr := eq_of_heq hr
  congr 1
  refine (S.existsUnique (r ≫ S.map) (fun v ↦ S.num (r.app _ v)) (fun e ↦ ?_)
    fun p v ↦ ?_).unique ⟨rfl, fun _ ↦ rfl⟩ ⟨hr.symm, fun v ↦ (hn' _ v.property).symm.trans
      (hn _ v.property)⟩
  · rw [δ_naturality_apply, δ_naturality_apply]
    have H := S.compatible.right (r.app _ e)
    rwa [join.inr_map_assoc] at H
  · have H := S.compatible.mixed p (r.app _ v)
    rwa [NatTrans.comp_app, ConcreteCategory.comp_apply, join.map_mixed] at H

/-- Every element outside the boundary comes from the coordinate of its last vertex over `Δ[n]`. -/
private lemma exists_lift
    (S : ∀ x : {x : ℕ // finPointedOp.descend (top b) x 0 ≠ 0}, Coordinate c x) {m : ℕ}
    (W : Δ[m] ⟶ elements b) (d : JoinData Δ[m] Δ[n] K)
    (hd : W ≫ elements.π b = join.homEquiv.symm d)
    (j : Fin (m + 1)) (hj : yonedaEquiv d.p j = 0)
    (hlast : d.left.app _ ⟨stdSimplex.obj₀Equiv.symm j,
        (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hj⟩ = stdSimplex.obj₀Equiv.symm (Fin.last n))
    (hnum : ∀ (i : Fin (m + 1)) (hi : yonedaEquiv d.p i = 0),
        elements.num (W.app _ (stdSimplex.obj₀Equiv.symm i)) = finPointedOp.descend (top b)
          (elements.num (W.app _ (stdSimplex.obj₀Equiv.symm j)))
          (d.left.app _ ⟨stdSimplex.obj₀Equiv.symm i,
            (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hi⟩ 0))
    (hx : finPointedOp.descend (top b) (elements.num (W.app _ (stdSimplex.obj₀Equiv.symm j))) 0 ≠
      0) :
    ∃ d' : JoinData Δ[m] Δ[n] (S ⟨_, hx⟩).shape,
      join.homEquiv.symm d' ≫ (S ⟨_, hx⟩).lift hc hx = W := by
  have hπ {k : SimplexCategoryᵒᵖ} (e : (Δ[m] : SSet.{u}).obj k) :
      (W.app _ e).val.fst = (join.homEquiv.symm d).app _ e := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hd k) e
    exact h
  generalize S ⟨_, hx⟩ = S'
  obtain ⟨r', ⟨hr, hz⟩, -⟩ := S'.existsUnique d.right
    (fun v ↦ elements.num (W.app _ v.val)) (fun e ↦ by
      have H := elements.num_edge (W.app _ e.val)
      rw [← δ_naturality_apply, ← δ_naturality_apply, hπ,
        join.homEquiv_symm_app_right d _ e.property] at H
      rw [inr_comp_eq b hc]
      exact H) (fun q v ↦ by
      obtain ⟨v, hv⟩ := v
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      have hi : yonedaEquiv d.p i = 1 := (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).1 hv
      have H := (elements.num_edge (W.app _
        (stdSimplex.edge m j i (join.le_of_mem_joinFiber d.p hj hi)))).1
      rw [← δ_naturality_apply, ← δ_naturality_apply, stdSimplex.δ_zero_edge,
        stdSimplex.δ_one_edge, hπ, join.homEquiv_symm_app_edge d hj hi, hlast] at H
      rw [app_mixed_last b hc]
      exact H)
  refine ⟨⟨d.p, d.left, r'⟩, elements.hom_ext ?_ fun v ↦ ?_⟩
  · apply join.homEquiv.injective
    refine (homEquiv_lift hc S' hx ⟨d.p, d.left, r'⟩).trans ?_
    rw [JoinData.postcomp_mk, Category.comp_id, hr, hd, Equiv.apply_symm_apply]
  · by_cases hv : v ∈ (joinFiber d.p 0).obj _
    · refine (num_lift_left hc S' hx ⟨d.p, d.left, r'⟩ v hv).trans ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      exact (hnum i ((obj₀Equiv_symm_mem_joinFiber_iff _ _ _).1 hv)).symm
    · have hv' := (notMem_joinFiber_zero_iff_mem_one _).1 hv
      refine (num_lift_right hc S' hx ⟨d.p, d.left, r'⟩ v hv').trans ?_
      exact hz ⟨v, hv'⟩

/-- Every element outside the boundary comes from exactly one coordinate. -/
lemma existsUnique_lift
    (S : ∀ x : {x : ℕ // finPointedOp.descend (top b) x 0 ≠ 0}, Coordinate c x) {m : ℕ}
    (s : (elements b) _⦋m⦌)
    (hs : s.val.fst ∉ (Subcomplex.range (join.map ∂Δ[n].ι (𝟙 K))).obj _) :
    ∃! q : Σ x, (join Δ[n] (S x).shape) _⦋m⦌,
      ((S q.fst).lift hc q.fst.property).app _ q.snd = s := by
  obtain ⟨W, rfl⟩ := yonedaEquiv.surjective s
  obtain ⟨j, hj, hlast, hnum, hx⟩ := exists_last b W (by rwa [yonedaEquiv_comp])
  obtain ⟨d', hW⟩ := exists_lift hc S W _ (Equiv.symm_apply_apply _ _).symm j hj hlast hnum hx
  refine ⟨⟨⟨_, hx⟩, yonedaEquiv (join.homEquiv.symm d')⟩, ?_, ?_⟩
  · exact (yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv hW)
  · rintro ⟨⟨x', hx'⟩, q⟩ hq
    obtain ⟨Q, rfl⟩ := yonedaEquiv.surjective q
    obtain ⟨D, rfl⟩ := join.homEquiv.symm.surjective Q
    have hq := yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans hq)
    have hm := (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hj
    obtain rfl := num_lift_last hc (S ⟨x', hx'⟩) hx' D W hq _ hm hlast
    rw [lift_injective hc _ hx D d' (hq.trans hW.symm)]

end Limit

/-- An element which is not sent to the basepoint is an element of the last pointed set. -/
private lemma descend_last_of_ne_zero {n : ℕ} (T : finPointedOp.{u} _⦋n⦌) {x : ℕ}
    (hx : finPointedOp.descend T x 0 ≠ 0) : finPointedOp.descend T x (Fin.last n) = x := by
  have hne : finPointedOp.descend T x (Fin.last n) ≠ 0 :=
    ((finPointedOp.isSection_descend T hx) (le_refl (Fin.last n))).2
  have h (a : ℕ) : finPointedOp.descend T a (Fin.last n) = TauCeti.FinPointed.Hom.act (𝟙 _) a :=
    congrArg (TauCeti.FinPointed.Hom.act · a) (congrArg Quiver.Hom.unop
      ((show Fin (n + 1) ⥤ TauCeti.FinPointed.{u}ᵒᵖ from T).map_id _))
  rw [h] at hne ⊢
  exact TauCeti.FinPointed.act_id_of_lt (TauCeti.FinPointed.act_id_ne_zero_iff.1 hne).2

lemma IsElement.descend_ne_zero {b : join Δ[0] K ⟶ finPointedOp.{u}} {x : ℕ}
    (hx : IsElement b x) : finPointedOp.descend (top b) x 0 ≠ 0 := by
  have h := (edgeAct_eq_descend (join.inl _ _ ≫ b) (stdSimplex.edge 0 0 0 le_rfl) rfl x).symm.trans
    hx.1
  exact fun h' ↦ hx.2 (h.symm.trans h')

lemma isElement_of_ne_zero {n : ℕ} {b : join Δ[n] K ⟶ finPointedOp.{u}}
    {c : join Δ[0] K ⟶ finPointedOp.{u}}
    (hc : join.map (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 K) ≫ b = c) {x : ℕ}
    (hx : finPointedOp.descend (top b) x 0 ≠ 0) : IsElement c x := by
  refine ⟨?_, fun h ↦ hx ((congrArg (finPointedOp.descend _ · 0) h).trans
    (finPointedOp.act_zero _ _))⟩
  rw [← hc, join.inl_map_assoc]
  exact (edgeAct_eq_descend (join.inl _ _ ≫ b)
    ((const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]).app _
      (stdSimplex.edge 0 0 0 le_rfl)) rfl x).trans (descend_last_of_ne_zero _ hx)

lemma ev_eq_of_eq {n : SimplexCategoryᵒᵖ} {s t : (tuple C).obj n} (hst : s = t)
    {x y : Fin (n.unop.len + 1) → ℕ} (hxy : x = y) (h : IsSection ((proj C).app n s) x)
    (h' : IsSection ((proj C).app n t) y) : ev s x h = ev t y h' := by
  subst hst hxy
  rfl

lemma snd_eq_of_num {P K₁ K₂ : SSet.{u}} {b₁ : K₁ ⟶ finPointedOp.{u}}
    {b₂ : K₂ ⟶ finPointedOp.{u}} (f₁ : P ⟶ elements b₁) (f₂ : P ⟶ elements b₂)
    (h : ∀ v : P _⦋0⦌, elements.num (f₁.app _ v) = elements.num (f₂.app _ v))
    {n : SimplexCategoryᵒᵖ} (s : P.obj n) : (f₁.app n s).val.snd = (f₂.app n s).val.snd := by
  funext i
  rw [elements.snd_eq_num, elements.snd_eq_num, ← NatTrans.naturality_apply,
    ← NatTrans.naturality_apply]
  exact h _

/-- A simplex of `Δ[n] ⋆ L` lies in `∂Δ[n] ⋆ L` if its image in `Δ[n] ⋆ K` lies in `∂Δ[n] ⋆ K`. -/
private lemma mem_range_of_map {L : SSet.{u}} (A : C.Subcomplex) (f : L ⟶ K)
    {n : SimplexCategoryᵒᵖ} (s : (join C L).obj n)
    (hs : (join.map (𝟙 _) f).app _ s ∈ (Subcomplex.range (join.map A.ι (𝟙 K))).obj _) :
    s ∈ (Subcomplex.range (join.map A.ι (𝟙 L))).obj _ := by
  induction n using Opposite.rec with | op n
  rw [join.mem_range_map_ι_id_iff] at hs ⊢
  intro k y hy
  have e := join.objEquiv_map_app (𝟙 C) f s
  have := hs k y (by rwa [e, JoinData.postcomp_p])
  rwa [JoinData.congr_left_app e y _ (by rwa [JoinData.postcomp_p]),
    JoinData.postcomp_left_app] at this

private lemma const_last (n : ℕ) :
    (const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) : Δ[0] ⟶ (Δ[n + 1] : SSet.{u})) =
      boundary.last n ≫ ∂Δ[n + 1].ι := by
  rw [const_comp]
  exact congrArg const (boundary.vertex_val _ _).symm

/-- At the last vertex, the elements determined by a coordinate are those of its cone. -/
lemma num_lift_cone {n : ℕ} {b : join Δ[n] K ⟶ finPointedOp.{u}}
    {c : join Δ[0] K ⟶ finPointedOp.{u}}
    (hc : join.map (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 K) ≫ b = c)
    {x : ℕ} (S : Coordinate c x) (hx : finPointedOp.descend (top b) x 0 ≠ 0)
    (t : (join Δ[0] S.shape) _⦋0⦌) :
    elements.num ((join.map (const (stdSimplex.obj₀Equiv.symm (Fin.last n))) (𝟙 _) ≫
      S.lift hc hx).app _ t) = elements.num ((elements.joinLift _ _ _ S.compatible).app _ t) := by
  obtain ⟨p, rfl⟩ | ⟨l, rfl⟩ := join.vertex_cases t
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app (join.inl_map
      (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]) (𝟙 S.shape)) (op ⦋0⦌)) p
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at e
    rw [elements.num_joinLift_inl, NatTrans.comp_app, ConcreteCategory.comp_apply, e]
    exact (elements.num_joinLift_inl _ _).trans (descend_last hc S)
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app (join.inr_map
      (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]) (𝟙 S.shape)) (op ⦋0⦌)) l
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at e
    rw [elements.num_joinLift_inr, NatTrans.comp_app, ConcreteCategory.comp_apply, e]
    exact elements.num_joinLift_inr _ _

private lemma exists_extension_lift {n : ℕ} {c : join Δ[0] K ⟶ tuple C}
    {g : join (∂Δ[n + 1] : SSet) K ⟶ tuple C} {b : join Δ[n + 1] K ⟶ finPointedOp.{u}}
    (g' : (Subcomplex.range (join.map ∂Δ[n + 1].ι (𝟙 K)) : SSet) ⟶ tuple C)
    (hbA : (Subcomplex.range (join.map ∂Δ[n + 1].ι (𝟙 K))).ι ≫ b = g' ≫ proj C)
    (hc : join.map (const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) (𝟙 K) ≫ b =
      c ≫ proj C)
    (hg' : Subcomplex.toRange (join.map ∂Δ[n + 1].ι (𝟙 K)) ≫ g' = g)
    (hg : join.map (boundary.last n) (𝟙 K) ≫ g = c)
    {x : ℕ} (S : Coordinate (c ≫ proj C) x) (hx : finPointedOp.descend (top b) x 0 ≠ 0)
    (hS : IsLimitCone (S.cone c rfl)) :
    ∃ G : join Δ[n + 1] S.shape ⟶ C,
      (((Subcomplex.range (join.map ∂Δ[n + 1].ι (𝟙 K))).preimage (elements.π b)).preimage
        (S.lift hc hx)).ι ≫ G =
      ((Subcomplex.range (join.map ∂Δ[n + 1].ι (𝟙 K))).preimage (elements.π b)).fromPreimage
        (S.lift hc hx) ≫ evalOn g' hbA := by
  have hfst {k : SimplexCategoryᵒᵖ} (p : (join Δ[n + 1] S.shape).obj k) :
      ((S.lift hc hx).app _ p).val.fst = (join.map (𝟙 _) S.map).app _ p := rfl
  have hcomm : join.map ∂Δ[n + 1].ι (𝟙 S.shape) ≫ join.map (𝟙 _) S.map =
      join.map (𝟙 _) S.map ≫ join.map ∂Δ[n + 1].ι (𝟙 K) := by
    simp only [← join.map_comp, Category.id_comp, Category.comp_id]
  let v := join.map ∂Δ[n + 1].ι (𝟙 S.shape) ≫ S.lift hc hx
  have hv {k : SimplexCategoryᵒᵖ} (q : (join (∂Δ[n + 1] : SSet) S.shape).obj k) :
      (v.app _ q).val.fst =
        (join.map ∂Δ[n + 1].ι (𝟙 K)).app _ ((join.map (𝟙 _) S.map).app _ q) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm k) q
    exact h
  let w : join (∂Δ[n + 1] : SSet) S.shape ⟶
      ((Subcomplex.range (join.map ∂Δ[n + 1].ι (𝟙 K))).preimage (elements.π b) : SSet) :=
    Subcomplex.lift v (by
      rintro k _ ⟨q, rfl⟩
      exact ⟨_, (hv q).symm⟩)
  rw [isLimitCone_iff_exists_extension] at hS
  obtain ⟨G, hG⟩ := hS n (w ≫ evalOn g' hbA) (by
    ext k s
    refine ev_eq_of_eq ?_ (snd_eq_of_num (join.map (boundary.last n) (𝟙 _) ≫ v)
      (elements.joinLift _ _ _ S.compatible) (fun t ↦ ?_) s) _ _
    · have e : join.map (boundary.last n) (𝟙 S.shape) ≫ join.map (𝟙 _) S.map ≫ g =
          join.map (𝟙 _) S.map ≫ c := by
        refine .trans ?_ (congrArg (join.map (𝟙 _) S.map ≫ ·) hg)
        simp only [← Category.assoc, ← join.map_comp, Category.id_comp, Category.comp_id]
      refine .trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app e k) s)
      rw [← hg']
      refine congrArg (g'.app k) (Subtype.ext ?_)
      exact hv _
    · have e : join.map (boundary.last n) (𝟙 S.shape) ≫ v =
          join.map (const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) (𝟙 _) ≫
            S.lift hc hx := by
        rw [const_last]
        simp only [v, ← Category.assoc, ← join.map_comp, Category.comp_id]
      rw [e]
      exact num_lift_cone hc S hx t)
  refine ⟨G, ?_⟩
  ext k p
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, rfl⟩ := mem_range_of_map ∂Δ[n + 1] S.map p hp
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hG k) q

/-- A map from `∂Δ[n + 1] ⋆ K` to tuples, with a prescribed extension to `Δ[n + 1] ⋆ K` of its
projection to the pointed sets, extends to `Δ[n + 1] ⋆ K` if all the coordinates of the cone at its
last vertex are limit cones. -/
theorem exists_extension_of_coordinate {c : join Δ[0] K ⟶ tuple C} {n : ℕ}
    (g : join (∂Δ[n + 1] : SSet) K ⟶ tuple C) (hg : join.map (boundary.last n) (𝟙 K) ≫ g = c)
    (b : join Δ[n + 1] K ⟶ finPointedOp.{u}) (hb : join.map ∂Δ[n + 1].ι (𝟙 K) ≫ b = g ≫ proj C)
    (S : ∀ x, IsElement (c ≫ proj C) x → Coordinate (c ≫ proj C) x)
    (hS : ∀ x hx, IsLimitCone ((S x hx).cone c rfl)) :
    ∃ G : join Δ[n + 1] K ⟶ tuple C, join.map ∂Δ[n + 1].ι (𝟙 K) ≫ G = g ∧ G ≫ proj C = b := by
  have hc : join.map (const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) (𝟙 K) ≫ b =
      c ≫ proj C := by
    rw [const_last, ← Category.id_comp (𝟙 K), join.map_comp, Category.assoc, hb,
      ← Category.assoc, hg]
  let i : join (∂Δ[n + 1] : SSet) K ⟶ join Δ[n + 1] K := join.map ∂Δ[n + 1].ι (𝟙 K)
  let g' : (Subcomplex.range i : SSet) ⟶ tuple C := inv (Subcomplex.toRange i) ≫ g
  have hg' : Subcomplex.toRange i ≫ g' = g := IsIso.hom_inv_id_assoc _ _
  have hbA : (Subcomplex.range i).ι ≫ b = g' ≫ proj C := by
    rw [← cancel_epi (Subcomplex.toRange i), ← Category.assoc, ← Category.assoc, hg']
    exact hb
  let S' (x : {x : ℕ // finPointedOp.descend (top b) x 0 ≠ 0}) : Coordinate (c ≫ proj C) x :=
    S x (isElement_of_ne_zero hc x.property)
  have H (x : {x : ℕ // finPointedOp.descend (top b) x 0 ≠ 0}) :=
    exists_extension_lift g' hbA hc hg' hg (S' x) x.property (hS x _)
  choose F hF using H
  obtain ⟨G, hG', hG, -⟩ := exists_extension_of_existsUnique g' hbA
    (fun x ↦ join Δ[n + 1] (S' x).shape)
    (fun x ↦ (S' x).lift hc x.property) (fun m s hs ↦ by
      induction m using Opposite.rec with | op m
      induction m using SimplexCategory.rec with | _ m
      exact existsUnique_lift hc S' s hs) F hF
  refine ⟨G, ?_, hG'⟩
  rw [← hg', ← hG]
  rfl

/-- **Limits of tuples are computed coordinate by coordinate.** A cone of tuples is a limit cone
if its projection to the pointed sets is a limit cone and if all of its coordinates are. -/
theorem isLimitCone_of_coordinate {b₀ : join Δ[0] K ⟶ finPointedOp.{u}} (hb : IsLimitCone b₀)
    (S : ∀ x, IsElement b₀ x → Coordinate b₀ x) (c : join Δ[0] K ⟶ tuple C)
    (hc₀ : c ≫ proj C = b₀) (hS : ∀ x hx, IsLimitCone ((S x hx).cone c hc₀)) :
    IsLimitCone c := by
  subst hc₀
  rw [isLimitCone_iff_exists_extension] at hb ⊢
  intro n g hg
  obtain ⟨b, hb'⟩ := hb n (g ≫ proj C) (by rw [← Category.assoc, hg])
  obtain ⟨G, hG, -⟩ := exists_extension_of_coordinate g hg b hb' S hS
  exact ⟨G, hG⟩

end tuple

end SSet
