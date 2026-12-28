/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.GeometricSetup
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Cartesian
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Morphism

/-!
# Constant tuples

For an object `x` of `C` and a finite pointed set `k`, the constant tuple `(x, …, x)` indexed by
`k` is an object of `tuple C`. This construction is functorial in both variables: it is a map
`SSet.tuple.diagonal C : C ⊗ N(Fin_*ᵒᵖ) ⟶ tuple C` over `N(Fin_*ᵒᵖ)`. A map `x ⟶ y` of `C` and a map
of pointed sets give the map of constant tuples all of whose components are `x ⟶ y`.

For fixed `k` the map `C ⟶ tuple C` is a morphism of geometric setups
(`SSet.tuple.isGeometricSetupHom_diagonalAt`). For `k = ⟨1⟩` it is the inclusion of the objects of
`C` as tuples of length one.

## References

* J. Lurie, *Higher Algebra*, Construction 2.4.3.1 and Example 2.4.3.5.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory TauCeti

namespace SSet.tuple

open finPointedOp

variable (C : SSet.{u})

/-- The constant tuples of objects of `C`, as a functor of the object and of the indexing set. -/
def diagonal : C ⊗ finPointedOp.{u} ⟶ tuple C :=
  mk (snd _ _) (elements.π _ ≫ fst _ _)

@[reassoc (attr := simp)]
lemma diagonal_proj : diagonal C ≫ proj C = snd _ _ := mk_proj _ _

variable {C}

lemma proj_app_diagonal_app {n : SimplexCategoryᵒᵖ} (s : (C ⊗ finPointedOp.{u}).obj n) :
    (proj C).app n ((diagonal C).app n s) = s.2 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (diagonal_proj C) n) s

lemma ev_diagonal_app {n : SimplexCategoryᵒᵖ} (s : (C ⊗ finPointedOp.{u}).obj n)
    (x : Fin (n.unop.len + 1) → ℕ) (h : IsSection ((proj C).app n ((diagonal C).app n s)) x) :
    ev ((diagonal C).app n s) x h = s.1 :=
  ev_mk _ _ s x h (by
    have := proj_app_diagonal_app s
    rw [this] at h
    exact h)

/-- The components of a map of constant tuples are the given map. -/
@[simp]
lemma component_diagonal_app (e : (C ⊗ finPointedOp.{u}) _⦋1⦌) (a : ℕ)
    (h : edgeAct ((proj C).app _ ((diagonal C).app _ e)) a ≠ 0) :
    component ((diagonal C).app _ e) a h = e.1 :=
  ev_diagonal_app e _ _

variable (C) in
/-- The constant tuples indexed by the finite pointed set `k`, as a functor of the object. -/
def diagonalAt (k : finPointedOp.{u} _⦋0⦌) : C ⟶ tuple C :=
  lift (𝟙 C) (const k) ≫ diagonal C

@[reassoc (attr := simp)]
lemma diagonalAt_proj (k : finPointedOp.{u} _⦋0⦌) : diagonalAt C k ≫ proj C = const k := by
  rw [diagonalAt, Category.assoc, diagonal_proj, lift_snd]

variable (C) in
/-- The constant tuples of the object `x`, as a functor of the indexing set. -/
def constant (x : C _⦋0⦌) : finPointedOp.{u} ⟶ tuple C :=
  lift (const x) (𝟙 _) ≫ diagonal C

@[reassoc (attr := simp)]
lemma constant_proj (x : C _⦋0⦌) : constant C x ≫ proj C = 𝟙 _ := by
  rw [constant, Category.assoc, diagonal_proj, lift_snd]

lemma proj_app_constant_app (x : C _⦋0⦌) {n : SimplexCategoryᵒᵖ} (s : finPointedOp.{u}.obj n) :
    (proj C).app n ((constant C x).app n s) = s :=
  proj_app_diagonal_app ((lift (const x) (𝟙 _)).app n s)

lemma component_diagonalAt_app (k : finPointedOp.{u} _⦋0⦌) (e : C _⦋1⦌) (a : ℕ)
    (h : edgeAct ((proj C).app _ ((diagonalAt C k).app _ e)) a ≠ 0) :
    component ((diagonalAt C k).app _ e) a h = e :=
  component_diagonal_app ((lift (𝟙 C) (const k)).app _ e) a h

lemma component_constant_app (x : C _⦋0⦌) (e : finPointedOp.{u} _⦋1⦌) (a : ℕ)
    (h : edgeAct ((proj C).app _ ((constant C x).app _ e)) a ≠ 0) :
    component ((constant C x).app _ e) a h = C.σ 0 x :=
  (component_diagonal_app ((lift (const x) (𝟙 _)).app _ e) a h).trans
    (const_app_one x e)

lemma diagonalAt_app_zero (k : finPointedOp.{u} _⦋0⦌) (x : C _⦋0⦌) :
    (diagonalAt C k).app _ x = (diagonal C).app _ (x, k) := by
  refine congrArg ((diagonal C).app (op ⦋0⦌)) (Prod.ext rfl ?_)
  calc (const k).app (op ⦋0⦌) x = (const k).app _ (yonedaEquiv (yonedaEquiv.symm x)) := by
        rw [Equiv.apply_symm_apply]
    _ = yonedaEquiv (yonedaEquiv.symm x ≫ const k) := (yonedaEquiv_comp _ _).symm
    _ = k := by rw [comp_const, yonedaEquiv_const]

lemma diagonalAt_app_one (k : finPointedOp.{u} _⦋0⦌) (e : C _⦋1⦌) :
    (diagonalAt C k).app _ e = (diagonal C).app _ (e, (Edge.id k).edge) :=
  congrArg ((diagonal C).app (op ⦋1⦌)) (Prod.ext rfl (const_app_one k e))

/-- The map of constant tuples of the object `x` given by a map of pointed sets in the opposite
direction. -/
def constantEdge (x : C _⦋0⦌) {m n : FinPointed.{u}} (α : n ⟶ m) :
    (tuple C).Edge ((diagonalAt C (ComposableArrows.mk₀ (op m))).app _ x)
      ((diagonalAt C (ComposableArrows.mk₀ (op n))).app _ x) :=
  .mk ((diagonal C).app _ (C.σ 0 x, (nerve.edgeMk α.op).edge))
    (by
      rw [← δ_naturality_apply]
      exact (congrArg ((diagonal C).app _) (Prod.ext (δ_comp_σ_succ_apply (0 : Fin 1) x)
        (nerve.edgeMk α.op).src_eq)).trans (diagonalAt_app_zero _ x).symm)
    (by
      rw [← δ_naturality_apply]
      exact (congrArg ((diagonal C).app _) (Prod.ext (δ_comp_σ_self_apply (0 : Fin 1) x)
        (nerve.edgeMk α.op).tgt_eq)).trans (diagonalAt_app_zero _ x).symm)

lemma constantEdge_edge (x : C _⦋0⦌) {m n : FinPointed.{u}} (α : n ⟶ m) :
    (constantEdge x α).edge = (diagonal C).app _ (C.σ 0 x, (nerve.edgeMk α.op).edge) := rfl

/-- The cone on a coordinate of a cone of constant tuples is the given cone. -/
private lemma cone_diagonalAt {K : SSet.{u}} (k : finPointedOp.{u} _⦋0⦌) (c : join Δ[0] K ⟶ C)
    {x : ℕ} (S : Coordinate (const k) x)
    (h : (c ≫ diagonalAt C k) ≫ proj C = const k) :
    S.cone (c ≫ diagonalAt C k) h = join.map (𝟙 _) S.map ≫ c := by
  ext n s
  exact ev_diagonal_app _ _ _

/-- **The constant tuples indexed by `k` define a morphism of geometric setups** from `C` to the
tuples of objects of `C`. -/
theorem isGeometricSetupHom_diagonalAt [Quasicategory C] (E : Set (C _⦋1⦌))
    (k : finPointedOp.{u} _⦋0⦌) : IsGeometricSetupHom E (edges E) (diagonalAt C k) where
  mapsTo e he := by
    refine ⟨?_, fun a h ↦ by rwa [component_diagonalAt_app]⟩
    refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id k) ?_).1 (Edge.isEquivalence_id k)
    rw [Edge.mk'_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, diagonalAt_proj]
    exact (const_app_one k e).symm
  isPullbackSquare {s} hs _ := by
    have hv {K : SSet.{u}} (v : K _⦋1⦌) : (const k : K ⟶ finPointedOp.{u}).app _ v =
        (Edge.id k).edge := const_app_one k v
    have hb : IsLimitCone (const k : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ finPointedOp.{u}) := by
      refine (isLimitCone_iff_of_isEquivalence _ ?_).2 ?_
      · refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id k) ?_).1 (Edge.isEquivalence_id k)
        rw [Edge.mk'_edge, comp_const, comp_const, ← σ_zero_eq_yonedaEquiv_const]
        rfl
      · refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id k) ?_).1 (Edge.isEquivalence_id k)
        rw [Edge.mk'_edge, hv]
    have hc : (square.coneIso.hom ≫ s ≫ diagonalAt C k) ≫ proj C = const k := by
      rw [Category.assoc, Category.assoc, diagonalAt_proj, comp_const, comp_const]
    have hx' (x : ℕ) (hx : IsElement (const k : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ _) x) :
        edgeAct (Edge.id k).edge x = x := by
      have := hx.1
      rwa [comp_const, hv] at this
    let S (x : ℕ) (hx : IsElement (const k : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ _) x) :
        Coordinate (const k : join Δ[0] (Λ[2, 2] : SSet.{u}) ⟶ _) x :=
      .ofMono (𝟙 _) (fun _ s _ ↦ ⟨s, rfl⟩) (fun _ ↦ x) hx
        (fun p l ↦ by rw [hv]; exact hx' x hx)
        (fun p l a ha h ↦ ⟨l, rfl, by
          rw [hv] at h
          have ha' : IsValid k a := by simpa [SimplexCategory.const_eq_id] using ha
          rw [isValid_iff] at ha'
          exact h.symm.trans ha'⟩)
    refine (isLimitCone_coneIso_hom_comp_iff _).1 (isLimitCone_of_coordinate hb S _ hc ?_)
    intro x hx
    have := cone_diagonalAt k (square.coneIso.hom ≫ s) (S x hx) (by simp)
    refine (congrArg IsLimitCone (.trans this ?_)).mpr ((isLimitCone_coneIso_hom_comp_iff s).2 hs)
    exact (congrArg (· ≫ _) join.map_id).trans (Category.id_comp _)

/-- A map of constant tuples of the object `x` is Cartesian over the pointed sets if every element
of the source other than the basepoint has exactly one preimage. -/
theorem isCartesian_constant [Quasicategory C] (x : C _⦋0⦌) {k k' : finPointedOp.{u} _⦋0⦌}
    (f : finPointedOp.Edge k k') (hf : ∀ b, IsValid k b → b ≠ 0 →
      ∃! a, IsValid k' a ∧ edgeAct f.edge a = b) :
    (f.map (constant C x)).IsCartesian (proj C) := by
  have h₀ := proj_app_constant_app x (n := op ⦋0⦌)
  have h₁ := proj_app_constant_app x (n := op ⦋1⦌)
  refine isCartesian_proj_of_existsUnique _ (fun b hb hb₀ ↦ ?_) fun a h ↦ ?_
  · rw [h₀] at hb
    rw [Edge.map_edge, h₁, h₀]
    exact hf b hb hb₀
  · refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id x) ?_).1 (Edge.isEquivalence_id x)
    exact (component_constant_app x f.edge a h).symm

/-! ### Tuples of length one -/

variable (C) in
/-- The inclusion of the objects of `C` as the tuples of length one. -/
abbrev single : C ⟶ tuple C := diagonalAt C (ComposableArrows.mk₀ (op (FinPointed.mk 1)))

/-- The inclusion of the tuples of length one is a morphism of geometric setups. -/
lemma isGeometricSetupHom_single [Quasicategory C] (E : Set (C _⦋1⦌)) :
    IsGeometricSetupHom E (edges E) (single C) := isGeometricSetupHom_diagonalAt E _

end SSet.tuple
