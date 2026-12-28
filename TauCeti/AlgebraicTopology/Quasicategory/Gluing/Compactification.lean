/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.FiniteOver
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Factorization
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Cone
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.PrecompositionCylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Constant
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Join
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteFactorization
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.SquareComparison

/-!
# Compactifications of a chain

Let `(C, E₀)` and `(C, E)` be geometric setups on a quasicategory with `E ⊆ E₀`, and let `E'` be a
class of edges such that every edge in `E₀` is an edge of `E'` followed by an edge of `E`. A
compactification of a chain of `n` edges in `E₀` is a triangular grid, indexed by the pairs `i ≤ j`
in `{0, …, n}`, whose maps in the first coordinate lie in `E`, whose elementary maps in the second
coordinate lie in `E'`, and whose diagonal is the given chain. We prove that the compactifications
of a chain form a weakly contractible simplicial set
(`SSet.IsGeometricSetup.isWeaklyContractible_compactifications`).

The argument is as follows. Let `g` be a finite diagram of grids with diagonal `τ`. Every grid maps
to the grid `(i, j) ↦ τ j` by maps in `E`, and the limit of `g` over this grid exists and has
diagonal `τ`, since limits of grids are computed pointwise and limits over a base with maps in `E`
exist. Factoring the maps of the limit in the second coordinate gives a compactification mapping to
every member of `g`. Hence `g` extends to a cone.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 4.
-/

public section

universe u

open CategoryTheory Simplicial Opposite CategoryTheory.nerve TauCeti TauCeti.Triangle
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet.IsGeometricSetup

variable {C : SSet.{u}} {E₀ E E' : Set (C _⦋1⦌)} {n : ℕ}

/-- In a naturality square whose other three sides lie in `E`, so does the fourth. -/
lemma mem_of_homotopy [Quasicategory C] (hE : IsGeometricSetup C E) {T : SSet.{u}} {f g : T ⟶ C}
    (H : Homotopy f g) {x y : T _⦋0⦌} (e : T.Edge x y)
    (hx : (H.component x).edge ∈ E) (hy : (H.component y).edge ∈ E) (hg : g.app _ e.edge ∈ E) :
    f.app _ e.edge ∈ E := by
  let i : (Δ[1] : SSet.{u}).Edge (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 _)) (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
      (stdSimplex.ext _ _ fun j ↦ by fin_cases j; rfl)
  have hc (z : T _⦋0⦌) : (((Edge.id z).tensor i).map H.h).edge = (H.component z).edge := by
    rw [Homotopy.component_edge, yonedaEquiv_comp, Edge.map_edge]
    refine congrArg (H.h.app _) (Prod.ext ?_ rfl)
    exact (Edge.id_edge z).trans (σ_zero_eq_yonedaEquiv_const z)
  have h₀ : ((e.tensor (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map H.h).edge = f.app _ e.edge := by
    conv_rhs => rw [← H.h₀]
    rfl
  have h₁ : ((e.tensor (Edge.id (stdSimplex.obj₀Equiv.symm 1))).map H.h).edge = g.app _ e.edge := by
    conv_rhs => rw [← H.h₁]
    rfl
  have hd := hE.mem_of_compStruct (((Edge.CompStruct.idComp e).tensor (.compId i)).map H.h)
    ((hc x).symm ▸ hx) (h₁.symm ▸ hg)
  exact h₀ ▸ hE.mem_of_postcomp (((Edge.CompStruct.compId e).tensor (.idComp i)).map H.h)
    ((hc y).symm ▸ hy) hd

/-- The structure map of the limit of a finite diagram over a base lies in `E`. -/
lemma edge_mem_of_isLimit [Quasicategory C] (hE : IsGeometricSetup C E) {Y : SSet.{u}} [Y.Finite]
    (f : join Y Δ[0] ⟶ C) (k : Δ[0] _⦋0⦌)
    (hf : ∀ y, ((join.edgeMk y k).map f).edge ∈ E) :
    (∃ d, slice.IsLimit f d) ∧ ∀ d, slice.IsLimit f d →
      (slice.edge d ((join.inr Y Δ[0]).app _ k)).edge ∈ E := by
  obtain ⟨q, hq⟩ : ∃ q : Y ⟶ slice (join.inr _ _ ≫ f), slice.homEquiv q = ⟨f, rfl⟩ :=
    slice.homEquiv.surjective _
  have h : ∃ d, slice.IsLimit f d ∧ (slice.leg d ((join.inr Y Δ[0]).app _ k)).edge ∈ E := by
    have := hE.exists_isLimit_of_finite_over q k fun y ↦ by
      rw [slice.leg_app_edge, hq]
      exact hf y
    rwa [hq] at this
  obtain ⟨d₀, hd₀, hd₀'⟩ := h
  refine ⟨⟨d₀, hd₀⟩, fun d hd ↦ ?_⟩
  obtain ⟨e⟩ := hd₀.nonempty_edge d
  rw [← slice.leg_eq_edge]
  exact hE.mem_of_compStruct (slice.legCompStruct e _)
    (hE.mem_of_isEquivalence _ ((hd.isEquivalence hd₀ e).map _)) hd₀'

section

variable [Quasicategory C] (hE : IsGeometricSetup C E) {R T : SSet.{u}} (j : R ⟶ T) [Mono j]
  {Y : SSet.{u}} [Y.Finite]
include hE

/-- A finite diagram in `Fun(T, C)` whose maps to a cone point lie in `E` at every vertex, and which
is constant on `R`, has a cone which is constant on `R` and whose map to the cone point lies
in `E` at every vertex. -/
private lemma exists_cone (p : join Y Δ[0] ⟶ (ihom T).obj C) {τ : ((ihom R).obj C) _⦋0⦌}
    (hp : p ≫ (pre j).app C = const τ) (k : Δ[0] _⦋0⦌)
    (hpE : ∀ y t, ((join.edgeMk y k).map (p ≫ evalAt t C)).edge ∈ E) :
    ∃ c : (slice p) _⦋0⦌, (slice.objEquiv c).val ≫ (pre j).app C = const τ ∧
      ∀ t, ((slice.edge c ((join.inr Y Δ[0]).app _ k)).map (evalAt t C)).edge ∈ E := by
  let b : (slice (p ≫ (pre j).app C)) _⦋0⦌ := slice.objEquiv.symm ⟨const τ, by
    rw [comp_const, hp]⟩
  have hb : (slice.objEquiv b).val = const τ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hconst {K D : SSet.{u}} [Quasicategory D] [IsWeaklyContractible K] {x : D _⦋0⦌} {q : K ⟶ D}
      (hq : q = const x) (d : (slice q) _⦋0⦌) (hd : (slice.objEquiv d).val = const x) :
      slice.IsLimit q d := by
    subst hq
    exact slice.isLimit_const_of_isWeaklyContractible x d hd
  obtain ⟨c, hcb, hc⟩ := slice.exists_forall_isLimit_evalAt_of_mono (p := p) j b
    (fun r ↦ hconst (x := (evalAt r C).app _ τ) (by rw [hp, const_comp]) _ (by
      rw [slice.objEquiv_map_app_coe, hb, const_comp, comp_const]))
    (fun t ↦ (hE.edge_mem_of_isLimit _ k fun y ↦ hpE y t).1)
  refine ⟨c, ?_, fun t ↦ ?_⟩
  · rw [← hb, ← hcb, slice.objEquiv_map_app_coe, join.map_id, Category.id_comp]
  · have := (hE.edge_mem_of_isLimit _ k fun y ↦ hpE y t).2 _ (hc t)
    rw [slice.edge_map_app] at this
    simpa using this

end

/-- A triangular grid is a compactification of its diagonal, relative to classes `E` and `E'` of
edges, if its maps in the first coordinate lie in `E` and its elementary maps in the second
coordinate lie in `E'`. -/
@[expose]
def IsCompactification (E E' : Set (C _⦋1⦌)) (L : nerve (Triangle.{u} n) ⟶ C) : Prop :=
  (∀ (x y : Triangle.{u} n) (h : x ≤ y), x.col = y.col → L.app _ (leEdge h).edge ∈ E) ∧
    ∀ (x y : Triangle.{u} n) (h : x ≤ y), x.row = y.row → y.col = x.col + 1 →
      L.app _ (leEdge h).edge ∈ E'

section

variable [Quasicategory C] {R : SSet.{u}} (j : R ⟶ nerve (Triangle.{u} n)) [Mono j]
  (s : nerve (Triangle.{u} n) ⟶ R)
  (hs : ∀ x : (nerve (Triangle.{u} n)) _⦋0⦌, nerveEquiv ((s ≫ j).app _ x) = (nerveEquiv x).diag)
  (hj : ∀ x : R _⦋0⦌, (nerveEquiv (j.app _ x)).row = (nerveEquiv (j.app _ x)).col)
include hs hj

omit [Quasicategory C] in
/-- The diagonal is a retract of the triangle. -/
private lemma comp_retraction : j ≫ s = 𝟙 _ := by
  rw [← cancel_mono j, Category.assoc, Category.id_comp]
  exact hom_ext_of_preorder fun x ↦ (hs (j.app _ x)).trans (ext_iff'.2 ⟨(hj x).symm, rfl⟩)

/-- A family of grids with diagonal `τ` maps to the grid which is constant along columns, by a
transformation which is constant on the diagonal. Its value at a vertex is given by a map of the
grid in the first coordinate. -/
private lemma exists_collapse {τ : ((ihom R).obj C) _⦋0⦌} {Y : SSet.{u}}
    (u : Y ⟶ (fiber ((pre j).app C) τ : SSet)) (k : Δ[0] _⦋0⦌) :
    ∃ g : join Y Δ[0] ⟶ (fiber ((pre j).app C) τ : SSet), join.inl _ _ ≫ g = u ∧
      (g.app _ ((join.inr _ _).app _ k)).val = ((pre s).app C).app _ τ ∧
      ∀ y t, ((join.edgeMk y k).map (g ≫ (fiber ((pre j).app C) τ).ι ≫ evalAt (vert t) C)).edge =
        (ihomObj₀Equiv _ C (u.app _ y).val).app _ (leEdge t.le_diag).edge := by
  let F := fiber ((pre j).app C) τ
  have hle (x : nerve (Triangle.{u} n) _⦋0⦌) :
      nerveEquiv ((𝟙 _ : nerve (Triangle.{u} n) ⟶ nerve (Triangle.{u} n)).app _ x) ≤
        nerveEquiv ((s ≫ j).app _ x) :=
    (le_diag _).trans_eq (hs x).symm
  let h := cylinderOfLE (𝟙 _) (s ≫ j) hle
  have hjs' := comp_retraction j s hs hj
  have hjs : j ≫ s ≫ j = j := by rw [reassoc_of% hjs']
  have hh : j ▷ Δ[1] ≫ h = fst _ _ ≫ j := by
    rw [whiskerRight_comp_cylinderOfLE _ _ _ _ (by rw [hjs, Category.comp_id]), hjs]
  have hu : u ≫ F.ι ≫ (pre j).app C = const τ := by rw [fiber.ι_comp, comp_const]
  have hG : precompCylinder h (u ≫ F.ι) ≫ (pre j).app C = const τ := by
    rw [precompCylinder_pre_app, hh, precompCylinder_fst_comp, Category.assoc, hu, comp_const]
  have hH : h = (homotopyOfLE _ _ hle).h := (homotopyOfLE_h _ _ _).symm
  have h₀ : ι₀ ≫ h = 𝟙 _ := by rw [hH, Homotopy.h₀]
  have h₁ : ι₁ ≫ h = s ≫ j := by rw [hH, Homotopy.h₁]
  let z : (F : SSet) _⦋0⦌ := ⟨((pre s).app C).app _ τ, by
    refine mem_fiber_of_app_eq_map _ _ _ (𝟙 _) ?_
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, hjs',
      pre_id]
    simp⟩
  let H : Homotopy u (const z) := Homotopy.mk' (fiber.lift _ _ _ hG)
    (by rw [← cancel_mono F.ι, Category.assoc, fiber.lift_ι, ι₀_precompCylinder, h₀]; simp)
    (by
      rw [← cancel_mono F.ι, Category.assoc, fiber.lift_ι, ι₁_precompCylinder, h₁, pre_map]
      simp only [NatTrans.comp_app]
      rw [Category.assoc, reassoc_of% hu, const_comp, const_comp]
      rfl)
  obtain ⟨q, hq, hq'⟩ := slice.exists_lift H
  obtain rfl : stdSimplex.obj₀Equiv.symm 0 = k :=
    stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
  refine ⟨(slice.homEquiv q).val, (slice.comp_π q).symm.trans hq, ?_, fun y t ↦ ?_⟩
  · refine congrArg Subtype.val (a₂ := z) ?_
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, (slice.homEquiv q).property,
      yonedaEquiv_symm_zero]
    simp
  · have h₂ : ((join.edgeMk y (stdSimplex.obj₀Equiv.symm 0)).map (slice.homEquiv q).val).edge =
        (H.component y).edge := by
      rw [← hq' y, slice.arrow, slice.leg_app_edge]
    rw [Edge.map_edge, NatTrans.comp_app, ConcreteCategory.comp_apply, ← Edge.map_edge, h₂,
      Homotopy.component_edge, ← yonedaEquiv_comp]
    have h₃ : (lift (const y) (𝟙 Δ[1]) ≫ H.h) ≫ F.ι ≫ evalAt (vert t) C =
        lift (const (vert t)) (𝟙 _) ≫ h ≫ ihomObj₀Equiv _ C (u.app _ y).val := by
      rw [Homotopy.mk'_h, Category.assoc, fiber.lift_ι_assoc, precompCylinder_evalAt]
      rfl
    rw [h₃, hH, ← Category.assoc, SSet.yonedaEquiv_comp, ← Homotopy.component_edge]
    refine congrArg _ (edge_eq_of_eq _ _ rfl ?_)
    exact nerveEquiv.injective (hs (vert t))

omit hj [Mono j] in
/-- A natural transformation to a grid which is constant along columns detects the maps in the
first coordinate that lie in `E`. -/
private lemma app_mem_of_edge (hE : IsGeometricSetup C E) {τ : ((ihom R).obj C) _⦋0⦌}
    {L M : ((ihom (nerve (Triangle.{u} n))).obj C) _⦋0⦌} (hM : ((pre s).app C).app _ τ = M)
    (hjs : s ≫ j ≫ s = s) (a : Edge L M)
    (ha : ∀ t, (a.map (evalAt (vert t) C)).edge ∈ E) (x y : Triangle.{u} n) (h : x ≤ y)
    (hxy : x.col = y.col) : (ihomObj₀Equiv _ C L).app _ (leEdge h).edge ∈ E := by
  obtain ⟨l, rfl⟩ := (ihomObj₀Equiv _ C).symm.surjective L
  obtain ⟨m, rfl⟩ := (ihomObj₀Equiv _ C).symm.surjective M
  obtain ⟨t, rfl⟩ := (ihomObj₀Equiv _ C).symm.surjective τ
  rw [pre_app_app_ihomObj₀Equiv_symm] at hM
  obtain rfl := (ihomObj₀Equiv _ C).symm.injective hM
  rw [Equiv.apply_symm_apply]
  have hc (z : Triangle.{u} n) : ((ihomEdgeEquiv _ _ a).component (vert z)).edge ∈ E := by
    rw [Homotopy.component_eq_ofEq_map_evalAt, Equiv.symm_apply_apply]
    exact ha z
  refine hE.mem_of_homotopy (ihomEdgeEquiv _ _ a) _ (hc x) (hc y) ?_
  have hd : x.diag = y.diag := ext_iff'.2 ⟨hxy, hxy⟩
  have h₁ : ((s ≫ j).app _ (leEdge h).edge) = (leEdge hd.le).edge :=
    edge_eq_of_eq ((leEdge h).map (s ≫ j)) _ (nerveEquiv.injective (hs _))
      (nerveEquiv.injective (hs _))
  have h₂ := hE.app_leEdge_mem_of_eq (s ≫ t) hd.le hd
  rwa [← h₁, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc,
    reassoc_of% hjs] at h₂

/-- **Compactifications of a chain form a weakly contractible simplicial set.** Let `(C, E₀)`
and `(C, E)` be geometric setups on a quasicategory with `E ⊆ E₀` such that every edge in `E₀` is an
edge of `E'` followed by an edge of `E`. Let `j : R ⟶ nerve (Triangle n)` be a monomorphism onto the
diagonal, given together with a map `s` such that `s ≫ j` sends `(i, j)` to `(j, j)`. For every
diagram `τ : R ⟶ C` with edges in `E₀`, the grids which restrict to `τ` along `j`, whose maps in the
first coordinate lie in `E` and whose elementary maps in the second coordinate lie in `E'`, form a
weakly contractible simplicial set. -/
theorem isWeaklyContractible_compactifications (hE : IsGeometricSetup C E)
    (hE₀ : IsGeometricSetup C E₀) (hE₀' : E ⊆ E₀)
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E₀ → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E' ∧ p.edge ∈ E)
    (τ : ((ihom R).obj C) _⦋0⦌) (hτ : ∀ {x y : R _⦋0⦌} (e : R.Edge x y),
      (ihomObj₀Equiv _ C τ).app _ e.edge ∈ E₀) :
    IsWeaklyContractible ((fiber ((pre j).app C) τ ⊓ fullEnhancedSubcategory _
      (fun L ↦ IsCompactification E E' (ihomObj₀Equiv _ C L)) :
        ((ihom (nerve (Triangle.{u} n))).obj C).Subcomplex) : SSet) := by
  refine isWeaklyContractible_iff_forall_finite_exists_comp_eq.2 fun Y _ g ↦ ?_
  let F := fiber ((pre j).app C) τ
  let u : Y ⟶ (F : SSet) := g ≫ Subcomplex.homOfLE inf_le_left
  have hu (y : Y _⦋0⦌) : IsCompactification E E' (ihomObj₀Equiv _ C (u.app _ y).val) :=
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (g.app _ y).property.2
  let k : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨p, hp, hz, hleg⟩ := exists_collapse j s hs hj u k
  have hpτ : (p ≫ F.ι) ≫ (pre j).app C = const τ := by
    rw [Category.assoc, fiber.ι_comp, comp_const]
  obtain ⟨c, hc, hcE⟩ := hE.exists_cone j (p ≫ F.ι) hpτ k fun y t ↦ by
    obtain ⟨t, rfl⟩ : ∃ x, vert x = t := ⟨nerveEquiv t, nerveEquiv.injective rfl⟩
    rw [Category.assoc, hleg]
    exact (hu y).1 _ _ _ rfl
  have hjs : s ≫ j ≫ s = s := by rw [comp_retraction j s hs hj, Category.comp_id]
  obtain ⟨l, hl⟩ := (ihomObj₀Equiv _ C).symm.surjective ((slice.π _).app _ c)
  have hL := app_mem_of_edge j s hs hE hz.symm hjs
    (slice.edge c ((join.inr Y Δ[0]).app _ k)) fun t ↦ hcE _
  rw [← hl, Equiv.apply_symm_apply] at hL
  have hlτ : (ihomObj₀Equiv _ C).symm (j ≫ l) = τ := by
    rw [← pre_app_app_ihomObj₀Equiv_symm, hl, slice.π_app, ← SSet.yonedaEquiv_comp,
      Category.assoc, hc, comp_const, yonedaEquiv_const]
  -- All maps of the grid lie in `E₀`, by comparison with the diagonal.
  have hL₀ (x y : Triangle.{u} n) (h : x ≤ y) : l.app _ (leEdge h).edge ∈ E₀ := by
    have hd : x.diag ≤ y.diag := ⟨h.2, h.2⟩
    have h₁ : ((s ≫ j).app _ (leEdge h).edge) = (leEdge hd).edge :=
      edge_eq_of_eq ((leEdge h).map (s ≫ j)) _ (nerveEquiv.injective (hs _))
        (nerveEquiv.injective (hs _))
    have h₂ : l.app _ (leEdge hd).edge ∈ E₀ := by
      refine Set.mem_of_eq_of_mem ?_ (hτ ((leEdge h).map s))
      rw [← hlτ, Equiv.apply_symm_apply]
      exact congrArg (l.app _) h₁.symm
    have h₃ := hE₀.app_leEdge_mem_of_le l x.le_diag hd (hE₀' (hL _ _ x.le_diag rfl)) h₂
    obtain ⟨k⟩ := (nerve.nonempty_compStruct_iff (homOfLE h) (homOfLE y.le_diag)
      (homOfLE (x.le_diag.trans hd))).2 rfl
    exact hE₀.mem_of_postcomp (k.map l) (hE₀' (hL _ _ y.le_diag rfl)) h₃
  obtain ⟨B, H, hH, hBE, hBE'⟩ := hE.exists_factorization_triangle hE₀ hE₀' hfac l hL₀ hL
  -- The factorization is an edge of the fibre with target the vertex of the cone.
  let β := (ihomEdgeEquiv B l).symm H
  have hβ : β.edge ∈ F.obj (op ⦋1⦌) := by
    refine mem_fiber_of_app_eq_map _ _ _ (SimplexCategory.σ 0) ?_
    rw [ihomEdgeEquiv_symm_apply_edge, ← SSet.yonedaEquiv_comp, curry_pre_app, hH j hj,
      ← σ_zero_ihomObj₀Equiv_symm, hlτ]
    rfl
  let c' : (slice p) _⦋0⦌ := slice.objEquiv.symm ⟨fiber.lift (slice.objEquiv c).val _ τ hc, by
    rw [← cancel_mono F.ι, Category.assoc, fiber.lift_ι, (slice.objEquiv c).property]⟩
  have hc' : (slice.objEquiv c').val ≫ F.ι = (slice.objEquiv c).val := by
    rw [Equiv.apply_symm_apply, fiber.lift_ι]
  have : HasLiftingProperty Λ[1, 1].ι (slice.π p) :=
    (rightFibration_iff_hasLiftingProperty _).1 inferInstance (1 : Fin 2) (by decide)
  obtain ⟨b, -, hb⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ (slice.π p) c' ⟨_, hβ⟩ (by
    refine Subtype.ext (β.tgt_eq.trans ?_)
    rw [hl, slice.π_app, slice.π_app, ← hc', ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl)
  let d := (slice p).δ 1 b
  have hd : ((slice.π p).app _ d).val = (ihomObj₀Equiv _ C).symm B := by
    change ((slice.π p).app _ ((slice p).δ 1 b)).val = _
    rw [δ_naturality_apply, hb]
    exact β.src_eq
  let G := join.map (𝟙 _) (join.inl Y Δ[0]) ≫ (slice.objEquiv d).val
  have hG : join.inr _ _ ≫ G = u := by
    rw [join.inr_map_assoc, (slice.objEquiv d).property, hp]
  have hG' : join.inl _ _ ≫ G = join.inl _ _ ≫ (slice.objEquiv d).val := by
    rw [join.inl_map_assoc, Category.id_comp]
  refine ⟨join Δ[0] Y, inferInstance, join.inr _ _, Subcomplex.lift (G ≫ F.ι) (le_inf ?_ ?_), ?_⟩
  · rw [range_le_fiber_iff, Category.assoc, fiber.ι_comp, comp_const]
  · refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun v ↦ ?_
    obtain ⟨v, rfl⟩ | ⟨y, rfl⟩ := join.vertex_cases v
    · obtain rfl : stdSimplex.obj₀Equiv.symm 0 = v :=
        stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
      have : (G ≫ F.ι).app _ ((join.inl _ _).app _ (stdSimplex.obj₀Equiv.symm 0)) =
          (ihomObj₀Equiv _ C).symm B := by
        have h₀ : stdSimplex.obj₀Equiv.symm 0 = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
          stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
        rw [← hd, slice.π_app, ← hG', ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h₀,
          ← SSet.yonedaEquiv_comp, Category.id_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
        rfl
      rw [this, Equiv.apply_symm_apply]
      exact ⟨hBE, hBE'⟩
    · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, reassoc_of% hG]
      exact hu y
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, reassoc_of% hG]
    rfl

end

end SSet.IsGeometricSetup
