/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

/-!
# Existence of coCartesian transports

Let `p : X ⟶ S` be an inner fibration of simplicial sets and `e : s ⟶ t` an edge of `S`. Suppose
that every vertex `x` of the fiber `X_s` is the source of a `p`-coCartesian edge over `e`. This file
chooses these edges functorially in `x`: it constructs a functor of fibers `X_s ⟶ X_t` associated to
`e`, that is, a coCartesian transport along `e` (`SSet.CoCartesianTransport`). When `p` is a
coCartesian fibration this applies to all edges of `S`. Only the lifts of `e` are needed, so it also
applies to maps with coCartesian lifts of some edges only, such as `∞`-operads and inert edges.

The fiber `X_s` may be replaced by any simplicial set `K` with a map `f : K ⟶ X` which `p` sends to
the vertex `s`. One wants a homotopy `K ⊗ Δ[1] ⟶ X` over `e` which starts at `f` and whose edges
`{x} × Δ[1]` are `p`-coCartesian. In curried form, for `β : Δ[1] ⟶ S`, this is a lifting problem
against the restriction `Fun_S(Δ[1], X) ⟶ Fun_S(Λ[1, 0], X)` of functors over `β` to the initial
vertex of `Δ[1]`. In general this map does not lift against all monomorphisms, but its restriction
to the `p`-coCartesian edges does as soon as it lifts against vertices, which is the hypothesis on
`e`. On simplices of positive dimension it is lifting along the prism
`(Λ[1, 0] ⊗ Δ[n + 1]) ∪ (Δ[1] ⊗ ∂Δ[n + 1]) ⟶ Δ[1] ⊗ Δ[n + 1]`, whose vertical edge
`(0, 0) ⟶ (1, 0)` lies in the domain and is sent to a coCartesian edge
(`SSet.prodStdSimplex.exists_lift_unionProd_horn_zero`).

These are the existence statements matching the uniqueness statements
`SSet.Homotopy.exists_isEquivalence_of_isCoCartesian` and
`SSet.CoCartesianTransport.exists_isEquivalence`.

## Main results

* `SSet.exists_lift_ihomOver_pre_horn_one_zero`: for an inner fibration `p` and `β : Δ[1] ⟶ S`,
  restriction to the initial vertex, from the `p`-coCartesian edges over `β` to the vertices of `X`
  over the source of `β`, lifts against a monomorphism `Y ⟶ Z` as soon as it does so at each vertex
  of `Z`.
* `SSet.exists_homotopy_isCoCartesian`: a family of vertices of `X_s` parametrized by a simplicial
  set is the start of a family of coCartesian edges over `e`, if each of its members is the source
  of a coCartesian edge over `e`.
* `SSet.nonempty_coCartesianTransport_of_exists_isCoCartesian`: an edge has a coCartesian transport
  if it has coCartesian lifts starting at all vertices of the fiber over its source.
* `SSet.CoCartesianFibration.nonempty_coCartesianTransport`: **existence of coCartesian
  transports** along the edges of the base of a coCartesian fibration.

## References

* J. Lurie, *Higher Topos Theory*, §2.4.2 for the functors associated to an edge, and
  Proposition 3.1.2.1 for the lifting of families of edges (in the dual form of Remark 2.4.1.9).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A lifting problem of `B ⟶ Z` against the restriction `Fun_S(K, X) ⟶ Fun_S(A, X)` of functors
over `β : K ⟶ S` has a solution when the corresponding map `(A ⊗ Z) ∪ (K ⊗ B) ⟶ X` extends to
`K ⊗ Z` over `β`. -/
private lemma exists_lift_ihomOver_pre_of_unionProd {K Z : SSet.{u}} (A : K.Subcomplex)
    (B : Z.Subcomplex) (β : K ⟶ S) (t : (B : SSet) ⟶ ihomOver p β)
    (b : Z ⟶ ihomOver p (A.ι ≫ β)) (w : t ≫ ihomOver.pre A.ι = B.ι ≫ b)
    (h : ∀ a : (Subcomplex.unionProd A B : SSet) ⟶ X,
      Subcomplex.unionProd.ι₁ A B ≫ a = (ihomOver.homEquiv t).val →
      a ≫ p = (Subcomplex.unionProd A B).ι ≫ fst _ _ ≫ β →
        ∃ L : K ⊗ Z ⟶ X, (Subcomplex.unionProd A B).ι ≫ L = a ∧ L ≫ p = fst _ _ ≫ β) :
    ∃ l : Z ⟶ ihomOver p β, B.ι ≫ l = t ∧ l ≫ ihomOver.pre A.ι = b := by
  have hpush := Subcomplex.unionProd.isPushout A B
  let a := hpush.desc (ihomOver.homEquiv t).val (ihomOver.homEquiv b).val (by
    rw [← ihomOver.homEquiv_comp_pre_coe, w, ihomOver.homEquiv_comp_coe])
  obtain ⟨L, hL, hLp⟩ := h a (hpush.inl_desc _ _ _)
    (hpush.hom_ext (by simp [a, (ihomOver.homEquiv t).property])
      (by simp [a, (ihomOver.homEquiv b).property]))
  refine ⟨ihomOver.homEquiv.symm ⟨L, hLp⟩, ihomOver.homEquiv.injective (Subtype.ext ?_),
    ihomOver.homEquiv.injective (Subtype.ext ?_)⟩
  · rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply, ← Subcomplex.unionProd.ι₁_ι,
      Category.assoc, hL, hpush.inl_desc]
  · rw [ihomOver.homEquiv_comp_pre_coe, Equiv.apply_symm_apply, ← Subcomplex.unionProd.ι₂_ι,
      Category.assoc, hL, hpush.inr_desc]

/-- The boundary case of `SSet.exists_lift_ihomOver_pre_horn_one_zero` in positive dimensions:
lifting along the prism `(Λ[1, 0] ⊗ Δ[n + 1]) ∪ (Δ[1] ⊗ ∂Δ[n + 1]) ⟶ Δ[1] ⊗ Δ[n + 1]`, whose
vertical edge over the vertex `0` lies in `Δ[1] ⊗ ∂Δ[n + 1]`. -/
private lemma exists_lift_boundary_succ_pre_horn_one_zero [InnerFibration p] (β : Δ[1] ⟶ S)
    {n : ℕ} (t₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ ihomOver p β)
    (b₀ : Δ[n + 1] ⟶ ihomOver p (Λ[1, 0].ι ≫ β))
    (w₀ : t₀ ≫ ihomOver.pre Λ[1, 0].ι = ∂Δ[n + 1].ι ≫ b₀)
    (ht₀ : ∀ z : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌,
      (Edge.mk' (yonedaEquiv (ihomOver.obj₀Equiv (t₀.app _ z)).val)).IsCoCartesian p) :
    ∃ l : Δ[n + 1] ⟶ ihomOver p β,
      ∂Δ[n + 1].ι ≫ l = t₀ ∧ l ≫ ihomOver.pre Λ[1, 0].ι = b₀ := by
  refine exists_lift_ihomOver_pre_of_unionProd _ _ β t₀ b₀ w₀ fun a ha hap ↦ ?_
  -- The vertical edge over the vertex `0` of `Δ[n + 1]` comes from `Δ[1] ⊗ ∂Δ[n + 1]`.
  have hy : ((Subcomplex.unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1]).app _
      (stdSimplex.edge 1 0 1 (Fin.zero_le _), boundary.edgeZero n)).val =
      (stdSimplex.edge 1 0 1 (Fin.zero_le _), stdSimplex.const (n + 1) 0 _) :=
    Prod.ext rfl (boundary.edgeZero_val n)
  have h1 : yonedaEquiv (𝟙 Δ[1]) = stdSimplex.edge.{u} 1 0 1 (Fin.zero_le _) := by
    ext i; fin_cases i <;> rfl
  refine prodStdSimplex.exists_lift_unionProd_horn_zero (m := 0) p a _ hap
    (hy ▸ ((Subcomplex.unionProd.ι₁ _ _).app _ _).property)
    ((ht₀ (boundary.vertex n 0)).of_edge_eq ?_)
  rw [Edge.mk'_edge, Edge.mk'_edge, ihomOver.obj₀Equiv_app_coe, yonedaEquiv_comp,
    ← Category.id_comp (lift _ _), yonedaEquiv_comp, lift_id_const_app_one, ← yonedaEquiv_const_one,
    ← boundary.edgeZero_eq_yonedaEquiv_const, ← ha, h1]
  exact congrArg (a.app _) (Subtype.ext hy)

/-- A `p`-coCartesian edge `f` over `β : Δ[1] ⟶ S` is a functor `Δ[1] ⟶ X` over `β`. Its
restriction to `Λ[1, 0]` is the functor `v : Λ[1, 0] ⟶ X` over `β` given by the source of `f`. -/
private lemma exists_pre_horn_one_zero_eq (β : Δ[1] ⟶ S)
    (v : (ihomOver p (Λ[1, 0].ι ≫ β) : SSet) _⦋0⦌) {x y : X _⦋0⦌} (f : Edge x y)
    (hf : f.IsCoCartesian p) (hfβ : (f.map p).edge = yonedaEquiv β)
    (hv : yonedaEquiv (horn.ι 0 1 (by decide) ≫ (ihomOver.obj₀Equiv v).val) = x) :
    ∃ a : (ihomOver p β : SSet) _⦋0⦌,
      (Edge.mk' (yonedaEquiv (ihomOver.obj₀Equiv a).val)).IsCoCartesian p ∧
        (ihomOver.pre Λ[1, 0].ι).app _ a = v := by
  refine ⟨ihomOver.obj₀Equiv.symm ⟨yonedaEquiv.symm f.edge, ?_⟩, hf.of_edge_eq (by simp),
    ihomOver.obj₀Equiv.injective (Subtype.ext ?_)⟩
  · rw [yonedaEquiv_symm_comp, Equiv.symm_apply_eq]
    exact hfβ
  · -- The horn `Λ[1, 0]` is the vertex `j : Δ[0] ≅ Λ[1, 0]`.
    let j : Δ[0] ⟶ (Λ[1, 0] : SSet.{u}) := horn.ι 0 1 (by decide)
    have : IsIso j := horn.isIso_ι_one (0 : Fin 2) 1 (by decide)
    have hj : j ≫ Λ[1, 0].ι = stdSimplex.δ 1 := horn.ι_ι _ _ _
    rw [ihomOver.obj₀Equiv_pre_app_coe, Equiv.apply_symm_apply, ← cancel_epi j, reassoc_of% hj,
      stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq, ← hv, Equiv.symm_apply_apply]

section InnerFibration

variable [InnerFibration p]

/-- **Lifting families of coCartesian edges.** Let `p : X ⟶ S` be an inner fibration and
`β : Δ[1] ⟶ S`. Restriction `Fun_S(Δ[1], X) ⟶ Fun_S(Λ[1, 0], X)` of functors over `β` sends an edge
of `X` over `β` to its source. Let `b` be a family of vertices of `X` over the source of `β`,
parametrized by `Z`, each of which is the source of a `p`-coCartesian edge over `β`. Then `b`
extends to a family of `p`-coCartesian edges over `β`, which can be prescribed along a monomorphism
`i : Y ⟶ Z`. -/
theorem exists_lift_ihomOver_pre_horn_one_zero (β : Δ[1] ⟶ S) {Y Z : SSet.{u}} (i : Y ⟶ Z)
    [Mono i] (t : Y ⟶ ihomOver p β) (b : Z ⟶ ihomOver p (Λ[1, 0].ι ≫ β))
    (w : t ≫ ihomOver.pre Λ[1, 0].ι = i ≫ b)
    (ht : ∀ y : Y _⦋0⦌,
      (Edge.mk' (yonedaEquiv (ihomOver.obj₀Equiv (t.app _ y)).val)).IsCoCartesian p)
    (hb : ∀ z : Z _⦋0⦌, ∃ a : (ihomOver p β : SSet) _⦋0⦌,
      (Edge.mk' (yonedaEquiv (ihomOver.obj₀Equiv a).val)).IsCoCartesian p ∧
        (ihomOver.pre Λ[1, 0].ι).app _ a = b.app _ z) :
    ∃ l : Z ⟶ ihomOver p β, i ≫ l = t ∧ l ≫ ihomOver.pre Λ[1, 0].ι = b ∧
      ∀ z : Z _⦋0⦌,
        (Edge.mk' (yonedaEquiv (ihomOver.obj₀Equiv (l.app _ z)).val)).IsCoCartesian p :=
  exists_lift_of_forall_boundary_succ (ihomOver.pre Λ[1, 0].ι)
    (fun v ↦ (Edge.mk' (yonedaEquiv (ihomOver.obj₀Equiv v).val)).IsCoCartesian p)
    (fun _ t₀ b₀ w₀ ht₀ ↦ exists_lift_boundary_succ_pre_horn_one_zero β t₀ b₀ w₀ ht₀) i t b w ht hb

variable {s t : S _⦋0⦌} (e : Edge s t)

/-- **Existence of coCartesian lifts of an edge, parametrized.** Let `p : X ⟶ S` be an inner
fibration, `e : s ⟶ t` an edge of `S`, and `f : K ⟶ X` a map into the fiber over `s`. Suppose that
`f x` is the source of a `p`-coCartesian edge over `e` for every vertex `x` of `K`. Then `f` is the
start of a homotopy over `e`, ending in the fiber over `t`, whose edges `{x} × Δ[1]` are
`p`-coCartesian. The end of the homotopy is unique up to equivalence
(`SSet.Homotopy.exists_isEquivalence_of_isCoCartesian`). -/
theorem exists_homotopy_isCoCartesian {K : SSet.{u}} (f : K ⟶ X) (hf : f ≫ p = const s)
    (h : ∀ x : K _⦋0⦌, ∃ (y : X _⦋0⦌) (g : Edge (f.app _ x) y),
      g.IsCoCartesian p ∧ (g.map p).edge = e.edge) :
    ∃ (g : K ⟶ (fiber p t : SSet)) (H : Homotopy f (g ≫ (fiber p t).ι)),
      H.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
        ∀ x : K _⦋0⦌,
          (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h))).IsCoCartesian p := by
  -- By adjunction, `f` is a family `b` of functors `Λ[1, 0] ⟶ X` over `e`.
  obtain ⟨b, hb⟩ : ∃ b : K ⟶ ihomOver p (Λ[1, 0].ι ≫ yonedaEquiv.symm e.edge),
      (ihomOver.homEquiv b).val = snd _ _ ≫ f :=
    ⟨ihomOver.homEquiv.symm ⟨snd _ _ ≫ f, by
      rw [Category.assoc, hf, horn_one_ι_eq_const, const_comp, e.yonedaEquiv_symm_edge_app_zero,
        comp_const, comp_const]⟩, by rw [Equiv.apply_symm_apply]⟩
  -- Lift this family along `∅ ⟶ K`.
  obtain ⟨l, -, hl, hlc⟩ := exists_lift_ihomOver_pre_horn_one_zero (yonedaEquiv.symm e.edge)
    (⊥ : K.Subcomplex).ι (Subcomplex.isInitialBot.to _) b (Subcomplex.isInitialBot.hom_ext _ _)
    (fun y ↦ y.property.elim) fun x ↦ by
      obtain ⟨y, g, hg, hge⟩ := h x
      refine exists_pre_horn_one_zero_eq _ _ g hg (by simpa using hge) ?_
      rw [ihomOver.obj₀Equiv_app_coe, hb]
      simp [← yonedaEquiv_symm_zero]
  let H : K ⊗ Δ[1] ⟶ X := (β_ _ _).hom ≫ (ihomOver.homEquiv l).val
  have hH : H ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge := by
    simp [H, (ihomOver.homEquiv l).property]
  have hH₀ : ι₀ ≫ H = f := by
    have hf₀ : K ◁ Λ[1, 0].ι ≫ H = fst _ _ ≫ f := by
      rw [BraidedCategory.braiding_naturality_right_assoc, ← ihomOver.homEquiv_comp_pre_coe, hl, hb,
        braiding_hom_snd_assoc]
    rw [whiskerLeft_horn_one_ι, lift_const_zero_eq_comp_ι₀, Category.id_comp,
      Category.assoc] at hf₀
    -- The projection `K ⊗ Λ[1, 0] ⟶ K` has a section, given by the vertex of `Λ[1, 0]`.
    simpa using congrArg (lift (𝟙 K) (const (yonedaEquiv (horn.ι 0 1 (by decide)))) ≫ ·) hf₀
  let g : K ⟶ (fiber p t : SSet) := fiber.lift (ι₁ ≫ H) p t (by
    rw [Category.assoc, hH, ι₁_snd_assoc, const_comp, e.yonedaEquiv_symm_edge_app_one])
  refine ⟨g, .mk' H hH₀ (fiber.lift_ι _ _ _ _).symm, hH, fun x ↦ (hlc x).of_edge_eq ?_⟩
  rw [Edge.mk'_edge, Edge.mk'_edge, Homotopy.mk'_h, ihomOver.obj₀Equiv_app_coe]
  simp [H]

/-- **Existence of coCartesian transports along an edge with coCartesian lifts.** Let `p : X ⟶ S` be
an inner fibration and `e : s ⟶ t` an edge of `S`. If every vertex of the fiber `X_s` is the source
of a `p`-coCartesian edge over `e`, then `e` has a coCartesian transport: a functor of fibers
`X_s ⟶ X_t` associated to `e`. It is unique up to equivalence
(`SSet.CoCartesianTransport.exists_isEquivalence`). -/
theorem nonempty_coCartesianTransport_of_exists_isCoCartesian
    (h : ∀ x : (fiber p s : SSet) _⦋0⦌, ∃ (y : X _⦋0⦌) (g : Edge x.val y),
      g.IsCoCartesian p ∧ (g.map p).edge = e.edge) :
    Nonempty (CoCartesianTransport p e) := by
  obtain ⟨g, H, hH, hc⟩ := exists_homotopy_isCoCartesian e (fiber p s).ι (fiber.ι_comp p s) h
  exact ⟨⟨g, H.h, H.h₀, H.h₁, hH, hc⟩⟩

end InnerFibration

/-- **Existence of coCartesian transports.** Let `p : X ⟶ S` be a coCartesian fibration. Every edge
`e : s ⟶ t` of `S` has a coCartesian transport: a functor of fibers `X_s ⟶ X_t` associated to `e`,
which is unique up to equivalence (`SSet.CoCartesianTransport.exists_isEquivalence`). -/
instance CoCartesianFibration.nonempty_coCartesianTransport [CoCartesianFibration p]
    {s t : S _⦋0⦌} (e : Edge s t) : Nonempty (CoCartesianTransport p e) :=
  nonempty_coCartesianTransport_of_exists_isCoCartesian e fun x ↦ by
    obtain ⟨y, g, hg, h⟩ := exists_isCoCartesian_lift (p := p) (x := x.val)
      (e.ofEq (fiber.app_coe_obj₀ p x).symm rfl)
    exact ⟨y, g, hg, h.trans (Edge.ofEq_edge _ _ _)⟩

end SSet
