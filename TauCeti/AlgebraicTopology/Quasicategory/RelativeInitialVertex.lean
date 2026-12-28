/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Lifting

/-!
# Relatively initial vertices

Let `p : X ⟶ S` be a map of simplicial sets. A vertex `x` of `X` is *initial over `S`*
(`SSet.IsInitialVertexOver`) if every boundary `∂Δ[n + 1] ⟶ X` with initial vertex `x` can be filled
over every filling of its image in `S`. For an inner fibration of quasicategories this holds if `p`
induces weak homotopy equivalences `Hom(x, y) ⟶ Hom(p x, p y)` for all `y`.

The main theorem is that such vertices are closed under the colimits that `p` preserves. The proof
fills boundaries: a filling problem with initial vertex the cone point of `φ : K ⋆ Δ[0] ⟶ X` extends
along the right anodyne inclusion `Δ[0] ⟶ K ⋆ Δ[0]`, is solved over `K`, where all vertices are
initial over `S`, and the solution extends to the cone point because `φ` is a relative colimit.

This file is the dual of `TauCeti.AlgebraicTopology.Quasicategory.RelativeTerminalVertex`.

## Main definitions

* `SSet.IsInitialVertexOver`: relatively initial vertices.

## Main results

* `SSet.isInitialVertexOver_of_isWeakHomotopyEquivalence`: the criterion by mapping spaces.
* `SSet.exists_lift_join_of_isInitialVertexOver`: filling of cones on a diagram of relatively
  initial vertices.
* `SSet.IsColimitCocone.isInitialVertexOver`: closure under colimits.
* `SSet.exists_lift_of_isInitialVertexOver`: a diagram lifts along an inner fibration if its
  vertices lift to relatively initial vertices.

## References

* J. Lurie, *Higher Topos Theory*, §4.3.1.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {K X S : SSet.{u}}

/-- A vertex `x` of `X` is *initial over `S`* if every boundary with initial vertex `x` can be
filled over every filling of its image in `S`. -/
def IsInitialVertexOver (p : X ⟶ S) (x : X _⦋0⦌) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃t : (∂Δ[n + 1] : SSet) ⟶ X⦄ ⦃b : Δ[n + 1] ⟶ S⦄ (sq : CommSq t ∂Δ[n + 1].ι p b),
    t.app _ (boundary.vertex n 0) = x → sq.HasLift

/-- The definition of relatively initial vertices, unfolded. -/
lemma isInitialVertexOver_iff (p : X ⟶ S) (x : X _⦋0⦌) : IsInitialVertexOver p x ↔
    ∀ ⦃n : ℕ⦄ ⦃t : (∂Δ[n + 1] : SSet) ⟶ X⦄ ⦃b : Δ[n + 1] ⟶ S⦄ (sq : CommSq t ∂Δ[n + 1].ι p b),
      t.app _ (boundary.vertex n 0) = x → sq.HasLift :=
  Iff.rfl

variable {p : X ⟶ S}

/-- A vertex `x` is initial over the target of an inner fibration `p` if `p` induces weak homotopy
equivalences on the mapping spaces out of `x`. -/
theorem isInitialVertexOver_of_isWeakHomotopyEquivalence [InnerFibration p] [Quasicategory S]
    {x : X _⦋0⦌} (h : ∀ y : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y p)) :
    IsInitialVertexOver p x :=
  fun _ _ _ sq hx ↦ rightMappingSpace.hasLift_boundary_succ p h sq hx

/-- A map all of whose vertices are initial over the target, and which is surjective on vertices, is
a trivial fibration. -/
theorem rlp_monomorphisms_of_isInitialVertexOver (h : ∀ x, IsInitialVertexOver p x)
    (hp : ∀ s : S _⦋0⦌, ∃ x : X _⦋0⦌, p.app _ x = s) : (monomorphisms SSet.{u}).rlp p := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨_ | n⟩
  · refine ⟨fun {t b} _ ↦ ?_⟩
    obtain ⟨x, hx⟩ := hp (yonedaEquiv b)
    refine ⟨⟨⟨yonedaEquiv.symm x, by ext, ?_⟩⟩⟩
    rw [yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply]
  · exact ⟨fun sq ↦ h _ sq rfl⟩

/-- **Filling cones on relatively initial vertices.** Let `f : K ⟶ X` be a diagram whose vertices
are initial over `S`. An extension of `f` to `K ⋆ ∂Δ[n]` extends to `K ⋆ Δ[n]` over `S`, with
prescribed restriction `Δ[n] ⟶ X`. -/
theorem exists_lift_join_of_isInitialVertexOver {f : K ⟶ X}
    (hf : ∀ k, IsInitialVertexOver p (f.app _ k)) {n : ℕ} {a : join K ∂Δ[n] ⟶ X} {τ : Δ[n] ⟶ X}
    {c : join K Δ[n] ⟶ S} (ha : join.inl _ _ ≫ a = f) (hτ : join.inr _ _ ≫ a = ∂Δ[n].ι ≫ τ)
    (hc : join.map (𝟙 K) ∂Δ[n].ι ≫ c = a ≫ p) (hcτ : join.inr _ _ ≫ c = τ ≫ p) :
    ∃ l : join K Δ[n] ⟶ X, join.map (𝟙 K) ∂Δ[n].ι ≫ l = a ∧ join.inr _ _ ≫ l = τ ∧ l ≫ p = c := by
  -- The data are a map from `K` to the target of the relative slice map `g` of `∂Δ[n] ⟶ Δ[n]`.
  let g := slice.restrictionMap ∂Δ[n].ι p τ
  let v : K ⟶ pullback
      (slice.map (𝟙 _) p (by simp) : slice (∂Δ[n].ι ≫ τ) ⟶ slice (∂Δ[n].ι ≫ τ ≫ p))
      (slice.map ∂Δ[n].ι (𝟙 S) (by simp) : slice (τ ≫ p) ⟶ slice (∂Δ[n].ι ≫ τ ≫ p)) :=
    pullback.lift (slice.homEquiv.symm ⟨a, hτ⟩) (slice.homEquiv.symm ⟨c, hcτ⟩)
      (slice.hom_ext (by simp [hc]))
  have hv : v ≫ pullback.fst _ _ ≫ slice.π _ = f := by
    rw [pullback.lift_fst_assoc, slice.comp_π, Equiv.apply_symm_apply, ha]
  -- The base change of `g` to `K` is a trivial fibration, because `g` lifts boundaries whose
  -- initial vertex lies over a vertex of `K`.
  have H : (monomorphisms SSet.{u}).rlp (pullback.snd g v) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    refine ⟨fun {s k} sq ↦ ?_⟩
    have sq' : CommSq (s ≫ pullback.fst _ _) ∂Δ[m].ι g (k ≫ v) :=
      ⟨by rw [Category.assoc, pullback.condition, sq.w_assoc]⟩
    have := slice.hasLift_restrictionMap_of_hasLift_boundary sq' fun {_ _} sq'' h ↦
      hf (k.app _ (stdSimplex.obj₀Equiv.symm 0)) sq''
        (h.trans (by rw [Category.assoc, hv, NatTrans.comp_app_apply]))
    exact ⟨⟨⟨pullback.lift sq'.lift k sq'.fac_right,
      pullback.hom_ext (by simp [sq'.fac_left]) (by simp [sq.w]), pullback.lift_snd _ _ _⟩⟩⟩
  have := H (initial.to K) (monomorphisms.infer_property _)
  have sq : CommSq (initial.to _) (initial.to K) (pullback.snd g v) (𝟙 K) :=
    ⟨initial.hom_ext _ _⟩
  have hl : (sq.lift ≫ pullback.fst _ _) ≫ g = v := by
    rw [Category.assoc, pullback.condition, sq.fac_right_assoc, Category.id_comp]
  have hl₁ := congrArg (fun F ↦ (slice.homEquiv F).val) (hl =≫ pullback.fst _ _)
  have hl₂ := congrArg (fun F ↦ (slice.homEquiv F).val) (hl =≫ pullback.snd _ _)
  simp only [g, v, Category.assoc, pullback.lift_fst, pullback.lift_snd,
    slice.restrictionMap_fst, slice.restrictionMap_snd, Equiv.apply_symm_apply] at hl₁ hl₂
  simp only [← Category.assoc, slice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
    Category.comp_id] at hl₁ hl₂
  exact ⟨_, hl₁, (slice.homEquiv _).property, hl₂⟩

/-- Cocones extend along right anodyne maps `i : L ⟶ M`, relative to a monomorphism `j : A ⟶ B` of
families. -/
private lemma exists_extension_join {L M A B C : SSet.{u}} [Quasicategory C] {i : L ⟶ M}
    (hi : rightAnodyneExtensions i) (j : A ⟶ B) [Mono j] {a : join M A ⟶ C} {c : join L B ⟶ C}
    (h : join.map (𝟙 L) j ≫ c = join.map i (𝟙 A) ≫ a) :
    ∃ l : join M B ⟶ C, join.map (𝟙 M) j ≫ l = a ∧ join.map i (𝟙 B) ≫ l = c := by
  have hc : join.inl _ _ ≫ c = i ≫ join.inl _ _ ≫ a := by
    have := join.inl L A ≫= h
    rwa [join.inl_map_assoc, join.inl_map_assoc, Category.id_comp] at this
  have := coslice.rlp_map_of_rightAnodyneExtensions (join.inl _ _ ≫ a) hi j
    (monomorphisms.infer_property j)
  have sq : CommSq (coslice.homEquiv.symm ⟨a, rfl⟩) j
      (coslice.map i (𝟙 C) (by simp) :
        coslice (join.inl _ _ ≫ a) ⟶ coslice (i ≫ join.inl _ _ ≫ a))
      (coslice.homEquiv.symm ⟨c, hc⟩) := ⟨coslice.hom_ext (by
    rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.comp_id, h])⟩
  refine ⟨(coslice.homEquiv sq.lift).val, ?_, ?_⟩
  · rw [← coslice.homEquiv_comp_coe, sq.fac_left, Equiv.apply_symm_apply]
  · have := congrArg (fun F ↦ (coslice.homEquiv F).val) sq.fac_right
    beta_reduce at this
    rwa [coslice.homEquiv_comp_map_coe, Category.comp_id, Equiv.apply_symm_apply] at this

/-- **Relatively initial vertices are closed under colimits.** If the vertices of a diagram are
initial over the target of an inner fibration `p`, then so is the cone point of a colimit cocone
that `p` preserves. -/
theorem IsColimitCocone.isInitialVertexOver [Quasicategory S] [InnerFibration p]
    {φ : join K Δ[0] ⟶ X} (hφ : IsColimitCocone φ) (hφp : IsColimitCocone (φ ≫ p))
    (h : ∀ k : K _⦋0⦌, IsInitialVertexOver p (φ.app _ ((join.inl K Δ[0]).app _ k))) :
    IsInitialVertexOver p (yonedaEquiv (join.inr K Δ[0] ≫ φ)) := by
  have := quasicategory_of_innerFibration p
  intro n t b sq ht
  obtain ⟨n, rfl⟩ : ∃ m, n = 0 + m := ⟨n, (Nat.zero_add n).symm⟩
  refine slice.hasLift_boundary_of_hasLift_restrictionMap (n := 0) (m := n) sq
    fun {σ a' b'} sq' hb ↦ ?_
  let e : Δ[0] ⟶ X := join.inr K Δ[0] ≫ φ
  -- The lifting problem is a map `a₀ : Δ[0] ⋆ ∂Δ[n] ⟶ X` and an extension `c₀` of its image.
  let A₀ := slice.homEquiv (b' ≫ pullback.fst _ _)
  let C₀ := slice.homEquiv (b' ≫ pullback.snd _ _)
  have hA₀ : join.inl _ _ ≫ A₀.val = e := by
    rw [← slice.comp_π, Category.assoc]
    apply yonedaEquiv.injective
    refine Eq.trans ?_ (hb.trans ht)
    exact congrArg ((b' ≫ pullback.fst _ _ ≫ slice.π _).app _) 
      (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  have hAC : join.map (𝟙 _) ∂Δ[n].ι ≫ C₀.val = A₀.val ≫ p := by
    have h := congrArg (fun F ↦ (slice.homEquiv (b' ≫ F)).val) (pullback.condition
      (f := (slice.map (𝟙 _) p (by simp) : slice (∂Δ[n].ι ≫ σ) ⟶ slice (∂Δ[n].ι ≫ σ ≫ p)))
      (g := (slice.map ∂Δ[n].ι (𝟙 S) (by simp) : slice (σ ≫ p) ⟶ slice (∂Δ[n].ι ≫ σ ≫ p))))
    simp only [← Category.assoc, slice.homEquiv_comp_map_coe, join.map_id, Category.id_comp,
      Category.comp_id] at h
    exact h.symm
  -- Extend both along the right anodyne map `Δ[0] ⟶ K ⋆ Δ[0]`.
  obtain ⟨α, hα, hα'⟩ := exists_extension_join (join.rightAnodyneExtensions_inr K)
    (initial.to (∂Δ[n] : SSet.{u})) (a := (coslice.homEquiv (p := φ) (initial.to _)).val)
    (c := A₀.val) (congrArg (fun F ↦ (coslice.homEquiv (p := e) F).val)
      (initial.hom_ext (initial.to _ ≫ coslice.homEquiv.symm ⟨A₀.val, hA₀⟩)
        (initial.to _ ≫ coslice.map (join.inr K Δ[0]) (𝟙 X) (by simp [e]))) |> fun h ↦ by
      rwa [coslice.homEquiv_comp_coe, coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply,
        Category.comp_id] at h)
  have hαφ : join.inl _ _ ≫ α = φ := by
    rw [← (coslice.homEquiv (p := φ) (initial.to _)).property, ← hα, join.inl_map_assoc,
      Category.id_comp]
  obtain ⟨γ, hγ, hγ'⟩ := exists_extension_join (join.rightAnodyneExtensions_inr K) ∂Δ[n].ι
    (a := α ≫ p) (c := C₀.val) (by rw [hAC, ← hα', Category.assoc])
  have hγφ : join.inl _ _ ≫ γ = φ ≫ p := by
    rw [← hαφ, Category.assoc, ← hγ, join.inl_map_assoc, Category.id_comp]
  -- Solve the lifting problem over `K`.
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_join_of_isInitialVertexOver
    (f := join.inl K Δ[0] ≫ φ) (p := p) (fun k ↦ by rw [NatTrans.comp_app_apply]; exact h k)
    (a := join.map (join.inl K Δ[0]) (𝟙 _) ≫ α) (τ := σ)
    (c := join.map (join.inl K Δ[0]) (𝟙 _) ≫ γ)
    (by rw [join.inl_map_assoc, hαφ])
    (by rw [← A₀.property, ← hα', join.inr_map_assoc, join.inr_map_assoc])
    (by
      rw [Category.assoc, ← hγ, ← join.map_comp_assoc, ← join.map_comp_assoc]
      simp only [Category.id_comp, Category.comp_id])
    (by rw [← C₀.property, ← hγ', join.inr_map_assoc, join.inr_map_assoc])
  have hlφ : join.inl _ _ ≫ l = join.inl _ _ ≫ φ := by
    rw [← hαφ, ← join.inl_map_assoc _ (𝟙 _), ← hl₁, join.inl_map_assoc, Category.id_comp]
  -- Extend the solution to the cone point.
  have hR := hφ.rlp_restrictionMap hφp ∂Δ[n].ι (monomorphisms.infer_property _)
  have sq₂ : CommSq (coslice.homEquiv.symm ⟨α, hαφ⟩) ∂Δ[n].ι
      (coslice.restrictionMap (join.inl K Δ[0]) p φ)
      (pullback.lift (coslice.homEquiv.symm ⟨l, hlφ⟩) (coslice.homEquiv.symm ⟨γ, hγφ⟩)
        (coslice.hom_ext (by simp [hl₃]))) :=
    ⟨pullback.hom_ext (coslice.hom_ext (by simp [hl₁])) (coslice.hom_ext (by simp [hγ]))⟩
  let L := (coslice.homEquiv sq₂.lift).val
  have hL₁ : join.map (join.inl K Δ[0]) (𝟙 _) ≫ L = l := by
    have h := sq₂.fac_right =≫ pullback.fst _ _
    rw [Category.assoc, coslice.restrictionMap_fst, pullback.lift_fst] at h
    have h' := (coslice.homEquiv_comp_map_coe _ _ _ _).symm.trans
      ((congrArg (fun F ↦ (coslice.homEquiv F).val) h).trans
        (congrArg Subtype.val (Equiv.apply_symm_apply _ _)))
    rwa [Category.comp_id] at h'
  have hL₂ : L ≫ p = γ := by
    have h := sq₂.fac_right =≫ pullback.snd _ _
    rw [Category.assoc, coslice.restrictionMap_snd, pullback.lift_snd] at h
    have h' := (coslice.homEquiv_comp_map_coe _ _ _ _).symm.trans
      ((congrArg (fun F ↦ (coslice.homEquiv F).val) h).trans
        (congrArg Subtype.val (Equiv.apply_symm_apply _ _)))
    rwa [join.map_id, Category.id_comp] at h'
  have hL₃ : join.map (𝟙 _) ∂Δ[n].ι ≫ L = α := by
    rw [← coslice.homEquiv_comp_coe, sq₂.fac_left, Equiv.apply_symm_apply]
  have hM : join.inr _ _ ≫ join.map (join.inr K Δ[0]) (𝟙 _) ≫ L = σ := by
    rw [← hl₂, ← hL₁, join.inr_map_assoc, join.inr_map_assoc]
  have hU (u v : (∂Δ[0] : SSet.{u}) ⟶ slice σ) : u = v := by
    revert u v
    rw [boundary_zero]
    exact fun u v ↦ NatTrans.ext (funext fun _ ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ x.property.elim)
  refine ⟨⟨⟨slice.homEquiv.symm ⟨_, hM⟩, hU _ _, pullback.hom_ext ?_ ?_⟩⟩⟩
  · refine slice.hom_ext ?_
    rw [Category.assoc, slice.restrictionMap_fst, slice.homEquiv_comp_map_coe, Category.comp_id,
      Equiv.apply_symm_apply]
    change _ = A₀.val
    rw [← hα', ← hL₃, ← join.map_comp_assoc, ← join.map_comp_assoc]
    simp only [Category.id_comp, Category.comp_id]
  · refine slice.hom_ext ?_
    rw [Category.assoc, slice.restrictionMap_snd, slice.homEquiv_comp_map_coe, join.map_id,
      Category.id_comp, Equiv.apply_symm_apply, Category.assoc, hL₂]
    exact hγ'

/-- **Lifting diagrams to relatively initial vertices.** A diagram `b : K ⟶ S` lifts along `p` if
every vertex of `b` lifts to a vertex of `X` which is initial over `S`. -/
theorem exists_lift_of_isInitialVertexOver (b : K ⟶ S)
    (h : ∀ k : K _⦋0⦌, ∃ x, IsInitialVertexOver p x ∧ p.app _ x = b.app _ k) :
    ∃ l : K ⟶ X, l ≫ p = b ∧ ∀ k : K _⦋0⦌, IsInitialVertexOver p (l.app _ k) := by
  obtain ⟨l, -, hl, hl'⟩ := exists_lift_of_forall_boundary_succ p (IsInitialVertexOver p)
    (fun n t b w ht ↦ by
      have sq : CommSq t ∂Δ[n + 1].ι p b := ⟨w⟩
      have := ht _ sq rfl
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩)
    (initial.to K) (initial.to X) b (initial.hom_ext _ _)
    (fun y ↦ ((initial.to ((⊥ : K.Subcomplex) : SSet)).app _ y).property.elim) h
  exact ⟨l, hl, hl'⟩

namespace IsInitialVertexOver

/-- Edges out of the image of a relatively initial vertex lift, with prescribed target. -/
theorem exists_edge {x : X _⦋0⦌} (hx : IsInitialVertexOver p x) (y : X _⦋0⦌)
    (e : S.Edge (p.app _ x) (p.app _ y)) : ∃ e' : X.Edge x y, p.app _ e'.edge = e.edge := by
  have sq : CommSq (boundary.descOne x y) ∂Δ[1].ι p (yonedaEquiv.symm e.edge) := ⟨by
    refine boundary.hom_ext fun j ↦ ?_
    rw [boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, ← Category.assoc,
      boundary.ι_descOne]
    fin_cases j
    · simp [e.tgt_eq]
    · simp [e.src_eq]⟩
  have hv : (boundary.descOne x y).app _ (boundary.vertex 0 0) = x := by
    have h := congrArg yonedaEquiv (boundary.ι_descOne x y 1)
    rw [yonedaEquiv_comp] at h
    refine .trans (congrArg _ ?_) (h.trans (yonedaEquiv_const x))
    refine (boundary.map_const_yonedaEquiv_ι (n := 0) 1 0).symm.trans ?_
    rw [SimplexCategory.const_eq_id, op_id]
    exact Functor.map_id_apply (∂Δ[0 + 1] : SSet.{u}) _ _
  have := hx sq hv
  have hj (j : Fin 2) : X.δ j (yonedaEquiv sq.lift) = ![y, x] j := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι_assoc, sq.fac_left, boundary.ι_descOne]
    fin_cases j <;> exact yonedaEquiv_const _
  refine ⟨Edge.mk (yonedaEquiv sq.lift) (hj 1) (hj 0), ?_⟩
  exact (yonedaEquiv_comp _ _).symm.trans
    ((congrArg yonedaEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _))

private lemma isColimitCocone_iff_isEquivalence [Quasicategory X] (φ : join Δ[0] Δ[0] ⟶ X) :
    IsColimitCocone φ ↔
      (Edge.mk' (yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ φ))).IsEquivalence := by
  rw [isColimitCocone_iff_of_eq rfl,
    coslice.isColimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)]
  refine Edge.isEquivalence_iff_of_edge_eq ?_
  have h : const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = 𝟙 (Δ[0] : SSet.{u}) := by
    ext
  rw [coslice.edge_edge, Edge.mk'_edge, Equiv.apply_symm_apply, h, join.map_id, Category.id_comp]

/-- Relatively initial vertices of an inner fibration are closed under equivalences. -/
theorem of_isEquivalence [Quasicategory S] [InnerFibration p] {x y : X _⦋0⦌}
    (hx : IsInitialVertexOver p x) (e : X.Edge x y) (he : e.IsEquivalence) :
    IsInitialVertexOver p y := by
  have := quasicategory_of_innerFibration p
  let φ := (join.coneEdgeEquiv y x).symm e
  have hφ : yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ φ.val) = e.edge := by
    rw [join.coneEdgeEquiv_symm_apply_coe, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  have h₁ : IsColimitCocone φ.val := (isColimitCocone_iff_isEquivalence _).2
    ((Edge.isEquivalence_iff_of_edge_eq (by rw [Edge.mk'_edge, hφ])).1 he)
  have h₂ : IsColimitCocone (φ.val ≫ p) := (isColimitCocone_iff_isEquivalence _).2
    ((Edge.isEquivalence_iff_of_edge_eq (by
      rw [Edge.mk'_edge, Edge.map_edge, ← Category.assoc, yonedaEquiv_comp, hφ])).1 (he.map p))
  have h := h₁.isInitialVertexOver h₂ fun k ↦ by
    rw [← NatTrans.comp_app_apply, φ.property.1]
    simpa using hx
  rwa [φ.property.2, yonedaEquiv_const] at h

end IsInitialVertexOver

end SSet
