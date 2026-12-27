/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Invariance
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.EvaluationTarget
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Looping detects stability
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
open Opposite MorphismProperty

namespace SSet

namespace loopCriterion

/-- The map between products of simplices given by a monotone map on vertices. -/
private noncomputable def ofMonotone {n m k : ℕ} (f : Fin (n + 1) × Fin (m + 1) →o Fin (k + 1)) :
    (Δ[n] ⊗ Δ[m] : SSet.{u}) ⟶ Δ[k] :=
  (prodStdSimplex.isoNerve n m).hom ≫
    nerveMap (Monotone.functor
      (f := fun x : ULift.{u} (Fin (n + 1) × Fin (m + 1)) ↦ ULift.up (f x.down))
      fun _ _ h ↦ f.monotone h) ≫ (stdSimplex.isoNerve k).inv

private lemma hom_ext_stdSimplex {X : SSet.{u}} {n : ℕ} {f g : X ⟶ Δ[n]}
    (h : ∀ {l : ℕ} (x : X _⦋l⦌) (i : Fin (l + 1)), f.app _ x i = g.app _ x i) : f = g := by
  refine NatTrans.ext (funext fun ⟨⟨l⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact stdSimplex.ext _ _ (h x)

private lemma ofMonotone_app {n m k l : ℕ} (f : Fin (n + 1) × Fin (m + 1) →o Fin (k + 1))
    (x : (Δ[n] ⊗ Δ[m] : SSet.{u}) _⦋l⦌) (i : Fin (l + 1)) :
    (ofMonotone f).app _ x i = f (x.1 i, x.2 i) :=
  (rfl)

/-- The maximum. -/
private noncomputable def sup : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  ofMonotone ⟨fun x ↦ x.1 ⊔ x.2, by decide⟩

/-- The map `(t, (a, b)) ↦ b` for `t = 0` and `(t, (a, b)) ↦ 2 + a` for `t = 1`. -/
private noncomputable def stair : (Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}) ⟶ Δ[3] :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫
      ofMonotone (k := 3) ⟨fun x ↦ if x.1 = 0 then 0 else x.2.natAdd 2, by decide⟩)
    (snd _ _ ≫ snd _ _) ≫ ofMonotone ⟨fun x ↦ x.1 ⊔ x.2.castLE (by decide), by decide⟩

private lemma stair_app {l : ℕ} (x : (Δ[1] ⊗ (Δ[1] ⊗ Δ[1]) : SSet.{u}) _⦋l⦌) (i : Fin (l + 1)) :
    stair.app _ x i = (if x.1 i = 0 then 0 else (x.2.1 i).natAdd 2) ⊔ (x.2.2 i).castLE (by decide) :=
  (rfl)

/-- The vertex `(a, b)` of the square. -/
private noncomputable abbrev pt (a b : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
  (square.inclFst b).app _ (stdSimplex.const 1 a _)

private lemma exists_eq_pt (k : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : ∃ a b, k = pt a b := by
  refine ⟨k.1 0, k.2 0, Prod.ext ?_ ?_⟩ <;> refine stdSimplex.ext _ _ fun t ↦ ?_ <;>
    fin_cases t <;> rfl

private lemma vertex_eq {C : SSet.{u}} (τ : Δ[1] ⊗ Δ[1] ⟶ C) (a b : Fin 2) :
    square.vertex τ a b = τ.app _ (pt a b) := by
  rw [square.vertex_def, yonedaEquiv_comp, square.yonedaEquiv_lift_δ_δ]

private lemma exists_eq_const (k : (Δ[1] : SSet.{u}) _⦋0⦌) : ∃ a, k = stdSimplex.const 1 a _ := by
  refine ⟨k 0, stdSimplex.ext _ _ fun t ↦ ?_⟩
  fin_cases t
  rfl

/-- A map from the interval is an equivalence if the edge that it represents is one. -/
private def IsEqv {C : SSet.{u}} (e : Δ[1] ⟶ C) : Prop := (Edge.mk' (yonedaEquiv e)).IsEquivalence

variable {C : SSet.{u}} [Quasicategory C]

omit [Quasicategory C] in
private lemma isEqv_const (x : C _⦋0⦌) : IsEqv (const x : Δ[1] ⟶ C) :=
  (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.id x)
    (by rw [Edge.id_edge, σ_zero_eq_yonedaEquiv_const]; rfl)).2 (Edge.isEquivalence_id x)

private lemma isEqv_comp_iff {D : SSet.{u}} [Quasicategory D] {p : C ⟶ D}
    (hp : (monomorphisms SSet.{u}).rlp p) (e : Δ[1] ⟶ C) : IsEqv (e ≫ p) ↔ IsEqv e := by
  refine Iff.trans ?_ ((IsCatEquiv.of_rlp hp).isEquivalence_map_iff (Edge.mk' (yonedaEquiv e)))
  exact Edge.isEquivalence_iff_of_edge_eq (yonedaEquiv_comp _ _)

omit [Quasicategory C] in
private lemma isEqv_of_isZeroVertex {e : Δ[1] ⟶ C}
    (h : ∀ a, C.IsZeroVertex (e.app _ (stdSimplex.const 1 a _))) : IsEqv e := by
  have h' (a : Fin 2) : C.IsZeroVertex (C.δ a.rev (yonedaEquiv e)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    convert h a using 1
    rw [yonedaEquiv_comp]
    congr 1
    refine stdSimplex.ext _ _ fun t ↦ ?_
    fin_cases t
    fin_cases a <;> rfl
  obtain ⟨I⟩ := (h' 0).isInitialVertex.nonempty_invStruct (h' 1).isInitialVertex
    (Edge.mk' (yonedaEquiv e))
  exact I.isEquivalence

/-- A homotopy of squares whose components are equivalences preserves pushout squares. -/
private lemma isPushoutSquare_iff_of_homotopy (H : (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (h : ∀ a b, IsEqv (lift (const (pt a b)) (𝟙 _) ≫ H)) :
    IsPushoutSquare (ι₀ ≫ H) ↔ IsPushoutSquare (ι₁ ≫ H) := by
  let J : Homotopy (ι₀ ≫ H) (ι₁ ≫ H) := .mk' H rfl rfl
  have := isPushoutSquare_iff_of_isEquivalence ((ihomEdgeEquiv _ _).symm J) (by
    rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
    intro k
    obtain ⟨a, b, rfl⟩ := exists_eq_pt k
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (h a b)
    rw [ihomEdgeEquiv_symm_map_evalAt_edge]
    rfl)
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

omit [Quasicategory C] in
/-- If looping is an equivalence, then two fibre squares with the same fibre are equivalent. -/
private lemma exists_isEquivalence_of_inclFst_eq
    (hf : (monomorphisms SSet.{u}).rlp (fiberSquares.fiber C))
    {σ τ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsFiberSq σ) (hτ : IsFiberSq τ)
    (h : square.inclFst 0 ≫ σ = square.inclFst 0 ≫ τ) :
    ∃ e : Edge ((ihomObj₀Equiv _ C).symm σ) ((ihomObj₀Equiv _ C).symm τ), e.IsEquivalence := by
  let x : (fiberSquares C : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ C).symm σ, (fiberSquares.mem_iff _).2 (by rwa [Equiv.apply_symm_apply])⟩
  let y : (fiberSquares C : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ C).symm τ, (fiberSquares.mem_iff _).2 (by rwa [Equiv.apply_symm_apply])⟩
  obtain ⟨e, he⟩ := exists_edge_isEquivalence_of_rlp_monomorphisms hf (x := x) (x' := y) (by
    rw [fiberSquares.fiber_def]
    change ((pre (square.inclFst 0)).app C).app _ ((ihomObj₀Equiv _ C).symm σ) =
      ((pre (square.inclFst 0)).app C).app _ ((ihomObj₀Equiv _ C).symm τ)
    rw [pre_app_app_ihomObj₀Equiv_symm, pre_app_app_ihomObj₀Equiv_symm, h])
  exact ⟨e.map (fiberSquares C).ι, he.map _⟩

/-- If looping is an equivalence, then a map with zero fibre is an equivalence. -/
private lemma isEqv_of_isFiberSq (hf : (monomorphisms SSet.{u}).rlp (fiberSquares.fiber C))
    {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsFiberSq σ) (h₀ : C.IsZeroVertex (σ.app _ (pt 0 0))) :
    IsEqv (square.inclSnd 1 ≫ σ) := by
  let ρ : Δ[1] ⊗ Δ[1] ⟶ C := fst _ _ ≫ square.inclFst 0 ≫ σ
  have hρ : IsFiberSq ρ := by
    refine ⟨?_, ?_⟩
    · rw [vertex_eq]
      change C.IsZeroVertex (σ.app _ _)
      convert h₀ using 2
      refine Prod.ext ?_ ?_ <;> refine stdSimplex.ext _ _ fun t ↦ ?_ <;> fin_cases t <;> rfl
    · rw [← square.isPullbackSquare_flip_iff]
      have : (β_ _ _).hom ≫ ρ = snd _ _ ≫ square.inclFst 0 ≫ σ := by simp [ρ]
      rw [this]
      exact square.isPullbackSquare_snd_comp (square.inclFst 0 ≫ σ)
  obtain ⟨e, he⟩ := exists_isEquivalence_of_inclFst_eq hf hσ hρ (by simp [ρ])
  obtain ⟨H, h₀, h₁⟩ := exists_isom_factorization_of_isEquivalence e he
  rw [Equiv.apply_symm_apply] at h₀ h₁
  have h₂ : IsEqv (square.inclSnd 1 ≫ ρ) := by
    have : square.inclSnd 1 ≫ ρ = const (σ.app _ (pt 1 0)) := by
      simp [ρ]
    rw [this]
    exact isEqv_const _
  rw [h₁, ← Category.assoc, isEqv_comp_iff (isom.rlp_evalAt 1)] at h₂
  rwa [h₀, ← Category.assoc, isEqv_comp_iff (isom.rlp_evalAt 0)]

omit [Quasicategory C] in
/-- A simplex extends to a cone on it whose cone point is a zero vertex. -/
private lemma exists_cone (h₀ : C.HasZeroVertex) {n : ℕ} (s : Δ[n] ⟶ C) :
    ∃ T : Δ[n + 1] ⟶ C, stdSimplex.δ 0 ≫ T = s ∧ C.IsZeroVertex (T.app _ (stdSimplex.const _ 0 _)) := by
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 h₀
  obtain ⟨r, hr⟩ := exists_section_of_rlp ((isInitialVertex_iff_rlp_monomorphisms_π o).1
    ho.isInitialVertex)
  refine ⟨(join.coneIso n).inv ≫ (coslice.homEquiv (s ≫ r)).val, ?_, ?_⟩
  · rw [join.δ_zero_comp_coneIso_inv_assoc, ← coslice.comp_π, Category.assoc, hr, Category.comp_id]
  · have h := join.const_zero_comp_coneIso_inv_assoc (n := n) (coslice.homEquiv (s ≫ r)).val
    rw [(coslice.homEquiv (s ≫ r)).property] at h
    have h' := congrArg yonedaEquiv h
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp] at h'
    convert ho using 1
    refine Eq.trans ?_ h'
    congr 1

/-- The family of edges `(a, b) ↦ (T b ⟶ T (2 + a))` of a `3`-simplex `T`. -/
private noncomputable def edges (T : Δ[3] ⟶ C) : Δ[1] ⊗ Δ[1] ⟶ (ihom Δ[1]).obj C :=
  curry (stair ≫ T)

/-- The family of edges of a `3`-simplex is a pushout square. -/
private lemma isPushoutSquare_edges (T : Δ[3] ⟶ C) : IsPushoutSquare (edges T) := by
  refine (isPushoutSquare_iff _).2 (coslice.isColimit_of_forall_evalAt _ fun k ↦ ?_)
  rw [← isPushoutSquare_comp_iff_isColimit]
  obtain ⟨a, rfl⟩ := exists_eq_const k
  rw [edges, curry_evalAt]
  revert a
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h : lift (const (stdSimplex.const 1 0 _)) (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) ≫ stair =
        snd _ _ ≫ lift (const (stdSimplex.const 1 0 _)) (square.inclSnd 0) ≫ stair := by
      exact hom_ext_stdSimplex fun _ _ ↦ rfl
    rw [reassoc_of% h]
    exact square.isPushoutSquare_snd_comp _
  · have h : lift (const (stdSimplex.const 1 1 _)) (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) ≫ stair =
        fst _ _ ≫ lift (const (stdSimplex.const 1 1 _)) (square.inclFst 0) ≫ stair := by
      refine hom_ext_stdSimplex fun x i ↦ ?_
      change (if (1 : Fin 2) = 0 then 0 else (x.1 i).natAdd 2) ⊔ (x.2 i).castLE _ =
        (if (1 : Fin 2) = 0 then 0 else (x.1 i).natAdd 2) ⊔ (0 : Fin 2).castLE _
      generalize x.1 i = a
      generalize x.2 i = b
      revert a b
      decide
    have h' := square.isPushoutSquare_snd_comp
      ((lift (const (stdSimplex.const 1 1 _)) (square.inclFst 0) ≫ stair) ≫ T)
    rw [← square.isPushoutSquare_flip_iff] at h'
    rw [reassoc_of% h]
    simpa using h'

/-- **The main construction.** Let `F ⟶ x ⟶ z` be composable edges, and let `q` be a fibre square
whose fibre is `F ⟶ x`. There is a family of fibre squares, parametrized by the square, whose family
of fibres is `(a, b) ↦ (T b ⟶ T (2 + a))` for a `3`-simplex `T` on `0 ⟶ F ⟶ x ⟶ z`, whose value at
`(0, 1)` is `q`, and whose vertices `(1, 1)` form a pushout square. -/
private lemma exists_family (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hf : (monomorphisms SSet.{u}).rlp (fiberSquares.fiber C)) (s : Δ[2] ⟶ C)
    {q : Δ[1] ⊗ Δ[1] ⟶ C} (hq : IsFiberSq q) (hqs : square.inclFst 0 ≫ q = stdSimplex.δ 2 ≫ s) :
    ∃ (U : (Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C) (T : Δ[3] ⟶ C), stdSimplex.δ 0 ≫ T = s ∧
      C.IsZeroVertex (T.app _ (stdSimplex.const _ 0 _)) ∧
      (∀ k, IsFiberSq (lift (𝟙 _) (const k) ≫ U)) ∧
      lift (𝟙 _) (const (pt 0 1)) ≫ U = q ∧
      square.inclFst 0 ▷ (Δ[1] ⊗ Δ[1]) ≫ U = stair ≫ T ∧
      IsPushoutSquare (lift (const (pt 1 1)) (𝟙 _) ≫ U) := by
  obtain ⟨T, hT, hT₀⟩ := exists_cone h₀ s
  let y : (fiberSquares C : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ C).symm q, (fiberSquares.mem_iff _).2 (by rwa [Equiv.apply_symm_apply])⟩
  have hy : (fiberSquares.fiber C).app _ y = (edges T).app _ (pt 0 1) := by
    refine Eq.trans ?_ ((ihomObj₀Equiv _ C).symm_apply_apply _)
    rw [ihomObj₀Equiv_app, edges, uncurry_curry, fiberSquares.fiber_def]
    change ((pre (square.inclFst 0)).app C).app _ ((ihomObj₀Equiv _ C).symm q) = _
    rw [pre_app_app_ihomObj₀Equiv_symm, hqs, ← hT]
    have h : lift (𝟙 (Δ[1] : SSet.{u})) (const (pt 0 1)) ≫ stair =
        stdSimplex.δ 2 ≫ stdSimplex.δ 0 := by
      refine hom_ext_stdSimplex fun x i ↦ ?_
      change (if x i = 0 then 0 else (0 : Fin 2).natAdd 2) ⊔ (1 : Fin 2).castLE _ =
        (0 : Fin 4).succAbove ((2 : Fin 3).succAbove (x i))
      generalize x i = a
      revert a
      decide
    rw [reassoc_of% h]
  have : Mono (const (pt 0 1) : Δ[0] ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u})) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have sq : CommSq (const y : Δ[0] ⟶ _) (const (pt 0 1) : Δ[0] ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u}))
      (fiberSquares.fiber C) (edges T) := ⟨by rw [const_comp, const_comp, hy]⟩
  have := hf _ (MorphismProperty.monomorphisms.infer_property
    (const (pt 0 1) : Δ[0] ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u})))
  let G := sq.lift
  have hG : (const (pt 0 1) : Δ[0] ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u})) ≫ G = const y := sq.fac_left
  have hG' : G ≫ fiberSquares.fiber C = edges T := sq.fac_right
  refine ⟨uncurry (G ≫ (fiberSquares C).ι), T, hT, hT₀, fun k ↦ ?_, ?_, ?_, ?_⟩
  · rw [← ihomObj₀Equiv_app]
    exact (fiberSquares.mem_iff _).1 (G.app _ k).property
  · rw [← ihomObj₀Equiv_app]
    have h : G.app _ (pt 0 1) = y := by
      have h := congrArg yonedaEquiv hG
      rwa [const_comp, yonedaEquiv_const, yonedaEquiv_const] at h
    change ihomObj₀Equiv _ _ (G.app _ (pt 0 1)).val = q
    rw [h]
    exact Equiv.apply_symm_apply _ _
  · rw [← uncurry_pre_app, Category.assoc, ← fiberSquares.fiber_def, hG', edges, uncurry_curry]
  · rw [← curry_evalAt, curry_uncurry]
    have h₁ : IsPushoutSquare G := by
      rw [← isPushoutSquare_comp_iff_of_rlp _ hf, hG']
      exact isPushoutSquare_edges T
    have h₂ := ((isPushoutSquare_comp_iff_of_rlp _
      (fiberSquares.rlp_base h₀ hC)).2 h₁).comp_evalAt_one
    rwa [fiberSquares.base_def, Category.assoc, Category.assoc, pre_app_comp_evalAt,
      ← square.inclFst_app_const, ← Category.assoc] at h₂

private lemma hom_ext_square {X : SSet.{u}} {f g : X ⟶ Δ[1] ⊗ Δ[1]}
    (h₁ : ∀ {l : ℕ} (x : X _⦋l⦌) (i : Fin (l + 1)), (f.app _ x).1 i = (g.app _ x).1 i)
    (h₂ : ∀ {l : ℕ} (x : X _⦋l⦌) (i : Fin (l + 1)), (f.app _ x).2 i = (g.app _ x).2 i) : f = g :=
  CartesianMonoidalCategory.hom_ext _ _ (hom_ext_stdSimplex h₁) (hom_ext_stdSimplex h₂)

private lemma comp_congr {X D : SSet.{u}} {f g : X ⟶ (Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1])}
    (U : (Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ D)
    (h₁ : ∀ {l : ℕ} (x : X _⦋l⦌) (i : Fin (l + 1)), (f.app _ x).1.1 i = (g.app _ x).1.1 i)
    (h₂ : ∀ {l : ℕ} (x : X _⦋l⦌) (i : Fin (l + 1)), (f.app _ x).1.2 i = (g.app _ x).1.2 i)
    (h₃ : ∀ {l : ℕ} (x : X _⦋l⦌) (i : Fin (l + 1)), (f.app _ x).2.1 i = (g.app _ x).2.1 i)
    (h₄ : ∀ {l : ℕ} (x : X _⦋l⦌) (i : Fin (l + 1)), (f.app _ x).2.2 i = (g.app _ x).2.2 i) :
    f ≫ U = g ≫ U :=
  congrArg (· ≫ U) (CartesianMonoidalCategory.hom_ext _ _ (hom_ext_square h₁ h₂)
    (hom_ext_square h₃ h₄))

section

variable {U : (Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C} {T : Δ[3] ⟶ C}

/-- The homotopy `((a, b), t) ↦ U ((1, b ⊔ t), (a, b))`. -/
private noncomputable def homotopyTarget (U : (Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C) :
    (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
  lift (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ sup ≫ square.inclSnd 1) (fst _ _) ≫ U

/-- The homotopy `((a, b), t) ↦ U ((1, b), (a, b ⊔ t))`. -/
private noncomputable def homotopyParameter (U : (Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C) :
    (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
  lift (fst _ _ ≫ snd _ _ ≫ square.inclSnd 1)
    (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ sup)) ≫ U

private lemma isPushoutSquare_mixed (hT₀ : C.IsZeroVertex (T.app _ (stdSimplex.const _ 0 _)))
    (hf : (monomorphisms SSet.{u}).rlp (fiberSquares.fiber C))
    (hU : ∀ k, IsFiberSq (lift (𝟙 _) (const k) ≫ U))
    (hUT : square.inclFst 0 ▷ (Δ[1] ⊗ Δ[1]) ≫ U = stair ≫ T)
    (h : IsPushoutSquare (lift (const (pt 1 1)) (𝟙 _) ≫ U)) :
    IsPushoutSquare (lift (snd _ _ ≫ square.inclSnd 1) (fst _ _ ≫ square.inclFst 1) ≫ U) := by
  have h₁ : ι₁ ≫ homotopyTarget U = lift (const (pt 1 1)) (𝟙 _) ≫ U := by
    rw [homotopyTarget]
    simp only [← Category.assoc]
    refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
    · rfl
    · change x.2 i ⊔ (1 : Fin 2) = 1
      generalize x.2 i = a
      revert a
      decide
    · rfl
    · rfl
  have h₂ : ι₀ ≫ homotopyTarget U = ι₀ ≫ homotopyParameter U := by
    rw [homotopyTarget, homotopyParameter]
    simp only [← Category.assoc]
    refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
    · rfl
    · change x.2 i ⊔ (0 : Fin 2) = x.2 i
      generalize x.2 i = a
      revert a
      decide
    · rfl
    · change x.2 i = x.2 i ⊔ (0 : Fin 2)
      generalize x.2 i = a
      revert a
      decide
  have h₃ : ι₁ ≫ homotopyParameter U =
      lift (snd _ _ ≫ square.inclSnd 1) (fst _ _ ≫ square.inclFst 1) ≫ U := by
    rw [homotopyParameter]
    simp only [← Category.assoc]
    refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
    · rfl
    · rfl
    · rfl
    · change x.2 i ⊔ (1 : Fin 2) = 1
      generalize x.2 i = a
      revert a
      decide
  rw [← h₃, ← isPushoutSquare_iff_of_homotopy, ← h₂, isPushoutSquare_iff_of_homotopy, h₁]
  · exact h
  · intro a
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · -- The square at `(a, 0)` has a zero fibre.
      have := isEqv_of_isFiberSq hf (hU (pt a 0)) (by
        have h := congrArg (fun f ↦ f.app _ (stdSimplex.const 1 0 (op ⦋0⦌), pt a 0)) hUT
        convert hT₀ using 1
        exact h)
      convert this using 1
      rw [homotopyTarget]
      simp only [← Category.assoc]
      refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
      · rfl
      · change (0 : Fin 2) ⊔ x i = x i
        generalize x i = a
        revert a
        decide
      · rfl
      · rfl
    · have : lift (const (pt a 1)) (𝟙 _) ≫ homotopyTarget U = const (U.app _ (pt 1 1, pt a 1)) := by
        refine Eq.trans ?_ (const_comp _ U)
        rw [homotopyTarget]
        simp only [← Category.assoc]
        refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
        · rfl
        · change (1 : Fin 2) ⊔ x i = 1
          generalize x i = a
          revert a
          decide
        · rfl
        · rfl
      rw [this]
      exact isEqv_const _
  · intro a
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · -- The family of fibres is constant at the target.
      have h : lift (const (pt a 0)) (𝟙 _) ≫ homotopyParameter U =
          const ((stair ≫ T).app _ (stdSimplex.const 1 1 _, pt a 0)) := by
        have h' : lift (const (pt a 0)) (𝟙 _) ≫ homotopyParameter U =
            lift (const (stdSimplex.const 1 1 _)) (square.inclSnd a) ≫ stair ≫ T := by
          rw [homotopyParameter, ← hUT]
          simp only [← Category.assoc]
          refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
          · rfl
          · rfl
          · rfl
          · change (0 : Fin 2) ⊔ x i = x i
            generalize x i = a
            revert a
            decide
        rw [h', ← const_comp, ← Category.assoc, ← Category.assoc]
        congr 1
        refine hom_ext_stdSimplex fun x i ↦ ?_
        change (if (1 : Fin 2) = 0 then 0 else a.natAdd 2) ⊔ (x i).castLE _ =
          (if (1 : Fin 2) = 0 then 0 else a.natAdd 2) ⊔ (0 : Fin 2).castLE _
        generalize x i = b
        clear h'
        revert a b
        decide
      rw [h]
      exact isEqv_const _
    · have : lift (const (pt a 1)) (𝟙 _) ≫ homotopyParameter U =
          const (U.app _ (pt 1 1, pt a 1)) := by
        refine Eq.trans ?_ (const_comp _ U)
        rw [homotopyParameter]
        simp only [← Category.assoc]
        refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
        · rfl
        · rfl
        · rfl
        · change (1 : Fin 2) ⊔ x i = 1
          generalize x i = a
          revert a
          decide
      rw [this]
      exact isEqv_const _

/-- The homotopy `((a, b), t) ↦ U ((a ⊔ t, b), (a, 1))`. -/
private noncomputable def homotopySource (U : (Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C) :
    (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
  lift (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ sup) (fst _ _ ≫ snd _ _))
    (fst _ _ ≫ fst _ _ ≫ square.inclFst 1) ≫ U

/-- The homotopy `((a, b), t) ↦ U ((a, b), (a ⊔ t, 1))`. -/
private noncomputable def homotopyCorner (U : (Δ[1] ⊗ Δ[1]) ⊗ (Δ[1] ⊗ Δ[1]) ⟶ C) :
    (Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
  lift (fst _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ sup ≫ square.inclFst 1) ≫ U

private lemma isPushoutSquare_corner
    (hU : ∀ k, IsFiberSq (lift (𝟙 _) (const k) ≫ U))
    (hUT : square.inclFst 0 ▷ (Δ[1] ⊗ Δ[1]) ≫ U = stair ≫ T)
    (hU₀ : ∀ b, IsEqv (square.inclFst b ≫ lift (𝟙 _) (const (pt 0 1)) ≫ U))
    (h : IsPushoutSquare (lift (snd _ _ ≫ square.inclSnd 1) (fst _ _ ≫ square.inclFst 1) ≫ U)) :
    IsPushoutSquare (lift (𝟙 _) (const (pt 1 1)) ≫ U) := by
  have h₁ : ι₁ ≫ homotopySource U =
      lift (snd _ _ ≫ square.inclSnd 1) (fst _ _ ≫ square.inclFst 1) ≫ U := by
    rw [homotopySource]
    simp only [← Category.assoc]
    refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
    · change x.1 i ⊔ (1 : Fin 2) = 1
      generalize x.1 i = a
      revert a
      decide
    · rfl
    · rfl
    · rfl
  have h₂ : ι₀ ≫ homotopySource U = ι₀ ≫ homotopyCorner U := by
    rw [homotopySource, homotopyCorner]
    simp only [← Category.assoc]
    refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
    · change x.1 i ⊔ (0 : Fin 2) = x.1 i
      generalize x.1 i = a
      revert a
      decide
    · rfl
    · change x.1 i = x.1 i ⊔ (0 : Fin 2)
      generalize x.1 i = a
      revert a
      decide
    · rfl
  have h₃ : ι₁ ≫ homotopyCorner U = lift (𝟙 _) (const (pt 1 1)) ≫ U := by
    rw [homotopyCorner]
    simp only [← Category.assoc]
    refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
    · rfl
    · rfl
    · change x.1 i ⊔ (1 : Fin 2) = 1
      generalize x.1 i = a
      revert a
      decide
    · rfl
  rw [← h₃, ← isPushoutSquare_iff_of_homotopy, ← h₂, isPushoutSquare_iff_of_homotopy, h₁]
  · exact h
  · refine Fin.forall_fin_two.2 ⟨fun b ↦ ?_, fun b ↦ ?_⟩
    · convert hU₀ b using 1
      rw [homotopySource]
      simp only [← Category.assoc]
      refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
      · change (0 : Fin 2) ⊔ x i = x i
        generalize x i = a
        revert a
        decide
      · rfl
      · rfl
      · rfl
    · have : lift (const (pt 1 b)) (𝟙 _) ≫ homotopySource U = const (U.app _ (pt 1 b, pt 1 1)) := by
        refine Eq.trans ?_ (const_comp _ U)
        rw [homotopySource]
        simp only [← Category.assoc]
        refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
        · change (1 : Fin 2) ⊔ x i = 1
          generalize x i = a
          revert a
          decide
        · rfl
        · rfl
        · rfl
      rw [this]
      exact isEqv_const _
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun b ↦ ?_⟩
    · -- The family of fibres is constant at the source.
      have h : lift (const (pt 0 0)) (𝟙 _) ≫ homotopyCorner U =
          const (T.app _ (stdSimplex.const 3 1 _)) := by
        have h' : lift (const (pt 0 0)) (𝟙 _) ≫ homotopyCorner U =
            lift (const (stdSimplex.const 1 0 _)) (square.inclFst 1) ≫ stair ≫ T := by
          rw [homotopyCorner, ← hUT]
          simp only [← Category.assoc]
          refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
          · rfl
          · rfl
          · change (0 : Fin 2) ⊔ x i = x i
            generalize x i = a
            revert a
            decide
          · rfl
        rw [h', ← const_comp, ← Category.assoc]
        congr 1
      rw [h]
      exact isEqv_const _
    · -- The vertices `(0, 1)` of the fibre squares are zero vertices.
      refine isEqv_of_isZeroVertex fun a ↦ ?_
      have := (hU (pt a 1)).isZeroVertex
      rw [vertex_eq] at this
      convert this using 1
      have h : lift (const (pt 0 1)) (𝟙 _) ≫ homotopyCorner U =
          lift (const (pt 0 1)) (square.inclFst 1) ≫ U := by
        rw [homotopyCorner]
        simp only [← Category.assoc]
        refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
        · rfl
        · rfl
        · change (0 : Fin 2) ⊔ x i = x i
          generalize x i = a
          revert a
          decide
        · rfl
      rw [h]
      rfl
    · have : lift (const (pt 1 b)) (𝟙 _) ≫ homotopyCorner U = const (U.app _ (pt 1 b, pt 1 1)) := by
        refine Eq.trans ?_ (const_comp _ U)
        rw [homotopyCorner]
        simp only [← Category.assoc]
        refine comp_congr U (fun x i ↦ ?_) (fun x i ↦ ?_) (fun x i ↦ ?_) fun x i ↦ ?_
        · rfl
        · rfl
        · change (1 : Fin 2) ⊔ x i = 1
          generalize x i = a
          revert a
          decide
        · rfl
      rw [this]
      exact isEqv_const _

end

/-- Two composable maps out of the interval extend to the `2`-simplex. -/
private lemma exists_two_simplex {f g : Δ[1] ⟶ C} (h : stdSimplex.δ 0 ≫ f = stdSimplex.δ 1 ≫ g) :
    ∃ s : Δ[2] ⟶ C, stdSimplex.δ 2 ≫ s = f ∧ stdSimplex.δ 0 ≫ s = g := by
  obtain ⟨s, hs⟩ := Quasicategory.hornFilling (n := 2) (i := 1) (by decide) (by decide)
    (horn₂₁.isPushout.desc f g h)
  refine ⟨s, ?_, ?_⟩
  · rw [← horn₂₁.isPushout.inl_desc f g h, hs, horn.ι_ι_assoc]
  · rw [← horn₂₁.isPushout.inr_desc f g h, hs, horn.ι_ι_assoc]

omit [Quasicategory C] in
private lemma δ_zero_comp (f : Δ[1] ⟶ C) :
    stdSimplex.δ 0 ≫ f = const (f.app _ (stdSimplex.const 1 1 _)) := by
  rw [← const_comp]
  congr 1
  refine hom_ext_stdSimplex fun x i ↦ ?_
  change (0 : Fin 2).succAbove (x i) = 1
  generalize x i = a
  revert a
  decide

omit [Quasicategory C] in
private lemma δ_one_comp (f : Δ[1] ⟶ C) :
    stdSimplex.δ 1 ≫ f = const (f.app _ (stdSimplex.const 1 0 _)) := by
  rw [← const_comp]
  congr 1
  refine hom_ext_stdSimplex fun x i ↦ ?_
  change (1 : Fin 2).succAbove (x i) = 0
  generalize x i = a
  revert a
  decide

private lemma exists_isFiberSq_inclSnd (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c) (f : Δ[1] ⟶ C) :
    ∃ q, IsFiberSq q ∧ square.inclSnd 1 ≫ q = f := by
  obtain ⟨r, hr⟩ := exists_section_of_rlp (fiberSquares.rlp_base h₀ hC)
  let y := r.app _ ((ihomObj₀Equiv _ C).symm f)
  have hy : (fiberSquares.base C).app _ y = (ihomObj₀Equiv _ C).symm f :=
    congrArg (fun k ↦ k.app _ ((ihomObj₀Equiv _ C).symm f)) hr
  refine ⟨ihomObj₀Equiv _ C y.val, (fiberSquares.mem_iff _).1 y.property, ?_⟩
  apply (ihomObj₀Equiv _ C).symm.injective
  rw [← hy, ← pre_app_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply, fiberSquares.base_def]
  rfl

omit [Quasicategory C] in
private lemma exists_isFiberSq_inclFst (hf : (monomorphisms SSet.{u}).rlp (fiberSquares.fiber C))
    (f : Δ[1] ⟶ C) : ∃ q, IsFiberSq q ∧ square.inclFst 0 ≫ q = f := by
  obtain ⟨r, hr⟩ := exists_section_of_rlp hf
  let y := r.app _ ((ihomObj₀Equiv _ C).symm f)
  have hy : (fiberSquares.fiber C).app _ y = (ihomObj₀Equiv _ C).symm f :=
    congrArg (fun k ↦ k.app _ ((ihomObj₀Equiv _ C).symm f)) hr
  refine ⟨ihomObj₀Equiv _ C y.val, (fiberSquares.mem_iff _).1 y.property, ?_⟩
  apply (ihomObj₀Equiv _ C).symm.injective
  rw [← hy, ← pre_app_app_ihomObj₀Equiv_symm, Equiv.symm_apply_apply, fiberSquares.fiber_def]
  rfl

/-- **Pushouts exist.** -/
private lemma exists_isColimit (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hf : (monomorphisms SSet.{u}).rlp (fiberSquares.fiber C)) (p : (Λ[2, 0] : SSet.{u}) ⟶ C) :
    ∃ c, coslice.IsColimit p c := by
  let g := horn.ι 0 2 (by decide) ≫ p
  let f := horn.ι 0 1 (by decide) ≫ p
  have hfg : f.app _ (stdSimplex.const 1 0 (op ⦋0⦌)) = g.app _ (stdSimplex.const 1 0 _) := by
    change p.app _ _ = p.app _ _
    congr 1
  obtain ⟨q, hq, hqf⟩ := exists_isFiberSq_inclSnd h₀ hC f
  obtain ⟨s, hs₂, hs₀⟩ := exists_two_simplex (f := square.inclFst 0 ≫ q) (g := g) (by
    rw [δ_zero_comp, δ_one_comp, ← hfg, ← hqf]
    exact congrArg (fun k ↦ const (q.app _ k)) (square.inclFst_app_const 1 0))
  obtain ⟨U, T, hT, hT₀, hU, hUq, hUT, hUp⟩ := exists_family h₀ hC hf s hq hs₂.symm
  have hA := isPushoutSquare_mixed hT₀ hf hU hUT hUp
  have hA₀ : square.inclFst 0 ≫
      lift (snd _ _ ≫ square.inclSnd 1) (fst _ _ ≫ square.inclFst 1) ≫ U = g := by
    have h : square.inclFst 0 ≫
        lift (snd _ _ ≫ square.inclSnd 1) (fst _ _ ≫ square.inclFst 1) ≫ U =
          lift (const (stdSimplex.const 1 1 _)) (square.inclFst 1) ≫ stair ≫ T := by
      rw [← hUT]
      simp only [← Category.assoc]
      exact comp_congr U (fun x i ↦ rfl) (fun x i ↦ rfl) (fun x i ↦ rfl) fun x i ↦ rfl
    rw [h, ← hs₀, ← hT, ← Category.assoc, ← Category.assoc]
    congr 1
    refine hom_ext_stdSimplex fun x i ↦ ?_
    change (if (1 : Fin 2) = 0 then 0 else (x i).natAdd 2) ⊔ (1 : Fin 2).castLE _ =
        (0 : Fin 4).succAbove ((0 : Fin 3).succAbove (x i))
    generalize x i = a
    revert a
    decide
  have hA₁ : square.inclSnd 0 ≫
      lift (snd _ _ ≫ square.inclSnd 1) (fst _ _ ≫ square.inclFst 1) ≫ U = f := by
    rw [← hqf, ← hUq]
    simp only [← Category.assoc]
    exact comp_congr U (fun x i ↦ rfl) (fun x i ↦ rfl) (fun x i ↦ rfl) fun x i ↦ rfl
  have hp : square.span (lift (snd _ _ ≫ square.inclSnd 1) (fst _ _ ≫ square.inclFst 1) ≫ U) =
      p := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · exact (square.ι_two_comp_span _).trans hA₀
    · exact (square.ι_one_comp_span _).trans hA₁
  exact ⟨_, (isPushoutSquare_iff_isColimit hp).1 hA⟩

/-- **Fibre squares are pushout squares.** -/
private lemma isPushoutSquare_of_isFiberSq (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hf : (monomorphisms SSet.{u}).rlp (fiberSquares.fiber C)) {q : Δ[1] ⊗ Δ[1] ⟶ C}
    (hq : IsFiberSq q) : IsPushoutSquare q := by
  let D : Δ[1] ⊗ Δ[1] ⟶ C := snd _ _ ≫ square.inclSnd 0 ≫ q
  have hD : IsFiberSq D := by
    refine ⟨?_, square.isPullbackSquare_snd_comp _⟩
    have := hq.isZeroVertex
    rw [vertex_eq] at this ⊢
    convert this using 1
    change q.app _ _ = q.app _ _
    congr 1
  have hD' (b : Fin 2) : square.inclFst b ≫ D = const (q.app _ (pt 0 b)) := by
    rw [← const_comp]
    change square.inclFst b ≫ snd _ _ ≫ square.inclSnd 0 ≫ q = _
    simp only [← Category.assoc]
    congr 1
  obtain ⟨U, T, hT, hT₀, hU, hUq, hUT, hUp⟩ := exists_family h₀ hC hf
    (stdSimplex.σ 0 ≫ square.inclFst 0 ≫ q) hD (by
      rw [hD', ← const_comp, ← Category.assoc, ← Category.assoc]
      congr 1
      refine hom_ext_square (fun x i ↦ ?_) fun x i ↦ rfl
      change (0 : Fin 2) = (0 : Fin 2).predAbove ((2 : Fin 3).succAbove (x i))
      generalize x i = a
      revert a
      decide)
  have hA := isPushoutSquare_corner hU hUT (fun b ↦ by
    rw [hUq, hD']
    exact isEqv_const _) (isPushoutSquare_mixed hT₀ hf hU hUT hUp)
  obtain ⟨e, he⟩ := exists_isEquivalence_of_inclFst_eq hf (hU (pt 1 1)) hq (by
    have h : square.inclFst 0 ≫ lift (𝟙 _) (const (pt 1 1)) ≫ U =
        lift (𝟙 _) (const (pt 1 1)) ≫ stair ≫ T := by
      rw [← hUT]
      simp only [← Category.assoc]
      exact comp_congr U (fun x i ↦ rfl) (fun x i ↦ rfl) (fun x i ↦ rfl) fun x i ↦ rfl
    have h' : stdSimplex.δ 1 ≫ stdSimplex.σ 0 ≫ square.inclFst 0 ≫ q = square.inclFst 0 ≫ q := by
      rw [← Category.assoc]
      refine Eq.trans ?_ (Category.id_comp _)
      congr 1
      refine hom_ext_stdSimplex fun x i ↦ ?_
      change (0 : Fin 2).predAbove ((1 : Fin 3).succAbove (x i)) = x i
      generalize x i = a
      revert a
      decide
    rw [h, ← h', ← hT, ← Category.assoc, ← Category.assoc]
    congr 1
    refine hom_ext_stdSimplex fun x i ↦ ?_
    change (if x i = 0 then 0 else (1 : Fin 2).natAdd 2) ⊔ (1 : Fin 2).castLE _ =
        (0 : Fin 4).succAbove ((1 : Fin 3).succAbove (x i))
    generalize x i = a
    revert a
    decide)
  have := isPushoutSquare_iff_of_isEquivalence e he
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact this.1 hA

omit [Quasicategory C] in
/-- Two fibre squares with the same base are equivalent. -/
private lemma exists_isEquivalence_of_inclSnd_eq
    (hb : (monomorphisms SSet.{u}).rlp (fiberSquares.base C))
    {σ τ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsFiberSq σ) (hτ : IsFiberSq τ)
    (h : square.inclSnd 1 ≫ σ = square.inclSnd 1 ≫ τ) :
    ∃ e : Edge ((ihomObj₀Equiv _ C).symm σ) ((ihomObj₀Equiv _ C).symm τ), e.IsEquivalence := by
  let x : (fiberSquares C : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ C).symm σ, (fiberSquares.mem_iff _).2 (by rwa [Equiv.apply_symm_apply])⟩
  let y : (fiberSquares C : SSet) _⦋0⦌ :=
    ⟨(ihomObj₀Equiv _ C).symm τ, (fiberSquares.mem_iff _).2 (by rwa [Equiv.apply_symm_apply])⟩
  obtain ⟨e, he⟩ := exists_edge_isEquivalence_of_rlp_monomorphisms hb (x := x) (x' := y) (by
    rw [fiberSquares.base_def]
    change ((pre (square.inclSnd 1)).app C).app _ ((ihomObj₀Equiv _ C).symm σ) =
      ((pre (square.inclSnd 1)).app C).app _ ((ihomObj₀Equiv _ C).symm τ)
    rw [pre_app_app_ihomObj₀Equiv_symm, pre_app_app_ihomObj₀Equiv_symm, h])
  exact ⟨e.map (fiberSquares C).ι, he.map _⟩

/-- The opposite of a square, transposed. -/
private noncomputable def opSq {C : SSet.{u}} (σ : Δ[1] ⊗ Δ[1] ⟶ C) : Δ[1] ⊗ Δ[1] ⟶ C.op :=
  (β_ _ _).hom ≫ (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map σ

omit [Quasicategory C] in
private lemma isFiberSq_opSq {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPushoutSquare σ)
    (h₀ : C.IsZeroVertex (square.vertex σ 0 1)) : IsFiberSq (opSq σ) where
  isZeroVertex := by
    rw [vertex_eq] at h₀ ⊢
    have h : (opSq σ).app _ (pt 0 1) = C.opObjEquiv.symm (σ.app _ (pt 0 1)) := by
      have h' : (prodStdSimplex.opIso 1 1).inv.app (op ⦋0⦌) (pt 1 0) =
          opObjEquiv.symm (pt.{u} 0 1) := by
        have h'' : (prodStdSimplex.opIso 1 1).hom.app (op ⦋0⦌) (opObjEquiv.symm (pt.{u} 0 1)) =
            pt 1 0 := by
          rw [prodStdSimplex.opIso_hom_app_apply]
          refine Prod.ext ?_ ?_ <;> refine stdSimplex.ext _ _ fun t ↦ ?_ <;> fin_cases t <;> rfl
        rw [← h'', ← NatTrans.comp_app_apply, Iso.hom_inv_id]
        rfl
      exact congrArg ((opFunctor.map σ).app (op ⦋0⦌)) h'
    rw [h]
    exact (isZeroVertex_iff _).2 ⟨(isInitialVertex_op_iff _).2 h₀.isTerminalVertex,
      (isInitialVertex_iff_isTerminalVertex_op _).1 h₀.isInitialVertex⟩
  isPullbackSquare :=
    (square.isPullbackSquare_flip_iff _).2 ((square.isPushoutSquare_iff_isPullbackSquare_op σ).1 hσ)

omit [Quasicategory C] in
private lemma isPushoutSquare_opSq_iff (σ : Δ[1] ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare (opSq σ) ↔ IsPullbackSquare σ :=
  (square.isPushoutSquare_flip_iff _).trans (square.isPullbackSquare_iff_isPushoutSquare_op σ).symm

omit [Quasicategory C] in
private lemma inclSnd_opSq (σ : Δ[1] ⊗ Δ[1] ⟶ C) : square.inclSnd 1 ≫ opSq σ =
    yonedaEquiv.symm (C.opObjEquiv.symm (yonedaEquiv (square.inclFst 0 ≫ σ))) := by
  have h := square.edgeFst_opIso_inv_comp_edge σ 1
  rw [square.edgeFst_edge, square.edgeFst_edge] at h
  have h₀ : (1 : Fin 2).rev = 0 := rfl
  rw [h₀] at h
  rw [← h, Equiv.symm_apply_apply, opSq, ← Category.assoc, lift_braiding_hom]

/-- **Cofibre squares are pullback squares.** -/
private lemma isPullbackSquare_of_isZeroVertex (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hf : (monomorphisms SSet.{u}).rlp (fiberSquares.fiber C)) {q : Δ[1] ⊗ Δ[1] ⟶ C}
    (hq : IsPushoutSquare q) (hq₀ : C.IsZeroVertex (square.vertex q 0 1)) :
    IsPullbackSquare q := by
  obtain ⟨r, hr, hrq⟩ := exists_isFiberSq_inclFst hf (square.inclFst 0 ≫ q)
  -- The squares `q` and `r` are cofibre squares of the same edge.
  have h₀' : C.op.HasZeroVertex := by
    obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 h₀
    exact hasZeroVertex_iff.2 ⟨C.opObjEquiv.symm o, (isZeroVertex_iff _).2 ⟨
      (isInitialVertex_op_iff _).2 ho.isTerminalVertex,
      (isInitialVertex_iff_isTerminalVertex_op _).1 ho.isInitialVertex⟩⟩
  have hC' (p : (Λ[2, 2] : SSet.{u}) ⟶ C.op) : ∃ c, slice.IsLimit p c := by
    let e := horn.opIso.{u} 2 0
    let r := opFunctor.preimage (e.hom ≫ p)
    have h := (coslice.exists_isColimit_iff_exists_isLimit_op r).1 (exists_isColimit h₀ hC hf r)
    have hr : opFunctor.map r = e.hom ≫ p := Functor.map_preimage _ _
    rw [hr] at h
    exact (slice.exists_isLimit_iff_of_isIso (p := p) (q := e.hom ≫ p)
      e.hom (𝟙 C.op) (by simp)).1 h
  obtain ⟨e, he⟩ := exists_isEquivalence_of_inclSnd_eq (fiberSquares.rlp_base h₀' hC')
    (isFiberSq_opSq hq hq₀) (isFiberSq_opSq (isPushoutSquare_of_isFiberSq h₀ hC hf hr)
      hr.isZeroVertex) (by rw [inclSnd_opSq, inclSnd_opSq, hrq])
  have := isPushoutSquare_iff_of_isEquivalence e he
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, isPushoutSquare_opSq_iff,
    isPushoutSquare_opSq_iff] at this
  exact this.2 hr.isPullbackSquare

private lemma exists_rectangle {σ τ : Δ[1] ⊗ Δ[1] ⟶ C}
    (h : square.inclSnd 1 ≫ σ = square.inclSnd 0 ≫ τ) :
    ∃ p : Δ[2] ⊗ Δ[1] ⟶ C, rectangle.face 2 ≫ p = σ ∧ rectangle.face 0 ≫ p = τ := by
  refine rectangle.exists_of_squares σ τ ((square.δ_rev_tensorHom_id_comp_eq_iff σ τ 1 0).2 ?_)
  rw [square.edgeSnd_edge, square.edgeSnd_edge]
  exact congrArg yonedaEquiv h

end loopCriterion

open loopCriterion in
/-- **Looping detects stability** (Lurie, *Higher Algebra*, Corollary 1.4.2.27). A quasicategory
with a zero vertex and pullbacks is stable if its loop functor is an equivalence. -/
theorem IsStable.of_isCatEquiv_loop {C : SSet.{u}} [Quasicategory C] (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    (hΩ : IsCatEquiv (loopSquares.loop C)) : C.IsStable := by
  have hf := fiberSquares.rlp_fiber h₀ hC hΩ
  refine .of_exists_isLimit_of_exists_isColimit h₀ hC (loopCriterion.exists_isColimit h₀ hC hf)
    fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · -- Paste with the fibre square of the left edge.
    obtain ⟨L, hL, hLσ⟩ := exists_isFiberSq_inclSnd h₀ hC (square.inclSnd 0 ≫ σ)
    obtain ⟨p, hp₂, hp₀⟩ := exists_rectangle hLσ
    have hL' : IsPushoutSquare (rectangle.face 2 ≫ p) :=
      hp₂ ▸ isPushoutSquare_of_isFiberSq h₀ hC hf hL
    have h₁ : IsFiberSq (rectangle.face 1 ≫ p) :=
      ⟨by rw [rectangle.vertex_face_one_zero, hp₂]; exact hL.isZeroVertex,
        (rectangle.isPullbackSquare_paste_horiz_iff p (hp₀ ▸ hσ)).1 (hp₂ ▸ hL.isPullbackSquare)⟩
    exact hp₀ ▸ (rectangle.isPushoutSquare_paste_horiz_iff p hL').2
      (isPushoutSquare_of_isFiberSq h₀ hC hf h₁)
  · -- Paste with the cofibre square of the right edge.
    obtain ⟨R, hR, hRσ⟩ := exists_isFiberSq_inclFst hf (square.inclSnd 1 ≫ σ)
    obtain ⟨p, hp₂, hp₀⟩ := exists_rectangle (σ := σ) (τ := (β_ _ _).hom ≫ R) (by
      rw [← hRσ, ← Category.assoc, lift_braiding_hom])
    have hR' : IsPushoutSquare (rectangle.face 0 ≫ p) :=
      hp₀ ▸ (square.isPushoutSquare_flip_iff R).2 (isPushoutSquare_of_isFiberSq h₀ hC hf hR)
    have h₁ := (rectangle.isPushoutSquare_paste_horiz_iff p (hp₂ ▸ hσ)).1 hR'
    have h₁' := isPullbackSquare_of_isZeroVertex h₀ hC hf
      ((square.isPushoutSquare_flip_iff _).2 h₁) (by
        rw [square.vertex_flip, rectangle.vertex_face_one_one, hp₀, square.vertex_flip]
        exact hR.isZeroVertex)
    exact hp₂ ▸ (rectangle.isPullbackSquare_paste_horiz_iff p
      (hp₀ ▸ (square.isPullbackSquare_flip_iff R).2 hR.isPullbackSquare)).2
        ((square.isPullbackSquare_flip_iff _).1 h₁')

end SSet
