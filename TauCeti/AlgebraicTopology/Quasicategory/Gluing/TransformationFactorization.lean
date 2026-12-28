/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.CartesianTransformation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cospan
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Square

/-!
# Factorization of cartesian transformations

Let `C` be a quasicategory with pullbacks and `K` a simplicial set with a contraction `H` to a
vertex `t`, such as the nerve of a partial order with a greatest element. A cartesian
transformation `m` between maps `K ⟶ C` is the base change of its component at `t`. We show that a
factorization of this component into an edge of `E₂` followed by an edge of `E₁` yields a
factorization of `m` into a cartesian transformation with components in `E₂` followed by one with
components in `E₁`.

## Main declarations

* `SSet.shiftSquare H m`: the square of an edge `m` of `Fun(K, C)` given by a map
  `H : K ⊗ Δ[1] ⟶ K`.
* `SSet.exists_factorization_cartesianEdges`: the factorization.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed

namespace SSet

variable {C K : SSet.{u}}

lemma pre_const_app (t : K _⦋0⦌) :
    (MonoidalClosed.pre (const t : K ⟶ K)).app C = evalAt t C ≫ constMaps K C := by
  rw [evalAt_constMaps, eq_comm, curry_eq_iff, uncurry_pre, evalAt_eq, comp_lift_assoc, comp_const]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

section shiftSquare

variable (H : (K ⊗ Δ[1] : SSet.{u}) ⟶ K)

/-- The transformations of `Fun(K, C)` given by a map `H : K ⊗ Δ[1] ⟶ K`. -/
noncomputable def shiftMap : (Δ[1] ⊗ (ihom K).obj C : SSet.{u}) ⟶ (ihom K).obj C :=
  curry ((α_ K Δ[1] _).inv ≫ H ▷ _ ≫ (ihom.ev K).app C)

/-- The square of an edge `m` of `Fun(K, C)` given by a map `H : K ⊗ Δ[1] ⟶ K`: its first direction
is that of `H` and its second direction that of `m`. -/
noncomputable def shiftSquare (m : ((ihom K).obj C) _⦋1⦌) :
    (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ (ihom K).obj C :=
  Δ[1] ◁ yonedaEquiv.symm m ≫ shiftMap H

/-- The edge of `K` given by a map `H : K ⊗ Δ[1] ⟶ K` at a vertex. -/
noncomputable def shiftEdge (x : K _⦋0⦌) : K _⦋1⦌ :=
  yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H)

lemma shiftSquare_evalAt (m : ((ihom K).obj C) _⦋1⦌) (x : K _⦋0⦌) :
    shiftSquare H m ≫ evalAt x C = naturalitySquare (shiftEdge H x) m := by
  rw [shiftSquare, shiftMap, Category.assoc, curry_evalAt, naturalitySquare, shiftEdge,
    Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, whiskerRight_fst, tensorHom_fst]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine (congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)).trans
      (Category.assoc _ _ _) <;> simp [comp_const]
  · simp

lemma edgeSnd_shiftSquare (m : ((ihom K).obj C) _⦋1⦌) (a : Fin 2) :
    (square.edgeSnd (shiftSquare H m) a).edge =
      ((MonoidalClosed.pre (lift (𝟙 K) (const (stdSimplex.const 1 a _)) ≫ H)).app C).app _ m := by
  rw [square.edgeSnd_edge, shiftSquare, lift_whiskerLeft_assoc, Category.id_comp]
  have h : lift (const (stdSimplex.const 1 a _)) (𝟙 _) ≫ shiftMap H =
      (MonoidalClosed.pre (lift (𝟙 K) (const (stdSimplex.const 1 a _)) ≫ H)).app C := by
    rw [shiftMap, ← curry_natural_left, curry_eq_iff, uncurry_pre, ← Category.assoc,
      ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, whiskerRight_fst]
      rw [← Category.assoc, ← Category.assoc]
      refine (congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)).trans
        (Category.assoc _ _ _) <;> simp [comp_const]
    · simp
  rw [← h, ← yonedaEquiv.apply_symm_apply m, ← yonedaEquiv_comp, comp_lift_assoc, comp_const,
    Category.comp_id, Equiv.apply_symm_apply]

lemma δ_shiftEdge (x : K _⦋0⦌) (a : Fin 2) :
    K.δ a.rev (shiftEdge H x) =
      (lift (𝟙 K) (const (stdSimplex.const 1 a _)) ≫ H).app _ x := by
  have h := const_comp_yonedaEquiv_symm (Y := Δ[0]) (shiftEdge H x) a
  rw [shiftEdge, Equiv.symm_apply_apply, comp_lift_assoc, comp_const, Category.comp_id] at h
  have h' : lift (const x : Δ[0] ⟶ K) (const (stdSimplex.const 1 a _)) ≫ H =
      const ((lift (𝟙 K) (const (stdSimplex.const 1 a _)) ≫ H).app _ x) := by
    rw [← const_comp, comp_lift_assoc, comp_const, Category.comp_id]
  have := (h'.symm.trans h).symm
  have := ConcreteCategory.congr_hom (NatTrans.congr_app this (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  rwa [const_app_zero_apply, const_app_zero_apply] at this

end shiftSquare

variable [Quasicategory C] {E E₀ E₁ E₂ : Set (C _⦋1⦌)}

/-- A constant transformation is cartesian. -/
lemma constMaps_app_mem_cartesianEdges {f : C _⦋1⦌} (hf : f ∈ E) :
    (constMaps K C).app _ f ∈ cartesianEdges K E := by
  refine ⟨fun x ↦ ?_, fun k ↦ ?_⟩
  · rwa [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, constMaps_evalAt]
  · have h (b : Fin 2) : (square.edgeFst (naturalitySquare (C := C) k
        ((constMaps K C).app _ f)) b).IsEquivalence := by
      refine (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.id (C.δ b.rev f)) ?_).2
        (Edge.isEquivalence_id _)
      rw [edgeFst_naturalitySquare, ← δ_naturality_apply,
        ihomObj₀Equiv_constMaps_app, const_app_one]
    exact (square.isPullbackSquare_iff_isEquivalence_edgeFst (h 1)).2 (h 0)

open HomotopyCategory

/-- **Factorization of cartesian transformations.** Let `H` be a contraction of `K` to a vertex `t`
fixed by `H`. If the component at `t` of a cartesian transformation `m` factors into an edge of
`E₂` followed by an edge of `E₁`, then `m` factors into a cartesian transformation with components
in `E₂` followed by one with components in `E₁`. -/
theorem exists_factorization_cartesianEdges (hC : IsGeometricSetup C Set.univ)
    (hE₁ : IsGeometricSetup C E₁) (hE₂ : IsGeometricSetup C E₂)
    (H : (K ⊗ Δ[1] : SSet.{u}) ⟶ K) (t : K _⦋0⦌)
    (h₀ : lift (𝟙 K) (const (stdSimplex.const 1 0 _)) ≫ H = 𝟙 K)
    (h₁ : lift (𝟙 K) (const (stdSimplex.const 1 1 _)) ≫ H = const t)
    (ht : lift (const t) (𝟙 Δ[1]) ≫ H = const t)
    {F G : ((ihom K).obj C) _⦋0⦌} (m : ((ihom K).obj C).Edge F G)
    (hm : m.edge ∈ cartesianEdges K E)
    (hfac : ∃ y, ∃ (q : C.Edge ((evalAt t C).app _ F) y) (p : C.Edge y ((evalAt t C).app _ G)),
      Nonempty (Edge.CompStruct q p (m.map (evalAt t C))) ∧ q.edge ∈ E₂ ∧ p.edge ∈ E₁) :
    ∃ L, ∃ (q : ((ihom K).obj C).Edge F L) (p : ((ihom K).obj C).Edge L G),
      Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ cartesianEdges K E₂ ∧
        p.edge ∈ cartesianEdges K E₁ := by
  obtain ⟨y, q, p, ⟨s⟩, hq, hp⟩ := hfac
  have hE₁' := isGeometricSetup_cartesianEdges K hC hE₁
  -- The square of `m` with its component at `t`.
  let σ := shiftSquare H m.edge
  have hσ₀ : (square.edgeSnd σ 0).edge = m.edge := by
    rw [edgeSnd_shiftSquare, h₀]
    simp
  have hσ₁ : (square.edgeSnd σ 1).edge = ((m.map (evalAt t C)).map (constMaps K C)).edge := by
    rw [edgeSnd_shiftSquare, h₁, pre_const_app]
    rfl
  let e := (square.edgeFst σ 0).ofEq (by rw [← (square.edgeSnd σ 0).src_eq, hσ₀, m.src_eq])
    (by rw [← (square.edgeSnd σ 1).src_eq, hσ₁, Edge.src_eq])
  let e' := (square.edgeFst σ 1).ofEq (by rw [← (square.edgeSnd σ 0).tgt_eq, hσ₀, m.tgt_eq])
    (by rw [← (square.edgeSnd σ 1).tgt_eq, hσ₁, Edge.tgt_eq])
  -- The components of `e` and `e'` at `t` are equivalences.
  have he (b : Fin 2) : (evalAt t C).app _ (square.edgeFst σ b).edge ∈ C.core.obj (op ⦋1⦌) := by
    have h : (evalAt t C).app _ (square.edgeFst σ b).edge =
        (square.edgeFst (naturalitySquare (shiftEdge H t) m.edge) b).edge := by
      rw [← shiftSquare_evalAt, square.edgeFst_comp_edge]
    rw [h, edgeFst_naturalitySquare, shiftEdge, ht, yonedaEquiv_const_one]
    exact (Edge.edge_mem_core_iff ((Edge.id t).map _)).2 ((Edge.isEquivalence_id t).map _)
  obtain ⟨r, ⟨sr⟩⟩ := e.exists_compStruct (q.map (constMaps K C))
  obtain ⟨d, ⟨sd⟩⟩ := m.exists_compStruct e'
  obtain ⟨sr'⟩ := (homMk_comp_homMk_eq_iff r (p.map (constMaps K C)) d).1 (by
    rw [← homMk_comp_homMk sr, Category.assoc, homMk_comp_homMk (s.map (constMaps K C)),
      ← homMk_comp_homMk sd]
    exact square.homMk_comp_homMk_eq_of_edge_eq σ rfl hσ₁ hσ₀ rfl)
  -- The factorization is given by the base change of the constant transformation of `p`.
  obtain ⟨P, hP₂, hP₁, hP⟩ := hE₁'.exists_isPullbackSquare_of_mem e' (p.map (constMaps K C))
    (constMaps_app_mem_cartesianEdges hp)
  let p' := (square.edgeFst P 0).ofEq rfl (by rw [← (square.edgeSnd P 1).src_eq, hP₂, e'.src_eq])
  let h := (square.edgeSnd P 0).ofEq rfl (by rw [← (square.edgeFst P 1).src_eq, hP₁, Edge.src_eq])
  have hp' : p'.edge ∈ cartesianEdges K E₁ :=
    hE₁'.mem_of_isPullbackSquare hP (hP₁ ▸ constMaps_app_mem_cartesianEdges hp)
  obtain ⟨τ, -, -, hτ₁, hτ₂, hτ₃, hτ₄⟩ := sd.exists_square sr'
  obtain ⟨q', ⟨s₁⟩, ⟨s₂⟩⟩ := hP.exists_compStruct (hτ₄.trans hP₁.symm) (hτ₂.trans hP₂.symm)
    hτ₁ hτ₃ (p := p') (p' := h) rfl rfl
  have hq' (k) : IsPullbackSquare (naturalitySquare k q'.edge) :=
    (isPullbackSquare_naturalitySquare_iff s₁ k (hp'.2 k)).2 (hm.2 k)
  -- The component of `q'` at `t` lies in `E₂`.
  have hq't : (evalAt t C).app _ q'.edge ∈ E₂ := by
    have hr : (r.map (evalAt t C)).edge ∈ E₂ := by
      refine hE₂.mem_of_compStruct (sr.map (evalAt t C))
        (hE₂.mem_of_isEquivalence _ ((Edge.edge_mem_core_iff _).1 (he 0))) ?_
      rw [Edge.map_edge, Edge.map_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        constMaps_evalAt]
      exact hq
    refine hE₂.mem_of_compStruct_of_isEquivalence (s₂.map (evalAt t C)) ?_ hr
    have hPt := (isPullbackSquare_iff_forall_evalAt hC).1 hP t
    have := isGeometricSetup_core.edgeSnd_mem_of_isPullbackSquare hPt
    rw [square.edgeSnd_comp_edge, square.edgeSnd_comp_edge, hP₂] at this
    exact (Edge.edge_mem_core_iff _).1 (this (he 1))
  refine ⟨_, q', p', ⟨s₁⟩, ⟨fun x ↦ ?_, hq'⟩, hp'⟩
  -- The other components are base changes of it.
  have := hE₂.edgeSnd_mem_of_isPullbackSquare (hq' (shiftEdge H x))
  rw [edgeSnd_naturalitySquare, edgeSnd_naturalitySquare, δ_shiftEdge, δ_shiftEdge, h₀, h₁,
    const_app_zero_apply] at this
  exact this hq't

/-- **Factorization of cartesian transformations between diagrams on a partial order with a greatest
element.** -/
theorem exists_factorization_cartesianEdges_nerve {Q : Type u} [PartialOrder Q] [OrderTop Q]
    (hC : IsGeometricSetup C Set.univ) (hE₁ : IsGeometricSetup C E₁) (hE₂ : IsGeometricSetup C E₂)
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E₀ → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E₂ ∧ p.edge ∈ E₁)
    ⦃F G : ((ihom (nerve Q)).obj C) _⦋0⦌⦄ (m : ((ihom (nerve Q)).obj C).Edge F G)
    (hm : m.edge ∈ cartesianEdges (nerve Q) E₀) :
    ∃ L, ∃ (q : ((ihom (nerve Q)).obj C).Edge F L) (p : ((ihom (nerve Q)).obj C).Edge L G),
      Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ cartesianEdges (nerve Q) E₂ ∧
        p.edge ∈ cartesianEdges (nerve Q) E₁ := by
  let t : (nerve Q) _⦋0⦌ := nerveEquiv.symm ⊤
  have h (x : (nerve Q) _⦋0⦌) : nerveEquiv ((𝟙 (nerve Q) : nerve Q ⟶ nerve Q).app _ x) ≤
      nerveEquiv ((const t : nerve Q ⟶ nerve Q).app _ x) := by
    rw [const_app_zero_apply, Equiv.apply_symm_apply]
    exact le_top
  refine exists_factorization_cartesianEdges hC hE₁ hE₂ (nerve.cylinderOfLE (𝟙 _) (const t) h) t
    ?_ ?_ ?_ m hm (hfac _ (hm.1 t))
  · refine nerve.hom_ext_of_preorder fun x ↦ ?_
    exact (nerve.nerveEquiv_cylinderOfLE_app _ _ h _).trans (ite_eq_left rfl)
  · refine nerve.hom_ext_of_preorder fun x ↦ ?_
    exact (nerve.nerveEquiv_cylinderOfLE_app _ _ h _).trans
      (ite_eq_right (show ¬ (1 : Fin 2) = 0 by decide))
  · refine nerve.hom_ext_of_preorder fun x ↦ ?_
    refine (nerve.nerveEquiv_cylinderOfLE_app _ _ h _).trans ?_
    split_ifs
    · rfl
    · exact congrArg nerveEquiv ((const_app_zero_apply t _).trans
        (const_app_zero_apply t x).symm)

end SSet
