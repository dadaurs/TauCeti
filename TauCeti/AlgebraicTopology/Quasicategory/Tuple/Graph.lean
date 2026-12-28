/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.LabelCategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting

/-!
# The graph of a map as a pullback square of tuples

Let `f : x ⟶ y` be a map of a quasicategory `C`. In the quasicategory of finite tuples of objects of
`C` there is a commutative square

```
  x ⟶ (x, y)
  |      |
  v      v
  y ⟶ (y, y)
```

whose vertical maps have the components `f` and `(f, id)`, whose upper map has the components `id`
and `f`, and whose lower map is the diagonal of `y`. It is a pullback square if `f` belongs to a
geometric setup (`SSet.tuple.graph.exists_isPullbackSquare_graph`). If `C` has finite products, the
upper map is the graph `x ⟶ x × y` of `f`. Base change along this square is the projection formula.

All maps between the tuples `x`, `y`, `(x, x)`, `(x, y)` and `(y, y)` which are built from `f` and
identities come from the category of tuples of labels in `{0 < 1}`, by the diagram `f`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.1.8.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory TauCeti

namespace SSet

open HomotopyCategory in
/-- Let two squares have a common edge, and let the horizontal composites of their upper and of
their lower edges be equivalences. If the second one is a pullback square, then so is the first. -/
theorem IsPullbackSquare.of_comp_isEquivalence {C : SSet.{u}} [Quasicategory C]
    {σ τ : Δ[1] ⊗ Δ[1] ⟶ C} (hτ : IsPullbackSquare τ)
    (h : (square.edgeSnd σ 1).edge = (square.edgeSnd τ 0).edge)
    (hc : ∀ b, ∃ (x y z : C _⦋0⦌) (f : C.Edge x y) (g : C.Edge y z) (k : C.Edge x z),
      (square.edgeFst σ b).edge = f.edge ∧ (square.edgeFst τ b).edge = g.edge ∧
        Nonempty (Edge.CompStruct f g k) ∧ k.IsEquivalence) :
    IsPullbackSquare σ := by
  obtain ⟨x, y, z, f, g, k, hf, hg, ⟨c⟩, hk⟩ := hc 1
  obtain ⟨p, hσ', hτ', hp⟩ := rectangle.exists_of_squares_of_compStruct 1 σ τ h hf hg c
  rw [← hσ', rectangle.isPullbackSquare_paste_horiz_iff p (hτ' ▸ hτ),
    square.isPullbackSquare_iff_isEquivalence_edgeFst]
  · obtain ⟨x', y', z', f', g', k', hf', hg', ⟨c'⟩, hk'⟩ := hc 0
    let l : C.Edge x' z' := (square.edgeFst (rectangle.face 1 ≫ p) 0).ofEq
      (by rw [rectangle.vertex_face_one_zero, hσ', ← (square.edgeFst σ 0).src_eq, hf', f'.src_eq])
      (by rw [rectangle.vertex_face_one_one, hτ', ← (square.edgeFst τ 0).tgt_eq, hg', g'.tgt_eq])
    have hl := (homMk_comp_homMk_eq_iff f' g' l).2
      ⟨rectangle.compStruct p 0 (hσ' ▸ hf') (hτ' ▸ hg') rfl⟩
    have hk'' := (homMk_comp_homMk_eq_iff f' g' k').2 ⟨c'⟩
    exact (Edge.isEquivalence_iff_of_edge_eq (e := l)
      (e' := square.edgeFst (rectangle.face 1 ≫ p) 0) rfl).1
      ((Edge.isEquivalence_iff_of_homMk_eq (hk''.symm.trans hl)).1 hk')
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 hk
    rw [rectangle.edgeFst_face_edge, hp]
    exact c.d₁

namespace tuple.graph

open Labels

/-- The labels `(0, …, 0)`, `(1, …, 1)` and `(0, 1)` of the tuples of objects `x` and `y`. -/
abbrev zero (_ : ℕ) : ULift.{u} (Fin 2) := ⟨0⟩

/-- The labels `(1, …, 1)`. -/
abbrev one (_ : ℕ) : ULift.{u} (Fin 2) := ⟨1⟩

/-- The labels `(0, 1)`. -/
def zeroOne (a : ℕ) : ULift.{u} (Fin 2) := if a = 2 then ⟨1⟩ else ⟨0⟩

lemma zeros_le (s : ℕ → ULift.{u} (Fin 2)) (a : ℕ) : zero a ≤ s a := Fin.zero_le (s a).down

lemma le_ones (s : ℕ → ULift.{u} (Fin 2)) (a : ℕ) : s a ≤ one a := Fin.le_last (s a).down

variable {C : SSet.{u}} {x y : C _⦋0⦌} (f : C.Edge x y)

/-- The map `f` as a diagram on `{0 < 1}`. -/
def diagram : nerve (ULift.{u} (Fin 2)) ⟶ C :=
  (stdSimplex.isoNerve 1).inv ≫ yonedaEquiv.symm f.edge

lemma diagram_app_leEdge (h : (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩) :
    (diagram f).app _ (nerve.leEdge h).edge = f.edge := by
  let t : (nerve (ULift.{u} (Fin 2))).Edge (nerveEquiv.symm ⟨0⟩) (nerveEquiv.symm ⟨1⟩) :=
    nerve.leEdge h
  have h₁ : t.edge = (stdSimplex.isoNerve 1).hom.app _ (yonedaEquiv (𝟙 _)) :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  change (diagram f).app _ t.edge = _
  rw [h₁, diagram, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id_assoc,
    ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

lemma diagram_app_zero : (diagram f).app (op ⦋0⦌) (nerveEquiv.symm ⟨0⟩) = x := by
  have h : (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ := Fin.zero_le _
  exact (congrArg ((diagram f).app _) (nerve.leEdge h).src_eq.symm).trans
    ((δ_naturality_apply _ _ _).trans ((congrArg (C.δ 1) (diagram_app_leEdge f h)).trans f.src_eq))

lemma diagram_app_one : (diagram f).app (op ⦋0⦌) (nerveEquiv.symm ⟨1⟩) = y := by
  have h : (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ := Fin.zero_le _
  exact (congrArg ((diagram f).app _) (nerve.leEdge h).tgt_eq.symm).trans
    ((δ_naturality_apply _ _ _).trans ((congrArg (C.δ 0) (diagram_app_leEdge f h)).trans f.tgt_eq))

/-- If `f` belongs to a geometric setup, the diagram takes values in it. -/
lemma diagram_app_mem {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E)
    (hf : f.edge ∈ E) {p q : ULift.{u} (Fin 2)} (h : p ≤ q) :
    (diagram f).app _ (nerve.leEdge h).edge ∈ E := by
  by_cases hpq : p = q
  · exact hE.mem_of_isEquivalence (Edge.mk' _) (isEquivalence_app_leEdge _ h hpq)
  · obtain ⟨p⟩ := p
    obtain ⟨q⟩ := q
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 1 := by
      have : p ≤ q := h
      have : p ≠ q := fun h ↦ hpq (congrArg _ h)
      omega
    exact (diagram_app_leEdge f h).symm ▸ hf

/-! ### The tuples and their maps -/

/-- The tuple with the labels `0` is the constant tuple of `x`. -/
lemma toTuple_app_zero (n : FinPointed.{u}) :
    (toTuple (diagram f)).app (op ⦋0⦌) (nerveEquiv.symm ⟨n, zero⟩) =
      (diagonalAt C (ComposableArrows.mk₀ (op n))).app (op ⦋0⦌) x :=
  (toTuple_app_of_const _ fun _ ↦ rfl).trans
    (congrArg ((diagonalAt C (ComposableArrows.mk₀ (op n))).app (op ⦋0⦌)) (diagram_app_zero f))

/-- The tuple with the labels `1` is the constant tuple of `y`. -/
lemma toTuple_app_one (n : FinPointed.{u}) :
    (toTuple (diagram f)).app (op ⦋0⦌) (nerveEquiv.symm ⟨n, one⟩) =
      (diagonalAt C (ComposableArrows.mk₀ (op n))).app (op ⦋0⦌) y :=
  (toTuple_app_of_const _ fun _ ↦ rfl).trans
    (congrArg ((diagonalAt C (ComposableArrows.mk₀ (op n))).app (op ⦋0⦌)) (diagram_app_one f))

/-- The diagram is constant on the identities. -/
lemma diagram_app_leEdge_refl (p : ULift.{u} (Fin 2)) {z : C _⦋0⦌}
    (hz : (diagram f).app (op ⦋0⦌) (nerveEquiv.symm p) = z) :
    (diagram f).app _ (nerve.leEdge (le_refl p)).edge = C.σ 0 z := by
  subst hz
  refine .trans ?_ (σ_naturality_apply (diagram f) 0 _)
  exact congrArg ((diagram f).app _)
    (nerve.edge_eq_leEdge (Edge.id (nerveEquiv.symm p)) rfl rfl).choose_spec.symm

lemma edge_zero {m n : FinPointed.{u}} (α : n ⟶ m) :
    (edge (diagram f) (A := ⟨m, zero⟩) (B := ⟨n, zero⟩) ⟨α, fun _ _ ↦ le_rfl⟩).edge =
      (constantEdge x α).edge :=
  (edge_edge_of_const _ _ le_rfl (fun _ ↦ rfl) fun _ ↦ rfl).trans
    (congrArg (fun e ↦ (diagonal C).app (op ⦋1⦌) (e, (nerve.edgeMk α.op).edge))
      (diagram_app_leEdge_refl f _ (diagram_app_zero f)))

lemma edge_one {m n : FinPointed.{u}} (α : n ⟶ m) :
    (edge (diagram f) (A := ⟨m, one⟩) (B := ⟨n, one⟩) ⟨α, fun _ _ ↦ le_rfl⟩).edge =
      (constantEdge y α).edge :=
  (edge_edge_of_const _ _ le_rfl (fun _ ↦ rfl) fun _ ↦ rfl).trans
    (congrArg (fun e ↦ (diagonal C).app (op ⦋1⦌) (e, (nerve.edgeMk α.op).edge))
      (diagram_app_leEdge_refl f _ (diagram_app_one f)))

/-- The map of tuples of length one from the labels `0` to `1` is `f`. -/
lemma edge_single :
    (edge (diagram f) (homOfLE (m := .mk 1) (zeros_le one.{u}))).edge =
      (f.map (single C)).edge := by
  refine (edge_edge_of_const (diagram f) (homOfLE (m := .mk 1) (zeros_le one.{u}))
    (p := ⟨0⟩) (q := ⟨1⟩) (Fin.zero_le _) (fun _ ↦ rfl) fun _ ↦ rfl).trans ?_
  refine .trans ?_ ((Edge.map_edge f _).trans (diagonalAt_app_one _ f.edge)).symm
  exact congrArg ((diagonal C).app (op ⦋1⦌)) (Prod.ext (diagram_app_leEdge f _)
    (ComposableArrows.ext₁ rfl rfl rfl))


lemma zeroOne_one : zeroOne.{u} 1 = ⟨0⟩ := by simp [zeroOne]

lemma zeroOne_two : zeroOne.{u} 2 = ⟨1⟩ := by simp [zeroOne]

lemma one_le_zeroOne {a : ℕ} (h : a = 2) (b : ℕ) : one b ≤ zeroOne.{u} a := by
  rw [h, zeroOne_two]

/-- The pointed map `⟨1⟩ ⟶ ⟨2⟩` which hits the first element. -/
def inclFst : FinPointed.mk.{u} 1 ⟶ .mk 2 := ⟨fun j ↦ if j = 0 then 0 else 1, by simp⟩

lemma act_inclFst {a : ℕ} (h : inclFst.{u}.act a ≠ 0) : a = 1 ∧ inclFst.{u}.act a = 1 := by
  rw [FinPointed.Hom.act] at h ⊢
  split_ifs at h ⊢ with ha
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by simp at ha; omega
    · simp [inclFst] at h
    · simp [inclFst]
  · exact absurd rfl h

lemma inclFst_fold : inclFst.{u} ≫ FinPointed.fold (.mk 2) = 𝟙 _ := by
  refine FinPointed.hom_ext fun j ↦ ?_
  rw [FinPointed.comp_toFun, FinPointed.fold_toFun, FinPointed.id_toFun]
  obtain rfl | rfl : j = 0 ∨ j = 1 := Fin.exists_fin_two.1 ⟨j, rfl⟩
  all_goals simp [inclFst]

lemma act_ρ_zero {a : ℕ} (h : (FinPointed.ρ (n := .mk.{u} 2) 0).act a ≠ 0) : a = 1 := by
  rw [FinPointed.Hom.act] at h
  split_ifs at h with ha
  · obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by simp at ha; omega
    all_goals simp_all [FinPointed.ρ_toFun]
  · exact absurd rfl h

lemma act_ρ_one {a : ℕ} (h : (FinPointed.ρ (n := .mk.{u} 2) 1).act a ≠ 0) : a = 2 := by
  rw [FinPointed.Hom.act] at h
  split_ifs at h with ha
  · obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by simp at ha; omega
    all_goals simp_all [FinPointed.ρ_toFun]
  · exact absurd rfl h

variable [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- **The graph of `f` gives a pullback square of tuples** `x ⟶ (x, y)`, `y ⟶ (y, y)`. -/
theorem exists_isPullbackSquare_graph (hE : IsGeometricSetup C E) (hf : f.edge ∈ E) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ tuple C, IsPullbackSquare σ ∧
      (square.edgeFst σ 1).edge = (edge (diagram f) (homOfLE (m := .mk 2) (le_ones zeroOne))).edge ∧
      (square.edgeSnd σ 1).edge = (edge (diagram f) (A := ⟨.mk 1, one⟩) (B := ⟨.mk 2, one⟩)
        ⟨FinPointed.fold _, fun _ _ ↦ le_rfl⟩).edge ∧
      (square.edgeFst σ 0).edge =
        (edge (diagram f) (homOfLE (m := .mk 1) (zeros_le one.{u}))).edge ∧
      (square.edgeSnd σ 0).edge = (edge (diagram f) (A := ⟨.mk 1, zero⟩) (B := ⟨.mk 2, zeroOne⟩)
        ⟨FinPointed.fold _, fun a _ ↦ zeros_le zeroOne a⟩).edge := by
  let s : Fin 2 → ℕ → ULift.{u} (Fin 2) := ![zero, one]
  let t : Fin 2 → ℕ → ULift.{u} (Fin 2) := ![zeroOne, one]
  have hα : ∀ i a, (FinPointed.fold (.mk 2)).act a ≠ 0 →
      s i ((FinPointed.fold (.mk 2)).act a) ≤ t i a :=
    Fin.forall_fin_two.2 ⟨fun a _ ↦ zeros_le zeroOne a, fun a _ ↦ le_rfl⟩
  let σ := Labels.square (diagram f) (α := FinPointed.fold (.mk 2)) (s := s) (t := t)
    (zeros_le one.{u}) (le_ones zeroOne) hα
  have hw : ∀ i a, inclFst.act a ≠ 0 → t i (inclFst.act a) = s i a := by
    refine Fin.forall_fin_two.2 ⟨fun a h ↦ ?_, fun a _ ↦ rfl⟩
    rw [(act_inclFst h).2]
    exact zeroOne_one
  let τ := Labels.square (diagram f) (α := inclFst) (s := t) (t := s)
    (le_ones zeroOne) (zeros_le one.{u}) fun i a h ↦ (hw i a h).le
  have hτ : IsPullbackSquare τ := isPullbackSquare_square _ _ _ _ hE (diagram_app_mem f hE hf) hw
    (fun a a' _ _ h h' ↦ (act_inclFst h').1.trans (act_inclFst (h ▸ h')).1.symm) fun a ha ha₀ ↦ by
      obtain rfl | rfl : a = 1 ∨ a = 2 := by simp at ha; omega
      · exact .inl ⟨1, by rw [FinPointed.Hom.act_of_lt _ (by simp)]; simp [inclFst]⟩
      · exact .inr zeroOne_two
  refine ⟨σ, (square.isPullbackSquare_flip_iff σ).1 (IsPullbackSquare.of_comp_isEquivalence
    ((square.isPullbackSquare_flip_iff τ).2 hτ) ?_ fun b ↦ ?_),
    edgeFst_square_one _ _ _ _, edgeSnd_square _ _ _ _ 1, edgeFst_square_zero _ _ _ _,
    edgeSnd_square _ _ _ _ 0⟩
  · rw [square.edgeSnd_flip_edge, square.edgeSnd_flip_edge]
    exact (edgeFst_square_one _ _ _ _).trans (edgeFst_square_zero _ _ _ _).symm
  · let k : (⟨.mk 1, s b⟩ : Labels (ULift.{u} (Fin 2))) ⟶ ⟨.mk 2, t b⟩ :=
      ⟨FinPointed.fold _, hα b⟩
    let r : (⟨.mk 2, t b⟩ : Labels (ULift.{u} (Fin 2))) ⟶ ⟨.mk 1, s b⟩ :=
      ⟨inclFst, fun a h ↦ (hw b a h).le⟩
    have hkr : k ≫ r = 𝟙 _ := Labels.hom_ext inclFst_fold
    refine ⟨_, _, _, edge (diagram f) k, edge (diagram f) r, edge (diagram f) (𝟙 _), ?_, ?_,
      nonempty_compStruct _ _ _ _ hkr, ?_⟩
    · rw [square.edgeFst_flip_edge]
      exact edgeSnd_square _ _ _ _ b
    · rw [square.edgeFst_flip_edge]
      exact edgeSnd_square _ _ _ _ b
    · rw [edge, nerve.edgeMk_id]
      exact (Edge.isEquivalence_id _).map _

/-- The square `x ⟶ (x, y)`, `y ⟶ (y, y)` of the inclusions of the first entries is a pullback
square. -/
theorem exists_isPullbackSquare_fst (hE : IsGeometricSetup C E) (hf : f.edge ∈ E) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ tuple C, IsPullbackSquare σ ∧
      (square.edgeFst σ 1).edge = (edge (diagram f) (homOfLE (m := .mk 2) (le_ones zeroOne))).edge ∧
      (square.edgeSnd σ 1).edge = (edge (diagram f) (A := ⟨.mk 1, one⟩) (B := ⟨.mk 2, one⟩)
        ⟨FinPointed.ρ (n := .mk 2) 0, fun _ _ ↦ le_rfl⟩).edge ∧
      (square.edgeFst σ 0).edge =
        (edge (diagram f) (homOfLE (m := .mk 1) (zeros_le one.{u}))).edge ∧
      (square.edgeSnd σ 0).edge = (edge (diagram f) (A := ⟨.mk 1, zero⟩) (B := ⟨.mk 2, zeroOne⟩)
        ⟨FinPointed.ρ (n := .mk 2) 0, fun a _ ↦ zeros_le zeroOne a⟩).edge := by
  let s : Fin 2 → ℕ → ULift.{u} (Fin 2) := ![zero, one]
  let t : Fin 2 → ℕ → ULift.{u} (Fin 2) := ![zeroOne, one]
  have hw : ∀ i a, (FinPointed.ρ (n := .mk.{u} 2) 0).act a ≠ 0 →
      s i ((FinPointed.ρ (n := .mk.{u} 2) 0).act a) = t i a := by
    refine Fin.forall_fin_two.2 ⟨fun a h ↦ ?_, fun a _ ↦ rfl⟩
    rw [act_ρ_zero h]
    exact zeroOne_one.symm
  refine ⟨Labels.square (diagram f) (s := s) (t := t) (zeros_le one.{u}) (le_ones zeroOne)
    fun i a h ↦ (hw i a h).le, isPullbackSquare_square _ _ _ _ hE (diagram_app_mem f hE hf) hw
    (fun a a' _ _ h h' ↦ (act_ρ_zero h').trans (act_ρ_zero (h ▸ h')).symm) fun a ha ha₀ ↦ ?_,
    edgeFst_square_one _ _ _ _, edgeSnd_square _ _ _ _ 1, edgeFst_square_zero _ _ _ _,
    edgeSnd_square _ _ _ _ 0⟩
  obtain rfl : a = 1 := by simp at ha; omega
  exact .inl ⟨1, by rw [FinPointed.Hom.act_of_lt _ (by simp)]; simp [FinPointed.ρ_toFun]⟩

/-- The square `y ⟶ (x, y)`, `y ⟶ (y, y)` of the inclusions of the second entries is a pullback
square. -/
theorem exists_isPullbackSquare_snd (hE : IsGeometricSetup C E) (hf : f.edge ∈ E) :
    ∃ σ : Δ[1] ⊗ Δ[1] ⟶ tuple C, IsPullbackSquare σ ∧
      (square.edgeFst σ 1).edge = (edge (diagram f) (homOfLE (m := .mk 2) (le_ones zeroOne))).edge ∧
      (square.edgeSnd σ 1).edge = (edge (diagram f) (A := ⟨.mk 1, one⟩) (B := ⟨.mk 2, one⟩)
        ⟨FinPointed.ρ (n := .mk 2) 1, fun _ _ ↦ le_rfl⟩).edge ∧
      (square.edgeFst σ 0).edge = (edge (diagram f) (𝟙 (⟨.mk 1, one⟩ : Labels _))).edge ∧
      (square.edgeSnd σ 0).edge = (edge (diagram f) (A := ⟨.mk 1, one⟩) (B := ⟨.mk 2, zeroOne⟩)
        ⟨FinPointed.ρ (n := .mk 2) 1, fun a h ↦ one_le_zeroOne (act_ρ_one h) 0⟩).edge := by
  let s : Fin 2 → ℕ → ULift.{u} (Fin 2) := fun _ ↦ one
  let t : Fin 2 → ℕ → ULift.{u} (Fin 2) := ![zeroOne, one]
  have hw : ∀ i a, (FinPointed.ρ (n := .mk.{u} 2) 1).act a ≠ 0 →
      s i ((FinPointed.ρ (n := .mk.{u} 2) 1).act a) = t i a := by
    refine Fin.forall_fin_two.2 ⟨fun a h ↦ ?_, fun a _ ↦ rfl⟩
    rw [act_ρ_one h]
    exact zeroOne_two.symm
  refine ⟨Labels.square (diagram f) (s := s) (t := t) (fun _ ↦ le_rfl) (le_ones zeroOne)
    fun i a h ↦ (hw i a h).le, isPullbackSquare_square _ _ _ _ hE (diagram_app_mem f hE hf) hw
    (fun a a' _ _ h h' ↦ (act_ρ_one h').trans (act_ρ_one (h ▸ h')).symm) fun _ _ _ ↦ ?_,
    edgeFst_square_one _ _ _ _, edgeSnd_square _ _ _ _ 1, edgeFst_square_zero _ _ _ _,
    edgeSnd_square _ _ _ _ 0⟩
  exact .inr rfl

end tuple.graph

end SSet
