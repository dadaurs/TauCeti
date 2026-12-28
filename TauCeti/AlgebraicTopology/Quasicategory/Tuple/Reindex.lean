/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Component

/-!
# Reindexing tuples

Let `g : K ⟶ tuple C` be a family of tuples over `b : K ⟶ finPointedOp`. A map `h : P ⟶ K`, a map
`b' : P ⟶ finPointedOp` and compatible maps from the pointed sets of `b'` to those of `b`
(`SSet.tuple.IsReindexing`) give a family of tuples over `b'`, whose component at `a` is the
component of `g` at the image of `a` (`SSet.tuple.reindex`, `SSet.tuple.component_reindex`).

As an application, a map `f : X ⟶ Z` of tuples and an element `w` of `Z` are part of a commutative
square whose other edges are the projections `Z ⟶ Z_w` and `X ⟶ X_w` to one component and the
component `X_w ⟶ Z_w` of `f` (`SSet.tuple.exists_factorization`).
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace SSet

namespace tuple

open finPointedOp

variable {C K P Q : SSet.{u}}

/-- The compatibility of maps `y v` of finite pointed sets from the fibres of `b'` to those of
`b`, along the map `h`, which send no element other than the basepoint to the basepoint. -/
def IsReindexing (b : K ⟶ finPointedOp.{u}) (h : P ⟶ K) (b' : P ⟶ finPointedOp.{u})
    (y : P _⦋0⦌ → ℕ → ℕ) : Prop :=
  ∀ (e : P _⦋1⦌) (a : ℕ), IsValid (b'.app _ (P.δ 0 e)) a → edgeAct (b'.app _ e) a ≠ 0 →
    edgeAct (b.app _ (h.app _ e)) (y (P.δ 0 e) a) = y (P.δ 1 e) (edgeAct (b'.app _ e) a) ∧
      y (P.δ 1 e) (edgeAct (b'.app _ e) a) ≠ 0

section

variable {b : K ⟶ finPointedOp.{u}} {h : P ⟶ K} {b' : P ⟶ finPointedOp.{u}} {y : P _⦋0⦌ → ℕ → ℕ}

lemma isValid_num (e : (elements b') _⦋1⦌) :
    IsValid (b'.app _ (P.δ 0 e.val.fst)) (elements.num ((elements b').δ 0 e)) := by
  have := (e.property (le_refl 1)).1
  rw [act_eq_edgeAct] at this
  refine Eq.trans (congrArg (edgeAct · _) ?_) this
  rw [← σ_naturality_apply, ← NatTrans.naturality_apply]
  refine congrArg (b'.app _) ?_
  rw [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp]
  refine ConcreteCategory.congr_hom (congrArg (fun θ ↦ P.map (Quiver.Hom.op θ)) ?_) _
  ext i
  fin_cases i <;> rfl

lemma elements.num_δ_zero (s : (elements b') _⦋1⦌) :
    elements.num ((elements b').δ 0 s) = s.val.snd 1 := rfl

/-- The map of elements given by a reindexing. -/
def IsReindexing.elements (H : IsReindexing b h b' y) : SSet.elements b' ⟶ SSet.elements b :=
  elements.lift (elements.π b' ≫ h) (fun v ↦ y v.val.fst (elements.num v)) fun e ↦ by
    have h₁ := elements.num_edge e
    have h₂ := H e.val.fst _ (isValid_num e) (h₁.1 ▸ h₁.2)
    rwa [h₁.1] at h₂

@[simp]
lemma IsReindexing.elements_π (H : IsReindexing b h b' y) :
    H.elements ≫ elements.π b = elements.π b' ≫ h := rfl

@[simp]
lemma IsReindexing.num_elements (H : IsReindexing b h b' y) (v : (SSet.elements b') _⦋0⦌) :
    elements.num (H.elements.app _ v) = y v.val.fst (elements.num v) :=
  elements.num_lift_app _ _ _ v

end

variable {g : K ⟶ tuple C} {h : P ⟶ K} {b' : P ⟶ finPointedOp.{u}} {y : P _⦋0⦌ → ℕ → ℕ}

/-- The tuple over `b'` whose component at `a` over the vertex `v` is the component of `g` at
`y v a` over the vertex `h v`. -/
def reindex (H : IsReindexing (g ≫ proj C) h b' y) : P ⟶ tuple C :=
  mk b' (H.elements ≫ eval g)

@[simp]
lemma reindex_proj (H : IsReindexing (g ≫ proj C) h b' y) : reindex H ≫ proj C = b' :=
  mk_proj _ _

lemma comp_mk (j : Q ⟶ P) (b' : P ⟶ finPointedOp.{u}) (f : elements b' ⟶ C) :
    j ≫ mk b' f = mk (j ≫ b') (elements.map b' j ≫ f) := by
  refine hom_ext (by rw [Category.assoc, mk_proj, mk_proj]) fun n s x hs hs' ↦ ?_
  have hx : IsSection ((j ≫ b').app n s) x := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (mk_proj (j ≫ b')
      (elements.map b' j ≫ f)) n) s
    exact this ▸ hs'
  exact (ev_mk b' f (j.app n s) x hs hx).trans (ev_mk (j ≫ b') _ s x hs' hx).symm

/-- Reindexing is compatible with restriction. -/
lemma comp_reindex (H : IsReindexing (g ≫ proj C) h b' y) (j : Q ⟶ P) {h₁ : Q ⟶ K}
    {b₁ : Q ⟶ finPointedOp.{u}} {y₁ : Q _⦋0⦌ → ℕ → ℕ} (H₁ : IsReindexing (g ≫ proj C) h₁ b₁ y₁)
    (hh : j ≫ h = h₁) (hb : j ≫ b' = b₁) (hy : ∀ v, y (j.app _ v) = y₁ v) :
    j ≫ reindex H = reindex H₁ := by
  subst hh hb
  have : elements.map b' j ≫ H.elements = H₁.elements := by
    refine elements.hom_ext rfl fun v ↦ ?_
    rw [H₁.num_elements, ← hy]
    exact H.num_elements ((elements.map b' j).app _ v)
  rw [reindex, comp_mk, ← Category.assoc, this]
  rfl

/-- Reindexing along identities does not change a tuple. -/
lemma reindex_eq_self {h b'} {y : K _⦋0⦌ → ℕ → ℕ} (H : IsReindexing (g ≫ proj C) h b' y)
    (hh : h = 𝟙 K) (hb : b' = g ≫ proj C) (hy : ∀ v a, y v a = a) : reindex H = g := by
  subst hh hb
  have : H.elements = 𝟙 _ := elements.hom_ext rfl fun v ↦ (H.num_elements v).trans (hy _ _)
  rw [reindex, this, Category.id_comp, mk_eval]

/-- The components of a reindexed tuple. -/
lemma component_reindex (H : IsReindexing (g ≫ proj C) h b' y) (e : P _⦋1⦌) {a : ℕ}
    (ha : IsValid (b'.app _ (P.δ 0 e)) a)
    (h₁ : edgeAct ((proj C).app _ ((reindex H).app _ e)) a ≠ 0)
    (h₂ : edgeAct ((proj C).app _ (g.app _ (h.app _ e))) (y (P.δ 0 e) a) ≠ 0) :
    component _ a h₁ = component (g.app _ (h.app _ e)) (y (P.δ 0 e) a) h₂ := by
  have hb : (proj C).app _ ((reindex H).app _ e) = b'.app _ e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (reindex_proj H) (op ⦋1⦌)) e
  have hx := isSection_descend _ h₁
  have hx₁ : descend ((proj C).app _ ((reindex H).app _ e)) a 1 = a := by
    refine Eq.trans ?_ ha
    refine (act_eq_edgeAct (n := op ⦋1⦌) _ (le_refl 1) a).trans (congrArg (edgeAct · a) ?_)
    rw [hb, ← σ_naturality_apply, ← NatTrans.naturality_apply]
    refine congrArg (b'.app _) ?_
    rw [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp]
    refine ConcreteCategory.congr_hom (congrArg (fun θ ↦ P.map (Quiver.Hom.op θ)) ?_) _
    ext i
    fin_cases i <;> rfl
  obtain ⟨s, hs, hsa, hv⟩ : ∃ s : (SSet.elements b') _⦋1⦌, s.val.fst = e ∧
      elements.num ((SSet.elements b').δ 0 s) = a ∧
      component _ a h₁ = (H.elements ≫ eval g).app _ s :=
    ⟨⟨(e, _), hb ▸ hx⟩, rfl,
      (elements.num_δ_zero _).trans hx₁, ev_mk b' (H.elements ≫ eval g) e _ hx _⟩
  subst hs
  refine hv.trans (evalOver_app_edge g rfl (H.elements.app _ s) rfl ?_ h₂)
  rw [← δ_naturality_apply, H.num_elements, hsa]
  rfl

lemma IsReindexing.comp {b : K ⟶ finPointedOp.{u}} (H : IsReindexing b h b' y) (j : Q ⟶ P) :
    IsReindexing b (j ≫ h) (j ≫ b') (fun v ↦ y (j.app _ v)) := fun e a ha h ↦ by
  have := H (j.app _ e) a (by rw [← δ_naturality_apply]; exact ha) h
  rwa [← δ_naturality_apply, ← δ_naturality_apply] at this

/-! ### Reindexing simplices -/

lemma edgeAct_yonedaEquiv_symm_app {n : ℕ} (T : finPointedOp.{u} _⦋n⦌) (e : (Δ[n] : SSet.{u}) _⦋1⦌)
    (a : ℕ) : edgeAct ((yonedaEquiv.symm T).app _ e) a =
      act (n := op ⦋n⦌) T (stdSimplex.monotone_apply e (Fin.zero_le 1)) a := rfl

lemma isValid_yonedaEquiv_symm_app {n : ℕ} (T : finPointedOp.{u} _⦋n⦌) (e : (Δ[n] : SSet.{u}) _⦋1⦌)
    (a : ℕ) : IsValid ((yonedaEquiv.symm T).app _ (Δ[n].δ 0 e)) a ↔
      act (n := op ⦋n⦌) T (le_refl (e 1)) a = a := by
  rw [IsValid, ← σ_naturality_apply]
  rfl

/-- A reindexing of a simplex of finite pointed sets. -/
lemma isReindexing_of_act {n m : ℕ} (u : finPointedOp.{u} _⦋m⦌) (T : finPointedOp.{u} _⦋n⦌)
    (θ : ⦋n⦌ ⟶ ⦋m⦌) (Y : Fin (n + 1) → ℕ → ℕ)
    (H : ∀ (i j : Fin (n + 1)) (h : i ≤ j) (a : ℕ), act (n := op ⦋n⦌) T (le_refl j) a = a →
      act (n := op ⦋n⦌) T h a ≠ 0 →
      act (n := op ⦋m⦌) u (θ.toOrderHom.monotone h) (Y j a) = Y i (act (n := op ⦋n⦌) T h a) ∧
        Y i (act (n := op ⦋n⦌) T h a) ≠ 0) :
    IsReindexing (yonedaEquiv.symm u) (stdSimplex.map θ) (yonedaEquiv.symm T)
      (fun v ↦ Y (v 0)) := fun e a ha h ↦
  H (e 0) (e 1) (stdSimplex.monotone_apply e (Fin.zero_le 1)) a
    ((isValid_yonedaEquiv_symm_app T e a).1 ha) h

lemma exists_point_edge (z : finPointedOp.{u} _⦋0⦌) {w : ℕ} (hw : IsValid z w) (hw₀ : w ≠ 0) :
    ∃ (i : finPointedOp.{u} _⦋0⦌) (v : finPointedOp.Edge z i), edgeAct v.edge 1 = w ∧
      IsValid i 1 ∧ ∀ a, IsValid i a → a ≠ 0 → a = 1 := by
  obtain ⟨Z, rfl⟩ := nerveEquiv.symm.surjective z
  have hv (Z : FinPointed.{u}ᵒᵖ) (a : ℕ) :
      IsValid (nerveEquiv.symm Z) a ↔ FinPointed.Hom.act (𝟙 Z.unop) a = a := by
    rfl
  rw [hv] at hw
  have hlt : w < Z.unop.len + 1 := (FinPointed.act_id_ne_zero_iff.1 (by rwa [hw])).2
  let m : FinPointed.mk 1 ⟶ Z.unop :=
    ⟨fun i ↦ if i = 0 then 0 else ⟨w, hlt⟩, by simp⟩
  refine ⟨nerveEquiv.symm (op (FinPointed.mk 1)), nerve.edgeMk m.op, ?_, ?_, fun a ha ha₀ ↦ ?_⟩
  · change FinPointed.Hom.act m 1 = w
    rw [FinPointed.Hom.act_of_lt _ (by decide)]
    simp [m]
  · rw [hv]
    exact FinPointed.act_id_of_lt (by decide)
  · rw [hv] at ha
    have := (FinPointed.act_id_ne_zero_iff.1 (by rwa [ha])).2
    simp at this
    omega

/-- Every component is the component at an element of the pointed set. -/
lemma exists_isValid_component_eq (e : (tuple C) _⦋1⦌) (a : ℕ)
    (h : edgeAct ((proj C).app _ e) a ≠ 0) :
    ∃ (a' : ℕ) (h' : edgeAct ((proj C).app _ e) a' ≠ 0),
      IsValid (finPointedOp.δ 0 ((proj C).app _ e)) a' ∧ component e a' h' = component e a h ∧
      edgeAct ((proj C).app _ e) a' = edgeAct ((proj C).app _ e) a := by
  have h₁ := edgeAct_edgeAct_id (Edge.mk' ((proj C).app _ e)) a
  have h₂ : edgeAct ((proj C).app _ (Edge.id ((tuple C).δ 0 e)).edge) a =
      edgeAct (Edge.id (finPointedOp.δ 0 ((proj C).app _ e))).edge a := by
    rw [Edge.id_edge, Edge.id_edge, σ_naturality_apply, δ_naturality_apply]
  have h₃ : edgeAct ((proj C).app _ e)
      (edgeAct ((proj C).app _ (Edge.id ((tuple C).δ 0 e)).edge) a) ≠ 0 := by
    rw [h₂]
    exact h₁ ▸ h
  refine ⟨_, h₃, ?_, component_edgeAct_id (Edge.mk' e) a h₃ h, by rw [h₂]; exact h₁⟩
  rw [h₂, IsValid, ← Edge.id_edge]
  exact edgeAct_id_edgeAct (Edge.id _) a

/-- The components of an identity are identities. -/
lemma isEquivalence_component_σ (x : (tuple C) _⦋0⦌) (a : ℕ)
    (h : edgeAct ((proj C).app _ ((tuple C).σ 0 x)) a ≠ 0) :
    (Edge.mk' (component _ a h)).IsEquivalence := by
  have h' : edgeAct ((proj C).app _ (Edge.id x).edge) a ≠ 0 := by rwa [Edge.id_edge]
  exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := Edge.mk' _)
    (component_congr (Edge.id_edge x).symm rfl h)).2
      (isEquivalence_component (Edge.isEquivalence_id x) a h')

section Factorization

variable (u : finPointedOp.{u} _⦋1⦌) {w : ℕ} {T : finPointedOp.{u} _⦋2⦌}

private lemma act_refl_iff (T : finPointedOp.{u} _⦋2⦌) (a : ℕ) :
    act (n := op ⦋2⦌) T (le_refl 2) a = a ↔
      IsValid (finPointedOp.δ 0 (finPointedOp.δ 0 T)) a := by
  rw [act_eq_edgeAct, IsValid]
  refine iff_of_eq (congrArg (· = a) (congrArg (edgeAct · a) ?_))
  rw [SimplicialObject.δ, SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp_apply,
    ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  refine ConcreteCategory.congr_hom (congrArg (fun θ ↦ finPointedOp.map (Quiver.Hom.op θ)) ?_) _
  ext i
  fin_cases i <;> rfl

private lemma act_refl_iff_zero (u : finPointedOp.{u} _⦋1⦌) (a : ℕ) :
    act (n := op ⦋1⦌) u (le_refl 1) a = a ↔ IsValid (finPointedOp.δ 0 u) a := by
  rw [act_eq_edgeAct, IsValid]
  refine iff_of_eq (congrArg (· = a) (congrArg (edgeAct · a) ?_))
  rw [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp]
  refine ConcreteCategory.congr_hom (congrArg (fun θ ↦ finPointedOp.map (Quiver.Hom.op θ)) ?_) _
  ext i
  fin_cases i <;> rfl

private lemma act_refl_iff_one (u : finPointedOp.{u} _⦋1⦌) (a : ℕ) :
    act (n := op ⦋1⦌) u (le_refl 0) a = a ↔ IsValid (finPointedOp.δ 1 u) a := by
  rw [act_eq_edgeAct, IsValid]
  refine iff_of_eq (congrArg (· = a) (congrArg (edgeAct · a) ?_))
  rw [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp]
  refine ConcreteCategory.congr_hom (congrArg (fun θ ↦ finPointedOp.map (Quiver.Hom.op θ)) ?_) _
  ext i
  fin_cases i <;> rfl

private lemma isReindexing_left (hw : IsValid (finPointedOp.δ 0 u) w) (huw : edgeAct u w ≠ 0)
    (h₂ : finPointedOp.δ 2 T = u) (h₀ : edgeAct (finPointedOp.δ 0 T) 1 = w)
    (hT : ∀ a, IsValid (finPointedOp.δ 0 (finPointedOp.δ 0 T)) a → a ≠ 0 → a = 1) :
    IsReindexing (yonedaEquiv.symm u) (stdSimplex.map (SimplexCategory.σ 1))
      (yonedaEquiv.symm T) (fun v ↦ ![id, id, fun _ ↦ w] (v 0)) := by
  have hw₀ : w ≠ 0 := fun h ↦ huw (by rw [h, edgeAct_zero])
  subst h₂
  rw [← act_refl_iff_zero] at hw
  have h₀₂ : act (n := op ⦋2⦌) T (Fin.zero_le 2) 1 = edgeAct (finPointedOp.δ 2 T) w := by
    rw [← h₀]
    exact (edgeAct_δ T 1).symm
  refine isReindexing_of_act _ _ _ _ fun i j h a ha h' ↦ ?_
  have ha₀ : a ≠ 0 := fun h ↦ h' (by rw [h, act_zero])
  fin_cases j
  · fin_cases i
    · exact ⟨rfl, h'⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · fin_cases i
    · exact ⟨rfl, h'⟩
    · exact ⟨rfl, h'⟩
    · exact absurd h (by decide)
  · obtain rfl := hT a ((act_refl_iff T a).1 ha) ha₀
    fin_cases i
    · exact ⟨h₀₂.symm, h'⟩
    · exact ⟨hw.trans h₀.symm, h'⟩
    · exact ⟨hw, hw₀⟩

private lemma isReindexing_right (hw : IsValid (finPointedOp.δ 0 u) w) (huw : edgeAct u w ≠ 0)
    (h₂ : finPointedOp.δ 1 (finPointedOp.δ 2 T) = finPointedOp.δ 1 u)
    (h₁ : edgeAct (finPointedOp.δ 2 T) 1 = edgeAct u w)
    (h₀ : edgeAct (finPointedOp.δ 0 T) 1 = 1)
    (hT : ∀ a, IsValid (finPointedOp.δ 0 (finPointedOp.δ 0 T)) a → a ≠ 0 → a = 1)
    (hT' : ∀ a, IsValid (finPointedOp.δ 0 (finPointedOp.δ 2 T)) a → a ≠ 0 → a = 1) :
    IsReindexing (yonedaEquiv.symm u) (stdSimplex.map (SimplexCategory.σ 0))
      (yonedaEquiv.symm T) (fun v ↦ ![id, fun _ ↦ edgeAct u w, fun _ ↦ w] (v 0)) := by
  have hw₀ : w ≠ 0 := fun h ↦ huw (by rw [h, edgeAct_zero])
  rw [← act_refl_iff_zero] at hw
  have h₀₂ : act (n := op ⦋2⦌) T (Fin.zero_le 2) 1 = edgeAct u w := by
    refine (edgeAct_δ T 1).symm.trans ?_
    rw [h₀, h₁]
  have hv : act (n := op ⦋1⦌) u (le_refl 0) (edgeAct u w) = edgeAct u w :=
    (act_refl_iff_one u _).2 (isValid_edgeAct u w)
  refine isReindexing_of_act _ _ _ _ fun i j h a ha h' ↦ ?_
  have ha₀ : a ≠ 0 := fun h ↦ h' (by rw [h, act_zero])
  fin_cases j
  · fin_cases i
    · have hau : act (n := op ⦋1⦌) u (le_refl 0) a = a := by
        rw [act_refl_iff_one, ← h₂, ← act_refl_iff_one]
        exact ha
      exact ⟨hau.trans ha.symm, h'⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · obtain rfl := hT' a ((act_refl_iff_zero (finPointedOp.δ 2 T) a).1 ha) ha₀
    fin_cases i
    · exact ⟨hv.trans h₁.symm, h'⟩
    · exact ⟨hv, huw⟩
    · exact absurd h (by decide)
  · obtain rfl := hT a ((act_refl_iff T a).1 ha) ha₀
    fin_cases i
    · exact ⟨h₀₂.symm, h'⟩
    · exact ⟨rfl, huw⟩
    · exact ⟨hw, hw₀⟩

private lemma proj_δ_reindex {f : (tuple C) _⦋1⦌} {h : Δ[2] ⟶ Δ[1]} {T : finPointedOp.{u} _⦋2⦌}
    {y : Δ[2] _⦋0⦌ → ℕ → ℕ}
    (H : IsReindexing (yonedaEquiv.symm f ≫ proj C) h (yonedaEquiv.symm T) y) (i : Fin 3) :
    (proj C).app _ ((tuple C).δ i (yonedaEquiv (reindex H))) = finPointedOp.δ i T := by
  rw [δ_naturality_apply, ← yonedaEquiv_comp, reindex_proj, Equiv.apply_symm_apply]

/-- The faces of a reindexed `2`-simplex have the expected components. -/
private lemma component_δ_reindex {f : (tuple C) _⦋1⦌} {θ : ⦋2⦌ ⟶ ⦋1⦌} {T : finPointedOp.{u} _⦋2⦌}
    {y : Fin 3 → ℕ → ℕ}
    (H : IsReindexing (yonedaEquiv.symm f ≫ proj C) (stdSimplex.map θ) (yonedaEquiv.symm T)
      (fun v ↦ y (v 0))) (i : Fin 3) {k : (tuple C) _⦋1⦌}
    (hk : (tuple C).map (SimplexCategory.δ i ≫ θ).op f = k) {a : ℕ}
    (h : edgeAct ((proj C).app _ ((tuple C).δ i (yonedaEquiv (reindex H)))) a ≠ 0) :
    ∃ (a' : ℕ) (h' : edgeAct ((proj C).app _ k) (y (i.succAbove 1) a') ≠ 0),
      IsValid (finPointedOp.δ 0 (finPointedOp.δ i T)) a' ∧ a' ≠ 0 ∧
      component _ a h = component k (y (i.succAbove 1) a') h' := by
  obtain ⟨a', h', ha', he, -⟩ := exists_isValid_component_eq _ a h
  have ha₀ : a' ≠ 0 := fun h ↦ h' (by rw [h, edgeAct_zero])
  rw [← he]
  rw [proj_δ_reindex H i] at ha'
  let e : (Δ[2] : SSet.{u}) _⦋1⦌ := yonedaEquiv (stdSimplex.δ i)
  have hF : (tuple C).δ i (yonedaEquiv (reindex H)) = (reindex H).app _ e := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp]
  have hk' : (yonedaEquiv.symm f).app _ ((stdSimplex.map θ).app _ e) = k := by
    have h₁ : stdSimplex.δ i ≫ stdSimplex.map θ ≫ yonedaEquiv.symm f =
        yonedaEquiv.symm ((tuple C).map (SimplexCategory.δ i ≫ θ).op f) := by
      rw [yonedaEquiv_symm_map, Functor.map_comp, Category.assoc]
      rfl
    rw [← hk, ← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, h₁, Equiv.apply_symm_apply]
  have hv : (yonedaEquiv.symm T).app _ (Δ[2].δ 0 e) = finPointedOp.δ 0 (finPointedOp.δ i T) := by
    rw [δ_naturality_apply, ← yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
  have H₂ := H e a' (by rw [hv]; exact ha') (by
    have := h'
    rw [proj_δ_reindex H i] at this
    rwa [← yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply])
  have h₂ : edgeAct ((proj C).app _ k) (y (i.succAbove 1) a') ≠ 0 := by
    rw [← hk']
    exact H₂.1 ▸ H₂.2
  refine ⟨a', h₂, ha', ha₀, ?_⟩
  refine (component_congr hF rfl h').trans ((component_reindex H e (by rw [hv]; exact ha')
    (by rwa [← hF]) (by rw [hk']; exact h₂)).trans (component_congr hk' rfl _))

/-- **Splitting off one component of a map of tuples.** Let `f : Y ⟶ Z` be a map of tuples and `w`
an element of `Z` which is not sent to the basepoint. There are maps of tuples `π : Z ⟶ (Z_w)`,
`ρ : Y ⟶ (Y_{f(w)})` and `f₀ : (Y_{f(w)}) ⟶ (Z_w)` with `f ≫ π ≃ ρ ≫ f₀`, such that the components
of `π` and `ρ` are equivalences and the component of `f₀` is the component of `f` at `w`. -/
theorem exists_factorization (f : (tuple C) _⦋1⦌) {w : ℕ}
    (hw : IsValid (finPointedOp.δ 0 ((proj C).app _ f)) w)
    (hfw : edgeAct ((proj C).app _ f) w ≠ 0) :
    ∃ A B : (tuple C) _⦋2⦌, (tuple C).δ 2 A = f ∧ (tuple C).δ 1 A = (tuple C).δ 1 B ∧
      edgeAct ((proj C).app _ ((tuple C).δ 0 A)) 1 = w ∧
      (∀ a, IsValid (finPointedOp.δ 0 ((proj C).app _ ((tuple C).δ 0 A))) a → a ≠ 0 → a = 1) ∧
      (∀ a h, (Edge.mk' (component ((tuple C).δ 0 A) a h)).IsEquivalence) ∧
      edgeAct ((proj C).app _ ((tuple C).δ 2 B)) 1 = edgeAct ((proj C).app _ f) w ∧
      (∀ a h, (Edge.mk' (component ((tuple C).δ 2 B) a h)).IsEquivalence) ∧
      (Edge.mk' ((proj C).app _ ((tuple C).δ 0 B))).IsEquivalence ∧
      ∀ a h, component ((tuple C).δ 0 B) a h = component f w hfw := by
  let u := (proj C).app _ f
  have hu : yonedaEquiv.symm f ≫ proj C = yonedaEquiv.symm u := yonedaEquiv_symm_comp _ _
  have hw₀ : w ≠ 0 := fun h ↦ hfw (by rw [h, edgeAct_zero])
  obtain ⟨i, v, hv, hi, hi'⟩ := exists_point_edge _ hw hw₀
  obtain ⟨l, ⟨t⟩⟩ := (Edge.mk' u).exists_compStruct v
  have hl : edgeAct l.edge 1 = edgeAct u w := by
    rw [← edgeAct_edgeAct t, hv, Edge.mk'_edge]
  let t' := Edge.CompStruct.compId l
  have HA := isReindexing_left u (T := t.simplex) hw hfw t.d₂ (by rw [t.d₀, hv])
    (by rwa [t.d₀, v.tgt_eq])
  have HB := isReindexing_right u (T := t'.simplex) hw hfw (by rw [t'.d₂, l.src_eq])
    (by rw [t'.d₂, hl]) (by rw [t'.d₀, Edge.id_edge]; exact hi)
    (by rwa [t'.d₀, Edge.tgt_eq]) (by rwa [t'.d₂, Edge.tgt_eq])
  rw [← hu] at HA HB
  refine ⟨yonedaEquiv (reindex HA), yonedaEquiv (reindex HB), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp,
      comp_reindex HA _ (HA.comp (stdSimplex.δ 2)) rfl rfl fun _ ↦ rfl,
      reindex_eq_self, Equiv.apply_symm_apply]
    · exact yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl)
    · rw [hu]
      refine yonedaEquiv.injective ?_
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, t.d₂,
        Edge.mk'_edge]
    · intro v a
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases j <;> rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      comp_reindex HB _ (HB.comp (stdSimplex.δ 1)) rfl rfl fun _ ↦ rfl]
    congr 1
    refine comp_reindex HA _ _ ?_ ?_ fun v ↦ ?_
    · exact yonedaEquiv.injective (stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl)
    · refine yonedaEquiv.injective ?_
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, t.d₁, t'.d₁]
    · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases j <;> rfl
  · rw [proj_δ_reindex HA 0, t.d₀, hv]
  · have e : finPointedOp.δ 0 ((proj C).app _ ((tuple C).δ 0 (yonedaEquiv (reindex HA)))) = i :=
      (congrArg (finPointedOp.δ 0) (proj_δ_reindex HA 0)).trans (by rw [t.d₀, v.tgt_eq])
    exact fun a ha ↦ hi' a (e ▸ ha)
  · intro a h
    obtain ⟨a', h', -, -, he⟩ := component_δ_reindex HA 0 (k := (tuple C).σ 0 ((tuple C).δ 0 f)) (by
      rw [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp]
      refine ConcreteCategory.congr_hom (congrArg (fun θ ↦ (tuple C).map (Quiver.Hom.op θ)) ?_) _
      ext j
      fin_cases j <;> rfl) h
    rw [he]
    exact isEquivalence_component_σ _ _ _
  · rw [proj_δ_reindex HB 2, t'.d₂, hl]
  · intro a h
    obtain ⟨a', h', -, -, he⟩ := component_δ_reindex HB 2 (k := (tuple C).σ 0 ((tuple C).δ 1 f)) (by
      rw [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp]
      refine ConcreteCategory.congr_hom (congrArg (fun θ ↦ (tuple C).map (Quiver.Hom.op θ)) ?_) _
      ext j
      fin_cases j <;> rfl) h
    rw [he]
    exact isEquivalence_component_σ _ _ _
  · have e := (proj_δ_reindex HB 0).trans t'.d₀
    exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) e).2 (Edge.isEquivalence_id i)
  · intro a h
    obtain ⟨a', h', -, -, he⟩ := component_δ_reindex HB 0 (k := f) (by
      have : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 0 = 𝟙 _ := by
        ext j
        fin_cases j <;> rfl
      rw [this, op_id]
      exact ConcreteCategory.congr_hom ((tuple C).map_id _) f) h
    exact he

end Factorization

end tuple

end SSet
