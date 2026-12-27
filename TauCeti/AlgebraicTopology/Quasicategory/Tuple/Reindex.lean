/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Component

/-!
# Reindexing tuples
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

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
lemma reindex_eq_self {y : K _⦋0⦌ → ℕ → ℕ}
    (H : IsReindexing (g ≫ proj C) (𝟙 K) (g ≫ proj C) y) (hy : ∀ v a, y v a = a) :
    reindex H = g := by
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

end tuple

end SSet
