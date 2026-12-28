/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Reindex
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Square

/-!
# Families of tuples with entries in a diagram

Let `P` be a preorder and `g : N(P) ⟶ C` a diagram in a simplicial set `C`. A family of finite
pointed sets `b` over `K`, together with a label in `P` for every element other than the basepoint,
gives a family of tuples of objects of `C`, whose entry with label `w` is `g w`. The only condition
is that the labels increase along the maps of tuples (`SSet.tuple.IsLabelling`,
`SSet.tuple.labelled`). The components of the maps of tuples are the values of `g` on the
corresponding inequalities (`SSet.tuple.component_labelled`).

This is a convenient way to write down diagrams of tuples whose entries are composites and identities
of a few given maps of `C`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace SSet.tuple

open finPointedOp

variable {C K L : SSet.{u}} {P : Type u} [Preorder P]

/-- A label in `P` for the elements of a family of finite pointed sets, which increases along the
maps of tuples. -/
def IsLabelling (b : K ⟶ finPointedOp.{u}) (w : K _⦋0⦌ → ℕ → P) : Prop :=
  ∀ (e : K _⦋1⦌) (a : ℕ), IsValid (b.app _ (K.δ 0 e)) a → edgeAct (b.app _ e) a ≠ 0 →
    w (K.δ 1 e) (edgeAct (b.app _ e) a) ≤ w (K.δ 0 e) a

variable {b : K ⟶ finPointedOp.{u}} {w : K _⦋0⦌ → ℕ → P}

/-- The map from the elements of a family to the nerve of the set of labels. -/
def IsLabelling.map (h : IsLabelling b w) : elements b ⟶ nerve P :=
  nerve.homOfVertex (fun v ↦ w v.val.fst (elements.num v)) fun x y e ↦ by
    have h₁ := elements.num_edge e.edge
    have h₂ := h e.edge.val.fst _ (isValid_num e.edge) (h₁.1 ▸ h₁.2)
    rw [h₁.1] at h₂
    rwa [e.src_eq, e.tgt_eq, show K.δ 1 e.edge.val.fst = x.val.fst from
        congrArg (fun v ↦ v.val.fst) e.src_eq, show K.δ 0 e.edge.val.fst = y.val.fst from
        congrArg (fun v ↦ v.val.fst) e.tgt_eq] at h₂

@[simp]
lemma IsLabelling.nerveEquiv_map_app (h : IsLabelling b w) (v : (elements b) _⦋0⦌) :
    nerveEquiv (h.map.app _ v) = w v.val.fst (elements.num v) :=
  nerve.nerveEquiv_homOfVertex_app _ _ _

lemma IsLabelling.comp (h : IsLabelling b w) (j : L ⟶ K) :
    IsLabelling (j ≫ b) fun v ↦ w (j.app _ v) := fun e a ha h' ↦ by
  have := h (j.app _ e) a (by rw [← δ_naturality_apply]; exact ha) h'
  rwa [← δ_naturality_apply, ← δ_naturality_apply] at this

/-- The family of tuples given by a diagram in `C` and by labels of the elements of a family of
finite pointed sets. -/
def labelled (g : nerve P ⟶ C) (h : IsLabelling b w) : K ⟶ tuple C := mk b (h.map ≫ g)

variable (g : nerve P ⟶ C) (h : IsLabelling b w)

@[reassoc (attr := simp)]
lemma labelled_proj : labelled g h ≫ proj C = b := mk_proj _ _

lemma proj_app_labelled_app {n : SimplexCategoryᵒᵖ} (s : K.obj n) :
    (proj C).app n ((labelled g h).app n s) = b.app n s :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (labelled_proj g h) n) s

lemma labelled_congr {b' : K ⟶ finPointedOp.{u}} {w' : K _⦋0⦌ → ℕ → P} (h' : IsLabelling b' w')
    (hb : b = b') (hw : w = w') : labelled g h = labelled g h' := by
  subst hb hw
  rfl

/-- Restriction of a labelled family of tuples. -/
lemma comp_labelled (j : L ⟶ K) : j ≫ labelled g h = labelled g (h.comp j) := by
  rw [labelled, comp_mk, labelled, ← Category.assoc]
  congr 2
  refine nerve.hom_ext_of_preorder fun v ↦ ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact (h.nerveEquiv_map_app _).trans ((h.comp j).nerveEquiv_map_app v).symm

/-- The components of a map in a labelled family of tuples are the values of the diagram. -/
lemma component_labelled (e : K _⦋1⦌) {a : ℕ} (ha : IsValid (b.app _ (K.δ 0 e)) a)
    (h' : edgeAct ((proj C).app _ ((labelled g h).app _ e)) a ≠ 0) {x y : P} (hxy : x ≤ y)
    (hx : w (K.δ 1 e) (edgeAct (b.app _ e) a) = x) (hy : w (K.δ 0 e) a = y) :
    component ((labelled g h).app _ e) a h' = g.app _ (nerve.leEdge hxy).edge := by
  have hb : (proj C).app _ ((labelled g h).app _ e) = b.app _ e := proj_app_labelled_app g h e
  have H := isSection_descend _ h'
  have ha' : descend ((proj C).app _ ((labelled g h).app _ e)) a 1 = a := by
    refine Eq.trans ?_ ha
    refine (act_eq_edgeAct (n := op ⦋1⦌) _ (le_refl 1) a).trans (congrArg (edgeAct · a) ?_)
    rw [hb, ← σ_naturality_apply, ← NatTrans.naturality_apply]
    refine congrArg (b.app _) ?_
    rw [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp]
    refine ConcreteCategory.congr_hom (congrArg (fun θ ↦ K.map (Quiver.Hom.op θ)) ?_) _
    ext i
    fin_cases i <;> rfl
  obtain ⟨s, hs, hs₀, hv⟩ : ∃ s : (elements b) _⦋1⦌, s.val.fst = e ∧
      elements.num ((elements b).δ 0 s) = a ∧
      component ((labelled g h).app _ e) a h' = (h.map ≫ g).app _ s :=
    ⟨⟨(e, _), hb ▸ H⟩, rfl, (elements.num_δ_zero _).trans ha', ev_mk b (h.map ≫ g) e _ H _⟩
  subst hs
  have hs₁ : elements.num ((elements b).δ 1 s) = edgeAct (b.app _ s.val.fst) a := by
    rw [← (elements.num_edge s).1, hs₀]
  refine hv.trans (congrArg (g.app _) ?_)
  refine (nerve.edge_eq_leEdge ((Edge.mk' s).map h.map) ?_ ?_).choose_spec
  · rw [h.nerveEquiv_map_app, hs₁]
    exact hx
  · rw [h.nerveEquiv_map_app, hs₀]
    exact hy

/-- Every component of a map in a labelled family is the value of the diagram on the inequality of
the labels of an element of the target. -/
lemma exists_component_labelled_eq (e : K _⦋1⦌) {a : ℕ}
    (h' : edgeAct ((proj C).app _ ((labelled g h).app _ e)) a ≠ 0) :
    ∃ (a' : ℕ) (hxy : w (K.δ 1 e) (edgeAct (b.app _ e) a') ≤ w (K.δ 0 e) a'),
      IsValid (b.app _ (K.δ 0 e)) a' ∧ edgeAct (b.app _ e) a' ≠ 0 ∧
      edgeAct (b.app _ e) a' = edgeAct (b.app _ e) a ∧
      component ((labelled g h).app _ e) a h' = g.app _ (nerve.leEdge hxy).edge := by
  obtain ⟨a', h₁, ha', hc, h₂⟩ := exists_isValid_component_eq _ a h'
  have hb := proj_app_labelled_app g h e
  have h₃ := h₁
  rw [hb] at h₂ h₃
  rw [hb, ← δ_naturality_apply] at ha'
  exact ⟨a', h e a' ha' h₃, ha', h₃, h₂,
    hc.symm.trans (component_labelled g h e ha' h₁ _ rfl rfl)⟩

/-- The value of a diagram on an equality is an equivalence. -/
lemma isEquivalence_app_leEdge {x y : P} (hxy : x ≤ y) (e : x = y) :
    (Edge.mk' (g.app _ (nerve.leEdge hxy).edge)).IsEquivalence := by
  subst e
  have h₁ : (nerve.leEdge hxy).edge = (Edge.id (nerveEquiv.symm x)).edge :=
    (nerve.edge_eq_leEdge (Edge.id (nerveEquiv.symm x)) rfl rfl).choose_spec.symm
  have h₂ (v : (nerve P) _⦋0⦌) : (Edge.mk' (g.app _ (Edge.id v).edge)).IsEquivalence :=
    (Edge.isEquivalence_mk'_edge_iff ((Edge.id v).map g)).2 ((Edge.isEquivalence_id _).map g)
  rw [h₁]
  exact h₂ _

/-- The components of a map in a labelled family which preserves the labels are equivalences. -/
lemma isEquivalence_component_labelled (e : K _⦋1⦌)
    (hl : ∀ a, IsValid (b.app _ (K.δ 0 e)) a → edgeAct (b.app _ e) a ≠ 0 →
      w (K.δ 1 e) (edgeAct (b.app _ e) a) = w (K.δ 0 e) a) {a : ℕ}
    (h' : edgeAct ((proj C).app _ ((labelled g h).app _ e)) a ≠ 0) :
    (Edge.mk' (component ((labelled g h).app _ e) a h')).IsEquivalence := by
  obtain ⟨a', hxy, ha', h₁, -, hc⟩ := exists_component_labelled_eq g h e h'
  exact hc ▸ isEquivalence_app_leEdge g hxy (hl a' ha' h₁)

/-- A map in a labelled family lies in the class of maps of tuples defined by `E` if it lies over an
isomorphism and the diagram takes values in `E`. -/
lemma labelled_app_mem_edges {E : Set (C _⦋1⦌)} (e : K _⦋1⦌)
    (he : (Edge.mk' (b.app _ e)).IsEquivalence)
    (hE : ∀ {x y : P} (hxy : x ≤ y), g.app _ (nerve.leEdge hxy).edge ∈ E) :
    (labelled g h).app _ e ∈ edges E := by
  refine ⟨?_, fun a h' ↦ ?_⟩
  · rw [proj_app_labelled_app]
    exact he
  · obtain ⟨a', hxy, -, -, -, hc⟩ := exists_component_labelled_eq g h e h'
    exact hc ▸ hE hxy

end SSet.tuple
