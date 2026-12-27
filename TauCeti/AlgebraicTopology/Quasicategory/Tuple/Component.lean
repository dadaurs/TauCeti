/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Section
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup

/-!
# Components of maps of tuples

A map of tuples from `(X_i)` to `(Y_j)` over the pointed map `α` has a component
`X_{α(j)} ⟶ Y_j` for every `j` with `α(j) ≠ 0` (`SSet.tuple.component`). For a class `E` of edges
of `C`, let `SSet.tuple.edges E` be the class of maps of tuples which lie over an isomorphism of
finite pointed sets and have all their components in `E`. If `E` contains the equivalences, is
closed under composition or has right cancellation, the same holds for `SSet.tuple.edges E`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 2.3.2.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

namespace finPointedOp

/-- The element chosen at the last vertex only matters after the action of the identity. -/
lemma descend_map {n m : ℕ} (T : finPointedOp.{u} _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : ℕ) :
    descend (finPointedOp.map θ.op T)
      (act (n := op ⦋n⦌) T (Fin.le_last (θ.toOrderHom (Fin.last m))) a) =
    descend T a ∘ θ.toOrderHom :=
  funext fun j ↦ act_act (n := op ⦋n⦌) T (θ.toOrderHom.monotone (Fin.le_last j)) _ a

lemma descend_one_zero (u : finPointedOp.{u} _⦋1⦌) (a : ℕ) : descend u a 0 = edgeAct u a := rfl

variable {x y : finPointedOp.{u} _⦋0⦌}

@[simp]
lemma edgeAct_edgeAct_id (f : finPointedOp.Edge x y) (a : ℕ) :
    edgeAct f.edge (edgeAct (Edge.id y).edge a) = edgeAct f.edge a :=
  edgeAct_edgeAct (.compId f) a

@[simp]
lemma edgeAct_id_edgeAct (f : finPointedOp.Edge x y) (a : ℕ) :
    edgeAct (Edge.id x).edge (edgeAct f.edge a) = edgeAct f.edge a :=
  edgeAct_edgeAct (.idComp f) a

end finPointedOp

namespace tuple

open finPointedOp

variable {C K : SSet.{u}}

/-- The value of a simplex of tuples on the compatible family of elements determined by an element
`a` over the last vertex. -/
def value {n : ℕ} (t : (tuple C) _⦋n⦌) (a : ℕ) (h : descend ((proj C).app _ t) a 0 ≠ 0) : C _⦋n⦌ :=
  ev t _ (isSection_descend _ h)

lemma value_congr {n : ℕ} {t t' : (tuple C) _⦋n⦌} (ht : t = t') {a a' : ℕ}
    (ha : descend ((proj C).app _ t) a = descend ((proj C).app _ t') a')
    (h : descend ((proj C).app _ t) a 0 ≠ 0) :
    value t a h = value t' a' (by rwa [← ha]) := by
  subst ht
  unfold value
  congr 1

lemma value_map {n m : ℕ} (t : (tuple C) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) {a b : ℕ}
    (hb : descend ((proj C).app _ ((tuple C).map θ.op t)) b =
      descend ((proj C).app _ t) a ∘ θ.toOrderHom)
    (h : descend ((proj C).app _ t) a 0 ≠ 0)
    (h' : descend ((proj C).app _ ((tuple C).map θ.op t)) b 0 ≠ 0) :
    C.map θ.op (value t a h) = value ((tuple C).map θ.op t) b h' := by
  refine (ev_map θ.op t _ (isSection_descend _ h) (hb ▸ isSection_descend _ h')).symm.trans ?_
  unfold value
  congr 1
  exact hb.symm

/-- The component of a map of tuples at an element `a` of the target which is not sent to the
basepoint. -/
def component (e : (tuple C) _⦋1⦌) (a : ℕ) (h : edgeAct ((proj C).app _ e) a ≠ 0) : C _⦋1⦌ :=
  value e a h

lemma component_congr {e e' : (tuple C) _⦋1⦌} (he : e = e') {a a' : ℕ} (ha : a = a')
    (h : edgeAct ((proj C).app _ e) a ≠ 0) :
    component e a h = component e' a' (by rwa [← he, ← ha]) := by
  subst he ha
  rfl

/-- The component at `a` only depends on the class of `a` in the pointed set. -/
lemma component_edgeAct_id {x y : (tuple C) _⦋0⦌} (f : (tuple C).Edge x y) (a : ℕ)
    (h : edgeAct ((proj C).app _ f.edge) (edgeAct ((proj C).app _ (Edge.id y).edge) a) ≠ 0)
    (h' : edgeAct ((proj C).app _ f.edge) a ≠ 0) :
    component f.edge _ h = component f.edge a h' := by
  have e : edgeAct ((proj C).app _ (Edge.id y).edge) a =
      act (n := op ⦋1⦌) ((proj C).app _ f.edge) (le_refl 1) a := by
    rw [act_eq_edgeAct]
    congr 1
    rw [Edge.id_edge, ← NatTrans.naturality_apply, SimplicialObject.σ]
    conv_lhs => rw [← f.tgt_eq]
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    refine congrArg _ <| ConcreteCategory.congr_hom
      (congrArg (fun θ ↦ (tuple C).map (Quiver.Hom.op θ)) ?_) _
    ext i
    fin_cases i <;> rfl
  refine value_congr rfl ?_ h
  rw [e]
  exact funext fun j ↦ act_act (n := op ⦋1⦌) _ (Fin.le_last j) (le_refl 1) a

/-- The faces of the value of a `2`-simplex of tuples are the components of its faces. -/
lemma exists_component_δ (t : (tuple C) _⦋2⦌) (a : ℕ)
    (h : edgeAct ((proj C).app _ ((tuple C).δ 1 t)) a ≠ 0) :
    ∃ (s : C _⦋2⦌) (h₀ : edgeAct ((proj C).app _ ((tuple C).δ 0 t)) a ≠ 0)
      (h₂ : edgeAct ((proj C).app _ ((tuple C).δ 2 t))
        (edgeAct ((proj C).app _ ((tuple C).δ 0 t)) a) ≠ 0),
      C.δ 2 s = component _ _ h₂ ∧ C.δ 0 s = component _ _ h₀ ∧ C.δ 1 s = component _ _ h := by
  have e := edgeAct_δ ((proj C).app _ t) a
  rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply] at e
  have h₂ := h
  rw [← e] at h₂
  have h₀ : edgeAct ((proj C).app _ ((tuple C).δ 0 t)) a ≠ 0 := fun h' ↦ by simp [h'] at h₂
  have H : descend ((proj C).app _ t) a 0 ≠ 0 := by
    rw [δ_naturality_apply] at h
    exact h
  refine ⟨value t a H, h₀, h₂, ?_, ?_, ?_⟩
  · exact value_map t (SimplexCategory.δ 2) (by
      rw [NatTrans.naturality_apply, δ_naturality_apply]
      exact descend_map ((proj C).app _ t) (SimplexCategory.δ 2) a) H h₂
  · exact value_map t (SimplexCategory.δ 0) (by rw [NatTrans.naturality_apply]; rfl) H h₀
  · exact value_map t (SimplexCategory.δ 1) (by rw [NatTrans.naturality_apply]; rfl) H h

/-- An element of the pointed set at a vertex. -/
abbrev IsValid (k : finPointedOp.{u} _⦋0⦌) (a : ℕ) : Prop := edgeAct (finPointedOp.σ 0 k) a = a

lemma isValid_edgeAct (e : finPointedOp.{u} _⦋1⦌) (a : ℕ) :
    IsValid (finPointedOp.δ 1 e) (edgeAct e a) := by
  have := edgeAct_id_edgeAct (Edge.mk' e) a
  rwa [Edge.id_edge, Edge.mk'_edge] at this

/-- The value of the map from the elements of a family is the value of the corresponding simplex of
tuples at the last element. -/
lemma evalOver_app_eq_value {b : K ⟶ finPointedOp.{u}} (g : K ⟶ tuple C) (h : g ≫ proj C = b)
    {n : ℕ} (s : (elements b) _⦋n⦌)
    (hs : descend ((proj C).app _ (g.app _ s.val.fst)) (s.val.snd (Fin.last n)) 0 ≠ 0) :
    (evalOver g h).app _ s = value (g.app _ s.val.fst) (s.val.snd (Fin.last n)) hs := by
  subst h
  have H : IsSection ((proj C).app _ (g.app _ s.val.fst)) s.val.snd := s.property
  refine (evalOver_app g rfl s H).trans ?_
  unfold value
  congr 1
  exact (IsSection.descend_last _ H).symm

lemma evalOver_app_edge {b : K ⟶ finPointedOp.{u}} (g : K ⟶ tuple C) (h : g ≫ proj C = b)
    (e : (elements b) _⦋1⦌) {k : (tuple C) _⦋1⦌} {a : ℕ} (hk : g.app _ e.val.fst = k)
    (ha : elements.num ((elements b).δ 0 e) = a) (hs : edgeAct ((proj C).app _ k) a ≠ 0) :
    (evalOver g h).app _ e = component k a hs := by
  subst hk ha
  exact evalOver_app_eq_value g h e hs

/-- A composition of maps of tuples gives compositions of their components. -/
lemma exists_component_of_compStruct {x y z : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y}
    {g : (tuple C).Edge y z} {k : (tuple C).Edge x z} (t : Edge.CompStruct f g k) (a : ℕ)
    (h : edgeAct ((proj C).app _ k.edge) a ≠ 0) :
    ∃ (s : C _⦋2⦌) (h₀ : edgeAct ((proj C).app _ g.edge) a ≠ 0)
      (h₂ : edgeAct ((proj C).app _ f.edge) (edgeAct ((proj C).app _ g.edge) a) ≠ 0),
      C.δ 2 s = component _ _ h₂ ∧ C.δ 0 s = component _ _ h₀ ∧ C.δ 1 s = component _ _ h := by
  have H := exists_component_δ t.simplex a (by rwa [t.d₁])
  simpa only [t.d₀, t.d₁, t.d₂] using H

variable (E : Set (C _⦋1⦌))

/-- The maps of tuples over isomorphisms of finite pointed sets whose components lie in `E`. -/
def edges : Set ((tuple C) _⦋1⦌) :=
  {e | (Edge.mk' ((proj C).app _ e)).IsEquivalence ∧ ∀ a h, component e a h ∈ E}

variable {E}

lemma mem_edges_iff {e : (tuple C) _⦋1⦌} : e ∈ edges E ↔
    (Edge.mk' ((proj C).app _ e)).IsEquivalence ∧ ∀ a h, component e a h ∈ E := Iff.rfl

lemma edges_mono {E' : Set (C _⦋1⦌)} (h : E ⊆ E') : edges E ⊆ edges E' :=
  fun _ he ↦ ⟨he.1, fun a ha ↦ h (he.2 a ha)⟩

/-- The class of maps of tuples with components in `E` is closed under composition if `E` is. -/
lemma edges_comp (hE : ∀ {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z},
      Edge.CompStruct f g h → f.edge ∈ E → g.edge ∈ E → h.edge ∈ E)
    {x y z : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y} {g : (tuple C).Edge y z}
    {k : (tuple C).Edge x z} (t : Edge.CompStruct f g k) (hf : f.edge ∈ edges E)
    (hg : g.edge ∈ edges E) : k.edge ∈ edges E := by
  refine ⟨(Edge.isEquivalence_mk'_edge_iff (k.map (proj C))).2 ((t.map (proj C)).isEquivalence₀₂
    ((Edge.isEquivalence_mk'_edge_iff (f.map (proj C))).1 hf.1)
    ((Edge.isEquivalence_mk'_edge_iff (g.map (proj C))).1 hg.1)), fun a h ↦ ?_⟩
  obtain ⟨s, h₀, h₂, hs₂, hs₀, hs₁⟩ := exists_component_of_compStruct t a h
  obtain ⟨_, _, _, f', g', k', t', rfl⟩ := Edge.CompStruct.exists_of_simplex s
  rw [t'.d₂] at hs₂
  rw [t'.d₀] at hs₀
  rw [t'.d₁] at hs₁
  exact hs₁ ▸ hE t' (hs₂ ▸ hf.2 _ _) (hs₀ ▸ hg.2 _ _)

/-- An isomorphism of finite pointed sets is surjective away from the basepoint. -/
lemma exists_edgeAct_eq {x y : finPointedOp.{u} _⦋0⦌} {f : finPointedOp.Edge x y}
    (hf : f.IsEquivalence) (a : ℕ) :
    ∃ b, edgeAct f.edge b = edgeAct (Edge.id x).edge a :=
  ⟨_, edgeAct_edgeAct hf.invStruct.homInvId a⟩

/-- Right cancellation for `E` implies right cancellation for the maps of tuples with components
in `E`. -/
lemma edges_cancel (hE : ∀ {x y z : C _⦋0⦌} {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z},
      Edge.CompStruct f g h → g.edge ∈ E → h.edge ∈ E → f.edge ∈ E)
    {x y z : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y} {g : (tuple C).Edge y z}
    {k : (tuple C).Edge x z} (t : Edge.CompStruct f g k) (hg : g.edge ∈ edges E)
    (hk : k.edge ∈ edges E) : f.edge ∈ edges E := by
  have hg' := (Edge.isEquivalence_mk'_edge_iff (g.map (proj C))).1 hg.1
  refine ⟨(Edge.isEquivalence_mk'_edge_iff (f.map (proj C))).2 ((t.map (proj C)).isEquivalence₀₁
    hg' ((Edge.isEquivalence_mk'_edge_iff (k.map (proj C))).1 hk.1)), fun b hb ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_edgeAct_eq hg' b
  have e : edgeAct ((proj C).app _ g.edge) a = edgeAct ((proj C).app _ (Edge.id y).edge) b := by
    refine ha.trans (congrArg (edgeAct · b) ?_)
    rw [Edge.id_edge, Edge.id_edge, σ_naturality_apply]
  have hf' : edgeAct ((proj C).app _ f.edge) (edgeAct ((proj C).app _ (Edge.id y).edge) b) =
      edgeAct ((proj C).app _ f.edge) b :=
    edgeAct_edgeAct ((Edge.CompStruct.compId f).map (proj C)) b
  have hka : edgeAct ((proj C).app _ k.edge) a ≠ 0 := by
    have := edgeAct_edgeAct (t.map (proj C)) a
    refine fun h0 ↦ hb ?_
    rw [← hf', ← e]
    exact this.trans h0
  obtain ⟨s, h₀, h₂, hs₂, hs₀, hs₁⟩ := exists_component_of_compStruct t a hka
  obtain ⟨_, _, _, f', g', k', t', rfl⟩ := Edge.CompStruct.exists_of_simplex s
  rw [t'.d₂] at hs₂
  rw [t'.d₀] at hs₀
  rw [t'.d₁] at hs₁
  have := hE t' (hs₀ ▸ hg.2 _ _) (hs₁ ▸ hk.2 _ _)
  rwa [hs₂, component_congr rfl e, component_edgeAct_id f b _ hb] at this

/-- Two `2`-simplices exhibiting a left and a right inverse of an edge. -/
private lemma isEquivalence_of_simplices {u : C _⦋1⦌} {s t : C _⦋2⦌} {v w : C _⦋0⦌}
    (h₂ : C.δ 2 s = u) (h₁ : C.δ 1 s = C.σ 0 v) (h : C.δ 2 t = C.δ 0 s) (k₀ : C.δ 0 t = u)
    (k₁ : C.δ 1 t = C.σ 0 w) : (Edge.mk' u).IsEquivalence := by
  have hv : v = C.δ 1 u :=
    (δ_comp_σ_succ_apply 0 v).symm.trans ((congrArg (C.δ 1) h₁).symm.trans
      ((δ_comp_δ_self_apply (i := 1) s).trans (congrArg (C.δ 1) h₂)))
  have hv' : C.δ 0 (C.δ 0 s) = v :=
    (δ_comp_δ_self_apply (i := 0) s).trans
      ((congrArg (C.δ 0) h₁).trans (δ_comp_σ_self_apply 0 v))
  have hw : w = C.δ 0 u :=
    (δ_comp_σ_self_apply 0 w).symm.trans ((congrArg (C.δ 0) k₁).symm.trans
      ((δ_comp_δ_self_apply (i := 0) t).symm.trans (congrArg (C.δ 0) k₀)))
  have hw' : C.δ 1 (C.δ 0 s) = C.δ 0 u :=
    (δ_comp_δ_apply (i := 0) (j := 1) (by decide) s).symm.trans (congrArg (C.δ 0) h₂)
  subst hv hw
  let I : (Edge.mk' u).InvStruct :=
    { inv := Edge.mk (C.δ 0 s) hw' hv'
      homInvId := Edge.CompStruct.mk s h₂ rfl h₁
      invHomId := Edge.CompStruct.mk t h k₀ k₁ }
  exact I.isEquivalence

lemma exists_component_id_eq (x : (tuple C) _⦋0⦌) (a : ℕ)
    (h : edgeAct ((proj C).app _ (Edge.id x).edge) a ≠ 0) :
    ∃ v, component (Edge.id x).edge a h = C.σ 0 v := by
  have hx : descend ((proj C).app _ x) a 0 ≠ 0 := by
    rw [Edge.id_edge, σ_naturality_apply] at h
    exact h
  refine ⟨value x a hx, ?_⟩
  refine .trans ?_ (value_map x (SimplexCategory.σ 0) (b := a)
    (by rw [NatTrans.naturality_apply]; rfl) hx (by rwa [Edge.id_edge] at h)).symm
  exact component_congr (Edge.id_edge x) rfl h

/-- The components of an equivalence of tuples are equivalences. -/
lemma isEquivalence_component {x y : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y}
    (hf : f.IsEquivalence) (b : ℕ) (hb : edgeAct ((proj C).app _ f.edge) b ≠ 0) :
    (Edge.mk' (component f.edge b hb)).IsEquivalence := by
  have I := hf.invStruct
  have e₁ : edgeAct ((proj C).app _ (Edge.id x).edge) (edgeAct ((proj C).app _ f.edge) b) =
      edgeAct ((proj C).app _ f.edge) b :=
    edgeAct_edgeAct ((Edge.CompStruct.idComp f).map (proj C)) b
  have e₂ : edgeAct ((proj C).app _ f.edge) (edgeAct ((proj C).app _ (Edge.id y).edge) b) =
      edgeAct ((proj C).app _ f.edge) b :=
    edgeAct_edgeAct ((Edge.CompStruct.compId f).map (proj C)) b
  have e₃ : edgeAct ((proj C).app _ I.inv.edge) (edgeAct ((proj C).app _ f.edge) b) =
      edgeAct ((proj C).app _ (Edge.id y).edge) b :=
    edgeAct_edgeAct (I.invHomId.map (proj C)) b
  have hy : edgeAct ((proj C).app _ (Edge.id y).edge) b ≠ 0 := fun h ↦ hb (by
    rw [← e₂, h, edgeAct_zero])
  obtain ⟨s, h₀, h₂, hs₂, hs₀, hs₁⟩ := exists_component_of_compStruct I.homInvId
    (edgeAct ((proj C).app _ f.edge) b) (by rwa [e₁])
  obtain ⟨t, k₀, k₂, ht₂, ht₀, ht₁⟩ := exists_component_of_compStruct I.invHomId b hy
  obtain ⟨v, hv⟩ := exists_component_id_eq x _ (by rwa [e₁])
  obtain ⟨w, hw⟩ := exists_component_id_eq y b hy
  refine isEquivalence_of_simplices (hs₂.trans ?_) (hs₁.trans hv) (ht₂.trans hs₀.symm) ht₀
    (ht₁.trans hw)
  exact (component_congr rfl e₃ _).trans (component_edgeAct_id f b _ _)

/-- The equivalences of tuples have their components in any class containing the equivalences. -/
lemma mem_edges_of_isEquivalence
    (hE : ∀ {x y : C _⦋0⦌} (e : C.Edge x y), e.IsEquivalence → e.edge ∈ E)
    {x y : (tuple C) _⦋0⦌} {f : (tuple C).Edge x y} (hf : f.IsEquivalence) :
    f.edge ∈ edges E :=
  ⟨(Edge.isEquivalence_mk'_edge_iff (f.map (proj C))).2 (hf.map (proj C)),
    fun a h ↦ hE _ (isEquivalence_component hf a h)⟩

end tuple

end SSet
