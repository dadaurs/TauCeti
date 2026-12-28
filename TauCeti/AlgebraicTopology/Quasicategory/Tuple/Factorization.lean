/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.GeometricSetup

/-!
# Factorizations of maps of tuples

Let `m : x ⟶ z` be a map of finite tuples of objects of `C`, with components `m_a`. If for every
component a factorization `m_a = p_a ∘ q_a` is given, then `m` is a composite `p ∘ q`, where `p`
lies over an identity and has the components `p_a`, and `q` has the components `q_a`
(`SSet.tuple.exists_compStruct_of_component`). In particular, if every edge in `E` is an edge in `I`
followed by an edge in `P`, the same is true for the classes of maps of tuples defined by `E`, `I`
and `P` (`SSet.tuple.exists_factorization_edges`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 3.3.2 and
  Proposition 3.3.3.
-/

public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet.tuple

open finPointedOp

variable {C : SSet.{u}}

/-- A map over an isomorphism of finite pointed sets sends no element other than the basepoint to
the basepoint. -/
lemma edgeAct_ne_zero_of_isEquivalence {x y : finPointedOp.{u} _⦋0⦌} {f : finPointedOp.Edge x y}
    (hf : f.IsEquivalence) {a : ℕ} (ha : IsValid y a) (ha₀ : a ≠ 0) : edgeAct f.edge a ≠ 0 := by
  intro h
  refine ha₀ ?_
  rw [← ha, ← Edge.id_edge, ← edgeAct_edgeAct hf.invStruct.invHomId, h, edgeAct_zero]

/-- An element which is not sent to the basepoint is an element of the pointed set. -/
lemma isValid_of_edgeAct_ne_zero (e : finPointedOp.{u} _⦋1⦌) {a : ℕ} (h : edgeAct e a ≠ 0) :
    IsValid (finPointedOp.δ 0 e) a := by
  have key : edgeAct (finPointedOp.σ 0 (finPointedOp.δ 0 e)) a =
      TauCeti.FinPointed.Hom.act (𝟙 (e.obj 1).unop) a :=
    congrArg (fun f : e.obj 1 ⟶ e.obj 1 ↦ f.unop.act a) (e.map_id 1)
  refine key.trans (TauCeti.FinPointed.act_id_of_lt ?_)
  by_contra ha
  exact h (dite_eq_right ha)

section

variable (u : finPointedOp.{u} _⦋1⦌)

private lemma act_σ_one {i j i' j' : Fin 3} (h : i ≤ j) (h' : i' ≤ j')
    (hi : (SimplexCategory.σ (1 : Fin 2)).toOrderHom i = (SimplexCategory.σ 1).toOrderHom i')
    (hj : (SimplexCategory.σ (1 : Fin 2)).toOrderHom j = (SimplexCategory.σ 1).toOrderHom j')
    (a : ℕ) :
    act (n := op ⦋2⦌) (finPointedOp.σ 1 u) h a = act (n := op ⦋2⦌) (finPointedOp.σ 1 u) h' a :=
  act_congr u ((SimplexCategory.σ (1 : Fin 2)).toOrderHom.monotone h)
    ((SimplexCategory.σ (1 : Fin 2)).toOrderHom.monotone h') hi hj a

private lemma σ_one_eq {l : Fin 3} (hl : 1 ≤ l) :
    (SimplexCategory.σ (1 : Fin 2)).toOrderHom l =
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom (Fin.last 2) := by
  fin_cases l
  · exact absurd hl (by decide)
  · rfl
  · rfl

/-- A choice of elements over a simplex of `Δ[2]` which hits the vertex `1` extends uniquely to a
family over `Δ[2]` which is constant on the edge from `1` to `2`. -/
private lemma existsUnique_isSection_σ_one
    (hu : ∀ a, IsValid (finPointedOp.δ 0 u) a → a ≠ 0 → edgeAct u a ≠ 0) {m : SimplexCategory}
    (θ : m ⟶ ⦋2⦌) (hθ : ∃ k, θ.toOrderHom k = 1) {x : Fin (m.len + 1) → ℕ}
    (hx : IsSection (finPointedOp.map θ.op (finPointedOp.σ 1 u)) x) :
    ∃! y : Fin 3 → ℕ, IsSection (n := op ⦋2⦌) (finPointedOp.σ 1 u) y ∧ y ∘ θ.toOrderHom = x := by
  have hl : 1 ≤ θ.toOrderHom (Fin.last _) := by
    obtain ⟨k, hk⟩ := hθ
    exact hk ▸ θ.toOrderHom.monotone (Fin.le_last k)
  have ha := hx (le_refl (Fin.last _))
  have hx' : descend (finPointedOp.σ 1 u) (x (Fin.last _)) ∘ θ.toOrderHom = x := funext fun j ↦
    (act_σ_one u _ (θ.toOrderHom.monotone (Fin.le_last j)) rfl (σ_one_eq hl).symm _).trans
      (hx (Fin.le_last j)).1
  refine ⟨_, ⟨isSection_descend _ (hu _ ?_ ha.2), hx'⟩, ?_⟩
  · refine .trans ?_ ha.1
    exact act_congr u (le_refl 1)
      ((SimplexCategory.σ (1 : Fin 2)).toOrderHom.monotone (le_refl (θ.toOrderHom (Fin.last _))))
      (σ_one_eq hl).symm (σ_one_eq hl).symm _
  · rintro y ⟨hy, rfl⟩
    refine (hy.descend_last _).symm.trans (congrArg (descend (finPointedOp.σ 1 u)) ?_)
    refine (hy (le_refl (Fin.last 2))).1.symm.trans (.trans ?_ (hy (Fin.le_last _)).1)
    exact act_σ_one u _ _ (σ_one_eq hl).symm rfl _

end

/-- The map from `Δ[2]` to the elements of a family over `Δ[2]` given by a choice of elements. -/
private abbrev sectionMap (T : finPointedOp.{u} _⦋2⦌) {y : Fin 3 → ℕ}
    (hy : IsSection (n := op ⦋2⦌) T y) : Δ[2] ⟶ elements (yonedaEquiv.symm T) :=
  elements.ofSection _ (n := op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 _)) y hy

private lemma sectionMap_app (T : finPointedOp.{u} _⦋2⦌) {y : Fin 3 → ℕ}
    (hy : IsSection (n := op ⦋2⦌) T y) {n : SimplexCategoryᵒᵖ} (p : (Δ[2] : SSet.{u}).obj n) :
    ((sectionMap T hy).app n p).val = (p, y ∘ (stdSimplex.objEquiv p).toOrderHom) := by
  refine (elements.ofSection_app _ (n := op ⦋2⦌) _ y hy p).trans ?_
  exact Prod.ext (ConcreteCategory.congr_hom
    (NatTrans.congr_app (yonedaEquiv_symm_stdSimplex_id ⦋2⦌) n) p) rfl

private lemma preimage_ι_comp_eq {m : (tuple C) _⦋1⦌}
    {g : (Subcomplex.range (stdSimplex.δ.{u} (1 : Fin 3)) : SSet) ⟶ tuple C}
    (hg : Subcomplex.toRange (stdSimplex.δ 1) ≫ g = yonedaEquiv.symm m)
    {T : finPointedOp.{u} _⦋2⦌} (hA : Subcomplex.ι _ ≫ yonedaEquiv.symm T = g ≫ proj C)
    (hT : finPointedOp.δ 1 T = (proj C).app _ m) {y : Fin 3 → ℕ}
    (hy : IsSection (n := op ⦋2⦌) T y) (h : edgeAct ((proj C).app _ m) (y 2) ≠ 0) {s : C _⦋2⦌}
    (hs : C.δ 1 s = component m (y 2) h) :
    (((Subcomplex.range (stdSimplex.δ 1)).preimage (elements.π (yonedaEquiv.symm T))).preimage
        (sectionMap T hy)).ι ≫ yonedaEquiv.symm s =
      ((Subcomplex.range (stdSimplex.δ 1)).preimage (elements.π (yonedaEquiv.symm T))).fromPreimage
        (sectionMap T hy) ≫ evalOn g hA := by
  ext n ⟨p, hp⟩
  obtain ⟨p', hp'⟩ := hp
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective p'
  obtain rfl : (stdSimplex.δ 1).app n (stdSimplex.objEquiv.symm φ) = p :=
    hp'.trans (congrArg Prod.fst (sectionMap_app T hy p))
  have hgp : g.app n ⟨(stdSimplex.δ 1).app n (stdSimplex.objEquiv.symm φ), ⟨_, rfl⟩⟩ =
      (tuple C).map φ.op m :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg n) (stdSimplex.objEquiv.symm φ)
  have h₁ : IsSection ((proj C).app _ m) (y ∘ (SimplexCategory.δ 1).toOrderHom) := by
    have h := hy.map (SimplexCategory.δ 1).op
    rwa [show finPointedOp.map (SimplexCategory.δ 1).op T = _ from hT] at h
  have h₂ : IsSection ((proj C).app _ ((tuple C).map φ.op m))
      ((y ∘ (SimplexCategory.δ 1).toOrderHom) ∘ φ.toOrderHom) := by
    rw [NatTrans.naturality_apply]
    exact h₁.map φ.op
  have h₃ : ev m _ h₁ = component m (y 2) h := by
    unfold component value
    congr 1
    exact (h₁.descend_last _).symm
  have h₄ : (yonedaEquiv.symm s).app n ((stdSimplex.δ 1).app n (stdSimplex.objEquiv.symm φ)) =
      C.map φ.op (C.δ 1 s) := by
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    rfl
  refine h₄.trans ?_
  rw [hs, ← h₃]
  refine (ev_map φ.op m _ h₁ h₂).symm.trans ?_
  exact ev_congr hgp.symm h₂

/-- The `2`-simplex of tuples with a given face opposite to `1`, a given value at every element of
the last pointed set, and constant pointed sets on the edge from `1` to `2`. -/
private theorem exists_twoSimplex {x z : (tuple C) _⦋0⦌} (m : (tuple C).Edge x z)
    (hm : (m.map (proj C)).IsEquivalence)
    (S : ∀ a, edgeAct ((proj C).app _ m.edge) a ≠ 0 → C _⦋2⦌)
    (hS : ∀ a h, C.δ 1 (S a h) = component m.edge a h) :
    ∃ τ : (tuple C) _⦋2⦌, (proj C).app _ τ = finPointedOp.σ 1 ((proj C).app _ m.edge) ∧
      (tuple C).δ 1 τ = m.edge ∧ ∀ a h H, value τ a H = S a h := by
  let v : finPointedOp.{u} _⦋1⦌ := (proj C).app _ m.edge
  have hv : ∀ a, IsValid (finPointedOp.δ 0 v) a → a ≠ 0 → edgeAct v a ≠ 0 := fun a ha ↦
    edgeAct_ne_zero_of_isEquivalence hm (by rwa [← (m.map (proj C)).tgt_eq])
  let T : finPointedOp.{u} _⦋2⦌ := finPointedOp.σ 1 v
  let A : (Δ[2] : SSet.{u}).Subcomplex := Subcomplex.range (stdSimplex.δ 1)
  let g : (A : SSet) ⟶ tuple C :=
    inv (Subcomplex.toRange (stdSimplex.δ 1)) ≫ yonedaEquiv.symm m.edge
  have hg : Subcomplex.toRange (stdSimplex.δ 1) ≫ g = yonedaEquiv.symm m.edge :=
    IsIso.hom_inv_id_assoc _ _
  have hA : A.ι ≫ yonedaEquiv.symm T = g ≫ proj C := by
    rw [← cancel_epi (Subcomplex.toRange (stdSimplex.δ 1)), ← Category.assoc, ← Category.assoc, hg]
    refine (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans ?_
    rw [yonedaEquiv_symm_comp]
    exact congrArg yonedaEquiv.symm (δ_comp_σ_self_apply 1 v)
  let ι := {y : Fin 3 → ℕ // IsSection (n := op ⦋2⦌) T y}
  have hι (y : ι) : edgeAct v (y.val 2) ≠ 0 := by
    have := y.property (Fin.zero_le 2)
    exact fun h ↦ this.2 (this.1.symm.trans h)
  obtain ⟨F, hF, hFg, hFt⟩ := exists_extension_of_existsUnique g hA (fun _ : ι ↦ Δ[2])
    (fun y ↦ sectionMap T y.property)
    (fun n w hw ↦ by
      obtain ⟨⟨s, w⟩, hs⟩ := w
      obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
      have hθ : ∃ k, θ.toOrderHom k = 1 := by
        by_contra! H
        obtain ⟨φ, hφ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ 1 H
        exact hw ⟨stdSimplex.objEquiv.symm φ, congrArg stdSimplex.objEquiv.symm hφ.symm⟩
      obtain ⟨y, ⟨hy, hyx⟩, huniq⟩ := existsUnique_isSection_σ_one v hv θ hθ hs
      refine ⟨⟨⟨y, hy⟩, stdSimplex.objEquiv.symm θ⟩, Subtype.ext ((sectionMap_app T _ _).trans
        (Prod.ext rfl hyx)), ?_⟩
      rintro ⟨⟨y', hy'⟩, p⟩ hp
      have hp' := (sectionMap_app T _ _).symm.trans (congrArg Subtype.val hp)
      obtain rfl : p = stdSimplex.objEquiv.symm θ := congrArg Prod.fst hp'
      obtain rfl : y' = y := huniq y' ⟨hy', congrArg Prod.snd hp'⟩
      rfl)
    (fun y ↦ yonedaEquiv.symm (S (y.val 2) (hι y))) (fun y ↦
      preimage_ι_comp_eq hg hA (δ_comp_σ_self_apply 1 v) y.property (hι y) (hS _ _))
  let τ : (tuple C) _⦋2⦌ := yonedaEquiv F
  have hτ : (proj C).app _ τ = T := by
    rw [← yonedaEquiv_comp, hF, Equiv.apply_symm_apply]
  have hτ₁ : (tuple C).δ 1 τ = m.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← hg, ← hFg]
    rfl
  refine ⟨τ, hτ, hτ₁, fun a h H ↦ ?_⟩
  have hs : IsSection (n := op ⦋2⦌) T (descend T a) := isSection_descend _ (hτ ▸ H)
  have ha : descend T a 2 = a := by
      refine .trans ?_ (isValid_of_edgeAct_ne_zero v h)
      exact act_congr v (le_refl 1) (le_refl 1) rfl rfl a
  have h₁ := congrArg yonedaEquiv (hFt ⟨_, hs⟩)
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp] at h₁
  have h₂ := evalOver_app_eq_value F hF (yonedaEquiv (sectionMap T hs)) (n := 2)
  have e := sectionMap_app T hs (stdSimplex.objEquiv.symm (𝟙 _))
  have e₁ : F.app _ (yonedaEquiv (sectionMap T hs)).val.fst = τ :=
    congrArg (fun x ↦ F.app _ x.1) e
  have e₂ : (yonedaEquiv (sectionMap T hs)).val.snd (Fin.last 2) = a :=
    (congrArg (fun x ↦ x.2 (Fin.last 2)) e).trans ha
  rw [e₁, e₂] at h₂
  refine (h₂ H).symm.trans (h₁.trans ?_)
  congr 1

/-- **Factorizations of maps of tuples.** Let `m` be a map of tuples over an isomorphism of finite
pointed sets. Factorizations of its components give a factorization of `m`, whose second factor lies
over an identity. -/
theorem exists_compStruct_of_component {x z : (tuple C) _⦋0⦌} (m : (tuple C).Edge x z)
    (hm : (m.map (proj C)).IsEquivalence)
    (S : ∀ a, edgeAct ((proj C).app _ m.edge) a ≠ 0 → C _⦋2⦌)
    (hS : ∀ a h, C.δ 1 (S a h) = component m.edge a h) :
    ∃ (y : (tuple C) _⦋0⦌) (q : (tuple C).Edge x y) (p : (tuple C).Edge y z),
      Nonempty (Edge.CompStruct q p m) ∧
      (proj C).app _ q.edge = (proj C).app _ m.edge ∧
      (proj C).app _ p.edge = finPointedOp.σ 0 ((proj C).app _ z) ∧
      (∀ a h, ∃ h', component q.edge a h = C.δ 2 (S a h')) ∧
      ∀ a h, ∃ h', component p.edge a h = C.δ 0 (S a h') := by
  obtain ⟨τ, hτ, hτ₁, hval⟩ := exists_twoSimplex m hm S hS
  let v : finPointedOp.{u} _⦋1⦌ := (proj C).app _ m.edge
  have hq : (proj C).app _ ((tuple C).δ 2 τ) = v := by
    rw [δ_naturality_apply, hτ]
    exact δ_comp_σ_succ_apply 1 v
  have hp : (proj C).app _ ((tuple C).δ 0 τ) = finPointedOp.σ 0 ((proj C).app _ z) := by
    rw [δ_naturality_apply, hτ]
    refine (ConcreteCategory.congr_hom
      (finPointedOp.δ_comp_σ_of_le (i := 0) (j := 0) (Fin.zero_le _)) v).trans ?_
    refine congrArg (finPointedOp.σ 0) ((δ_naturality_apply _ _ _).symm.trans ?_)
    exact congrArg _ m.tgt_eq
  refine ⟨_, .mk ((tuple C).δ 2 τ) ?_ rfl, .mk ((tuple C).δ 0 τ) ?_ ?_, ⟨.mk τ rfl rfl hτ₁⟩, hq, hp,
    fun a h ↦ ?_, fun a h ↦ ?_⟩
  · rw [← m.src_eq, ← hτ₁]
    exact δ_comp_δ_apply (S := tuple C) (i := 1) (j := 1) le_rfl τ
  · exact (δ_comp_δ_apply (S := tuple C) (i := 0) (j := 1) (Fin.zero_le _) τ).symm
  · rw [← m.tgt_eq, ← hτ₁]
    exact (δ_comp_δ_apply (S := tuple C) (i := 0) (j := 0) le_rfl τ).symm
  · have h' : edgeAct v a ≠ 0 := by rwa [← hq]
    refine ⟨h', ?_⟩
    have H : descend ((proj C).app _ τ) a 0 ≠ 0 := by rw [hτ]; exact h'
    rw [← hval a h' H]
    refine (value_map τ (SimplexCategory.δ 2) (a := a) ?_ H h).symm
    refine .trans ?_ (descend_map ((proj C).app _ τ) (SimplexCategory.δ 2) a)
    rw [NatTrans.naturality_apply]
    refine congrArg (descend _) ?_
    rw [hτ]
    exact (isValid_of_edgeAct_ne_zero v h').symm
  · have h' : edgeAct v a ≠ 0 := by
      have hz := isValid_of_edgeAct_ne_zero _ h
      rw [show (proj C).app _ (Edge.mk _ _ _).edge = _ from hp] at hz h
      refine edgeAct_ne_zero_of_isEquivalence hm ?_ fun h₀ ↦ h (by rw [h₀, edgeAct_zero])
      rwa [show finPointedOp.δ 0 (finPointedOp.σ 0 ((proj C).app _ z)) = _ from
        δ_comp_σ_self_apply 0 _] at hz
    refine ⟨h', ?_⟩
    have H : descend ((proj C).app _ τ) a 0 ≠ 0 := by rw [hτ]; exact h'
    rw [← hval a h' H]
    exact (value_map τ (SimplexCategory.δ 0) (by rw [NatTrans.naturality_apply]; rfl) H h).symm

/-- **Factorizations in the classes of maps of tuples.** If every edge in `E` is an edge in `I`
followed by an edge in `P`, the same holds for the maps of tuples with components in `E`, `I` and
`P`. -/
theorem exists_factorization_edges {E I P : Set (C _⦋1⦌)}
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ I ∧ p.edge ∈ P)
    ⦃x z : (tuple C) _⦋0⦌⦄ (m : (tuple C).Edge x z) (hm : m.edge ∈ edges E) :
    ∃ (y : (tuple C) _⦋0⦌) (q : (tuple C).Edge x y) (p : (tuple C).Edge y z),
      Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ edges I ∧ p.edge ∈ edges P := by
  have H (a) (h : edgeAct ((proj C).app _ m.edge) a ≠ 0) : ∃ s : C _⦋2⦌,
      C.δ 1 s = component m.edge a h ∧ C.δ 2 s ∈ I ∧ C.δ 0 s ∈ P := by
    obtain ⟨y, q, p, ⟨t⟩, hq, hp⟩ := hfac (Edge.mk' (component m.edge a h)) (hm.2 a h)
    exact ⟨t.simplex, t.d₁, by rwa [t.d₂], by rwa [t.d₀]⟩
  choose S hS hI hP using H
  obtain ⟨y, q, p, t, hq, hp, hqI, hpP⟩ := exists_compStruct_of_component m
    ((Edge.isEquivalence_mk'_edge_iff (m.map (proj C))).1 hm.1) S hS
  refine ⟨y, q, p, t, ⟨?_, fun a h ↦ ?_⟩, ⟨?_, fun a h ↦ ?_⟩⟩
  · rw [hq]
    exact hm.1
  · obtain ⟨h', e⟩ := hqI a h
    exact e ▸ hI a h'
  · rw [hp, ← Edge.id_edge]
    exact (Edge.isEquivalence_mk'_edge_iff _).2 (Edge.isEquivalence_id _)
  · obtain ⟨h', e⟩ := hpP a h
    exact e ▸ hP a h'

end SSet.tuple
