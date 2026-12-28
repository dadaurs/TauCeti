/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The ∞-category of finite tuples

If `C` is a quasicategory then so is the simplicial set `tuple C` of finite tuples of objects
of `C`. The elements of a family over `Δ[n]` form a forest: an element at the last vertex
determines all the elements below it. Hence the simplices of `elements b` which do not lie over an
inner horn are the simplices, outside this horn, of the copies of `Δ[n]` given by the compatible
choices of elements over all of `Δ[n]`, and extending a map from the elements over the horn
amounts to filling one inner horn in `C` for each of these.

The extension principle behind this argument is `SSet.Subcomplex.exists_extension_of_existsUnique`.

## References

* J. Lurie, *Higher Algebra*, Proposition 2.4.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

/-- Let `A` be a subcomplex of `X` and `t i : P i ⟶ X` a family of maps such that every simplex
of `X` outside `A` is the image of exactly one simplex of the `P i`. Maps on `A` and on the `P i`
which agree on the preimages of `A` have a common extension to `X`. -/
lemma Subcomplex.exists_extension_of_existsUnique {X C : SSet.{u}} (A : X.Subcomplex)
    {ι : Type*} (P : ι → SSet.{u}) (t : ∀ i, P i ⟶ X)
    (h : ∀ ⦃n : SimplexCategoryᵒᵖ⦄ (x : X.obj n), x ∉ A.obj n →
      ∃! p : Σ i, (P i).obj n, (t p.fst).app n p.snd = x)
    (f : (A : SSet) ⟶ C) (g : ∀ i, P i ⟶ C)
    (hfg : ∀ (i : ι) ⦃n : SimplexCategoryᵒᵖ⦄ (p : (P i).obj n) (hp : (t i).app n p ∈ A.obj n),
      (g i).app n p = f.app n ⟨_, hp⟩) :
    ∃ F : X ⟶ C, A.ι ≫ F = f ∧ ∀ i, t i ≫ F = g i := by
  classical
  let F (n : SimplexCategoryᵒᵖ) (x : X.obj n) : C.obj n :=
    if hx : x ∈ A.obj n then f.app n ⟨x, hx⟩ else
      (g (h x hx).choose.fst).app n (h x hx).choose.snd
  have hA {n : SimplexCategoryᵒᵖ} (x : X.obj n) (hx : x ∈ A.obj n) : F n x = f.app n ⟨x, hx⟩ :=
    dite_eq_left hx
  have hP {n : SimplexCategoryᵒᵖ} (i : ι) (p : (P i).obj n) :
      F n ((t i).app n p) = (g i).app n p := by
    by_cases hx : (t i).app n p ∈ A.obj n
    · rw [hA _ hx, hfg i p hx]
    · have e := (h _ hx).unique (h _ hx).choose_spec.left (y₂ := ⟨i, p⟩) rfl
      refine (dite_eq_right hx).trans ?_
      rw [e]
  have hF {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : X.obj n) :
      F m (X.map θ x) = C.map θ (F n x) := by
    by_cases hx : x ∈ A.obj n
    · rw [hA x hx, hA _ (A.map θ hx)]
      exact ConcreteCategory.congr_hom (f.naturality θ) ⟨x, hx⟩
    · obtain ⟨⟨i, p⟩, rfl, -⟩ := h x hx
      have e : X.map θ ((t i).app n p) = (t i).app m ((P i).map θ p) :=
        (ConcreteCategory.congr_hom ((t i).naturality θ) p).symm
      rw [hP, e, hP]
      exact ConcreteCategory.congr_hom ((g i).naturality θ) p
  refine ⟨{ app n := ↾F n, naturality n m θ := by ext x; exact hF θ x }, ?_, fun i ↦ ?_⟩
  · ext n x
    exact hA x.val x.property
  · ext n p
    exact hP i p

namespace elements

variable {K : SSet.{u}} (b : K ⟶ finPointedOp.{u})

/-- The section of `elements b` over a simplex `s` of `K` attached to a compatible choice of
elements over `s`. -/
def ofSection {n : SimplexCategoryᵒᵖ} (s : K.obj n) (x : Fin (n.unop.len + 1) → ℕ)
    (h : IsSection (b.app n s) x) : stdSimplex.obj n.unop ⟶ elements b :=
  yonedaEquiv.symm ⟨(s, x), h⟩

@[simp]
lemma ofSection_app {n m : SimplexCategoryᵒᵖ} (s : K.obj n) (x : Fin (n.unop.len + 1) → ℕ)
    (h : IsSection (b.app n s) x) (p : (stdSimplex.obj n.unop).obj m) :
    ((ofSection b s x h).app m p).val =
      (K.map (stdSimplex.objEquiv p).op s, x ∘ (stdSimplex.objEquiv p).toOrderHom) :=
  rfl

end elements

namespace tuple

variable {K C : SSet.{u}} {A : K.Subcomplex} (g : (A : SSet) ⟶ tuple C) {b : K ⟶ finPointedOp.{u}}
  (hb : A.ι ≫ b = g ≫ proj C)

include hb in
lemma isSection_app {n : SimplexCategoryᵒᵖ} {s : K.obj n} (hs : s ∈ A.obj n)
    {x : Fin (n.unop.len + 1) → ℕ} (h : IsSection (b.app n s) x) :
    IsSection ((proj C).app n (g.app n ⟨s, hs⟩)) x := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app hb n) ⟨s, hs⟩
  exact this ▸ h

/-- The map on the elements of a family over a subcomplex attached to a map from this subcomplex
to `tuple C`. -/
def evalOn : (A.preimage (elements.π b) : SSet) ⟶ C where
  app n := ↾fun s ↦ ev (g.app n ⟨s.val.val.fst, s.property⟩) s.val.val.snd
    (isSection_app g hb s.property s.val.property)
  naturality n m θ := by
    ext s
    have h : g.app m ⟨K.map θ s.val.val.fst, A.map θ s.property⟩ =
        (tuple C).map θ (g.app n ⟨s.val.val.fst, s.property⟩) :=
      ConcreteCategory.congr_hom (g.naturality θ) ⟨s.val.val.fst, s.property⟩
    exact (ev_congr h _).trans (ev_map θ _ _ _ _)

/-- Extending a map from a subcomplex to `tuple C`, with a prescribed projection, amounts to
separate extension problems in `C` when the elements of the family outside the subcomplex are
parametrized by the simplices of a family of simplicial sets. -/
theorem exists_extension_of_existsUnique {ι : Type*} (P : ι → SSet.{u})
    (t : ∀ i, P i ⟶ elements b)
    (h : ∀ ⦃n : SimplexCategoryᵒᵖ⦄ (x : (elements b).obj n), x.val.fst ∉ A.obj n →
      ∃! p : Σ i, (P i).obj n, (t p.fst).app n p.snd = x)
    (G : ∀ i, P i ⟶ C) (hG : ∀ i, ((A.preimage (elements.π b)).preimage (t i)).ι ≫ G i =
      (A.preimage (elements.π b)).fromPreimage (t i) ≫ evalOn g hb) :
    ∃ (F : K ⟶ tuple C) (hF : F ≫ proj C = b), A.ι ≫ F = g ∧
      ∀ i, t i ≫ evalOver F hF = G i := by
  obtain ⟨F, hF, hF'⟩ := (A.preimage (elements.π b)).exists_extension_of_existsUnique P t h
    (evalOn g hb) G fun i n p hp ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (hG i) n) ⟨p, hp⟩
  refine ⟨mk b F, mk_proj b F, mk_extension g b hb F fun n s x h _ ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hF n) ⟨⟨(s.val, x), h⟩, s.property⟩, ?_⟩
  simpa using hF'

end tuple

/-! ### Elements over a simplex -/

section stdSimplex

variable {n : ℕ} (T : finPointedOp.{u} _⦋n⦌)

/-- The compatible choice of elements determined by an element at the last vertex. -/
def finPointedOp.descend (a : ℕ) (j : Fin (n + 1)) : ℕ :=
  finPointedOp.act (n := op ⦋n⦌) T (Fin.le_last j) a

lemma finPointedOp.isSection_descend {a : ℕ} (h : finPointedOp.descend T a 0 ≠ 0) :
    IsSection T (finPointedOp.descend T a) := fun i j hij ↦ by
  refine ⟨finPointedOp.act_act (n := op ⦋n⦌) T hij (Fin.le_last j) a, fun hi ↦ h ?_⟩
  have := finPointedOp.act_act (n := op ⦋n⦌) T (Fin.zero_le i) (Fin.le_last i) a
  change finPointedOp.act (n := op ⦋n⦌) T _ (finPointedOp.descend T a i) = _ at this
  rw [hi, finPointedOp.act_zero] at this
  exact this.symm

lemma IsSection.descend_last {x : Fin (n + 1) → ℕ} (h : IsSection (n := op ⦋n⦌) T x) :
    finPointedOp.descend T (x (Fin.last n)) = x :=
  funext fun j ↦ (h (Fin.le_last j)).1

lemma finPointedOp.act_congr {i j i' j' : Fin (n + 1)} (h : i ≤ j) (h' : i' ≤ j') (hi : i = i')
    (hj : j = j') (a : ℕ) :
    finPointedOp.act (n := op ⦋n⦌) T h a = finPointedOp.act (n := op ⦋n⦌) T h' a := by
  subst hi hj
  rfl

/-- A choice of elements over a simplex of `Δ[n]` which hits the first and the last vertex extends
uniquely to `Δ[n]`. -/
lemma existsUnique_isSection {m : SimplexCategory} (θ : m ⟶ ⦋n⦌) (h₀ : θ.toOrderHom 0 = 0)
    (h₁ : θ.toOrderHom (Fin.last _) = Fin.last n) {x : Fin (m.len + 1) → ℕ}
    (hx : IsSection (finPointedOp.map θ.op T) x) :
    ∃! y : Fin (n + 1) → ℕ, IsSection (n := op ⦋n⦌) T y ∧ y ∘ θ.toOrderHom = x := by
  have hx' : finPointedOp.descend T (x (Fin.last _)) ∘ θ.toOrderHom = x := funext fun j ↦
    (finPointedOp.act_congr T _ (θ.toOrderHom.monotone (Fin.le_last j)) rfl h₁.symm _).trans
      (hx (Fin.le_last j)).1
  refine ⟨_, ⟨finPointedOp.isSection_descend T fun h ↦ ?_, hx'⟩, ?_⟩
  · refine (hx (le_refl 0)).2 (.trans ?_ h)
    rw [← h₀]
    exact (congrFun hx' 0).symm
  · rintro y ⟨hy, rfl⟩
    exact (hy.descend_last T).symm.trans
      (congrArg (finPointedOp.descend T) (congrArg y h₁).symm)

end stdSimplex

/-! ### The quasicategory of tuples -/

/-- The finite tuples of objects of a quasicategory form a quasicategory. -/
instance tuple.quasicategory (C : SSet.{u}) [Quasicategory C] : Quasicategory (tuple C) where
  hornFilling' n i q h0 hn := by
    obtain ⟨b, hb⟩ := Quasicategory.hornFilling h0 hn (q ≫ proj C)
    obtain ⟨T, rfl⟩ := yonedaEquiv.symm.surjective b
    let ι := {y : Fin (n + 3) → ℕ // IsSection (n := op ⦋n + 2⦌) T y}
    let t (y : ι) : Δ[n + 2] ⟶ elements (yonedaEquiv.symm T) :=
      elements.ofSection _ (n := op ⦋n + 2⦌) (stdSimplex.objEquiv.symm (𝟙 _)) y.val y.property
    have ht (y : ι) {m : SimplexCategoryᵒᵖ} (p : (Δ[n + 2] : SSet.{u}).obj m) :
        ((t y).app m p).val = (p, y.val ∘ (stdSimplex.objEquiv p).toOrderHom) :=
      (elements.ofSection_app _ _ _ _ _).trans (Prod.ext (ConcreteCategory.congr_hom
        (NatTrans.congr_app (yonedaEquiv_symm_stdSimplex_id ⦋n + 2⦌) m) p) rfl)
    suffices ∃ G, Λ[n + 2, i].ι ≫ G = q ∧ G ≫ proj C = yonedaEquiv.symm T by
      obtain ⟨G, hG, -⟩ := this
      exact ⟨G, hG.symm⟩
    have H (y : ι) : ∃ G : Δ[n + 2] ⟶ C,
        ((Λ[n + 2, i].preimage (elements.π (yonedaEquiv.symm T))).preimage (t y)).ι ≫ G =
          (Λ[n + 2, i].preimage (elements.π (yonedaEquiv.symm T))).fromPreimage (t y) ≫
            evalOn q hb.symm := by
      have hA : (Λ[n + 2, i].preimage (elements.π (yonedaEquiv.symm T))).preimage (t y) =
          Λ[n + 2, i] := by
        ext m p
        change ((t y).app m p).val.fst ∈ Λ[n + 2, i].obj m ↔ _
        rw [ht]
      generalize (Λ[n + 2, i].preimage (elements.π (yonedaEquiv.symm T))).fromPreimage (t y) = r
      revert r
      rw [hA]
      intro r
      obtain ⟨G, hG⟩ := Quasicategory.hornFilling h0 hn (r ≫ evalOn q hb.symm)
      exact ⟨G, hG.symm⟩
    choose G hG using H
    obtain ⟨F, hF, h, -⟩ := exists_extension_of_existsUnique q hb.symm
      (fun _ : ι ↦ Δ[n + 2]) t (fun m x hx ↦ by
        obtain ⟨⟨s, x⟩, hs⟩ := x
        obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
        have H (j : Fin (n + 3)) (hj : j ≠ i) : ∃ k, θ.toOrderHom k = j := by
          by_contra hk
          refine hx ((mem_horn_iff _ _).2 fun h ↦ ?_)
          obtain h | h := (Set.eq_univ_iff_forall.1 h j)
          · exact hk h
          · exact hj h
        obtain ⟨y, ⟨hy, hyx⟩, huniq⟩ := existsUnique_isSection T θ
          (by
            obtain ⟨k, hk⟩ := H 0 h0.ne
            exact le_antisymm (hk ▸ θ.toOrderHom.monotone (Fin.zero_le k)) (Fin.zero_le _))
          (by
            obtain ⟨k, hk⟩ := H (Fin.last _) hn.ne'
            exact le_antisymm (Fin.le_last _) (hk ▸ θ.toOrderHom.monotone (Fin.le_last k)))
          hs
        refine ⟨⟨⟨y, hy⟩, stdSimplex.objEquiv.symm θ⟩, Subtype.ext ((ht _ _).trans
          (Prod.ext rfl hyx)), ?_⟩
        rintro ⟨⟨y', hy'⟩, p⟩ hp
        have hp' := (ht _ _).symm.trans (congrArg Subtype.val hp)
        obtain rfl : p = stdSimplex.objEquiv.symm θ := congrArg Prod.fst hp'
        obtain rfl : y' = y := huniq y' ⟨hy', congrArg Prod.snd hp'⟩
        rfl) G hG
    exact ⟨F, h, hF⟩

end SSet
