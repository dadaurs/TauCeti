/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Weighted
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import TauCeti.AlgebraicTopology.SimplicialSet.FrontFace
import TauCeti.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Maps to a weighted nerve

Let `Φ : B ⥤ SSet` be a diagram with weighted nerve `∫ Φ` over the nerve of `B`. For a map
`z : V ⟶ ∫ Φ` and a lift of its composite to the nerve of `B` to the nerve of the category over
an object `b`, all values of `z` can be pushed forward to `Φ.obj b`, which gives a map
`weightedNerve.push z t h : V ⟶ Φ.obj b`. We show that maps to `∫ Φ` are determined by these maps
(`weightedNerve.hom_ext_push`), and conversely that compatible maps on the categories over the
objects define a map to `∫ Φ` (`weightedNerve.ofPush`).

As consequences we obtain:

* `weightedNerve.isPullback_map`: weighted nerves preserve pullbacks of diagrams;
* `weightedNerve.tensorMap`: a natural family of maps `K ⊗ Φ.obj b ⟶ Ψ.obj b` induces a map
  `K ⊗ ∫ Φ ⟶ ∫ Ψ`;
* `weightedNerve.curry`, `weightedNerve.hom_ext_ev`: maps `V ⟶ ∫ Ψ ^ K` over the nerve of `B`,
  where the exponential is taken levelwise, are the same as maps `K ⊗ V ⟶ ∫ Ψ` over it.

These statements reduce homotopies over the nerve of `B` between maps to a weighted nerve to maps
to the weighted nerve of the diagram of path objects.
-/

public section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed SSet

universe v u

namespace CategoryTheory.Functor.weightedNerve

variable {B : Type u} [Category.{v} B] {Φ Ψ : B ⥤ SSet.{max u v}}

section Push

variable {b b' : B}

private lemma map_comp_app_apply {b₀ b₁ b₂ : B} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) {n : SimplexCategoryᵒᵖ}
    (x : (Φ.obj b₀).obj n) :
    (Φ.map (f ≫ g)).app n x = (Φ.map g).app n ((Φ.map f).app n x) := by
  rw [Φ.map_comp, NatTrans.comp_app_apply]

/-- The image in `Φ.obj b` of the last simplex of the family. -/
private noncomputable def pushSimplex {n : ℕ} (s : Simplex Φ n) (t : ComposableArrows (Over b) n)
    (h : s.base = t ⋙ Over.forget b) : (Φ.obj b) _⦋n⦌ :=
  (Φ.map (eqToHom (Functor.congr_obj h (Fin.last n)) ≫ (t.obj (Fin.last n)).hom)).app _
    (s.fib (Fin.last n))

private lemma pushSimplex_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex Φ n)
    (t : ComposableArrows (Over b) n) (h : s.base = t ⋙ Over.forget b)
    (h' : (s.map f).base = t.whiskerLeft (SimplexCategory.toCat.map f).toFunctor ⋙ Over.forget b) :
    pushSimplex (s.map f) (t.whiskerLeft (SimplexCategory.toCat.map f).toFunctor) h' =
      (Φ.obj b).map f.op (pushSimplex s t h) := by
  obtain ⟨c, x, hx⟩ := s
  obtain rfl : c = t ⋙ Over.forget b := h
  have ha : eqToHom (Functor.congr_obj h' (Fin.last m)) ≫
      ((t.whiskerLeft (SimplexCategory.toCat.map f).toFunctor).obj (Fin.last m)).hom =
      (t ⋙ Over.forget b).map (homOfLE (Fin.le_last (f.toOrderHom (Fin.last m)))) ≫
        (t.obj (Fin.last n)).hom := by
    refine (Category.id_comp _).trans ?_
    exact (Over.w (t.map (homOfLE (Fin.le_last (f.toOrderHom (Fin.last m)))))).symm
  have h₁ := hx (Fin.le_last (f.toOrderHom (Fin.last m)))
  let Y := Φ.obj ((t ⋙ Over.forget b).obj (Fin.last n))
  have h₂ : (Φ.map ((t ⋙ Over.forget b).map
      (homOfLE (Fin.le_last (f.toOrderHom (Fin.last m)))))).app _
        ((Φ.obj ((t ⋙ Over.forget b).obj (f.toOrderHom (Fin.last m)))).map
          (f.restrictFront (Fin.last m)).op (x (f.toOrderHom (Fin.last m)))) =
      Y.map f.op (x (Fin.last n)) := by
    rw [NatTrans.naturality_apply, h₁]
    exact (map_restrictFront_map_subinterval Y f (Fin.last m) (x (Fin.last n))).trans
      (map_subinterval_self Y _)
  unfold pushSimplex
  rw [ha]
  refine (map_comp_app_apply _ _ _).trans ?_
  refine (congrArg (fun r ↦ (Φ.map (t.obj (Fin.last n)).hom).app (op ⦋m⦌) r) h₂).trans ?_
  refine (NatTrans.naturality_apply _ _ _).trans ?_
  refine congrArg _ (congrArg (fun a ↦ (Φ.map a).app (op ⦋n⦌) (x (Fin.last n))) ?_)
  exact (Category.id_comp _).symm

private lemma pushSimplex_front {n : ℕ} (s : Simplex Φ n) (j : Fin (n + 1))
    (h : (s.map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le))).base =
      s.base.frontOver j ⋙ Over.forget _) :
    pushSimplex (s.map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)))
      (s.base.frontOver j) h = s.fib j := by
  let f : ⦋j⦌ ⟶ ⦋n⦌ := SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)
  have hf (k : Fin ((j : ℕ) + 1)) : (f.toOrderHom k : ℕ) = k := rfl
  have hj : f.toOrderHom (Fin.last _) ≤ j := Fin.le_def.2 (hf _).le
  have ha : eqToHom (Functor.congr_obj h (Fin.last j)) ≫
      ((s.base.frontOver j).obj (Fin.last j)).hom = s.base.map (homOfLE hj) :=
    Category.id_comp _
  have h₁ := s.map_app_fib hj
  let Y := Φ.obj (s.base.obj j)
  unfold pushSimplex
  rw [ha]
  refine (NatTrans.naturality_apply (Φ.map (s.base.map (homOfLE hj)))
    (f.restrictFront (Fin.last _)).op (s.fib (f.toOrderHom (Fin.last _)))).trans ?_
  rw [h₁]
  refine (Y.map_comp_apply _ _ _).symm.trans ?_
  refine (congrArg (fun g ↦ Y.map g (s.fib j)) (?_ : _ = 𝟙 _)).trans (Y.map_id_apply _ _)
  rw [← op_comp, ← op_id]
  refine congrArg Quiver.Hom.op ?_
  ext k : 3
  refine Fin.ext ((?_ : _ = ((f.restrictFront (Fin.last _)).toOrderHom k : ℕ)).trans
    ((SimplexCategory.Hom.val_restrictFront_toOrderHom_apply f _ k).trans (hf _)))
  rfl

/-- Simplices with the same string agree when the maps to the values of the diagram agree. -/
private lemma simplex_ext {n : ℕ} {s s' : Simplex Φ n} (h : s.base = s'.base)
    (H : ∀ (j : Fin (n + 1)) (h₁ h₂),
      pushSimplex (s.map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)))
        (s.base.frontOver j) h₁ =
      pushSimplex (s'.map (SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)))
        (s.base.frontOver j) h₂) : s = s' := by
  obtain ⟨c, x, hx⟩ := s
  obtain ⟨c', x', hx'⟩ := s'
  obtain rfl : c = c' := h
  refine Simplex.ext rfl fun j ↦ ?_
  have h₁ := H j (ComposableArrows.frontOver_comp_forget _ _).symm
    (ComposableArrows.frontOver_comp_forget _ _).symm
  have h₂ : x j = x' j := (pushSimplex_front ⟨c, x, hx⟩ j _).symm.trans
    (h₁.trans (pushSimplex_front ⟨c, x', hx'⟩ j _))
  rw [eqToHom_refl, Φ.map_id]
  exact h₂

variable {V V' : SSet.{max u v}}

/-- x -/
private lemma base_app_eq {z : V ⟶ Φ.weightedNerve} {t : V ⟶ nerve (Over b)}
    (h : z ≫ π Φ = t ≫ nerve.overForget b) {n : SimplexCategoryᵒᵖ} (x : V.obj n) :
    (z.app _ x).base = t.app _ x ⋙ Over.forget b := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h n) x
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, π_app, nerve.overForget_app] at h₁
  exact h₁

/-- A map `z` to the weighted nerve of `Φ` whose string is equipped with maps to `b` gives a map to
`Φ.obj b`: it sends a simplex to the image of the last simplex of its family. -/
noncomputable def push (z : V ⟶ Φ.weightedNerve) (t : V ⟶ nerve (Over b))
    (h : z ≫ π Φ = t ≫ nerve.overForget b) : V ⟶ Φ.obj b where
  app n := ↾fun x ↦ pushSimplex (n := n.unop.len) (z.app _ x) (t.app _ x)
    (base_app_eq h x)
  naturality n m f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    have key {s s' : Simplex Φ m.unop.len} (hs : s = s')
        {r r' : ComposableArrows (Over b) m.unop.len}
        (hr : r = r') (h₁ : s.base = r ⋙ Over.forget b) (h₂ : s'.base = r' ⋙ Over.forget b) :
        pushSimplex s r h₁ = pushSimplex s' r' h₂ := by subst hs hr; rfl
    exact (key (z.naturality_apply f x) (t.naturality_apply f x)
      (base_app_eq h (V.map f x)) (by
      have := base_app_eq h (V.map f x)
      rwa [z.naturality_apply f x, t.naturality_apply f x] at this)).trans
        (pushSimplex_map f.unop _ _ (base_app_eq h x) _)

/-- The value of `push z t` on a simplex `x` is the image of the last simplex of the family of
`z x`. -/
lemma push_app (z : V ⟶ Φ.weightedNerve) (t : V ⟶ nerve (Over b))
    (h : z ≫ π Φ = t ≫ nerve.overForget b) {n : ℕ} (x : V _⦋n⦌) {s : Simplex Φ n}
    (hs : z.app _ x = s) {r : ComposableArrows (Over b) n} (hr : t.app _ x = r)
    (h' : s.base = r ⋙ Over.forget b) :
    (push z t h).app _ x = (Φ.map (eqToHom (Functor.congr_obj h' (Fin.last n)) ≫
      (r.obj (Fin.last n)).hom)).app _ (s.fib (Fin.last n)) := by
  subst hs hr
  rfl

lemma comp_push (v : V' ⟶ V) (z : V ⟶ Φ.weightedNerve) (t : V ⟶ nerve (Over b))
    (h : z ≫ π Φ = t ≫ nerve.overForget b) :
    v ≫ push z t h = push (v ≫ z) (v ≫ t) (by rw [Category.assoc, h, Category.assoc]) := by
  rfl

lemma push_congr {z z' : V ⟶ Φ.weightedNerve} (hz : z = z') (t : V ⟶ nerve (Over b))
    (h : z ≫ π Φ = t ≫ nerve.overForget b) : push z t h = push z' t (hz ▸ h) := by
  subst hz
  rfl

lemma push_congr₂ {z z' : V ⟶ Φ.weightedNerve} (hz : z = z') {t t' : V ⟶ nerve (Over b)}
    (ht : t = t') (h : z ≫ π Φ = t ≫ nerve.overForget b) :
    push z t h = push z' t' (hz ▸ ht ▸ h) := by
  subst hz ht
  rfl

lemma push_comp_map (z : V ⟶ Φ.weightedNerve) (t : V ⟶ nerve (Over b))
    (h : z ≫ π Φ = t ≫ nerve.overForget b) (f : b ⟶ b') :
    push z t h ≫ Φ.map f = push z (t ≫ nerveMap (Over.map f))
      (by rw [h, Category.assoc, nerveMap_overMap_comp_overForget]) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine ((NatTrans.comp_app_apply _ _ _ _).symm.trans ?_ :
    (Φ.map f).app _ (pushSimplex (z.app n x) (t.app n x) (base_app_eq h x)) =
      pushSimplex (z.app n x) ((t ≫ nerveMap (Over.map f)).app n x)
        (base_app_eq (by rw [h, Category.assoc, nerveMap_overMap_comp_overForget]) x))
  unfold pushSimplex
  rw [← Φ.map_comp]
  exact congrArg (fun a ↦ (Φ.map a).app n ((z.app n x).fib (Fin.last _))) (Category.assoc _ _ _)

lemma push_comp_app (z : V ⟶ Φ.weightedNerve) (t : V ⟶ nerve (Over b))
    (h : z ≫ π Φ = t ≫ nerve.overForget b) (α : Φ ⟶ Ψ) :
    push z t h ≫ α.app b = push (z ≫ map α) t (by rw [Category.assoc, map_π, h]) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) n)
    ((z.app n x).fib (Fin.last _))

private lemma yonedaEquiv_push {n : ℕ} (z : Δ[n] ⟶ Φ.weightedNerve) (t : Δ[n] ⟶ nerve (Over b))
    (h : z ≫ π Φ = t ≫ nerve.overForget b) {s : Simplex Φ n} {r : ComposableArrows (Over b) n}
    (hs : SSet.yonedaEquiv z = s) (hr : SSet.yonedaEquiv t = r) (h' : s.base = r ⋙ Over.forget b) :
    SSet.yonedaEquiv (push z t h) = pushSimplex s r h' := by
  subst hs hr
  rfl

/-- Maps to a weighted nerve agree when the maps to the values of the diagram agree. -/
lemma hom_ext_push {z z' : V ⟶ Φ.weightedNerve} (h : z ≫ π Φ = z' ≫ π Φ)
    (H : ∀ (n : ℕ) (v : Δ[n] ⟶ V) (b : B) (t : Δ[n] ⟶ nerve (Over b))
      (ht : v ≫ z ≫ π Φ = t ≫ nerve.overForget b),
      push (v ≫ z) t (by rw [Category.assoc, ht]) =
        push (v ≫ z') t (by rw [Category.assoc, ← h, ht])) : z = z' := by
  refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  induction n using SimplexCategory.rec with | _ n
  have hb : (z.app _ x).base = (z'.app _ x).base := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) x
    rwa [NatTrans.comp_app_apply, NatTrans.comp_app_apply, π_app, π_app] at this
  refine simplex_ext hb fun j h₁ h₂ ↦ ?_
  let f : ⦋j⦌ ⟶ ⦋n⦌ := SimplexCategory.subinterval 0 j ((Nat.zero_add _).trans_le j.is_le)
  have h₃ := H j (SSet.yonedaEquiv.symm (V.map f.op x)) ((z.app _ x).base.obj j)
    (SSet.yonedaEquiv.symm ((z.app _ x).base.frontOver j)) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans
        (Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _).symm))
      refine Eq.trans ?_ (ComposableArrows.overForget_app_frontOver _ j).symm
      exact ((z ≫ π Φ).naturality_apply f.op x).trans (congrArg _
        ((NatTrans.comp_app_apply _ _ _ _).trans (π_app _))))
  have hz (w : V ⟶ Φ.weightedNerve) :
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (V.map f.op x) ≫ w) = (w.app _ x).map f := by
    rw [SSet.yonedaEquiv_comp]
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans (w.naturality_apply f.op x)
  exact (yonedaEquiv_push _ _ _ (hz z) (Equiv.apply_symm_apply _ _) h₁).symm.trans
    ((congrArg SSet.yonedaEquiv h₃).trans
      (yonedaEquiv_push _ _ _ (hz z') (Equiv.apply_symm_apply _ _) h₂))

private lemma frontOver_last_comp_map_of_eq {n : ℕ} (c : ComposableArrows B n)
    (r : ComposableArrows (Over b) n) (h : c = r ⋙ Over.forget b) :
    c.frontOver (Fin.last n) ⋙ Over.map (eqToHom (Functor.congr_obj h (Fin.last n)) ≫
      (r.obj (Fin.last n)).hom) = r := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact ComposableArrows.frontOver_last_comp_map r

lemma push_comp_toWeightedNerve (p : V ⟶ nerve B) (v : V' ⟶ V) (t : V' ⟶ nerve (Over b))
    (h : v ≫ p = t ≫ nerve.overForget b) :
    push (v ≫ toWeightedNerve p) t (by rw [Category.assoc, toWeightedNerve_π, h]) =
      pullback.lift v t h := by
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst]
    refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    induction n using SimplexCategory.rec with | _ n
    have hb := base_app_eq (z := v ≫ toWeightedNerve p) (t := t)
      (by rw [Category.assoc, toWeightedNerve_π, h]) x
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (overPullback_map_fst p
      (eqToHom (Functor.congr_obj hb (Fin.last n)) ≫ ((t.app _ x).obj (Fin.last n)).hom))
        (op ⦋n⦌)) (((toWeightedNerve p).app _ (v.app _ x)).fib (Fin.last n))
    exact h₁.trans ((fst_toWeightedNerve_app_fib p (v.app _ x) (Fin.last _)).trans
      (map_subinterval_self V _))
  · rw [pullback.lift_snd]
    refine NatTrans.ext (funext fun ⟨n⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    induction n using SimplexCategory.rec with | _ n
    have hb := base_app_eq (z := v ≫ toWeightedNerve p) (t := t)
      (by rw [Category.assoc, toWeightedNerve_π, h]) x
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (overPullback_map_snd p
      (eqToHom (Functor.congr_obj hb (Fin.last n)) ≫ ((t.app _ x).obj (Fin.last n)).hom))
        (op ⦋n⦌)) (((toWeightedNerve p).app _ (v.app _ x)).fib (Fin.last n))
    refine (h₁.trans (NatTrans.comp_app_apply _ _ _ _)).trans ?_
    refine (congrArg (fun y ↦ (nerveMap (Over.map _)).app (op ⦋n⦌) y)
      (snd_toWeightedNerve_app_fib p (v.app _ x) (Fin.last _))).trans ?_
    exact frontOver_last_comp_map_of_eq _ _ hb

/-- The map to the weighted nerve given by a natural family of maps. -/
noncomputable def ofPush (p : V ⟶ nerve B) (α : overPullback p ⟶ Φ) : V ⟶ Φ.weightedNerve :=
  toWeightedNerve p ≫ map α

@[reassoc (attr := simp)]
lemma ofPush_π (p : V ⟶ nerve B) (α : overPullback p ⟶ Φ) : ofPush p α ≫ π Φ = p := by
  rw [ofPush, Category.assoc, map_π, toWeightedNerve_π]

lemma push_comp_ofPush (p : V ⟶ nerve B) (α : overPullback p ⟶ Φ) (v : V' ⟶ V)
    (t : V' ⟶ nerve (Over b)) (h : v ≫ p = t ≫ nerve.overForget b) :
    push (v ≫ ofPush p α) t (by rw [Category.assoc, ofPush_π, h]) =
      pullback.lift v t h ≫ α.app b := by
  rw [← push_comp_toWeightedNerve, push_comp_app]
  rfl

/-- The formation of weighted nerves preserves pullbacks of diagrams. -/
theorem isPullback_map {P Φ₁ Φ₂ : B ⥤ SSet.{max u v}} {a₁ : P ⟶ Φ₁} {a₂ : P ⟶ Φ₂}
    {β₁ : Φ₁ ⟶ Φ} {β₂ : Φ₂ ⟶ Φ} (h : ∀ b, IsPullback (a₁.app b) (a₂.app b) (β₁.app b) (β₂.app b)) :
    IsPullback (map a₁) (map a₂) (map β₁) (map β₂) := by
  have w : a₁ ≫ β₁ = a₂ ≫ β₂ := NatTrans.ext (funext fun b ↦ (h b).w)
  have hπ {V : SSet.{max u v}} {z₁ : V ⟶ Φ₁.weightedNerve} {z₂ : V ⟶ Φ₂.weightedNerve}
      (hz : z₁ ≫ map β₁ = z₂ ≫ map β₂) : z₂ ≫ π Φ₂ = z₁ ≫ π Φ₁ := by
    rw [← map_π β₂, ← reassoc_of% hz, map_π]
  have ext {V : SSet.{max u v}} {m m' : V ⟶ P.weightedNerve} (h₁ : m ≫ map a₁ = m' ≫ map a₁)
      (h₂ : m ≫ map a₂ = m' ≫ map a₂) : m = m' := by
    refine hom_ext_push (by rw [← map_π a₁, reassoc_of% h₁]) fun n v b t ht ↦ (h b).hom_ext ?_ ?_
    · rw [push_comp_app, push_comp_app]
      exact push_congr (by rw [Category.assoc, h₁, Category.assoc]) _ _
    · rw [push_comp_app, push_comp_app]
      exact push_congr (by rw [Category.assoc, h₂, Category.assoc]) _ _
  have lift {V : SSet.{max u v}} {z₁ : V ⟶ Φ₁.weightedNerve} {z₂ : V ⟶ Φ₂.weightedNerve}
      (hz : z₁ ≫ map β₁ = z₂ ≫ map β₂) :
      ∃ m : V ⟶ P.weightedNerve, m ≫ map a₁ = z₁ ∧ m ≫ map a₂ = z₂ := by
    let α₁ : overPullback (z₁ ≫ π Φ₁) ⟶ Φ₁ :=
      { app b := push (pullback.fst _ _ ≫ z₁) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])
        naturality b b' f := by
          rw [push_comp_map, comp_push]
          exact push_congr₂ (by rw [← Category.assoc, overPullback_map_fst])
            (overPullback_map_snd _ f) _ }
    let α₂ : overPullback (z₁ ≫ π Φ₁) ⟶ Φ₂ :=
      { app b := push (pullback.fst _ _ ≫ z₂) (pullback.snd _ _)
          (by rw [Category.assoc, hπ hz, pullback.condition])
        naturality b b' f := by
          rw [push_comp_map, comp_push]
          exact push_congr₂ (by rw [← Category.assoc, overPullback_map_fst])
            (overPullback_map_snd _ f) _ }
    have hα (b : B) : α₁.app b ≫ β₁.app b = α₂.app b ≫ β₂.app b := by
      dsimp only [α₁, α₂]
      rw [push_comp_app, push_comp_app]
      exact push_congr (by rw [Category.assoc, hz, Category.assoc]) _ _
    let α : overPullback (z₁ ≫ π Φ₁) ⟶ P :=
      { app b := (h b).lift _ _ (hα b)
        naturality b b' f := (h b').hom_ext
          (by rw [Category.assoc, IsPullback.lift_fst, α₁.naturality, Category.assoc,
            a₁.naturality, IsPullback.lift_fst_assoc])
          (by rw [Category.assoc, IsPullback.lift_snd, α₂.naturality, Category.assoc,
            a₂.naturality, IsPullback.lift_snd_assoc]) }
    refine ⟨ofPush _ α, ?_, ?_⟩
    · refine hom_ext_push (by rw [Category.assoc, map_π, ofPush_π]) fun n v b t ht ↦ ?_
      have ht' : v ≫ z₁ ≫ π Φ₁ = t ≫ nerve.overForget b := by
        rw [← ht, Category.assoc, map_π, ofPush_π]
      refine (push_congr (Category.assoc _ _ _).symm _ _).trans ?_
      rw [← push_comp_app _ _ (by rw [Category.assoc, ofPush_π, ht']),
        push_comp_ofPush _ _ _ _ ht', Category.assoc, IsPullback.lift_fst,
        comp_push]
      exact push_congr₂ (by rw [pullback.lift_fst_assoc]) (pullback.lift_snd _ _ _) _
    · refine hom_ext_push (by rw [Category.assoc, map_π, ofPush_π, hπ hz]) fun n v b t ht ↦ ?_
      have ht' : v ≫ z₁ ≫ π Φ₁ = t ≫ nerve.overForget b := by
        rw [← ht, Category.assoc, map_π, ofPush_π]
      refine (push_congr (Category.assoc _ _ _).symm _ _).trans ?_
      rw [← push_comp_app _ _ (by rw [Category.assoc, ofPush_π, ht']),
        push_comp_ofPush _ _ _ _ ht', Category.assoc, IsPullback.lift_snd,
        comp_push]
      exact push_congr₂ (by rw [pullback.lift_fst_assoc]) (pullback.lift_snd _ _ _) _
  exact ⟨⟨by rw [← map_comp, ← map_comp, w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (lift s.condition).choose) (fun s ↦ (lift s.condition).choose_spec.1)
    (fun s ↦ (lift s.condition).choose_spec.2) fun s m h₁ h₂ ↦
      ext (h₁.trans (lift s.condition).choose_spec.1.symm)
        (h₂.trans (lift s.condition).choose_spec.2.symm)⟩⟩

end Push

section Tensor

variable {K V : SSet.{max u v}}

/-- The map `K ⊗ ∫ Φ ⟶ ∫ Ψ` given by a natural family of maps `K ⊗ Φ.obj b ⟶ Ψ.obj b`. -/
noncomputable def tensorMap (θ : ∀ b, K ⊗ Φ.obj b ⟶ Ψ.obj b)
    (hθ : ∀ {b b' : B} (f : b ⟶ b'), K ◁ Φ.map f ≫ θ b' = θ b ≫ Ψ.map f) :
    K ⊗ Φ.weightedNerve ⟶ Ψ.weightedNerve :=
  ofPush (snd _ _ ≫ π Φ)
    { app b := lift (pullback.fst _ _ ≫ fst _ _)
        (push (pullback.fst _ _ ≫ snd _ _) (pullback.snd _ _)
          (by rw [Category.assoc, pullback.condition])) ≫ θ b
      naturality b b' f := by
        refine Eq.trans ?_ ((congrArg (_ ≫ ·) (hθ f)).trans (Category.assoc _ _ _).symm)
        refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
        congr 1
        rw [comp_lift, lift_whiskerLeft, push_comp_map, comp_push]
        congr 1
        · rw [← Category.assoc, overPullback_map_fst]
        · congr 1
          · rw [← Category.assoc, overPullback_map_fst]
          · exact overPullback_map_snd _ f }

variable (θ : ∀ b, K ⊗ Φ.obj b ⟶ Ψ.obj b)
  (hθ : ∀ {b b' : B} (f : b ⟶ b'), K ◁ Φ.map f ≫ θ b' = θ b ≫ Ψ.map f)

@[reassoc (attr := simp)]
lemma tensorMap_π : tensorMap θ hθ ≫ π Ψ = snd _ _ ≫ π Φ := ofPush_π _ _

lemma push_comp_tensorMap {b : B} (z : V ⟶ Φ.weightedNerve) (k : V ⟶ K) (t : V ⟶ nerve (Over b))
    (h : z ≫ π Φ = t ≫ nerve.overForget b) :
    push (lift k z ≫ tensorMap θ hθ) t (by rw [Category.assoc, tensorMap_π, lift_snd_assoc, h]) =
      lift k (push z t h) ≫ θ b := by
  refine (push_comp_ofPush _ _ (lift k z) t (by rw [lift_snd_assoc, h])).trans ?_
  rw [← Category.assoc, comp_lift, comp_push]
  congr 2
  · rw [pullback.lift_fst_assoc, lift_fst]
  · congr 1
    · rw [pullback.lift_fst_assoc, lift_snd]
    · rw [pullback.lift_snd]

section Curry

variable (Ψ K) in
/-- The evaluation map `K ⊗ ∫ Ψ ^ K ⟶ ∫ Ψ`. -/
noncomputable def ev : K ⊗ (Ψ ⋙ ihom K).weightedNerve ⟶ Ψ.weightedNerve :=
  tensorMap (Φ := Ψ ⋙ ihom K) (fun b ↦ (ihom.ev K).app (Ψ.obj b))
    fun f ↦ (ihom.ev K).naturality (Ψ.map f)

@[reassoc (attr := simp)]
lemma ev_π : ev Ψ K ≫ π Ψ = snd _ _ ≫ π _ :=
  tensorMap_π (Φ := Ψ ⋙ ihom K) (fun b ↦ (ihom.ev K).app (Ψ.obj b))
    fun f ↦ (ihom.ev K).naturality (Ψ.map f)

lemma push_comp_ev {b : B} (z : V ⟶ (Ψ ⋙ ihom K).weightedNerve) (k : V ⟶ K)
    (t : V ⟶ nerve (Over b)) (h : z ≫ π _ = t ≫ nerve.overForget b) :
    push (lift k z ≫ ev Ψ K) t (by rw [Category.assoc, ev_π, lift_snd_assoc, h]) =
      lift k (push z t h) ≫ (ihom.ev K).app (Ψ.obj b) :=
  push_comp_tensorMap (Φ := Ψ ⋙ ihom K) (fun b ↦ (ihom.ev K).app (Ψ.obj b))
    (fun f ↦ (ihom.ev K).naturality (Ψ.map f)) z k t h

variable (p : V ⟶ nerve B) (g : K ⊗ V ⟶ Ψ.weightedNerve) (hg : g ≫ π Ψ = snd _ _ ≫ p)

/-- The map to the family of exponentials that corresponds to a map `K ⊗ V ⟶ ∫ Ψ` over the
nerve of the index category. -/
noncomputable def curry : V ⟶ (Ψ ⋙ ihom K).weightedNerve :=
  ofPush p
    { app b := MonoidalClosed.curry (push (K ◁ pullback.fst _ _ ≫ g) (snd _ _ ≫ pullback.snd _ _)
        (by rw [Category.assoc, hg, whiskerLeft_snd_assoc, Category.assoc, pullback.condition]))
      naturality b b' f := by
        rw [Functor.comp_map, ← MonoidalClosed.curry_natural_right,
          ← MonoidalClosed.curry_natural_left,
          push_comp_map, comp_push]
        congr 2
        · rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, overPullback_map_fst]
        · rw [whiskerLeft_snd_assoc, Category.assoc]
          exact congrArg (_ ≫ ·) (overPullback_map_snd _ f) }

@[reassoc (attr := simp)]
lemma curry_π : curry p g hg ≫ π _ = p := ofPush_π _ _

@[reassoc]
lemma whiskerLeft_curry_ev : K ◁ curry p g hg ≫ ev Ψ K = g := by
  refine hom_ext_push (by rw [Category.assoc, ev_π, whiskerLeft_snd_assoc, curry_π, hg])
    fun n v b t ht ↦ ?_
  have h₂ : (v ≫ snd _ _) ≫ p = t ≫ nerve.overForget b := by
    rw [← ht, Category.assoc, Category.assoc, ev_π, whiskerLeft_snd_assoc, curry_π]
  have h₁ : v ≫ K ◁ curry p g hg = lift (v ≫ fst _ _) ((v ≫ snd _ _) ≫ curry p g hg) := by
    ext1 <;> simp
  refine (push_congr (by rw [← Category.assoc, h₁]) t _).trans
    ((push_comp_ev _ (v ≫ fst _ _) t (by rw [Category.assoc, curry_π, h₂])).trans ?_)
  refine (congrArg (fun w ↦ lift (v ≫ fst _ _) w ≫ (ihom.ev K).app (Ψ.obj b))
    (push_comp_ofPush p _ (v ≫ snd _ _) t h₂)).trans ?_
  rw [← lift_whiskerLeft, Category.assoc, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry, comp_push]
  refine push_congr₂ ?_ ?_ _
  · rw [lift_whiskerLeft_assoc, pullback.lift_fst]
    exact congrArg (· ≫ g) (by ext1 <;> simp)
  · exact (lift_snd_assoc _ _ _).trans (pullback.lift_snd _ _ _)

/-- A map to the family of exponentials is determined by its evaluation. -/
lemma hom_ext_ev {z z' : V ⟶ (Ψ ⋙ ihom K).weightedNerve} (h : z ≫ π _ = z' ≫ π _)
    (h' : K ◁ z ≫ ev Ψ K = K ◁ z' ≫ ev Ψ K) : z = z' := by
  refine hom_ext_push h fun n v b t ht ↦ MonoidalClosed.uncurry_injective ?_
  have key (w : V ⟶ (Ψ ⋙ ihom K).weightedNerve) (hw : v ≫ w ≫ π _ = t ≫ nerve.overForget b) :
      MonoidalClosed.uncurry (push (Φ := Ψ ⋙ ihom K) (v ≫ w) t (by rw [Category.assoc, hw])) =
        push (K ◁ v ≫ K ◁ w ≫ ev Ψ K) (snd _ _ ≫ t) (by
          rw [Category.assoc, Category.assoc, ev_π, whiskerLeft_snd_assoc, whiskerLeft_snd_assoc,
            hw, Category.assoc]) := by
    have h₀ {S T : SSet.{max u v}} (f : S ⟶ T) : K ◁ f = lift (fst _ _) (snd _ _ ≫ f) := by
      ext1 <;> simp
    rw [MonoidalClosed.uncurry_eq, h₀ (push _ _ _), comp_push,
      ← push_comp_ev _ _ _ (by simpa using congrArg (snd _ _ ≫ ·) hw)]
    refine push_congr ?_ _ _
    rw [← Category.assoc (K ◁ v)]
    exact congrArg (· ≫ ev Ψ K) (by ext1 <;> simp)
  rw [key z ht, key z' (by rw [← h, ht])]
  exact push_congr (by rw [h']) _ _

end Curry

end Tensor

end CategoryTheory.Functor.weightedNerve
