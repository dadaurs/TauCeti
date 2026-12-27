/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cofree

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.ExtendFibration

/-!
# Gluing left fibrations along a map

Let `p : E ⟶ Z` be a map and let `z : B ⟶ Z`. Let `K` be a subcomplex of `B`, let `q : U ⟶ K` be a
map and let `θ : U ⟶ E` be a map over `Z`. We define a simplicial set `SSet.gluing` over `B` whose
simplices are the triples of a simplex `b` of `B`, a simplex `e` of `E` with the same image in `Z`,
and a lift to `U` of the part of `b` which lies in `K`, compatible with `e`. It restricts to `U`
over `K`, and to the pullback of `E` away from `K`.

If `p` and `q` are left fibrations and `K` is a sieve in `B`, in the sense that its inclusion is a
right fibration, then `gluing` is a left fibration over `B`
(`SSet.gluing.leftFibration_π`). For `B = Z ⊗ Δ[1]` and `K = Z ⊗ {0}` this is the left fibration
over `Z ⊗ Δ[1]` given by a map `U ⟶ E` of left fibrations over `Z`.

## Main definitions and results

* `SSet.gluing`, `SSet.gluing.π`, `SSet.gluing.toRight`, `SSet.gluing.toLeft`: the simplicial set,
  its projection, and its maps to `E` and, over `K`, to `U`.
* `SSet.gluing.exists_lift`, `SSet.gluing.hom_ext`: maps to `gluing`.
* `SSet.gluing.leftFibration_π`: it is a left fibration.
* `SSet.gluing.isPullback_left`, `SSet.gluing.isPullback_right`,
  `SSet.gluing.isPullback_of_isPullback`: its restrictions.
-/

public section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet

variable {B Z E U : SSet.{u}} (z : B ⟶ Z) (p : E ⟶ Z) {K : B.Subcomplex} (q : U ⟶ K) (θ : U ⟶ E)

/-- The simplicial set over `B` whose simplices are the triples of a simplex `b` of `B`, a simplex
of `E` with the same image in `Z`, and a compatible lift to `U` of the part of `b` in `K`. The lift
is encoded by its values on the simplices of `b`. -/
def gluing : ((B ⊗ E) ⊗ cofree (Option (Σ k : ℕ, U _⦋k⦌))).Subcomplex where
  obj n := {x | z.app _ x.1.1 = p.app _ x.1.2 ∧ ∀ (k : ℕ) (f : ⦋k⦌ ⟶ n.unop),
    (B.map f.op x.1.1 ∈ K.obj (op ⦋k⦌) → ∃ u : U _⦋k⦌, x.2 ⟨k, f⟩ = some ⟨k, u⟩ ∧
      (q.app _ u).val = B.map f.op x.1.1 ∧ θ.app _ u = E.map f.op x.1.2 ∧
        ∀ (l : ℕ) (g : ⦋l⦌ ⟶ ⦋k⦌), x.2 ⟨l, g ≫ f⟩ = some ⟨l, U.map g.op u⟩) ∧
    (B.map f.op x.1.1 ∉ K.obj (op ⦋k⦌) → x.2 ⟨k, f⟩ = none)}
  map {n m} h := by
    rintro ⟨⟨b, e⟩, w⟩ ⟨h₁, h₂⟩
    refine ⟨?_, fun k f ↦ ?_⟩
    · change z.app _ (B.map h b) = p.app _ (E.map h e)
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
      exact congrArg _ h₁
    · have hB : B.map f.op (B.map h b) = B.map (f ≫ h.unop).op b :=
        (Functor.map_comp_apply B h f.op b).symm
      have hE : E.map f.op (E.map h e) = E.map (f ≫ h.unop).op e :=
        (Functor.map_comp_apply E h f.op e).symm
      change (B.map f.op (B.map h b) ∈ _ → ∃ u : U _⦋k⦌, w ⟨k, f ≫ h.unop⟩ = _ ∧
        _ = B.map f.op (B.map h b) ∧ _ = E.map f.op (E.map h e) ∧
          ∀ (l : ℕ) (g : ⦋l⦌ ⟶ ⦋k⦌), w ⟨l, (g ≫ f) ≫ h.unop⟩ = _) ∧
        (B.map f.op (B.map h b) ∉ _ → w ⟨k, f ≫ h.unop⟩ = none)
      rw [hB, hE]
      simpa only [Category.assoc] using h₂ k (f ≫ h.unop)

namespace gluing

/-- The projection of `gluing` to the base. -/
def π : (gluing z p q θ : SSet.{u}) ⟶ B := Subcomplex.ι _ ≫ fst _ _ ≫ fst _ _

/-- The map from `gluing` to `E`. -/
def toRight : (gluing z p q θ : SSet.{u}) ⟶ E := Subcomplex.ι _ ≫ fst _ _ ≫ snd _ _

@[reassoc]
lemma toRight_comp : toRight z p q θ ≫ p = π z p q θ ≫ z := by
  ext n x
  exact x.property.1.symm

private lemma exists_left {n : ℕ} (x : (gluing z p q θ : SSet.{u}) _⦋n⦌)
    (hx : (π z p q θ).app _ x ∈ K.obj (op ⦋n⦌)) :
    ∃ u : U _⦋n⦌, x.val.2 ⟨n, 𝟙 _⟩ = some ⟨n, u⟩ ∧
      (q.app _ u).val = (π z p q θ).app _ x ∧ θ.app _ u = (toRight z p q θ).app _ x ∧
        ∀ (l : ℕ) (g : ⦋l⦌ ⟶ ⦋n⦌), x.val.2 ⟨l, g⟩ = some ⟨l, U.map g.op u⟩ := by
  have hB : B.map (𝟙 ⦋n⦌).op x.val.1.1 = (π z p q θ).app _ x :=
    Functor.map_id_apply B _ _
  have hE : E.map (𝟙 ⦋n⦌).op x.val.1.2 = (toRight z p q θ).app _ x :=
    Functor.map_id_apply E _ _
  have h := (x.property.2 n (𝟙 _)).1
  rw [hB, hE] at h
  simpa only [Category.comp_id] using h hx

/-- The map to `U` from the part of `gluing` over `K`. -/
noncomputable def toLeft : ((K.preimage (π z p q θ)) : SSet.{u}) ⟶ U where
  app n := ↾fun x ↦ (exists_left z p q θ (n := n.unop.len) x.val x.property).choose
  naturality n m f := by
    ext x
    obtain ⟨⟨n⟩⟩ := n
    obtain ⟨⟨m⟩⟩ := m
    have h := (exists_left z p q θ (n := n) x.val x.property).choose_spec
    have h' := (exists_left z p q θ (n := m) _
      ((K.preimage (π z p q θ) : SSet.{u}).map f x).property).choose_spec
    have h₃ : x.val.val.2 ⟨m, 𝟙 _ ≫ f.unop⟩ = _ := h'.1
    rw [Category.id_comp, h.2.2.2 m f.unop] at h₃
    simpa using h₃.symm

private lemma toLeft_spec {n : ℕ} (x : ((K.preimage (π z p q θ)) : SSet.{u}) _⦋n⦌) :
    x.val.val.2 ⟨n, 𝟙 _⟩ = some ⟨n, (toLeft z p q θ).app _ x⟩ ∧
      (q.app _ ((toLeft z p q θ).app _ x)).val = (π z p q θ).app _ x.val ∧
      θ.app _ ((toLeft z p q θ).app _ x) = (toRight z p q θ).app _ x.val :=
  have h := (exists_left z p q θ (n := n) x.val x.property).choose_spec
  ⟨h.1, h.2.1, h.2.2.1⟩

@[reassoc]
lemma toLeft_comp : toLeft z p q θ ≫ q = K.fromPreimage (π z p q θ) := by
  rw [← cancel_mono K.ι]
  ext ⟨⟨n⟩⟩ x
  exact (toLeft_spec z p q θ x).2.1

@[reassoc]
lemma toLeft_comp_θ : toLeft z p q θ ≫ θ = Subcomplex.ι _ ≫ toRight z p q θ := by
  ext ⟨⟨n⟩⟩ x
  exact (toLeft_spec z p q θ x).2.2

variable {z p q θ} {T : SSet.{u}}

variable (z p q θ) in
/-- Two simplices of `gluing` are equal if they have the same images in `B`, `E` and `U`. -/
lemma ext_simplex {n : ℕ} {x y : (gluing z p q θ : SSet.{u}) _⦋n⦌}
    (h₁ : (π z p q θ).app _ x = (π z p q θ).app _ y)
    (h₂ : (toRight z p q θ).app _ x = (toRight z p q θ).app _ y)
    (h₃ : ∀ (k : ℕ) (f : ⦋k⦌ ⟶ ⦋n⦌) (h h'),
      (toLeft z p q θ).app (op ⦋k⦌) ⟨(gluing z p q θ : SSet.{u}).map f.op x, h⟩ =
        (toLeft z p q θ).app _ ⟨(gluing z p q θ : SSet.{u}).map f.op y, h'⟩) : x = y := by
  refine Subtype.ext (Prod.ext (Prod.ext h₁ h₂) (funext fun ⟨k, f⟩ ↦ ?_))
  have hx (x : (gluing z p q θ : SSet.{u}) _⦋n⦌) :
      ((gluing z p q θ : SSet.{u}).map f.op x).val.2 ⟨k, 𝟙 _⟩ = x.val.2 ⟨k, f⟩ :=
    congrArg (fun f ↦ x.val.2 ⟨k, f⟩) (Category.id_comp f)
  by_cases h : B.map f.op x.val.1.1 ∈ K.obj (op ⦋k⦌)
  · have h' : B.map f.op y.val.1.1 ∈ K.obj (op ⦋k⦌) := by
      have h₁' : x.val.1.1 = y.val.1.1 := h₁
      rwa [← h₁']
    refine (hx x).symm.trans (Eq.trans ?_ (hx y))
    exact ((toLeft_spec z p q θ ⟨(gluing z p q θ : SSet.{u}).map f.op x, h⟩).1.trans
      (congrArg (fun u ↦ some (Sigma.mk k u)) (h₃ k f h h'))).trans
      (toLeft_spec z p q θ ⟨(gluing z p q θ : SSet.{u}).map f.op y, h'⟩).1.symm
  · have h' : B.map f.op y.val.1.1 ∉ K.obj (op ⦋k⦌) := by
      have h₁' : x.val.1.1 = y.val.1.1 := h₁
      rwa [← h₁']
    exact ((x.property.2 k f).2 h).trans ((y.property.2 k f).2 h').symm

/-- Maps to `gluing` are determined by their composites with the projections. -/
lemma hom_ext {f g : T ⟶ gluing z p q θ} (h₁ : f ≫ π z p q θ = g ≫ π z p q θ)
    (h₂ : f ≫ toRight z p q θ = g ≫ toRight z p q θ)
    (h₃ : ∀ (n : ℕ) (t : T _⦋n⦌) (ht ht'),
      (toLeft z p q θ).app (op ⦋n⦌) ⟨f.app _ t, ht⟩ = (toLeft z p q θ).app _ ⟨g.app _ t, ht'⟩) :
    f = g := by
  rw [← cancel_mono (Subcomplex.ι _)]
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  · simpa [π] using h₁
  · simpa [toRight] using h₂
  · refine cofree.homEquiv.injective (funext fun n ↦ funext fun t ↦ ?_)
    change (f.app _ t).val.2 ⟨n, 𝟙 _⟩ = (g.app _ t).val.2 ⟨n, 𝟙 _⟩
    have h : (π z p q θ).app _ (f.app _ t) = (π z p q θ).app _ (g.app _ t) := congr($(h₁).app _ t)
    by_cases ht : (π z p q θ).app _ (f.app _ t) ∈ K.obj (op ⦋n⦌)
    · have ht' := ht
      rw [h] at ht'
      rw [(toLeft_spec z p q θ ⟨f.app _ t, ht⟩).1, (toLeft_spec z p q θ ⟨g.app _ t, ht'⟩).1,
        h₃ n t ht ht']
    · have ht' := ht
      rw [h] at ht'
      refine ((f.app _ t).property.2 n (𝟙 _)).2 ?_ |>.trans
        (((g.app _ t).property.2 n (𝟙 _)).2 ?_).symm
      · refine fun h ↦ ht ?_
        convert h using 1
        exact (Functor.map_id_apply B _ _).symm
      · refine fun h ↦ ht' ?_
        convert h using 1
        exact (Functor.map_id_apply B _ _).symm

/-- A map to `gluing` is given by a map `b` to `B`, a map to `E` and a map to `U` from the preimage
of `K` under `b`, which are compatible. -/
theorem exists_lift (b : T ⟶ B) (e : T ⟶ E) (hbe : b ≫ z = e ≫ p)
    (u : (K.preimage b : SSet.{u}) ⟶ U) (hu : u ≫ q = K.fromPreimage b)
    (hu' : u ≫ θ = Subcomplex.ι _ ≫ e) :
    ∃ f : T ⟶ gluing z p q θ, f ≫ π z p q θ = b ∧ f ≫ toRight z p q θ = e ∧
      ∀ (n : ℕ) (t : T _⦋n⦌) (ht : b.app _ t ∈ K.obj (op ⦋n⦌)) (ht'),
        (toLeft z p q θ).app (op ⦋n⦌) ⟨f.app _ t, ht'⟩ = u.app _ ⟨t, ht⟩ := by
  classical
  let w (n : ℕ) (t : T _⦋n⦌) : Option (Σ k : ℕ, U _⦋k⦌) :=
    if ht : b.app _ t ∈ K.obj (op ⦋n⦌) then some ⟨n, u.app _ ⟨t, ht⟩⟩ else none
  have hw {n : ℕ} (t : T _⦋n⦌) (ht : b.app _ t ∈ K.obj (op ⦋n⦌)) :
      w n t = some ⟨n, u.app _ ⟨t, ht⟩⟩ := dite_eq_left ht
  let f₀ : T ⟶ (B ⊗ E) ⊗ cofree (Option (Σ k : ℕ, U _⦋k⦌)) :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift b e) (cofree.lift w)
  have hf₀ : Subcomplex.range f₀ ≤ gluing z p q θ := by
    rintro ⟨⟨n⟩⟩ _ ⟨t, rfl⟩
    refine ⟨congr($(hbe).app _ t), fun k f ↦ ?_⟩
    change (B.map f.op (b.app _ t) ∈ _ → ∃ u' : U _⦋k⦌, w k (T.map f.op t) = _ ∧
        _ = B.map f.op (b.app _ t) ∧ _ = E.map f.op (e.app _ t) ∧
          ∀ (l : ℕ) (g : ⦋l⦌ ⟶ ⦋k⦌), w l (T.map (g ≫ f).op t) = _) ∧
        (B.map f.op (b.app _ t) ∉ _ → w k (T.map f.op t) = none)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    refine ⟨fun h ↦ ⟨u.app _ ⟨_, h⟩, hw _ h, ?_, ?_, fun l g ↦ ?_⟩, fun h ↦ dite_eq_right h⟩
    · exact congr(($(hu).app _ ⟨_, h⟩).val)
    · exact congr($(hu').app _ ⟨_, h⟩)
    · have h' : b.app _ (T.map (g ≫ f).op t) ∈ K.obj (op ⦋l⦌) := by
        have h'' : B.map g.op (b.app _ (T.map f.op t)) = b.app _ (T.map (g ≫ f).op t) := by
          rw [← NatTrans.naturality_apply, ← Functor.map_comp_apply]
          rfl
        exact h'' ▸ K.map g.op h
      rw [hw _ h', ← NatTrans.naturality_apply]
      congr 3
      exact Subtype.ext (Functor.map_comp_apply T f.op g.op t)
  refine ⟨Subcomplex.lift f₀ hf₀, ?_, ?_, fun n t ht ht' ↦ ?_⟩
  · simp [π, f₀]
  · simp [toRight, f₀]
  · have h := (toLeft_spec z p q θ ⟨(Subcomplex.lift f₀ hf₀).app _ t, ht'⟩).1
    have h' : ((Subcomplex.lift f₀ hf₀).app _ t).val.2 ⟨n, 𝟙 _⟩ = w n t := by
      change w n (T.map (𝟙 _) t) = _
      rw [T.map_id]
      rfl
    rw [h', hw t ht] at h
    simpa using h.symm

/-- A subcomplex of a simplex whose inclusion is a right fibration and which contains the last
vertex is everything. -/
private lemma eq_top_of_last_mem {n : ℕ} {V : (Δ[n] : SSet.{u}).Subcomplex} [RightFibration V.ι]
    (h : stdSimplex.obj₀Equiv.symm (Fin.last n) ∈ V.obj (op ⦋0⦌)) : V = ⊤ := by
  have := (rightAnodyneExtensions_const_last.{u} n).hasLiftingProperty V.ι
  have sq : CommSq (const ⟨_, h⟩ : Δ[0] ⟶ (V : SSet.{u}))
      (const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : Δ[0] ⟶ Δ[n]) V.ι (𝟙 _) :=
    ⟨by rw [const_comp, Category.comp_id]; rfl⟩
  refine top_le_iff.1 fun d x _ ↦ ?_
  have : (sq.lift.app d x).val = x := congr($(sq.fac_right).app d x)
  exact this ▸ (sq.lift.app d x).property

/-- A sieve in a simplex is everything or lies in every horn `Λ[n, i]` with `i < n`. -/
private lemma eq_top_or_le_horn {n : ℕ} (V : (Δ[n] : SSet.{u}).Subcomplex) [RightFibration V.ι]
    {i : Fin (n + 1)} (hi : i < Fin.last n) : V = ⊤ ∨ V ≤ Λ[n, i] := by
  by_cases h : stdSimplex.obj₀Equiv.symm (Fin.last n) ∈ V.obj (op ⦋0⦌)
  · exact .inl (eq_top_of_last_mem h)
  · refine .inr fun ⟨⟨d⟩⟩ x hx ↦ ?_
    rw [mem_horn_iff_notMem_range]
    refine ⟨Fin.last n, hi.ne', fun ⟨k, hk⟩ ↦ h ?_⟩
    have h' : stdSimplex.obj₀Equiv.symm (Fin.last n) =
        (Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op x :=
      stdSimplex.ext _ _ fun _ ↦ hk.symm
    rw [h']
    exact V.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op hx

variable (z p q θ) in
/-- If `p` and `q` are left fibrations and `K` is a sieve in `B`, then `gluing` is a left fibration
over `B`. -/
theorem leftFibration_π [LeftFibration p] [LeftFibration q] [RightFibration K.ι]
    (hθ : θ ≫ p = q ≫ K.ι ≫ z) : LeftFibration (π z p q θ) := by
  rw [leftFibration_iff_hasLiftingProperty]
  refine fun n i hi ↦ ⟨fun {a b} sq ↦ ?_⟩
  -- The restriction to the horn of the lift to `U`.
  have ha : (K.preimage b).preimage Λ[n, i].ι ≤ (K.preimage (π z p q θ)).preimage a := by
    intro d x hx
    have : (π z p q θ).app d (a.app d x) = b.app d x.val := congr($(sq.w).app d x)
    change (π z p q θ).app d (a.app d x) ∈ K.obj d
    rw [this]
    exact hx
  let a' : ((K.preimage b).preimage Λ[n, i].ι : SSet.{u}) ⟶ U :=
    Subcomplex.homOfLE ha ≫ Subcomplex.fromPreimage _ a ≫ toLeft z p q θ
  have : RightFibration (K.preimage b).ι := .of_isPullback
    (Subcomplex.isPullback_preimage K b).flip
  have ha₁ : a' ≫ q ≫ K.ι = Subcomplex.ι _ ≫ Λ[n, i].ι ≫ b := by
    simp only [a', Category.assoc, toLeft_comp_assoc, ← sq.w]
    rfl
  have ha₂ : a' ≫ θ = Subcomplex.ι _ ≫ a ≫ toRight z p q θ := by
    simp only [a', Category.assoc, toLeft_comp_θ]
    rfl
  have hb : K.fromPreimage b ≫ K.ι = (K.preimage b).ι ≫ b := rfl
  have hj : Subcomplex.fromPreimage (K.preimage b) Λ[n, i].ι ≫ (K.preimage b).ι =
      Subcomplex.ι _ ≫ Λ[n, i].ι := rfl
  suffices h : ∃ (e : Δ[n] ⟶ E) (u : (K.preimage b : SSet.{u}) ⟶ U), b ≫ z = e ≫ p ∧
      u ≫ q = K.fromPreimage b ∧ u ≫ θ = Subcomplex.ι _ ≫ e ∧
      Λ[n, i].ι ≫ e = a ≫ toRight z p q θ ∧
        Subcomplex.fromPreimage (K.preimage b) Λ[n, i].ι ≫ u = a' by
    obtain ⟨e, u, h₁, h₂, h₃, h₄, h₅⟩ := h
    obtain ⟨f, hf₁, hf₂, hf₃⟩ := exists_lift b e h₁ u h₂ h₃
    refine ⟨⟨f, hom_ext ?_ ?_ fun d t ht ht' ↦ ?_, hf₁⟩⟩
    · rw [Category.assoc, hf₁, sq.w]
    · rw [Category.assoc, hf₂, h₄]
    · have hb : b.app _ t.val ∈ K.obj (op ⦋d⦌) := by
        rw [← hf₁]
        exact ht
      exact (hf₃ d t.val hb ht).trans congr($(h₅).app _ ⟨t, hb⟩)
  obtain hV | hV := eq_top_or_le_horn (K.preimage b) hi
  · -- The simplex lies in `K`: lift to `U`.
    have hV' : (K.preimage b).preimage Λ[n, i].ι = ⊤ := by rw [hV]; rfl
    have : IsIso ((K.preimage b).preimage Λ[n, i].ι).ι := by
      rw [hV']
      infer_instance
    have : IsIso (K.preimage b).ι := by
      rw [hV]
      infer_instance
    have := (leftFibration_iff_hasLiftingProperty q).1 inferInstance i hi
    have sq' : CommSq (inv ((K.preimage b).preimage Λ[n, i].ι).ι ≫ a') Λ[n, i].ι q
        (inv (K.preimage b).ι ≫ K.fromPreimage b) := ⟨by
      rw [Category.assoc, IsIso.inv_comp_eq, ← cancel_mono K.ι]
      simp only [Category.assoc, ha₁, hb, IsIso.inv_hom_id_assoc]⟩
    refine ⟨sq'.lift ≫ θ, (K.preimage b).ι ≫ sq'.lift, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, hθ, sq'.fac_right_assoc, Category.assoc, reassoc_of% hb,
        IsIso.inv_hom_id_assoc]
    · rw [Category.assoc, sq'.fac_right, IsIso.hom_inv_id_assoc]
    · rw [Category.assoc]
    · rw [sq'.fac_left_assoc, Category.assoc, ha₂, IsIso.inv_hom_id_assoc]
    · rw [reassoc_of% hj, sq'.fac_left, IsIso.hom_inv_id_assoc]
  · have := (leftFibration_iff_hasLiftingProperty p).1 inferInstance i hi
    have sq' : CommSq (a ≫ toRight z p q θ) Λ[n, i].ι p (b ≫ z) :=
      ⟨by rw [Category.assoc, toRight_comp, ← Category.assoc, sq.w, Category.assoc]⟩
    let v : (K.preimage b : SSet.{u}) ⟶ ((K.preimage b).preimage Λ[n, i].ι) :=
      Subcomplex.lift (Subcomplex.homOfLE hV) (by
        rintro d _ ⟨x, rfl⟩
        exact x.property)
    have hv : v ≫ Subcomplex.ι _ = Subcomplex.homOfLE hV := Subcomplex.lift_ι _ _
    have hv' : Subcomplex.homOfLE hV ≫ Λ[n, i].ι = (K.preimage b).ι := rfl
    refine ⟨sq'.lift, v ≫ a', by simp, ?_, ?_, by simp, ?_⟩
    · rw [← cancel_mono K.ι, Category.assoc, Category.assoc, ha₁, reassoc_of% hv, reassoc_of% hv',
        hb]
    · rw [Category.assoc, ha₂, reassoc_of% hv, 
        ← reassoc_of% hv', sq'.fac_left]
    · have : Subcomplex.fromPreimage (K.preimage b) Λ[n, i].ι ≫ v = 𝟙 _ := by
        rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hv]
        rfl
      rw [reassoc_of% this]

variable (z p q θ) in
/-- The part of `gluing` over `K` is `U`. -/
theorem isPullback_left (hθ : θ ≫ p = q ≫ K.ι ≫ z) :
    ∃ g : U ⟶ gluing z p q θ, g ≫ toRight z p q θ = θ ∧ IsPullback g q (π z p q θ) K.ι ∧
      ∀ (n : ℕ) (x : U _⦋n⦌) (h), (toLeft z p q θ).app (op ⦋n⦌) ⟨g.app _ x, h⟩ = x := by
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_lift (z := z) (p := p) (q := q) (θ := θ) (q ≫ K.ι) θ
    (by rw [hθ, Category.assoc]) (Subcomplex.ι _) rfl rfl
  have hg (n : ℕ) (x : U _⦋n⦌) (h) : (toLeft z p q θ).app (op ⦋n⦌) ⟨g.app _ x, h⟩ = x :=
    hg₃ n x (q.app _ x).property h
  let r : U ⟶ K.preimage (π z p q θ) := Subcomplex.lift g (by
    rintro d _ ⟨x, rfl⟩
    change (g ≫ π z p q θ).app d x ∈ K.obj d
    rw [hg₁]
    exact (q.app _ x).property)
  have hr : r ≫ Subcomplex.ι _ = g := Subcomplex.lift_ι _ _
  have hr₁ : r ≫ toLeft z p q θ = 𝟙 _ := by
    ext ⟨⟨n⟩⟩ x
    exact hg n x _
  have hr₂ : toLeft z p q θ ≫ r = 𝟙 _ := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, hr, Category.id_comp]
    refine hom_ext ?_ ?_ fun n t _ _ ↦ hg n _ _
    · rw [Category.assoc, hg₁, toLeft_comp_assoc]
      rfl
    · rw [Category.assoc, hg₂, toLeft_comp_θ]
  have : IsIso r := ⟨toLeft z p q θ, hr₁, hr₂⟩
  refine ⟨g, hg₂, ?_, hg⟩
  have sq : IsPullback r q (K.fromPreimage (π z p q θ)) (𝟙 _) := .of_horiz_isIso ⟨by
    rw [← toLeft_comp, reassoc_of% hr₁, Category.comp_id]⟩
  have h := sq.paste_horiz (Subcomplex.isPullback_preimage K (π z p q θ))
  rw [Category.id_comp] at h
  rw [← hr]
  exact h

variable (z p q θ) in
/-- Away from `K`, the restriction of `gluing` along a map `w : W ⟶ B` is the pullback of `E`. -/
theorem isPullback_right {W E' : SSet.{u}} (w : W ⟶ B) (hw : K.preimage w = ⊥) {q' : E' ⟶ W}
    {e : E' ⟶ E} (sq : IsPullback e q' p (w ≫ z)) :
    ∃ g : E' ⟶ gluing z p q θ, g ≫ toRight z p q θ = e ∧ IsPullback g q' (π z p q θ) w := by
  have hE : K.preimage (q' ≫ w) = ⊥ := by
    refine le_bot_iff.1 fun d x hx ↦ ?_
    have : q'.app d x ∈ (K.preimage w).obj d := hx
    rw [hw] at this
    exact this
  obtain ⟨g, hg₁, hg₂, -⟩ := exists_lift (z := z) (p := p) (q := q) (θ := θ) (q' ≫ w) e
    (by rw [sq.w, Category.assoc]) (Subcomplex.homOfLE hE.le ≫ Subcomplex.isInitialBot.to _)
    (by
      ext d x
      exact (hE.le _ x.property).elim) (by
      ext d x
      exact (hE.le _ x.property).elim)
  refine ⟨g, hg₂, ⟨⟨hg₁⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun s ↦ sq.lift
    (s.fst ≫ toRight z p q θ) s.snd (by
      rw [Category.assoc, toRight_comp, s.condition_assoc])) (fun s ↦ ?_)
    (fun s ↦ sq.lift_snd _ _ _) fun s m h₁ h₂ ↦ sq.hom_ext ?_ ?_⟩⟩⟩
  · refine hom_ext ?_ ?_ fun n t ht ht' ↦ ?_
    · rw [Category.assoc, hg₁, sq.lift_snd_assoc, s.condition]
    · rw [Category.assoc, hg₂, sq.lift_fst]
    · have h : s.snd.app _ t ∈ (K.preimage w).obj (op ⦋n⦌) := by
        change (s.snd ≫ w).app _ t ∈ K.obj _
        rw [← s.condition]
        exact ht'
      rw [hw] at h
      exact h.elim
  · rw [sq.lift_fst, ← hg₂, reassoc_of% h₁]
  · rw [sq.lift_snd, h₂]

/-- Let `β : T ⟶ B`, let `G ⟶ T` be the pullback of `E` along `β ≫ z`, and suppose that its part
over the preimage of `K` is also the pullback of `U`, compatibly with `θ`. Then `G` is the pullback
of `gluing` along `β`. -/
lemma isPullback_of_isPullback {T G : SSet.{u}} (β : T ⟶ B) {e : G ⟶ E} {q' : G ⟶ T}
    (sq : IsPullback e q' p (β ≫ z)) (u : ((K.preimage β).preimage q' : SSet) ⟶ U)
    (hu : u ≫ θ = ((K.preimage β).preimage q').ι ≫ e)
    (sq' : IsPullback u ((K.preimage β).fromPreimage q') q (K.fromPreimage β)) :
    ∃ g : G ⟶ gluing z p q θ, g ≫ toRight z p q θ = e ∧ IsPullback g q' (π z p q θ) β := by
  obtain ⟨g, hg₁, hg₂, hg⟩ := exists_lift (z := z) (p := p) (q := q) (θ := θ) (q' ≫ β) e
    (by simpa using sq.w.symm) u sq'.w hu
  have ev {A₁ A₂ A₃ A₄ : SSet.{u}} {f₁ : A₁ ⟶ A₂} {f₂ : A₁ ⟶ A₃} {f₃ : A₂ ⟶ A₄} {f₄ : A₃ ⟶ A₄}
      (h : IsPullback f₁ f₂ f₃ f₄) (n) := (Limits.Types.isPullback_iff _ _ _ _).1
    (h.map ((CategoryTheory.evaluation _ _).obj n))
  refine ⟨g, hg₂, .of_forall_isPullback_app fun ⟨⟨n⟩⟩ ↦
    (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y ⟨h₁, h₂⟩ ↦ ?_, fun m t h ↦ ?_⟩⟩
  · exact congr($(hg₁).app _).symm.symm
  · refine (ev sq _).2.1 x y ⟨?_, h₂⟩
    refine congr($(hg₂).app _ x).symm.trans (Eq.trans ?_ congr($(hg₂).app _ y))
    exact congrArg ((toRight z p q θ).app _) h₁
  · obtain ⟨x, hx, hx'⟩ := (ev sq (op ⦋n⦌)).2.2 ((toRight z p q θ).app _ m) t
      (congr($(toRight_comp z p q θ).app _ m).trans (congrArg (z.app _) h))
    refine ⟨x, ext_simplex z p q θ ?_ ?_ fun k f h₁ h₂ ↦ ?_, hx'⟩
    · exact congr($(hg₁).app _ x).trans ((congrArg (β.app _) hx').trans h.symm)
    · exact congr($(hg₂).app _ x).trans hx
    · have h₂' : β.app _ (T.map f.op t) ∈ K.obj (op ⦋k⦌) := by
        have := h₂
        change (π z p q θ).app _ ((gluing z p q θ : SSet.{u}).map f.op m) ∈ K.obj _ at this
        rw [NatTrans.naturality_apply] at this ⊢
        rwa [← h]
      let v := (toLeft z p q θ).app _ ⟨(gluing z p q θ : SSet.{u}).map f.op m, h₂⟩
      obtain ⟨y, hy, hy'⟩ := (ev sq' (op ⦋k⦌)).2.2 v ⟨T.map f.op t, h₂'⟩ (by
        refine congr($(toLeft_comp z p q θ).app _ ⟨_, h₂⟩).trans (Subtype.ext ?_)
        change (π z p q θ).app _ ((gluing z p q θ : SSet.{u}).map f.op m) = β.app _ (T.map f.op t)
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
        exact congrArg _ h)
      have hyx : y.val = G.map f.op x := by
        refine (ev sq _).2.1 _ _ ⟨?_, ?_⟩
        · refine congr($(hu).app _ y).symm.trans ((congrArg (θ.app _) hy).trans ?_)
          refine congr($(toLeft_comp_θ z p q θ).app _ ⟨_, h₂⟩).trans ?_
          refine (NatTrans.naturality_apply (toRight z p q θ) f.op m).trans ?_
          exact (congrArg (E.map f.op) hx).symm.trans (NatTrans.naturality_apply e f.op x).symm
        · refine (congrArg Subtype.val hy').trans ?_
          exact (congrArg (T.map f.op) hx').symm.trans (NatTrans.naturality_apply q' f.op x).symm
      obtain ⟨y, hy₀⟩ := y
      obtain rfl : y = G.map f.op x := hyx
      have h₁' : (gluing z p q θ : SSet.{u}).map f.op (g.app _ x) = g.app _ (G.map f.op x) :=
        (NatTrans.naturality_apply g f.op x).symm
      have hy₁ : (q' ≫ β).app _ (G.map f.op x) ∈ K.obj (op ⦋k⦌) := hy₀
      have hv : u.app _ ⟨G.map f.op x, hy₁⟩ = v := hy
      refine Eq.trans ?_ hv
      have key (m' : (gluing z p q θ : SSet.{u}) _⦋k⦌) (hm : m' = g.app _ (G.map f.op x)) (hm') :
          (toLeft z p q θ).app _ ⟨m', hm'⟩ = u.app _ ⟨G.map f.op x, hy₁⟩ := by
        subst hm
        exact hg k _ hy₁ hm'
      exact key _ h₁' _

end gluing

end SSet
