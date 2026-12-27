/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.LocalDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Correspondence
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Entry
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.PullbackCriterion

/-!
# Restricting the last object of a chain of correspondences to one entry

A simplex of `Corr(C, E)^⊗` is a diagram of tuples indexed by the intervals `[i, j]` in a finite
ordinal. For an entry `a` of the tuple at the last object, the tuple at `[i, j]` with `j` the last
element has a corresponding entry, since it is identified with that of the last object. Replacing
these tuples by these entries gives a new simplex (`SSet.corrOperad.lastEntry`), whose last object
is the entry `a`.

More generally, let `θ : ⦋m⦌ ⟶ ⦋n⦌` be monotone, and let `S` be an upwards closed set of elements
which `θ` sends to the last element. We pull back a simplex along `θ` and replace the tuples at the
intervals `[i, j]` with `j` in `S`. This construction is compatible with restriction in `m`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TauCeti

namespace SSet.corrOperad

open corr tuple

variable {n m l : SimplexCategory}

section

variable {B : Index.{u} n ⥤ FinPointed.{u}ᵒᵖ}

private lemma act_map_congr {I J K : Index.{u} n} (h : J = K) (f : I ⟶ J) (g : I ⟶ K) (a : ℕ) :
    (B.map f).unop.act a = (B.map g).unop.act a := by
  subst h
  rw [Subsingleton.elim f g]

private lemma interval_congr {i j : Fin (n.len + 1)} (h : i = j) :
    interval.{u} i i le_rfl = interval j j le_rfl := by
  subst h
  rfl

lemma _root_.SSet.corr.IsLocal.isIso_map (hB : IsLocal B) {I J : Index.{u} n} (f : I ⟶ J)
    (h : I.top = J.top) : IsIso (B.map f) := by
  have := hB.isIso_toTop J
  have h₁ : B.map f ≫ B.map (toTop J) =
      B.map (toTop I) ≫ B.map (eqToHom (interval_congr h)) := by
    rw [← B.map_comp, ← B.map_comp]
    exact congrArg B.map (Subsingleton.elim _ _)
  have := hB.isIso_toTop I
  have : IsIso (B.map f ≫ B.map (toTop J)) := h₁ ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (B.map (toTop J))

lemma act_injective {X Y : FinPointed.{u}ᵒᵖ} (f : X ⟶ Y) [IsIso f] {a b : ℕ}
    (ha : a < Y.unop.len + 1) (hb : b < Y.unop.len + 1) (h : f.unop.act a = f.unop.act b) :
    a = b := by
  have H (c : ℕ) (hc : c < Y.unop.len + 1) : (inv f).unop.act (f.unop.act c) = c := by
    rw [← FinPointed.act_comp, ← unop_comp, IsIso.inv_hom_id]
    exact FinPointed.act_id_of_lt hc
  rw [← H a ha, h, H b hb]

/-- A monotone map together with an upwards closed set of elements sent to the last element. -/
structure IsLast (θ : m ⟶ n) (S : Fin (m.len + 1) → Prop) : Prop where
  mono {i j : Fin (m.len + 1)} (h : i ≤ j) : S i → S j
  eq_last {j : Fin (m.len + 1)} : S j → θ.toOrderHom j = Fin.last n.len

lemma IsLast.comp {θ : m ⟶ n} {S : Fin (m.len + 1) → Prop} (H : IsLast θ S) (φ : l ⟶ m) :
    IsLast (φ ≫ θ) (S ∘ φ.toOrderHom) where
  mono h := H.mono (φ.toOrderHom.monotone h)
  eq_last h := H.eq_last h

/-- The element at an interval corresponding to an element at its upper endpoint. -/
def lastElement (B : Index.{u} n ⥤ FinPointed.{u}ᵒᵖ) (a : ℕ) (I : Index.{u} n) : ℕ :=
  (B.map (toTop I)).unop.act a

lemma act_lastElement {I J : Index.{u} n} (f : I ⟶ J) (h : I.top = J.top) (a : ℕ) :
    (B.map f).unop.act (lastElement B a J) = lastElement B a I := by
  refine (IsEntry.act_comp B f (toTop J) a).symm.trans ?_
  exact act_map_congr (interval_congr h).symm _ _ a

/-- An element of the pointed set at the last object. -/
structure IsLastElement (B : Index.{u} n ⥤ FinPointed.{u}ᵒᵖ) (a : ℕ) : Prop where
  lt : a < (B.obj (interval (Fin.last n.len) (Fin.last n.len) le_rfl)).unop.len + 1
  ne_zero : a ≠ 0

variable {θ : m ⟶ n} {S : Fin (m.len + 1) → Prop} {a : ℕ}

lemma isEntry_lastElement (hB : IsLocal B) (H : IsLast θ S) (ha : IsLastElement B a) :
    IsEntry (indexMap θ ⋙ B) (fun v ↦ S v.top)
      (fun v ↦ lastElement B a ((indexMap θ).obj v)) := by
  have ht {v w : Index.{u} m} (f : v ⟶ w) (hw : S w.top) :
      ((indexMap θ).obj v).top = ((indexMap θ).obj w).top :=
    (H.eq_last (H.mono (leOfHom f).2 hw)).trans (H.eq_last hw).symm
  refine ⟨fun f ↦ H.mono (leOfHom f).2, fun {v} hv h ↦ ?_,
    fun f hw ↦ act_lastElement _ (ht f hw) a, fun {v w} f hw b hb h ↦ ?_⟩
  · have := hB.isIso_toTop ((indexMap θ).obj v)
    refine ha.ne_zero (act_injective (B.map (toTop ((indexMap θ).obj v))) ?_ (Nat.succ_pos _)
      (h.trans (FinPointed.Hom.act_zero _).symm))
    have hl : ((indexMap θ).obj v).top = Fin.last n.len := H.eq_last hv
    rw [interval_congr hl]
    exact ha.lt
  · have := hB.isIso_map ((indexMap θ).map f) (ht f hw)
    exact act_injective (B.map ((indexMap θ).map f)) hb (FinPointed.Hom.act_lt _ _)
      (h.trans (act_lastElement _ (ht f hw) a).symm)

end

variable {C : SSet.{u}} (s : shape.obj n ⟶ tuple C)

/-- The pointed sets underlying a diagram of tuples indexed by intervals. -/
noncomputable abbrev base : Index.{u} n ⥤ FinPointed.{u}ᵒᵖ := functorOfDiagram (s ≫ tuple.proj C)

variable {s} {θ : m ⟶ n} {S : Fin (m.len + 1) → Prop} {a : ℕ}

/-- The diagram obtained from `s` by restriction along `θ` and replacement of the tuples at the
intervals with upper endpoint in `S` by their entries corresponding to `a`. -/
noncomputable def lastEntry (hB : IsLocal (base s)) (H : IsLast θ S)
    (ha : IsLastElement (base s) a) : shape.obj m ⟶ tuple C :=
  entry (indexMap θ) s (nerveMap_functorOfDiagram _).symm (isEntry_lastElement hB H ha)

lemma lastEntry_proj (hB : IsLocal (base s)) (H : IsLast θ S) (ha : IsLastElement (base s) a) :
    lastEntry hB H ha ≫ tuple.proj C = nerveMap (isEntry_lastElement hB H ha).functor :=
  entry_proj (indexMap θ) s _ (isEntry_lastElement hB H ha)

lemma lastEntry_congr (hB : IsLocal (base s)) {θ' : m ⟶ n} (hθ : θ = θ')
    {S' : Fin (m.len + 1) → Prop} (hS : S = S') (H : IsLast θ S) (ha : IsLastElement (base s) a) :
    lastEntry hB H ha = lastEntry hB (hθ ▸ hS ▸ H : IsLast θ' S') ha := by
  subst hθ hS
  rfl

lemma map_lastEntry (hB : IsLocal (base s)) (H : IsLast θ S) (ha : IsLastElement (base s) a)
    (φ : l ⟶ m) : shape.map φ ≫ lastEntry hB H ha = lastEntry hB (H.comp φ) ha :=
  map_entry (indexMap θ) s _ (isEntry_lastElement hB H ha) (indexMap φ)

lemma lastEntry_of_notMem (hB : IsLocal (base s)) (H : IsLast θ S)
    (ha : IsLastElement (base s) a) (hS : ∀ j, ¬ S j) :
    lastEntry hB H ha = shape.map θ ≫ s := by
  have h : (nerveMap (indexMap θ) ≫ s) ≫ tuple.proj C = nerveMap (indexMap θ ⋙ base s) :=
    congrArg (nerveMap (indexMap θ) ≫ ·) (nerveMap_functorOfDiagram (s ≫ tuple.proj C)).symm
  refine (entry_comp (𝟭 _) (indexMap θ) s _ h (isEntry_lastElement hB H ha)).symm.trans ?_
  exact entry_of_notMem _ h _ fun v ↦ hS _

end SSet.corrOperad
