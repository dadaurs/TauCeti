/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.TowerSection.Basic

/-!
# Finite shifts of a tower

A section is determined up to canonical isomorphism by any tail. One recovers the
omitted stages by applying the transition functors. This is the ordinary categorical
part of shifting a Stefanich tower in Scholze, *Geometry and Higher Category Theory*,
Proposition 6.4. Identifying the shifted tower with a tower of relative algebras is a
separate step.
-/

@[expose] public section

universe v u

namespace CategoryTheory.TowerSection

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] (R : ∀ n, C (n + 1) ⥤ C n)

/-- Discard level zero of a section. -/
@[simps obj_obj obj_step map_app]
def tail : TowerSection R ⥤ TowerSection (C := fun n ↦ C (n + 1)) (fun n ↦ R (n + 1)) where
  obj X := ⟨fun n ↦ X.obj (n + 1), fun n ↦ X.step (n + 1)⟩
  map f := ⟨fun n ↦ f.app (n + 1), fun n ↦ f.comm (n + 1)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Recover the first level by restriction, taking the identity as comparison. -/
def prepend : TowerSection (C := fun n ↦ C (n + 1)) (fun n ↦ R (n + 1)) ⥤ TowerSection R where
  obj X :=
    { obj := fun
        | 0 => (R 0).obj (X.obj 0)
        | n + 1 => X.obj n
      step := fun
        | 0 => Iso.refl _
        | n + 1 => X.step n }
  map f :=
    { app := fun
        | 0 => (R 0).map (f.app 0)
        | n + 1 => f.app n
      comm := fun
        | 0 => (Category.id_comp _).trans (Category.comp_id _).symm
        | n + 1 => f.comm n }
  map_id _ := hom_ext fun
    | 0 => (R 0).map_id _
    | _ + 1 => rfl
  map_comp _ _ := hom_ext fun
    | 0 => (R 0).map_comp _ _
    | _ + 1 => rfl

/-- The comparison at zero identifies a section with its reconstruction from the tail. -/
def tailPrependIso : 𝟭 (TowerSection R) ≅ tail R ⋙ prepend R :=
  NatIso.ofComponents (fun X ↦ isoMk (fun
    | 0 => X.step 0
    | _ + 1 => Iso.refl _) (fun
    | 0 => by
      change (X.step 0).hom ≫ (R 0).map (𝟙 _) = (X.step 0).hom ≫ 𝟙 _
      rw [Functor.map_id]
    | n + 1 => by
      change (X.step (n + 1)).hom ≫ (R (n + 1)).map (𝟙 _) = 𝟙 _ ≫ (X.step (n + 1)).hom
      simp)) fun f ↦ hom_ext fun
        | 0 => (f.comm 0).symm
        | _ + 1 => (Category.comp_id _).trans (Category.id_comp _).symm

/-- Truncating a tower at level one gives an equivalent category of sections. -/
def tailEquivalence : TowerSection R ≌
    TowerSection (C := fun n ↦ C (n + 1)) (fun n ↦ R (n + 1)) where
  functor := tail R
  inverse := prepend R
  unitIso := tailPrependIso R
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

instance : (tail R).IsEquivalence := (tailEquivalence R).isEquivalence_functor

/-- Restrict a section to the levels starting at `k`. -/
@[simps obj_obj obj_step map_app]
def drop (k : ℕ) : TowerSection R ⥤
    TowerSection (C := fun n ↦ C (k + n)) (fun n ↦ R (k + n)) where
  obj X := ⟨fun n ↦ X.obj (k + n), fun n ↦ X.step (k + n)⟩
  map f := ⟨fun n ↦ f.app (k + n), fun n ↦ f.comm (k + n)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

namespace dropEquivalence

-- To induct on the shift, we need to replace the index function `n ↦ (k + 1) + n`
-- by `n ↦ k + (n + 1)`. These agree propositionally but not definitionally.
/-- Transition functor at a propositionally equal successor index. -/
def transition {i j : ℕ} (h : i + 1 = j) : C j ⥤ C i := by
  subst j
  exact R i

/-- Comparison at a propositionally equal successor index. -/
def transitionIso {i j : ℕ} (h : i + 1 = j) :
    evaluation R i ≅ evaluation R j ⋙ transition R h := by
  subst j
  exact comparison R i

/-- Restriction along any indexing function preserving successors. -/
def reindex (f : ℕ → ℕ) (hf : ∀ n, f n + 1 = f (n + 1)) :
    TowerSection R ⥤ TowerSection (C := fun n ↦ C (f n)) (fun n ↦ transition R (hf n)) where
  obj X := ⟨fun n ↦ X.obj (f n), fun n ↦ (transitionIso R (hf n)).app X⟩
  map g := ⟨fun n ↦ g.app (f n), fun n ↦ ((transitionIso R (hf n)).hom.naturality g).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Iterate the tail equivalence while keeping track of the forward functor. -/
def reindexEquivalence (k : ℕ) (f : ℕ → ℕ) (hf : ∀ n, f n + 1 = f (n + 1))
    (h : f = fun n ↦ k + n) :
    { e : TowerSection R ≌
      TowerSection (C := fun n ↦ C (f n)) (fun n ↦ transition R (hf n)) //
      e.functor = reindex R f hf } := by
  induction k generalizing f with
  | zero =>
    have he : f = id := h.trans (funext Nat.zero_add)
    clear h
    subst f
    exact ⟨Equivalence.refl, rfl⟩
  | succ k ih =>
    have he : f = fun n ↦ k + (n + 1) := h.trans (funext (Nat.succ_add k))
    clear h
    subst f
    let e := ih (fun n ↦ k + n) (fun _ ↦ rfl) rfl
    refine ⟨e.val.trans (tailEquivalence (C := fun n ↦ C (k + n)) (fun n ↦ R (k + n))), ?_⟩
    exact congrArg (fun F ↦ F ⋙ tail (C := fun n ↦ C (k + n)) (fun n ↦ R (k + n))) e.property

end dropEquivalence

/-- Deleting any finite initial segment of a tower is an equivalence. The inverse
iterates `prepend` and requires no adjunctions on the transition functors. -/
def dropEquivalence (k : ℕ) :
    TowerSection R ≌ TowerSection (C := fun n ↦ C (k + n)) (fun n ↦ R (k + n)) :=
  let e := dropEquivalence.reindexEquivalence R k (fun n ↦ k + n) (fun _ ↦ rfl) rfl
  e.val.changeFunctor (G := drop R k) (eqToIso e.property)

instance (k : ℕ) : (drop R k).IsEquivalence :=
  (dropEquivalence R k).isEquivalence_functor

@[simp]
lemma dropEquivalence_functor (k : ℕ) : (dropEquivalence R k).functor = drop R k := rfl

@[simp]
lemma drop_comp_evaluation (k n : ℕ) :
    drop R k ⋙ evaluation (C := fun i ↦ C (k + i)) (fun i ↦ R (k + i)) n =
      evaluation R (k + n) := rfl

@[simp]
lemma tail_comp_evaluation (n : ℕ) :
    tail R ⋙ evaluation (C := fun i ↦ C (i + 1)) (fun i ↦ R (i + 1)) n =
      evaluation R (n + 1) := rfl

end CategoryTheory.TowerSection
