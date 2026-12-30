/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import TauCeti.CategoryTheory.Category.Pointed.MarkedTwo
import Mathlib.Tactic.FinCases

/-!
# Algebras in modules, in the homotopy category

Let `B` be a commutative algebra in the modules over a commutative algebra `A`. Then the action
`A ⊗ B ⟶ B` is the composite of `f ⊗ B : A ⊗ B ⟶ B ⊗ B` and the multiplication of `B`, where
`f : A ⟶ B` is the map given by `a ↦ a • 1`. In terms of the unit object `A` of the modules,
this map is the map from the initial algebra. We prove this statement for functors on
`MarkedFinPointed × Fin_*` with values in a category over `Fin_*` which satisfy the Segal condition.
It is applied to homotopy categories of symmetric monoidal quasicategories.

## Main definitions

* `TauCeti.IsSegalCone`: a family of morphisms `y ⟶ z j` such that morphisms to `y` over a given
  morphism of the base are families of morphisms to the `z j`.
* `TauCeti.MarkedFinPointed.IsSegalAction`: the Segal condition for functors on
  `MarkedFinPointed × Fin_*`.

## Main results

* `TauCeti.MarkedFinPointed.IsSegalAction.exists_action_eq`: `a • b = f a * b`.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.4.1.7.
-/

public section

universe u v w v' w'

open CategoryTheory

namespace TauCeti

section IsSegalCone

variable {𝒳 : Type w} [Category.{v} 𝒳] {ℱ : Type w'} [Category.{v'} ℱ]

/-- A family of morphisms `r j : y ⟶ z j` in a category over `ℱ` is a *Segal cone* if a morphism
`x ⟶ y` over a given morphism of `ℱ` is the same as a family of morphisms `x ⟶ z j` over the
composites. -/
def IsSegalCone (Q : 𝒳 ⥤ ℱ) {J : Type*} {y : 𝒳} {z : J → 𝒳} (r : ∀ j, y ⟶ z j) : Prop :=
  ∀ ⦃x : 𝒳⦄ (f : Q.obj x ⟶ Q.obj y) (g : ∀ j, x ⟶ z j), (∀ j, Q.map (g j) = f ≫ Q.map (r j)) →
    ∃! h : x ⟶ y, Q.map h = f ∧ ∀ j, h ≫ r j = g j

namespace IsSegalCone

variable {Q : 𝒳 ⥤ ℱ} {J : Type*} {y : 𝒳} {z : J → 𝒳} {r : ∀ j : J, y ⟶ z j}

lemma hom_ext (h : IsSegalCone Q r) {x : 𝒳} {f g : x ⟶ y} (hQ : Q.map f = Q.map g)
    (hr : ∀ j, f ≫ r j = g ≫ r j) : f = g :=
  (h (Q.map f) (fun j ↦ f ≫ r j) fun _ ↦ Q.map_comp _ _).unique ⟨rfl, fun _ ↦ rfl⟩
    ⟨hQ.symm, fun j ↦ (hr j).symm⟩

lemma exists_hom (h : IsSegalCone Q r) {x : 𝒳} (f : Q.obj x ⟶ Q.obj y) (g : ∀ j, x ⟶ z j)
    (hg : ∀ j, Q.map (g j) = f ≫ Q.map (r j)) : ∃ k : x ⟶ y, Q.map k = f ∧ ∀ j, k ≫ r j = g j :=
  (h f g hg).exists

section IsHomLift

variable {a b : ℱ} {x : 𝒳}

/-- Two lifts of the same morphism are equal if their composites with a Segal cone are. -/
lemma hom_ext_of_isHomLift (h : IsSegalCone Q r) (k : a ⟶ b) {f g : x ⟶ y}
    [Q.IsHomLift k f] [Q.IsHomLift k g] (hr : ∀ j, f ≫ r j = g ≫ r j) : f = g :=
  h.hom_ext ((IsHomLift.fac' Q k f).trans (IsHomLift.fac' Q k g).symm) hr

/-- The existence of morphisms to a Segal cone, for lifts of given morphisms. -/
lemma exists_isHomLift (h : IsSegalCone Q r) {c : J → ℱ} (s : ∀ j, b ⟶ c j)
    [∀ j, Q.IsHomLift (s j) (r j)] (k : a ⟶ b) (hx : Q.obj x = a) (hy : Q.obj y = b)
    (g : ∀ j, x ⟶ z j) [∀ j, Q.IsHomLift (k ≫ s j) (g j)] :
    ∃ f : x ⟶ y, Q.IsHomLift k f ∧ ∀ j, f ≫ r j = g j := by
  subst hx hy
  obtain ⟨f, rfl, hf⟩ := h.exists_hom k g fun j ↦ by
    rw [IsHomLift.fac' Q (k ≫ s j) (g j), IsHomLift.fac' Q (s j) (r j)]
    simp
  exact ⟨f, .map f, hf⟩

/-- A criterion for Segal cones in terms of lifts of given morphisms. -/
lemma of_isHomLift {c : J → ℱ} (s : ∀ j, b ⟶ c j) [∀ j, Q.IsHomLift (s j) (r j)]
    (hy : Q.obj y = b) (H : ∀ ⦃x : 𝒳⦄ (k : Q.obj x ⟶ b) (g : ∀ j, x ⟶ z j),
      (∀ j, Q.IsHomLift (k ≫ s j) (g j)) →
        ∃! f : x ⟶ y, Q.IsHomLift k f ∧ ∀ j, f ≫ r j = g j) : IsSegalCone Q r := by
  subst hy
  intro x k g hg
  have hg' (j) : Q.IsHomLift (k ≫ s j) (g j) := by
    refine IsHomLift.of_fac' _ _ _ rfl (IsHomLift.codomain_eq Q (s j) (r j)) ?_
    rw [hg, IsHomLift.fac' Q (s j) (r j)]
    simp
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := H k g hg'
  refine ⟨f, ⟨(IsHomLift.eq_of_isHomLift Q k f).symm, hf'⟩, fun f' hf'' ↦ hu f' ⟨?_, hf''.2⟩⟩
  rw [← hf''.1]
  exact .map f'

end IsHomLift

/-- The Segal condition does not depend on the index set. -/
lemma of_equiv {J' : Type*} (e : J' ≃ J) (h : IsSegalCone Q fun j ↦ r (e j)) : IsSegalCone Q r := by
  intro x f g hg
  obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := h f (fun j ↦ g (e j)) fun j ↦ hg (e j)
  exact ⟨k, ⟨hk, e.forall_congr_right.1 hk'⟩, fun l hl ↦ hu l ⟨hl.1, fun j ↦ hl.2 (e j)⟩⟩

end IsSegalCone

end IsSegalCone

namespace MarkedFinPointed

/-- The smash product of a marked finite pointed set and a finite pointed set. -/
@[expose, simps!]
def smashForget : MarkedFinPointed.{u} × FinPointed.{u} ⥤ FinPointed.{u} :=
  forget.prod (𝟭 _) ⋙ FinPointed.smash

/-- The set `{a, m}` marked at `m`, the shape of an algebra acting on a module. -/
abbrev actionShape : MarkedFinPointed.{u} := mod (.mk 1)

/-- The set `{m}` marked at `m`, the shape of a module. -/
abbrev modShape : MarkedFinPointed.{u} := mod (.mk 0)

/-- The set `{a}`, the shape of an algebra. -/
abbrev algShape : MarkedFinPointed.{u} := null (.mk 1)

/-- The projection to the algebra. -/
@[expose]
def toAlg : actionShape.{u} ⟶ algShape :=
  ⟨⟨![0, 1, 0], rfl⟩, rfl⟩

/-- The projection to the module. -/
@[expose]
def toModule : actionShape.{u} ⟶ modShape :=
  ⟨⟨![0, 0, 1], rfl⟩, rfl⟩

/-- The action. -/
@[expose]
def action : actionShape.{u} ⟶ modShape :=
  ⟨⟨![0, 1, 1], rfl⟩, rfl⟩

/-- The inclusion of the module. -/
@[expose]
def fromModule : modShape.{u} ⟶ actionShape :=
  ⟨⟨![0, 2], rfl⟩, rfl⟩

lemma fromModule_action : fromModule.{u} ≫ action = 𝟙 _ :=
  hom_ext (FinPointed.hom_ext (by decide))

lemma fromModule_toModule : fromModule.{u} ≫ toModule = 𝟙 _ :=
  hom_ext (FinPointed.hom_ext (by decide))

/-- The fold map of `⟨2⟩`. -/
@[expose]
def foldTwo : FinPointed.mk.{u} 2 ⟶ .mk 1 := ⟨![0, 1, 1], rfl⟩

/-- The projections `⟨2⟩ ⟶ ⟨1⟩`. -/
@[expose]
def projTwo : Fin 2 → (FinPointed.mk.{u} 2 ⟶ .mk 1) :=
  ![⟨![0, 1, 0], rfl⟩, ⟨![0, 0, 1], rfl⟩]

lemma foldTwo_eq : foldTwo.{u} = FinPointed.fold (.mk 2) := by
  refine FinPointed.hom_ext fun i ↦ .trans ?_ (FinPointed.fold_toFun (n := .mk 2) i).symm
  revert i
  decide

lemma projTwo_eq (j : Fin 2) : projTwo.{u} j = FinPointed.ρ (n := .mk 2) j := by
  refine FinPointed.hom_ext fun i ↦ .trans ?_ (FinPointed.ρ_toFun (n := .mk 2) j i).symm
  revert i j
  decide

lemma isInert_projTwo (j : Fin 2) : (projTwo.{u} j).IsInert := by
  refine (FinPointed.Hom.isInert_iff _).2 ?_
  revert j
  unfold ExistsUnique
  decide

lemma existsUnique_projTwo : ∀ i : Fin 2, ∃! j, (projTwo.{u} j).toFun i.succ ≠ 0 := by
  unfold ExistsUnique
  decide

private lemma eq_of_incl_comp {b : MarkedFinPointed.{u}} {f g : actionShape ⟶ b}
    (h : ∀ i : Fin 2, (incl (.mk 1) false ≫ f.hom).toFun i = g.hom.toFun i.castSucc) : f = g :=
  ofBool_hom_ext (n := .mk 1) (t := false) (FinPointed.hom_ext fun i ↦ (h i).trans
    (congrArg g.hom.toFun (incl_false_toFun (.mk 1) i).symm))

/-- The projection to the algebra comes from the objects without action. -/
lemma linear_map_toNull : linear.map toNull = toAlg.{u} := by
  refine eq_of_incl_comp fun i ↦ ?_
  refine (congrArg (FinPointed.Hom.toFun · i) (incl_linear_map toNull)).trans ?_
  refine (congrArg (FinPointed.Hom.toFun · i) ((Category.id_comp _).trans (incl_true _))).trans ?_
  fin_cases i <;> rfl

/-- The projection to the module comes from the objects without action. -/
lemma linear_map_toMod : linear.map toMod = toModule.{u} := by
  refine eq_of_incl_comp fun i ↦ ?_
  refine (congrArg (FinPointed.Hom.toFun · i) (incl_linear_map toMod)).trans ?_
  refine (incl_false_toFun (.mk 0) _).trans ?_
  fin_cases i <;> rfl

/-- The action is the counit of the adjunction which forgets the marked point. -/
lemma linearAdjunction_counit_app_modShape : linearAdjunction.counit.app modShape = action.{u} := by
  refine eq_of_incl_comp fun i ↦ ?_
  refine (congrArg (FinPointed.Hom.toFun · i) (incl_linearAdjunction_counit_app modShape)).trans ?_
  fin_cases i <;> rfl

lemma smashForget_map_toAlg : smashForget.map (X := (actionShape, .mk 1)) (Y := (algShape, .mk 1))
    (toAlg.{u}, 𝟙 _) = projTwo 0 := by
  rw [projTwo_eq, ← linear_map_toNull]
  exact smash_linear_map_toNull

lemma smashForget_map_toModule : smashForget.map (X := (actionShape, .mk 1))
    (Y := (modShape, .mk 1)) (toModule.{u}, 𝟙 _) = projTwo 1 := by
  rw [projTwo_eq, ← linear_map_toMod]
  exact smash_linear_map_toMod

lemma smashForget_map_action : smashForget.map (X := (actionShape, .mk 1)) (Y := (modShape, .mk 1))
    (action.{u}, 𝟙 _) = foldTwo := by
  rw [foldTwo_eq, ← linearAdjunction_counit_app_modShape]
  exact smash_linearAdjunction_counit

/-- The Segal condition for a functor on `MarkedFinPointed × Fin_*` over the smash product: families
of inert maps to sets with one element which form a bijection exhibit the value as a product. -/
@[expose]
def IsSegalAction {𝒳 : Type w} [Category.{v} 𝒳] (Q : 𝒳 ⥤ FinPointed.{u})
    (Φ : MarkedFinPointed.{u} × FinPointed.{u} ⥤ 𝒳) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃y : MarkedFinPointed.{u} × FinPointed.{u}⦄
    (z : Fin n → MarkedFinPointed.{u} × FinPointed.{u}) (r : ∀ j, y ⟶ z j),
    (∀ j, (smashForget.obj (z j)).len = 1) → (∀ j, (smashForget.map (r j)).IsInert) →
    (∀ x : Fin ((smashForget.obj y).len + 1), x ≠ 0 →
      ∃! j, (smashForget.map (r j)).toFun x ≠ 0) → IsSegalCone Q fun j ↦ Φ.map (r j)

namespace IsSegalAction

/-- The set `{a, m}` marked at `m`. -/
private abbrev P : MarkedFinPointed.{u} := actionShape

private abbrev N : MarkedFinPointed.{u} := algShape

private abbrev L : MarkedFinPointed.{u} := modShape

private abbrev O : MarkedFinPointed.{u} := null (.mk 0)

private abbrev I : FinPointed.{u} := .mk 1

private abbrev II : FinPointed.{u} := .mk 2

private abbrev Z : FinPointed.{u} := .mk 0

private def toO : P.{u} ⟶ O := ⟨⟨fun _ ↦ 0, rfl⟩, rfl⟩

private def fromO : O ⟶ N.{u} := ⟨⟨fun _ ↦ 0, rfl⟩, rfl⟩

private def incl₂ : Fin 2 → (I.{u} ⟶ II) := ![⟨![0, 1], rfl⟩, ⟨![0, 2], rfl⟩]

private def toZ : I.{u} ⟶ Z := ⟨fun _ ↦ 0, rfl⟩

private def fromZ : Z.{u} ⟶ I := ⟨fun _ ↦ 0, rfl⟩

private def S₂ : Fin 2 → MarkedFinPointed.{u} := ![N, L]

private def toS₂ : ∀ j : Fin 2, P.{u} ⟶ S₂ j
  | 0 => toAlg
  | 1 => toModule

private def fst₂ : Fin 4 → Fin 2 := ![0, 0, 1, 1]

private def snd₂ : Fin 4 → Fin 2 := ![0, 1, 0, 1]

private def zeroI : I.{u} ⟶ I := toZ ≫ fromZ

private def dlt : Fin 2 → Fin 2 → (I.{u} ⟶ I) := ![![𝟙 I, zeroI], ![zeroI, 𝟙 I]]

private abbrev mk₂ {A A' : MarkedFinPointed.{u}} {B B' : FinPointed.{u}} (f : A ⟶ A')
    (g : B ⟶ B') : ((A, B) : MarkedFinPointed.{u} × FinPointed.{u}) ⟶ (A', B') := (f, g)

variable {𝒳 : Type w} [Category.{v} 𝒳] {Q : 𝒳 ⥤ FinPointed.{u}}
  {Φ : MarkedFinPointed.{u} × FinPointed.{u} ⥤ 𝒳} (e : Φ ⋙ Q ≅ smashForget)

/-- A morphism between values of `Φ` lies over a map between the smash products. -/
private def Over {x y : MarkedFinPointed.{u} × FinPointed.{u}} (f : Φ.obj x ⟶ Φ.obj y)
    (k : smashForget.obj x ⟶ smashForget.obj y) : Prop :=
  Q.map f ≫ e.hom.app y = e.hom.app x ≫ k

private lemma over_map {x y : MarkedFinPointed.{u} × FinPointed.{u}} (f : x ⟶ y) :
    Over e (Φ.map f) (smashForget.map f) :=
  e.hom.naturality f

private lemma over_id {x : MarkedFinPointed.{u} × FinPointed.{u}} :
    Over e (𝟙 (Φ.obj x)) (𝟙 (smashForget.obj x)) := by
  simp [Over]

private lemma Over.comp {x y z : MarkedFinPointed.{u} × FinPointed.{u}} {f : Φ.obj x ⟶ Φ.obj y}
    {g : Φ.obj y ⟶ Φ.obj z} {k k'} (h : Over e f k) (h' : Over e g k') :
    Over e (f ≫ g) (k ≫ k') := by
  rw [Over] at *
  rw [Functor.map_comp, Category.assoc, h', reassoc_of% h]

private lemma hom_ext {n : ℕ} {x y : MarkedFinPointed.{u} × FinPointed.{u}}
    {z : Fin n → MarkedFinPointed.{u} × FinPointed.{u}} {r : ∀ j, y ⟶ z j}
    (h : IsSegalCone Q fun j ↦ Φ.map (r j)) {f g : Φ.obj x ⟶ Φ.obj y} {k}
    (hf : Over e f k) (hg : Over e g k) (hr : ∀ j, f ≫ Φ.map (r j) = g ≫ Φ.map (r j)) : f = g :=
  h.hom_ext ((cancel_mono (e.hom.app y)).1 (Eq.trans hf (Eq.symm hg))) hr

private lemma exists_hom {n : ℕ} {x y : MarkedFinPointed.{u} × FinPointed.{u}}
    {z : Fin n → MarkedFinPointed.{u} × FinPointed.{u}} {r : ∀ j, y ⟶ z j}
    (h : IsSegalCone Q fun j ↦ Φ.map (r j)) (k : smashForget.obj x ⟶ smashForget.obj y)
    (g : ∀ j, Φ.obj x ⟶ Φ.obj (z j)) (hg : ∀ j, Over e (g j) (k ≫ smashForget.map (r j))) :
    ∃ f : Φ.obj x ⟶ Φ.obj y, Over e f k ∧ ∀ j, f ≫ Φ.map (r j) = g j := by
  obtain ⟨f, hf, hr⟩ := h.exists_hom (e.hom.app x ≫ k ≫ e.inv.app y) g fun j ↦ by
    have h₁ := hg j
    have h₂ := over_map e (r j)
    rw [Over] at h₁ h₂
    rw [← cancel_mono (e.hom.app (z j)), h₁]
    simp only [Category.assoc]
    rw [h₂, Iso.inv_hom_id_app_assoc]
  refine ⟨f, ?_, hr⟩
  rw [Over, hf]
  simp

variable (hΦ : IsSegalAction Q Φ)

include e hΦ in
private lemma eq_of_isEmpty {x y : MarkedFinPointed.{u} × FinPointed.{u}}
    (hy : (smashForget.obj y).len = 0) (f g : Φ.obj x ⟶ Φ.obj y) : f = g := by
  have : Subsingleton (Fin ((smashForget.obj y).len + 1)) := by
    rw [hy]
    exact inferInstanceAs (Subsingleton (Fin 1))
  refine (hΦ (n := 0) (y := y) (fun j ↦ j.elim0) (fun j ↦ j.elim0) (fun j ↦ j.elim0)
    (fun j ↦ j.elim0) fun k hk ↦ absurd (Subsingleton.elim _ _) hk).hom_ext ?_ fun j ↦ j.elim0
  refine (cancel_mono (e.hom.app y)).1 (FinPointed.hom_ext fun i ↦ ?_)
  exact Subsingleton.elim (α := Fin ((smashForget.obj y).len + 1)) _ _

include hΦ

private lemma isSegalCone_P : IsSegalCone Q fun j : Fin 2 ↦ Φ.map (mk₂ (toS₂ j) (𝟙 I)) := by
  refine hΦ (n := 2) (y := (P, I)) _ _ ?_ (fun j ↦ (FinPointed.Hom.isInert_iff _).2 ?_) ?_
  · decide
  · revert j
    unfold ExistsUnique
    decide
  · unfold ExistsUnique
    decide

private lemma isSegalCone_two (i : Fin 2) :
    IsSegalCone Q fun j : Fin 2 ↦ Φ.map (mk₂ (𝟙 (S₂ i)) (projTwo j)) := by
  refine hΦ (n := 2) (y := (S₂ i, II)) _ _ ?_ (fun j ↦ (FinPointed.Hom.isInert_iff _).2 ?_) ?_
  · revert i
    decide
  · revert i j
    unfold ExistsUnique
    decide
  · revert i
    unfold ExistsUnique
    decide

private lemma isSegalCone_four : IsSegalCone Q fun j : Fin 4 ↦
    Φ.map (mk₂ (toS₂ (fst₂ j)) (projTwo (snd₂ j))) := by
  refine hΦ (n := 4) (y := (P, II)) _ _ ?_ (fun j ↦ (FinPointed.Hom.isInert_iff _).2 ?_) ?_
  · decide
  · revert j
    unfold ExistsUnique
    decide
  · unfold ExistsUnique
    decide

omit hΦ in
@[reassoc]
private lemma map_mk₂_comp {A A' A'' : MarkedFinPointed.{u}} {B B' B'' : FinPointed.{u}}
    (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    Φ.map (mk₂ f g) ≫ Φ.map (mk₂ f' g') = Φ.map (mk₂ (f ≫ f') (g ≫ g')) :=
  (Φ.map_comp _ _).symm

/-- The map `⟨2⟩ = P ∧ ⟨1⟩ ⟶ P ∧ ⟨2⟩` which sends `a` to `(a, 1)` and `m` to `(m, 2)`. -/
private def diag : smashForget.obj (P.{u}, I) ⟶ smashForget.obj (P, II) := ⟨![0, 1, 4], rfl⟩

include e

private lemma exists_diag : ∃ d : Φ.obj (P, I) ⟶ Φ.obj (P, II), Over e d diag ∧
    ∀ s t, d ≫ Φ.map (mk₂ (toS₂ s) (projTwo t)) = Φ.map (mk₂ (toS₂ s) (dlt s t)) := by
  obtain ⟨d, hd, h⟩ := exists_hom e (isSegalCone_four hΦ) diag
    (fun j ↦ Φ.map (mk₂ (toS₂ (fst₂ j)) (dlt (fst₂ j) (snd₂ j)))) fun j ↦ by
      refine (congrArg (Over e _) ?_).mp (over_map e _)
      refine FinPointed.hom_ext ?_
      revert j
      decide
  exact ⟨d, hd, fun
    | 0, 0 => h 0
    | 0, 1 => h 1
    | 1, 0 => h 2
    | 1, 1 => h 3⟩

private lemma map_zeroI (f : P.{u} ⟶ N) :
    Φ.map (mk₂ f zeroI) = Φ.map (mk₂ (toO ≫ fromO) (𝟙 I)) := by
  have h₁ : Φ.map (mk₂ (𝟙 O) zeroI) = 𝟙 _ := eq_of_isEmpty e hΦ (y := (O, I)) (by decide) _ _
  have h₂ : Φ.map (mk₂ f toZ) = Φ.map (mk₂ (toO ≫ fromO) toZ) :=
    eq_of_isEmpty e hΦ (y := (N, Z)) (by decide) _ _
  calc Φ.map (mk₂ f zeroI) = Φ.map (mk₂ f toZ) ≫ Φ.map (mk₂ (𝟙 N) fromZ) := by
        rw [map_mk₂_comp, Category.comp_id, zeroI]
    _ = Φ.map (mk₂ toO (𝟙 I)) ≫ Φ.map (mk₂ (𝟙 O) zeroI) ≫ Φ.map (mk₂ fromO (𝟙 I)) := by
        rw [h₂]
        simp only [map_mk₂_comp, zeroI, Category.comp_id, Category.id_comp]
    _ = _ := by
        rw [h₁, Category.id_comp, map_mk₂_comp, Category.comp_id]

section Diag

private lemma diag_map {d : Φ.obj (P, I) ⟶ Φ.obj (P, II)} (hd : Over e d diag)
    (h : ∀ s t, d ≫ Φ.map (mk₂ (toS₂ s) (projTwo t)) = Φ.map (mk₂ (toS₂ s) (dlt s t))) (s : Fin 2) :
    d ≫ Φ.map (mk₂ (toS₂ s) (𝟙 II)) = Φ.map (mk₂ (toS₂ s) (incl₂ s)) := by
  refine hom_ext e (isSegalCone_two hΦ s) (hd.comp e (over_map e _))
    ((congrArg (Over e _) ?_).mp (over_map e _)) fun t ↦ ?_
  · refine FinPointed.hom_ext ?_
    clear h
    revert s
    decide
  · rw [Category.assoc, map_mk₂_comp, map_mk₂_comp, Category.comp_id, Category.id_comp, h]
    congr 2
    refine FinPointed.hom_ext ?_
    clear h
    revert s t
    decide

private lemma diag_fold {d : Φ.obj (P, I) ⟶ Φ.obj (P, II)} (hd : Over e d diag)
    (h : ∀ s t, d ≫ Φ.map (mk₂ (toS₂ s) (projTwo t)) = Φ.map (mk₂ (toS₂ s) (dlt s t))) :
    d ≫ Φ.map (mk₂ (𝟙 P) foldTwo) = 𝟙 _ := by
  refine hom_ext e (isSegalCone_P hΦ) (hd.comp e (over_map e _))
    (k := diag ≫ smashForget.map (mk₂ (𝟙 P) foldTwo))
    ((congrArg (Over e _) ?_).mp (over_id e)) fun s ↦ ?_
  · exact FinPointed.hom_ext (by decide)
  · have h' := diag_map e hΦ hd h s =≫ Φ.map (mk₂ (𝟙 (S₂ s)) foldTwo)
    rw [Category.assoc, map_mk₂_comp, map_mk₂_comp, Category.comp_id, Category.id_comp] at h'
    rw [Category.assoc, map_mk₂_comp, Category.comp_id, Category.id_comp, h', Category.id_comp]
    congr 2
    refine FinPointed.hom_ext ?_
    clear h h'
    revert s
    decide

private lemma diag_proj_one {d : Φ.obj (P, I) ⟶ Φ.obj (P, II)} (hd : Over e d diag)
    (h : ∀ s t, d ≫ Φ.map (mk₂ (toS₂ s) (projTwo t)) = Φ.map (mk₂ (toS₂ s) (dlt s t))) :
    d ≫ Φ.map (mk₂ (𝟙 P) (projTwo 1)) = Φ.map (mk₂ (toModule ≫ fromModule) (𝟙 I)) := by
  refine hom_ext e (isSegalCone_P hΦ) (hd.comp e (over_map e _))
    ((congrArg (Over e _) ?_).mp (over_map e _)) fun s ↦ ?_
  · exact FinPointed.hom_ext (by decide)
  · rw [Category.assoc, map_mk₂_comp, Category.comp_id, Category.id_comp, h, map_mk₂_comp,
      Category.comp_id]
    match s with
    | 0 =>
      refine (map_zeroI e hΦ toAlg).trans ?_
      congr 2
      exact MarkedFinPointed.hom_ext (FinPointed.hom_ext (by decide))
    | 1 =>
      change Φ.map (mk₂ toModule (𝟙 I)) = _
      congr 2
      exact MarkedFinPointed.hom_ext (FinPointed.hom_ext (by decide))

variable {a : FinPointed.{u} ⥤ 𝒳} (e' : a ⋙ Q ≅ 𝟭 _) (H : smashForget ⋙ a ⟶ Φ)
  (hH : ∀ x, Q.map (H.app x) ≫ e.hom.app x = e'.hom.app (smashForget.obj x))

omit hΦ in
include hH in
private lemma over_H {x y} [IsIso (H.app x)] (k : smashForget.obj x ⟶ smashForget.obj y) :
    Over e (inv (H.app x) ≫ a.map k ≫ H.app y) k := by
  rw [Over, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hH, Functor.map_inv,
    IsIso.inv_comp_eq, reassoc_of% hH]
  exact e'.hom.naturality k

private def inclA : smashForget.obj (N.{u}, I) ⟶ smashForget.obj (P, I) := ⟨![0, 1], rfl⟩

private def zeroA : smashForget.obj (N.{u}, I) ⟶ smashForget.obj (L, Z) := ⟨![0, 0], rfl⟩

include hH in
private lemma diag_proj_zero [IsIso (H.app (N, I))]
    {d : Φ.obj (P, I) ⟶ Φ.obj (P, II)} (hd : Over e d diag)
    (h : ∀ s t, d ≫ Φ.map (mk₂ (toS₂ s) (projTwo t)) = Φ.map (mk₂ (toS₂ s) (dlt s t))) :
    d ≫ Φ.map (mk₂ (𝟙 P) (projTwo 0)) =
      Φ.map (mk₂ toAlg (𝟙 I)) ≫ inv (H.app (N, I)) ≫ a.map inclA ≫ H.app (P, I) := by
  refine hom_ext e (isSegalCone_P hΦ) (hd.comp e (over_map e _))
    ((congrArg (Over e _) ?_).mp ((over_map e _).comp e (over_H e e' H hH _))) fun s ↦ ?_
  · exact FinPointed.hom_ext (by decide)
  · rw [Category.assoc, map_mk₂_comp, Category.comp_id, Category.id_comp, h, Category.assoc,
      Category.assoc, Category.assoc, ← H.naturality]
    match s with
    | 0 =>
      have h₁ : a.map inclA ≫ (smashForget ⋙ a).map (mk₂ toAlg.{u} (𝟙 I)) = 𝟙 _ := by
        rw [Functor.comp_map, ← a.map_comp, ← a.map_id]
        congr 1
        exact FinPointed.hom_ext (by decide)
      have h₂ := h₁ =≫ H.app _
      rw [Category.assoc] at h₂
      refine Eq.trans ?_ (congrArg (fun k ↦ Φ.map (mk₂ toAlg (𝟙 I)) ≫ inv (H.app (N, I)) ≫ k)
        h₂).symm
      rw [Category.id_comp, IsIso.inv_hom_id, Category.comp_id]
      rfl
    | 1 =>
      have h₁ : a.map inclA ≫ (smashForget ⋙ a).map (mk₂ toModule.{u} (𝟙 I)) =
          a.map zeroA ≫ (smashForget ⋙ a).map (mk₂ (𝟙 L) fromZ) := by
        rw [Functor.comp_map, Functor.comp_map, ← a.map_comp, ← a.map_comp]
        congr 1
        exact FinPointed.hom_ext (by decide)
      have h₂ := h₁ =≫ H.app _
      rw [Category.assoc] at h₂
      refine Eq.trans ?_ (congrArg (fun k ↦ Φ.map (mk₂ toAlg (𝟙 I)) ≫ inv (H.app (N, I)) ≫ k)
        h₂).symm
      rw [Category.assoc, H.naturality]
      have h₃ : Φ.map (mk₂ toModule toZ) = Φ.map (mk₂ toAlg (𝟙 I)) ≫ inv (H.app (N, I)) ≫
          a.map zeroA ≫ H.app (L, Z) :=
        eq_of_isEmpty e hΦ (y := (L, Z)) (by decide) _ _
      have h₄ := h₃ =≫ Φ.map (mk₂ (𝟙 L) fromZ)
      rw [map_mk₂_comp, Category.comp_id] at h₄
      simp only [Category.assoc] at h₄
      exact h₄

end Diag

variable {a : FinPointed.{u} ⥤ 𝒳} (e' : a ⋙ Q ≅ 𝟭 _) (H : smashForget ⋙ a ⟶ Φ)
  (hH : ∀ x, Q.map (H.app x) ≫ e.hom.app x = e'.hom.app (smashForget.obj x))
  [IsIso (H.app (algShape.{u}, FinPointed.mk.{u} 1))]

include hH in
/-- **The action on an algebra in modules is a multiplication.** Let `Φ` satisfy the Segal
condition, and let `H` be a transformation from a functor `a` of finite pointed sets to `Φ` which is
invertible at the algebra. Then the action is the composite of a map `w`, whose components are the
map given by `H` and the projection to the module, and the multiplication
`Φ(m, ⟨2⟩) ⟶ Φ(m, ⟨1⟩)`. -/
theorem exists_action_eq : ∃ w : Φ.obj (actionShape, .mk 1) ⟶ Φ.obj (modShape, .mk 2),
    Q.map w ≫ e.hom.app (modShape, .mk 2) = e.hom.app (actionShape, .mk 1) ∧
    w ≫ Φ.map (Y := (modShape, .mk 1)) (𝟙 _, projTwo 0) =
      Φ.map (X := (actionShape, .mk 1)) (Y := (algShape, .mk 1)) (toAlg, 𝟙 _) ≫
        inv (H.app (algShape, .mk 1)) ≫ H.app (modShape, .mk 1) ∧
    w ≫ Φ.map (Y := (modShape, .mk 1)) (𝟙 _, projTwo 1) =
      Φ.map (X := (actionShape, .mk 1)) (Y := (modShape, .mk 1)) (toModule, 𝟙 _) ∧
    w ≫ Φ.map (Y := (modShape, .mk 1)) (𝟙 _, foldTwo) =
      Φ.map (X := (actionShape, .mk 1)) (Y := (modShape, .mk 1)) (action, 𝟙 _) := by
  obtain ⟨d, hd, h⟩ := exists_diag e hΦ
  refine ⟨d ≫ Φ.map (mk₂ action (𝟙 II)), ?_, ?_, ?_, ?_⟩
  · refine (hd.comp e (over_map e _)).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    exact FinPointed.hom_ext (by decide)
  · have h₁ := diag_proj_zero e hΦ e' H hH hd h =≫ Φ.map (mk₂ action (𝟙 I))
    rw [Category.assoc, map_mk₂_comp, Category.id_comp, Category.comp_id] at h₁
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (d ≫ ·) (map_mk₂_comp _ _ _ _)).trans ?_
    rw [Category.comp_id, Category.id_comp]
    refine h₁.trans ?_
    simp only [Category.assoc]
    rw [← H.naturality, Functor.comp_map, ← a.map_comp_assoc]
    have h₂ : inclA ≫ smashForget.map (mk₂ action.{u} (𝟙 I)) = 𝟙 _ :=
      FinPointed.hom_ext (by decide)
    refine congrArg (fun k ↦ _ ≫ _ ≫ k) ((congrArg (fun k ↦ a.map k ≫ _) h₂).trans ?_)
    exact (congrArg (· ≫ H.app (modShape, I)) (a.map_id _)).trans (Category.id_comp _)
  · have h₁ := diag_proj_one e hΦ hd h =≫ Φ.map (mk₂ action (𝟙 I))
    rw [Category.assoc, map_mk₂_comp, Category.id_comp, Category.comp_id, map_mk₂_comp,
      Category.assoc, fromModule_action] at h₁
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (d ≫ ·) (map_mk₂_comp _ _ _ _)).trans ?_
    rw [Category.comp_id, Category.id_comp]
    exact h₁
  · have h₁ := diag_fold e hΦ hd h =≫ Φ.map (mk₂ action (𝟙 I))
    rw [Category.assoc, map_mk₂_comp, Category.id_comp, Category.comp_id, Category.id_comp] at h₁
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (d ≫ ·) (map_mk₂_comp _ _ _ _)).trans ?_
    rw [Category.comp_id, Category.id_comp]
    exact h₁

end IsSegalAction

end MarkedFinPointed

end TauCeti
