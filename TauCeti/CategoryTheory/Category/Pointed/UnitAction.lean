/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Pointed.SegalUnit

/-!
# Multiplication by the unit module, in the homotopy category

Let `A` be a commutative algebra in a symmetric monoidal category `C`, and let `M` be an `A`-module.
The equivalence `A ⊗_A M ≃ M` of modules induces a map `A ⊗ M ⟶ A ⊗_A M ≃ M` of objects of `C`.
We show that it is the action of `A` on `M`. The proof uses the values of the modules `A`, `M` and
of the pair `(A, M)` at finite pointed sets with a marked point, in the homotopy category: these are
functors on `MarkedFinPointed` with values in a category over `Fin_*`, and the statement follows
from the Segal condition.

## Main results

* `TauCeti.MarkedFinPointed.mul_eq_action`: the multiplication `(A, M) ⟶ M` is the action.

## References

* J. Lurie, *Higher Algebra*, Section 3.4.1.
-/

public section

universe u v w v' w'

open CategoryTheory

namespace TauCeti

variable {𝒳 : Type w} [Category.{v} 𝒳]

section Bool

variable {ℱ : Type w'} [Category.{v'} ℱ] {Q : 𝒳 ⥤ ℱ}

/-- Two morphisms to a Segal cone with two legs are equal if they lie over the same morphism and
their composites with the legs are equal. -/
lemma IsSegalCone.hom_ext_of_isHomLift_bool {y z z' : 𝒳} {r : y ⟶ z} {r' : y ⟶ z'}
    (h : IsSegalCone Q (Bool.rec r r' : ∀ j : Bool, y ⟶ Bool.rec z z' j)) {x : 𝒳}
    {a b : ℱ} (k : a ⟶ b) {f g : x ⟶ y} (_ : Q.IsHomLift k f) (_ : Q.IsHomLift k g)
    (h₁ : f ≫ r = g ≫ r) (h₂ : f ≫ r' = g ≫ r') : f = g :=
  h.hom_ext_of_isHomLift k fun
    | false => h₁
    | true => h₂

/-- The existence of morphisms to a Segal cone with two legs. -/
lemma IsSegalCone.exists_isHomLift_bool {y z z' : 𝒳} {r : y ⟶ z} {r' : y ⟶ z'}
    (h : IsSegalCone Q (Bool.rec r r' : ∀ j : Bool, y ⟶ Bool.rec z z' j)) {x : 𝒳}
    {a b c c' : ℱ} (k : a ⟶ b) (s : b ⟶ c) (s' : b ⟶ c')
    (hs : Q.IsHomLift s r)
    (hs' : Q.IsHomLift s' r') (hx : Q.obj x = a) {g : x ⟶ z} {g' : x ⟶ z'}
    (hg : Q.IsHomLift (k ≫ s) g) (hg' : Q.IsHomLift (k ≫ s') g') :
    ∃ f : x ⟶ y, Q.IsHomLift k f ∧ f ≫ r = g ∧ f ≫ r' = g' := by
  have h₁ (j : Bool) : Q.IsHomLift (Bool.rec s s' j : b ⟶ Bool.rec c c' j)
      (Bool.rec r r' j : y ⟶ Bool.rec z z' j) := by cases j <;> assumption
  have h₂ (j : Bool) : Q.IsHomLift (k ≫ (Bool.rec s s' j : b ⟶ Bool.rec c c' j))
      (Bool.rec g g' j : x ⟶ Bool.rec z z' j) := by cases j <;> assumption
  obtain ⟨f, hf, hf'⟩ := h.exists_isHomLift (c := fun j ↦ Bool.rec c c' j)
    (fun j ↦ Bool.rec s s' j) k hx (IsHomLift.domain_eq Q s r) (fun j ↦ Bool.rec g g' j)
  exact ⟨f, hf, hf' false, hf' true⟩

end Bool

namespace MarkedFinPointed

/-- The map of smash products given by a pair of maps. -/
abbrev smashMap {k k' : MarkedFinPointed.{u}} {n n' : FinPointed.{u}} (f : k ⟶ k') (g : n ⟶ n') :
    smashForget.obj (k, n) ⟶ smashForget.obj (k', n') :=
  smashForget.map (X := (k, n)) (Y := (k', n')) (f, g)

/-- The inclusion `⟨1⟩ ⟶ ⟨2⟩` of the second point. -/
@[expose]
def inclTwo : FinPointed.mk.{u} 1 ⟶ .mk 2 := ⟨![0, 2], rfl⟩

/-- The identity of `⟨2⟩`, as a map from `{a, m} ∧ ⟨1⟩` to `{m} ∧ ⟨2⟩`. -/
@[expose]
def actionToPair : smashForget.obj (actionShape.{u}, FinPointed.mk 1) ⟶
    smashForget.obj (modShape, FinPointed.mk 2) := ⟨![0, 1, 2], rfl⟩

/-- The identity of `⟨1⟩`, as a map from `{a} ∧ ⟨1⟩` to `{m} ∧ ⟨1⟩`. -/
@[expose]
def algToMod : smashForget.obj (algShape.{u}, FinPointed.mk 1) ⟶
    smashForget.obj (modShape, FinPointed.mk 1) := ⟨![0, 1], rfl⟩

private abbrev P : MarkedFinPointed.{u} := actionShape

private abbrev N : MarkedFinPointed.{u} := algShape

private abbrev L : MarkedFinPointed.{u} := modShape

private abbrev O : MarkedFinPointed.{u} := null (.mk 0)

private abbrev I : FinPointed.{u} := .mk 1

private abbrev II : FinPointed.{u} := .mk 2

private def toO : L.{u} ⟶ O := ⟨⟨fun _ ↦ 0, rfl⟩, rfl⟩

private def fromO : O ⟶ N.{u} := ⟨⟨fun _ ↦ 0, rfl⟩, rfl⟩

variable {Q : 𝒳 ⥤ FinPointed.{u}}

/-- The map `{a, m} ∧ ⟨1⟩ ⟶ {a, m} ∧ ⟨2⟩` with `a ↦ (a, 1)` and `m ↦ (m, 2)`. -/
private def diag : smashForget.obj (P.{u}, I) ⟶ smashForget.obj (P, II) := ⟨![0, 1, 4], rfl⟩

private def inclAlg₁ : smashForget.obj (N.{u}, I) ⟶ smashForget.obj (N, II) := ⟨![0, 1], rfl⟩

private def inclAlg₂ : smashForget.obj (N.{u}, I) ⟶ smashForget.obj (P, I) := ⟨![0, 1], rfl⟩

private def toZero₁ : smashForget.obj (N.{u}, I) ⟶ smashForget.obj (L, FinPointed.mk 0) :=
  ⟨![0, 0], rfl⟩

private def toZero₂ : smashForget.obj (N.{u}, I) ⟶ smashForget.obj (O, I) := ⟨![0, 0], rfl⟩

/-- **Multiplication by the unit module is the action.** Let `ΦM`, `ΦS` and `Φz` be the functors
given by a module `M`, by the unit module `S` and by the pair `z = (S, M)`, with the projections
`r₁` and `r₂` from `z`, the inclusion `i` of `M` given by the unit, and a map `μ : z ⟶ M` over the
fold map with `i ≫ μ = 𝟙`. Let `a` be the functor given by the algebra. Let `j : y ⟶ z` and
`J : y ⟶ (A, M)` be maps in the underlying category with the same components. Then `j ≫ μ` is the
composite of `J` and the action. -/
theorem mul_eq_action {ΦM ΦS Φz : MarkedFinPointed.{u} ⥤ 𝒳} {a : FinPointed.{u} ⥤ 𝒳}
    (hM : ∀ {k k'} (f : k ⟶ k'), Q.IsHomLift (smashMap f (𝟙 (.mk 1))) (ΦM.map f))
    (hS : ∀ {k k'} (f : k ⟶ k'), Q.IsHomLift (smashMap f (𝟙 (.mk 1))) (ΦS.map f))
    (hz : ∀ {k k'} (f : k ⟶ k'), Q.IsHomLift (smashMap f (𝟙 (.mk 2))) (Φz.map f))
    (ha : ∀ {n n'} (f : n ⟶ n'), Q.IsHomLift f (a.map f))
    {r₁ : Φz ⟶ ΦS} {r₂ : Φz ⟶ ΦM} {μ : Φz ⟶ ΦM} {i : ΦM ⟶ Φz}
    (hr₁ : ∀ k, Q.IsHomLift (smashMap (𝟙 k) (projTwo 0)) (r₁.app k))
    (hr₂ : ∀ k, Q.IsHomLift (smashMap (𝟙 k) (projTwo 1)) (r₂.app k))
    (hμ : ∀ k, Q.IsHomLift (smashMap (𝟙 k) foldTwo) (μ.app k))
    (hi : ∀ k, Q.IsHomLift (smashMap (𝟙 k) inclTwo) (i.app k))
    (hir : i ≫ r₂ = 𝟙 _) (hiμ : i ≫ μ = 𝟙 _)
    -- The values of the modules at sets without marked point are given by the algebra.
    (τS : ∀ k, a.obj (smashForget.obj (k, .mk 1)) ≅ ΦS.obj k)
    (hτS : ∀ k, Q.IsHomLift (𝟙 (smashForget.obj (k, FinPointed.mk 1))) (τS k).hom)
    (τS_map : ∀ {k k'} (f : k ⟶ k'),
      a.map (smashMap f (𝟙 _)) ≫ (τS k').hom = (τS k).hom ≫ ΦS.map f)
    (τM : ∀ n, a.obj (smashForget.obj (null n, .mk 1)) ≅ ΦM.obj (null n))
    (hτM : ∀ n, Q.IsHomLift (𝟙 (smashForget.obj (null n, FinPointed.mk 1))) (τM n).hom)
    (τM_map : ∀ {n n'} (f : null n ⟶ null n'),
      a.map (smashMap f (𝟙 _)) ≫ (τM n').hom = (τM n).hom ≫ ΦM.map f)
    (τz : a.obj (smashForget.obj (algShape, .mk 2)) ⟶ Φz.obj algShape)
    (hτz : Q.IsHomLift (𝟙 (smashForget.obj (algShape, FinPointed.mk 2))) τz)
    (τz_r₁ : τz ≫ r₁.app _ = a.map (smashMap (𝟙 _) (projTwo 0)) ≫ (τS _).hom)
    (τz_r₂ : τz ≫ r₂.app _ = a.map (smashMap (𝟙 _) (projTwo 1)) ≫ (τM _).hom)
    (τz_μ : τz ≫ μ.app _ = a.map (smashMap (𝟙 _) foldTwo) ≫ (τM _).hom)
    -- The composite of `i` and `r₁` is zero.
    (hir₁ : ∃ d : ΦM.obj modShape ⟶ a.obj (smashForget.obj (modShape, .mk 0)),
      i.app _ ≫ r₁.app _ = d ≫ a.map (smashMap (𝟙 _) ofPoint) ≫ (τS _).hom)
    -- The Segal conditions.
    (hzL : IsSegalCone Q (Bool.rec (r₁.app modShape) (r₂.app modShape) :
      ∀ j, Φz.obj modShape ⟶ Bool.rec (ΦS.obj modShape) (ΦM.obj modShape) j))
    (hSP : IsSegalCone Q (Bool.rec (ΦS.map toAlg) (ΦS.map toModule) :
      ∀ j, ΦS.obj actionShape ⟶ Bool.rec (ΦS.obj algShape) (ΦS.obj modShape) j))
    (hMP : IsSegalCone Q (Bool.rec (ΦM.map toAlg) (ΦM.map toModule) :
      ∀ j, ΦM.obj actionShape ⟶ Bool.rec (ΦM.obj algShape) (ΦM.obj modShape) j))
    (hzP : IsSegalCone Q (Bool.rec (Φz.map toAlg) (Φz.map toModule) :
      ∀ j, Φz.obj actionShape ⟶ Bool.rec (Φz.obj algShape) (Φz.obj modShape) j))
    (hO : ∀ {n : FinPointed.{u}} (_ : n.len = 0) {x} (f g : x ⟶ a.obj n), f = g)
    {y : 𝒳} (j : y ⟶ Φz.obj modShape) (_ : Q.IsHomLift actionToPair j)
    (J : y ⟶ ΦM.obj actionShape)
    (_ : Q.IsHomLift (𝟙 (smashForget.obj (actionShape, FinPointed.mk 1))) J)
    (h₁ : j ≫ r₁.app _ = J ≫ ΦM.map toAlg ≫ (τM _).inv ≫ a.map algToMod ≫ (τS _).hom)
    (h₂ : j ≫ r₂.app _ = J ≫ ΦM.map toModule) :
    j ≫ μ.app _ = J ≫ ΦM.map action := by
  have := @hM; have := @hS; have := @hz; have := @ha
  have := @hr₁; have := @hr₂; have := @hμ; have := @hi; have := hτz
  have hMi (n) : Q.IsHomLift (𝟙 (smashForget.obj (null n, FinPointed.mk 1))) (τM n).inv := by
    have : Q.IsHomLift (Iso.refl (smashForget.obj (null n, FinPointed.mk 1))).hom (τM n).hom :=
      hτM n
    exact IsHomLift.inv_lift_inv Q (Iso.refl _) (τM n)
  obtain ⟨d, hd⟩ := hir₁
  obtain ⟨p, hp'⟩ : ∃ p : y ⟶ a.obj (smashForget.obj (N, I)),
    p = J ≫ ΦM.map toAlg ≫ (τM _).inv := ⟨_, rfl⟩
  obtain ⟨g, hg'⟩ : ∃ g : y ⟶ ΦM.obj L, g = J ≫ ΦM.map toModule := ⟨_, rfl⟩
  have hp : Q.IsHomLift (smashMap toAlg.{u} (𝟙 I)) p := by
    have : Q.IsHomLift (𝟙 _ ≫ smashMap toAlg.{u} (𝟙 I) ≫ 𝟙 _) p := hp' ▸ inferInstance
    simpa using this
  have hg : Q.IsHomLift (smashMap toModule.{u} (𝟙 I)) g := by
    have : Q.IsHomLift (𝟙 _ ≫ smashMap toModule.{u} (𝟙 I)) g := hg' ▸ inferInstance
    simpa using this
  have hpM : p ≫ (τM _).hom = J ≫ ΦM.map toAlg := by simp [hp']
  -- The map from `(A, M)` to the action on the pair.
  obtain ⟨ι, hι, hι₁, hι₂⟩ := hzP.exists_isHomLift_bool diag (smashMap toAlg (𝟙 II))
    (smashMap toModule (𝟙 II))
    inferInstance inferInstance (IsHomLift.domain_eq Q (𝟙 (smashForget.obj (P, I))) J)
    (g := p ≫ a.map inclAlg₁ ≫ τz) (g' := g ≫ i.app L) (by
      have h : diag ≫ smashMap toAlg.{u} (𝟙 II) = smashMap toAlg (𝟙 I) ≫ inclAlg₁ ≫ 𝟙 _ :=
        FinPointed.hom_ext (by decide)
      rw [h]
      infer_instance) (by
      have h : diag ≫ smashMap toModule.{u} (𝟙 II) =
          smashMap toModule (𝟙 I) ≫ smashMap (𝟙 _) inclTwo :=
        FinPointed.hom_ext (by decide)
      rw [h]
      infer_instance)
  -- The composites of `ι` with the maps of the pair.
  have hr₁P : ι ≫ r₁.app P = p ≫ a.map inclAlg₂ ≫ (τS P).hom := by
    refine IsSegalCone.hom_ext_of_isHomLift_bool hSP (diag ≫ smashMap (𝟙 P) (projTwo 0))
      inferInstance ?_ ?_ ?_
    · have h : diag ≫ smashMap (𝟙 P) (projTwo.{u} 0) =
          smashMap toAlg (𝟙 I) ≫ inclAlg₂ ≫ 𝟙 _ := FinPointed.hom_ext (by decide)
      rw [h]
      infer_instance
    · rw [Category.assoc, ← r₁.naturality, reassoc_of% hι₁, τz_r₁, Category.assoc, Category.assoc,
        ← τS_map, ← a.map_comp_assoc, ← a.map_comp_assoc]
      refine congrArg (fun f ↦ p ≫ a.map f ≫ _) (FinPointed.hom_ext (by decide))
    · rw [Category.assoc, ← r₁.naturality, reassoc_of% hι₂, hd, Category.assoc, Category.assoc,
        ← τS_map, ← a.map_comp_assoc]
      have h : inclAlg₂.{u} ≫ smashMap toModule (𝟙 I) = toZero₁ ≫ smashMap (𝟙 L) ofPoint :=
        FinPointed.hom_ext (by decide)
      rw [h, a.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      refine congrArg (fun f ↦ (f ≫ _) ≫ _) (hO (by decide) _ _)
  have hr₂P : ι ≫ r₂.app P = g ≫ ΦM.map fromModule := by
    refine IsSegalCone.hom_ext_of_isHomLift_bool hMP (diag ≫ smashMap (𝟙 P) (projTwo 1))
      inferInstance ?_ ?_ ?_
    · have h : diag ≫ smashMap (𝟙 P) (projTwo.{u} 1) =
          smashMap toModule (𝟙 I) ≫ smashMap fromModule (𝟙 I) := FinPointed.hom_ext (by decide)
      rw [h]
      infer_instance
    · have h : fromModule.{u} ≫ toAlg = toO ≫ fromO :=
        MarkedFinPointed.hom_ext (FinPointed.hom_ext (by decide))
      rw [Category.assoc, ← r₂.naturality, reassoc_of% hι₁, τz_r₂, Category.assoc, ← ΦM.map_comp,
        h, ΦM.map_comp, ← a.map_comp_assoc]
      have h' : inclAlg₁.{u} ≫ smashMap (𝟙 N) (projTwo 1) = toZero₂ ≫ smashMap fromO (𝟙 I) :=
        FinPointed.hom_ext (by decide)
      rw [h', a.map_comp, Category.assoc, τM_map, ← cancel_epi (𝟙 y), Category.id_comp,
        Category.id_comp]
      have h₃ : p ≫ a.map toZero₂ = g ≫ ΦM.map toO ≫ (τM (.mk 0)).inv := hO (by decide) _ _
      rw [reassoc_of% h₃, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, ← r₂.naturality, reassoc_of% hι₂, Category.assoc, ← ΦM.map_comp,
        fromModule_toModule, ← NatTrans.comp_app, hir, ΦM.map_id, NatTrans.id_app]
  have hμP : ι ≫ μ.app P = J := by
    refine IsSegalCone.hom_ext_of_isHomLift_bool hMP (diag ≫ smashMap (𝟙 P) foldTwo) inferInstance
      ?_ ?_ ?_
    · have h : diag.{u} ≫ smashMap (𝟙 P) foldTwo = 𝟙 _ := FinPointed.hom_ext (by decide)
      rw [h]
      infer_instance
    · rw [Category.assoc, ← μ.naturality, reassoc_of% hι₁, τz_μ, ← a.map_comp_assoc]
      have h : inclAlg₁.{u} ≫ smashMap (𝟙 N) foldTwo = 𝟙 _ := FinPointed.hom_ext (by decide)
      rw [h, a.map_id, Category.id_comp, hpM]
    · rw [Category.assoc, ← μ.naturality, reassoc_of% hι₂, ← NatTrans.comp_app, hiμ,
        NatTrans.id_app, Category.comp_id, hg']
  -- The composite with the action on the pair is `j`.
  have hj : ι ≫ Φz.map action = j := by
    refine IsSegalCone.hom_ext_of_isHomLift_bool hzL (diag ≫ smashMap action (𝟙 II)) inferInstance
      ?_ ?_ ?_
    · have h : diag.{u} ≫ smashMap action (𝟙 II) = actionToPair := FinPointed.hom_ext (by decide)
      rw [h]
      infer_instance
    · rw [Category.assoc, r₁.naturality, reassoc_of% hr₁P, ← τS_map, ← a.map_comp_assoc, h₁]
      have h : inclAlg₂.{u} ≫ smashMap action (𝟙 I) = algToMod := FinPointed.hom_ext (by decide)
      rw [h]
      simp only [hp', Category.assoc]
    · rw [Category.assoc, r₂.naturality, reassoc_of% hr₂P, ← ΦM.map_comp, fromModule_action,
        ΦM.map_id, Category.comp_id, h₂, hg']
  rw [← hj, Category.assoc, μ.naturality, reassoc_of% hμP]

end MarkedFinPointed

end TauCeti
