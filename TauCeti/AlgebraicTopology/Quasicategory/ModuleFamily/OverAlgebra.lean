/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Algebra
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Fibration
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalComposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalFamily

/-!
# The symmetric monoidal quasicategory of modules over a commutative algebra

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory with fibrewise realizations. For a
commutative algebra `A` of `q` we construct the symmetric monoidal quasicategory `Mod_A(C)^⊗` of
`A`-modules, with the relative tensor product over `A`. The construction is functorial in `A`: the
symmetric monoidal quasicategories `Mod_A(C)^⊗` are the fibres of a coCartesian fibration over the
product of the quasicategory of commutative algebras and `N(Fin_*)`, so that a map of algebras
`A ⟶ A'` induces the base change functor `Mod_A(C)^⊗ ⟶ Mod_{A'}(C)^⊗`.

An object of `Mod_A(C)^⊗` over `m` is a functor on the finite pointed sets `n` with a marked point,
over `n ↦ n ∧ m`, which preserves inert maps, and whose restriction to the sets marked at the
basepoint is `n ↦ A(n ∧ m)`.

## Main definitions

* `SSet.modules q`: the family of the `Mod_A(C)^⊗` over all `A`.
* `SSet.modulesOver A`: the quasicategory `Mod_A(C)^⊗`, with its projection `SSet.modulesOver.π`.

## Main results

* `SSet.modules.coCartesianFibration_π`: functoriality in `A`.
* `SSet.modulesOver.symmetricMonoidal`: `Mod_A(C)^⊗` is symmetric monoidal.

## References

* J. Lurie, *Higher Algebra*, Definition 3.3.3.8 and Theorem 4.5.2.1.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Definition 3.9.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- The family of the symmetric monoidal quasicategories of modules over all commutative
algebras. -/
noncomputable def modules : SSet.{u} :=
  pullback (moduleFamily.toAlgebra q) (moduleFamily.algebraFamily q)

namespace modules

/-- The projection to the product of the quasicategory of commutative algebras and `N(Fin_*)`. -/
noncomputable def π : modules q ⟶ (commAlgebras q : SSet) ⊗ nerve FinPointed.{u} :=
  pullback.snd _ _

/-- The functor on the finite pointed sets with a marked point given by a module. -/
noncomputable def toFamily : modules q ⟶ moduleFamily q (𝟭 MarkedFinPointed.{u}) :=
  pullback.fst _ _

lemma isPullback :
    IsPullback (toFamily q) (π q) (moduleFamily.toAlgebra q) (moduleFamily.algebraFamily q) :=
  .of_hasPullback _ _

variable {q}

/-- **Base change of modules along maps of commutative algebras.** -/
theorem coCartesianFibration_π [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q) :
    CoCartesianFibration (π q) := by
  have := moduleFamily.coCartesianFibration_toAlgebra hq
  exact .of_isPullback (isPullback q)

end modules

variable {q}

/-- The symmetric monoidal quasicategory `Mod_A(C)^⊗` of modules over a commutative algebra. -/
noncomputable def modulesOver (A : (commAlgebras q : SSet) _⦋0⦌) : SSet.{u} :=
  pullback (modules.π q) (CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u})))

namespace modulesOver

variable (A : (commAlgebras q : SSet) _⦋0⦌)

/-- The projection of `Mod_A(C)^⊗` to `N(Fin_*)`. -/
noncomputable def π : modulesOver A ⟶ nerve FinPointed.{u} := pullback.snd _ _

/-- The inclusion of `Mod_A(C)^⊗` in the family of the modules over all commutative algebras. -/
noncomputable def ι : modulesOver A ⟶ modules q := pullback.fst _ _

lemma isPullback_ι : IsPullback (ι A) (π A) (modules.π q)
    (CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u}))) :=
  .of_hasPullback _ _

lemma isPullback : IsPullback (ι A ≫ modules.toFamily q) (π A) (moduleFamily.toAlgebra q)
    (CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u})) ≫
      moduleFamily.algebraFamily q) :=
  (isPullback_ι A).paste_horiz (modules.isPullback q)

theorem coCartesianFibration_π [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q) :
    CoCartesianFibration (π A) := by
  have := modules.coCartesianFibration_π hq
  exact .of_isPullback (isPullback_ι A)

section cone

variable (n : FinPointed.{u})

/-- The index set of the inert projections. -/
private abbrev J : Type u := ULift.{u} (Fin n.len)

/-- The cone of the inert projections `n ⟶ 1`. -/
private def cone : WithInitial (Discrete (J n)) ⥤ FinPointed.{u} :=
  WithInitial.lift (Discrete.functor fun _ ↦ .mk 1) (fun j ↦ FinPointed.ρ j.as.down) (by
    rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩
    exact Category.comp_id _)

private lemma inert_cone_map {x y : WithInitial (Discrete (J n))} (f : x ⟶ y) :
    FinPointed.inert ((cone n).map f) := by
  obtain x | _ := x <;> obtain y | _ := y
  · obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨⟨rfl⟩⟩ : (⟨x⟩ : Discrete (J n)) ⟶ ⟨y⟩ := f
    exact FinPointed.inert.id_mem _
  · exact f.elim
  · exact (FinPointed.inert_iff _).2 (FinPointed.isInert_ρ _)
  · exact FinPointed.inert.id_mem _

private abbrev leg (j : J n) : WithInitial (Discrete (J n)) := .of ⟨j⟩

private lemma leg_injective : Function.Injective (leg n) := fun i j h ↦ by
  cases h
  rfl

private lemma existsUnique_smash (k : FinPointed.{u}) (x : Fin (FinPointed.smash.obj (k, n)).len) :
    ∃! j : J n, (FinPointed.smash.map (X := (k, n)) (Y := (k, .mk 1))
      (𝟙 k, FinPointed.ρ j.down)).toFun x.succ ≠ 0 := by
  obtain ⟨y, z, h⟩ := FinPointed.exists_pair_eq (Fin.succ_ne_zero x)
  have h₁ (j : J n) : (FinPointed.smash.map (X := (k, n)) (Y := (k, .mk 1))
      (𝟙 k, FinPointed.ρ j.down)).toFun x.succ ≠ 0 ↔ z = j.down := by
    rw [← h]
    refine (not_congr ((FinPointed.smash_map_toFun_pair (x := (k, n)) (y := (k, .mk 1))
      (𝟙 k, FinPointed.ρ j.down) y.succ z.succ).congr_left.trans
        FinPointed.pair_eq_zero_iff)).trans ?_
    rw [FinPointed.id_toFun, FinPointed.ρ_toFun, or_iff_right (Fin.succ_ne_zero _)]
    split_ifs with hz
    · exact ⟨fun _ ↦ Fin.succ_injective _ hz, fun _ ↦ one_ne_zero⟩
    · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (congrArg Fin.succ h) hz⟩
  exact ⟨⟨z⟩, (h₁ _).2 rfl, fun j hj ↦ ULift.ext ((h₁ j).1 hj).symm⟩

end cone

/-- **Modules over a commutative algebra form a symmetric monoidal quasicategory.** -/
theorem symmetricMonoidal [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q) :
    SymmetricMonoidal (π A) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have := moduleFamily.coCartesianFibration_toAlgebra hq
  have := coCartesianFibration_π A hq
  have hs : IsSegal q := SymmetricMonoidal.isSegal
  refine ⟨(isSegal_iff_isSegalAlong _).2 fun n ↦ ?_⟩
  let hx := WithInitial.starInitial (C := Discrete (J n))
  let s : nerve FinPointed.{u} ⟶ (commAlgebras q : SSet) ⊗ nerve FinPointed.{u} :=
    CartesianMonoidalCategory.lift (const A) (𝟙 _)
  have hsπ : s ≫ moduleFamily.algebraFamily q ≫ moduleFamily.π q _ = 𝟙 _ := by
    rw [moduleFamily.algebraFamily_π, lift_snd]
  have hφ : nerveMap (cone n) ≫ (s ≫ moduleFamily.algebraFamily q) ≫
      markedFamily.ι q (moduleShape ((nullShape ⋙ linear) ⋙ 𝟭 MarkedFinPointed))
        (inertEdges (nullShape ⋙ linear)) ≫
      ihomFamily.π q (moduleShape ((nullShape ⋙ linear) ⋙ 𝟭 MarkedFinPointed)) =
        nerveMap (cone n) :=
    (congrArg (nerveMap (cone n) ≫ ·) ((Category.assoc _ _ _).trans hsπ)).trans
      (Category.comp_id _)
  have h : IsSegalAlong (π A) fun j : J n ↦
      (nerve.edgeMk (hx.to (leg n j))).map (nerveMap (cone n)) := by
    refine markedFamily.isSegalAlong_of_isPullback_restr
      (nerveMap (nullShape ⋙ linear)) (moduleShape_comp (nullShape ⋙ linear) (𝟭 _)) (fun _ h ↦ h)
      (isPullback A) hx.nerveContraction.h hx.nerveContraction.h₀ hx.nerveContraction.h₁
      hx.lift_const_nerveContraction_h (nerveEquiv.symm.injective.comp (leg_injective n))
      (fun j ↦ nerve.edgeMk (hx.to (leg n j))) (nerveMap (cone n)) (fun x y ε ↦ ?_) fun k ↦ ?_
    · refine (moduleFamily.isCoCartesian_algebraFamily q A (ε.map (nerveMap (cone n)))
        (inert_cone_map n _)).of_edge_eq ?_
      exact congrArg (fun z ↦ (moduleFamily.algebraFamily q).app _
        (z, (nerveMap (cone n)).app _ ε.edge))
          (const_app_one A ((nerveMap (cone n)).app _ ε.edge)).symm
    · obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
      rw [hφ]
      refine (hs.isSegalAlong_of_isInert (fun j : J n ↦ FinPointed.smash.map
        (X := (k.carrier, n)) (Y := (k.carrier, .mk 1)) (𝟙 _, FinPointed.ρ j.down)) (fun j ↦ ?_)
          (existsUnique_smash n k.carrier)).congr ?_ fun j ↦ ?_
      · exact FinPointed.Hom.IsInert.smash_map (x := (k.carrier, n)) (y := (k.carrier, .mk 1))
          (f := (𝟙 k.carrier, FinPointed.ρ j.down))
          ((FinPointed.inert_iff _).1 (FinPointed.inert.id_mem _)) (FinPointed.isInert_ρ _)
      · exact nerveEquiv.injective rfl
      · refine ComposableArrows.ext₁ rfl rfl ?_
        refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
        rfl
  exact IsSegalAlong.reindex (f := fun j : J n ↦ FinPointed.ρ j.down) (h.congr rfl fun j ↦
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    Equiv.ulift.symm

end modulesOver

end SSet
