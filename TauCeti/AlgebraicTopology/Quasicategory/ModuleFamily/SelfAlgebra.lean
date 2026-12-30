/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Pairs
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.CommAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction

/-!
# An algebra as an algebra in its modules

Let `A` be a commutative algebra of a symmetric monoidal quasicategory. We construct the commutative
algebra of `Mod_A(C)` given by `A` itself: it sends the marked finite pointed set `S` and the finite
pointed set `n` to `A(S ∧ n)`. Its underlying commutative algebra of `C` is `A`.

We also show that the two models of the quasicategory of commutative algebras, by sections and as a
family of functors with trivial parameters, are isomorphic.

## Main definitions

* `SSet.commAlgebrasIso q`: the isomorphism of the two models.
* `SSet.modulesOver.selfAlgebra A`: the commutative algebra `A` in `Mod_A(C)`.

## Main results

* `SSet.modulesOver.algebraForget_selfAlgebra`: its underlying commutative algebra is `A`.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.4.1.7.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

open moduleFamily (univAlgebra univAlgebra_comp isCoCartesian_univAlgebra)

/-- The comparison map from the commutative algebras as sections to the commutative algebras as a
family of functors. -/
noncomputable def toAlgebraFunctors : (commAlgebras q : SSet) ⟶ algebraFunctors q :=
  markedFamily.lift (stdSimplex.isTerminalObj₀.from _) (univAlgebra q)
    ((univAlgebra_comp q).trans (whiskerLeft_fst _ _).symm) fun w _ _ e he ↦
      (isCoCartesian_univAlgebra q w e ((FinPointed.inert_iff _).2 he)).of_edge_eq
        (congrArg (fun z ↦ (univAlgebra q).app _ (e.edge, z)) (const_app_one w e.edge).symm)

@[reassoc]
lemma whiskerLeft_toAlgebraFunctors_ev : nerve FinPointed.{u} ◁ (toAlgebraFunctors q ≫
    markedFamily.ι q _ _) ≫ ihomFamily.ev q algebraShape = univAlgebra q := by
  rw [toAlgebraFunctors, markedFamily.lift_ι, ihomFamily.whiskerLeft_lift_ev]

/-- The comparison map from the commutative algebras as a family of functors to the commutative
algebras as sections. -/
noncomputable def ofAlgebraFunctors : algebraFunctors q ⟶ (commAlgebras q : SSet) :=
  Subcomplex.lift (ihomOver.homEquiv.symm ⟨nerve FinPointed.{u} ◁ markedFamily.ι q _ _ ≫
    ihomFamily.ev q algebraShape, by
      rw [Category.assoc, ihomFamily.ev_comp, Category.comp_id]; rfl⟩) (by
    rw [commAlgebras_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
    intro G x y e he
    rw [ihomOver.obj₀Equiv_app_coe, Equiv.apply_symm_apply]
    exact markedFamily.isCoCartesian_of_app (𝟙 _) G e ((FinPointed.inert_iff _).1 he))

@[reassoc]
lemma homEquiv_ofAlgebraFunctors_ι : (ihomOver.homEquiv (ofAlgebraFunctors q ≫
    (commAlgebras q).ι)).val = nerve FinPointed.{u} ◁ markedFamily.ι q _ _ ≫
      ihomFamily.ev q algebraShape := by
  rw [ofAlgebraFunctors, Subcomplex.lift_ι, Equiv.apply_symm_apply]

/-- **The two models of the quasicategory of commutative algebras.** -/
@[expose, simps]
noncomputable def commAlgebrasIso : (commAlgebras q : SSet) ≅ algebraFunctors q where
  hom := toAlgebraFunctors q
  inv := ofAlgebraFunctors q
  hom_inv_id := by
    rw [← cancel_mono (commAlgebras q).ι]
    refine ihomOver.homEquiv.injective (Subtype.ext ?_)
    rw [Category.assoc, ihomOver.homEquiv_comp_coe, homEquiv_ofAlgebraFunctors_ι,
      ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_toAlgebraFunctors_ev,
      Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (markedFamily.ι q _ _)]
    refine ihomFamily.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_toAlgebraFunctors_ev,
      Category.id_comp, ← homEquiv_ofAlgebraFunctors_ι, ← ihomOver.homEquiv_comp_coe]

namespace modulesOver

variable {q} (A : (commAlgebras q : SSet) _⦋0⦌)

private lemma self_aux : (CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u})) ≫
    moduleFamily.algebraFamilyOf q (𝟭 _)) ≫ moduleFamily.toAlgebra q =
      𝟙 _ ≫ base A := by
  rw [Category.id_comp, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_mono (markedFamily.ι q _ _), Category.assoc, markedFamily.restr_ι _ _ fun _ h ↦ h]
  refine ihomFamily.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ihomFamily.restr_π]
    exact (moduleFamily.algebraFamilyOf_π q _).trans (moduleFamily.algebraFamilyOf_π q _).symm
  · rw [moduleFamily.algebraFamilyOf_ev, ← Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc, moduleFamily.algebraFamilyOf_ev]
    rfl

/-- The section of `Mod_A(C)^⊗` which sends `n` to the module `S ↦ A(S ∧ n)`. -/
noncomputable def self : nerve FinPointed.{u} ⟶ modulesOver A :=
  (isPullback A).lift (CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u})) ≫
    moduleFamily.algebraFamilyOf q (𝟭 _)) (𝟙 _) (self_aux A)

@[reassoc (attr := simp)]
lemma self_π : self A ≫ π A = 𝟙 _ := (isPullback A).lift_snd _ _ _

@[reassoc (attr := simp)]
lemma self_toModuleFamily : self A ≫ ι A ≫ modules.toFamily q =
    CartesianMonoidalCategory.lift (const A) (𝟙 (nerve FinPointed.{u})) ≫
      moduleFamily.algebraFamilyOf q (𝟭 _) := (isPullback A).lift_fst _ _ _

/-- The section `n ↦ A(n)` given by a commutative algebra. -/
noncomputable abbrev algebraSection : nerve FinPointed.{u} ⟶ X :=
  CartesianMonoidalCategory.lift (𝟙 _) (const A) ≫ univAlgebra q

lemma algebraSection_comp : algebraSection A ≫ q = 𝟙 _ := by
  rw [Category.assoc, univAlgebra_comp, lift_fst]

lemma isCoCartesian_map_algebraSection ⦃m n : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge m n)
    (he : FinPointed.inert e.edge.hom) : (e.map (algebraSection A)).IsCoCartesian q :=
  (isCoCartesian_univAlgebra q A e he).of_edge_eq
    (congrArg (fun z ↦ (univAlgebra q).app _ (e.edge, z)) (const_app_one A e.edge)).symm

/-- The module `A` is given by the functor `(S, n) ↦ A(S ∧ n)`. -/
lemma self_ev : nerve MarkedFinPointed.{u} ◁ (self A ≫ toModuleFamily A ≫ markedFamily.ι q _ _) ≫
    ihomFamily.ev q _ = moduleShape (𝟭 _) ≫ algebraSection A := by
  have h : self A ≫ toModuleFamily A ≫ markedFamily.ι q _ _ = CartesianMonoidalCategory.lift
      (const A) (𝟙 (nerve FinPointed.{u})) ≫ moduleFamily.algebraFamilyOf q (𝟭 _) ≫
        markedFamily.ι q _ _ := by
    rw [toModuleFamily, ← Category.assoc, self_toModuleFamily, Category.assoc]
  rw [h, MonoidalCategory.whiskerLeft_comp_assoc, moduleFamily.algebraFamilyOf_ev,
    comp_lift_assoc, comp_lift_assoc, comp_lift_assoc]
  simp only [whiskerLeft_fst, whiskerLeft_snd_assoc, lift_fst, lift_snd, Category.comp_id,
    comp_const]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp

/-- The values of the module `S ↦ A(S ∧ n)`. -/
lemma self_evalAt (k : (nerve MarkedFinPointed.{u}) _⦋0⦌) :
    self A ≫ toModuleFamily A ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ k =
      CartesianMonoidalCategory.lift (const k) (𝟙 _) ≫ moduleShape (𝟭 _) ≫ algebraSection A := by
  rw [← self_ev, lift_whiskerLeft_assoc, Category.id_comp]
  exact (ihomFamily.comp_evalAt (self A ≫ toModuleFamily A ≫ markedFamily.ι q _ _) k)

/-- The object of `C` underlying the module `A` is `A`. -/
lemma self_forgetTensor : self A ≫ forgetTensor A = algebraSection A := by
  rw [forgetTensor_eq_evalAt, self_evalAt]
  have h : CartesianMonoidalCategory.lift
      (const ((nerveMap linear.{u}).app _ moduleFamily.modVertex)) (𝟙 (nerve FinPointed.{u})) ≫
        moduleShape (𝟭 _) = 𝟙 _ := by
    refine Eq.trans ?_ moduleFamily.lift_modVertex_moduleShape
    rw [show moduleShape linear.{u} = nerveMap linear ▷ _ ≫ moduleShape (𝟭 _) from
      moduleShape_comp linear (𝟭 _), lift_whiskerRight_assoc, const_comp]
  rw [reassoc_of% h]

variable [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)

include hq in
lemma isCoCartesian_map_self ⦃m n : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge m n)
    (he : FinPointed.inert e.edge.hom) : (e.map (self A)).IsCoCartesian (π A) := by
  have := moduleFamily.coCartesianFibration_toAlgebra hq
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  refine (Edge.isCoCartesian_iff_map_of_isPullback (isPullback A) _).2 ?_
  refine Edge.IsCoCartesian.of_comp (r := moduleFamily.π q (nullShape ⋙ linear.{u})) ?_ ?_
  · have h : moduleFamily.toAlgebra q ≫ moduleFamily.π q (nullShape ⋙ linear.{u}) =
        moduleFamily.π q _ :=
      (markedFamily.restr_ι_assoc _ _ _ _).trans (congrArg _ (ihomFamily.restr_π _ _))
    rw [h]
    refine (moduleFamily.isCoCartesian_algebraFamilyOf q (𝟭 _) A e he).of_edge_eq ?_
    refine Eq.trans ?_ (congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) (self_toModuleFamily A)).symm
    exact congrArg (fun z ↦ (moduleFamily.algebraFamilyOf q (𝟭 _)).app _ (z, e.edge))
      (const_app_one A e.edge).symm
  · refine (moduleFamily.isCoCartesian_algebraFamily q A e he).of_edge_eq ?_
    have h : (self A ≫ ι A ≫ modules.toFamily q) ≫ moduleFamily.toAlgebra q = base A := by
      rw [Category.assoc, (isPullback A).w, self_π_assoc]
    refine Eq.trans ?_ (congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) h).symm
    exact congrArg (fun z ↦ (moduleFamily.algebraFamily q).app _ (z, e.edge))
      (const_app_one A e.edge).symm

private noncomputable def selfMap : Δ[0] ⟶ algebraFunctors (π A) :=
  markedFamily.lift (𝟙 Δ[0]) (fst _ _ ≫ self A) (by rw [Category.assoc, self_π]; rfl)
    fun w _ _ e he ↦ (isCoCartesian_map_self A hq e ((FinPointed.inert_iff _).2 he)).of_edge_eq
      rfl

/-- **The commutative algebra `A` in `Mod_A(C)`.** -/
noncomputable def selfAlgebra : (algebraFunctors (π A)) _⦋0⦌ :=
  (selfMap A hq).app _ (stdSimplex.obj₀Equiv.symm 0)

@[reassoc]
private lemma selfMap_ev : nerve FinPointed.{u} ◁ (selfMap A hq ≫ markedFamily.ι (π A) _ _) ≫
    ihomFamily.ev (π A) algebraShape = fst _ _ ≫ self A := by
  rw [selfMap, markedFamily.lift_ι, ihomFamily.whiskerLeft_lift_ev]

/-- The values of the commutative algebra `A` in `Mod_A(C)`. -/
lemma lift_selfAlgebra_ev : CartesianMonoidalCategory.lift (𝟙 (nerve FinPointed.{u}))
    (const ((markedFamily.ι (π A) _ _).app _ (selfAlgebra A hq))) ≫ ihomFamily.ev _ _ =
      self A := by
  have h : const ((markedFamily.ι (π A) _ _).app _ (selfAlgebra A hq)) =
      const (X := nerve FinPointed.{u}) (stdSimplex.obj₀Equiv.symm 0) ≫ selfMap A hq ≫
        markedFamily.ι (π A) _ _ := by
    rw [const_comp]
    rfl
  rw [h, ← lift_whiskerLeft_assoc, selfMap_ev, lift_fst_assoc, Category.id_comp]

/-- The commutative algebra underlying `A` is `A`. -/
theorem algebraForget_selfAlgebra : (algebraForget A hq).app _ (selfAlgebra A hq) =
    (toAlgebraFunctors q).app _ A := by
  have h : selfMap A hq ≫ algebraForget A hq = const A ≫ toAlgebraFunctors q := by
    rw [← cancel_mono (markedFamily.ι q _ _)]
    refine ihomFamily.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      algebraForget_ev, MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_toAlgebraFunctors_ev,
      ← MonoidalCategory.whiskerLeft_comp_assoc, selfMap_ev_assoc, self_forgetTensor,
      comp_lift_assoc, Category.comp_id, comp_const]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [lift_fst, whiskerLeft_fst]
    · rw [lift_snd, whiskerLeft_snd, comp_const]
  refine (congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h).trans ?_
  exact congrArg ((toAlgebraFunctors q).app _) (by simp [const]; rfl)

end modulesOver

end SSet
