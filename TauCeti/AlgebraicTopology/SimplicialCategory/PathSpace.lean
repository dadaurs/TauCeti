/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialCategory.Collage
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Equalizer
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder

/-!
# The mapping path space of a morphism of simplicial copresheaves

Let `φ : M ⟶ N` be a morphism of simplicial copresheaves on a simplicial category. Its mapping path
space `P` is the copresheaf whose value at `X` consists of a point `m` of `M(X)` and a path in
`N(X)` starting at `φ(m)`. If `M` and `N` take values in Kan complexes, then `P ⟶ M` is a pointwise
trivial fibration, and `P ⟶ N`, the end point of the path, is a pointwise Kan fibration. If `φ` is a
pointwise weak homotopy equivalence, the latter is a pointwise trivial fibration. A pointwise weak
homotopy equivalence is thus joined to the identity by a span of pointwise trivial fibrations.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.Hom.pathSpace φ`: the mapping path space, with its
  projections `CategoryTheory.SimplicialCopresheaf.Hom.pathSpace.source` and
  `CategoryTheory.SimplicialCopresheaf.Hom.pathSpace.target`, and the inclusion of the constant
  paths `CategoryTheory.SimplicialCopresheaf.Hom.pathSpace.const`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.Hom.pathSpace.rlp_source`.
* `CategoryTheory.SimplicialCopresheaf.Hom.pathSpace.rlp_target`.

## References

* J. Lurie, *Higher Topos Theory*, §A.3.3.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  MorphismProperty SSet HomotopicalAlgebra SSet.modelCategoryQuillen

universe v u

namespace CategoryTheory.SimplicialCopresheaf.Hom

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {M N : SimplicialCopresheaf C}
  (φ : Hom M N)

/-- The value at `X` of the mapping path space of `φ`. -/
noncomputable abbrev pathSpaceObj (X : C) : SSet.{v} :=
  homotopyEqualizer (fst (M.obj X) (N.obj X) ≫ φ.app X) (snd _ _)

namespace pathSpaceObj

/-- The point of `M(X)`. -/
noncomputable def source (X : C) : φ.pathSpaceObj X ⟶ M.obj X :=
  homotopyEqualizer.parameter _ _ ≫ fst _ _

/-- The path in `N(X)`. -/
noncomputable def path (X : C) : φ.pathSpaceObj X ⊗ Δ[1] ⟶ N.obj X :=
  (homotopyEqualizer.homEquiv _ _ _ (𝟙 (φ.pathSpaceObj X))).homotopy.h

/-- The end point of the path. -/
noncomputable def target (X : C) : φ.pathSpaceObj X ⟶ N.obj X := ι₁ ≫ path φ X

variable {φ}

lemma homEquiv_h {X : C} {K : SSet.{v}} (a : K ⟶ φ.pathSpaceObj X) :
    (homotopyEqualizer.homEquiv _ _ _ a).homotopy.h = a ▷ Δ[1] ≫ path φ X := by
  rw [path, ← homotopyEqualizer.homEquiv_comp_homotopy_h, Category.comp_id]

lemma target_eq (X : C) : target φ X = homotopyEqualizer.parameter _ _ ≫ snd _ _ := by
  rw [target, path, Homotopy.h₁, homotopyEqualizer.homEquiv_apply_value]
  exact congrArg (· ≫ snd _ _) (Category.id_comp _)

variable (φ) in
@[reassoc]
lemma ι₀_path (X : C) : ι₀ ≫ path φ X = source φ X ≫ φ.app X := by
  rw [path, Homotopy.h₀, homotopyEqualizer.homEquiv_apply_value, source, Category.assoc]
  rfl

lemma hom_ext {X : C} {K : SSet.{v}} {a b : K ⟶ φ.pathSpaceObj X}
    (h₁ : a ≫ source φ X = b ≫ source φ X) (h₂ : a ▷ Δ[1] ≫ path φ X = b ▷ Δ[1] ≫ path φ X) :
    a = b := by
  have h₃ : a ≫ target φ X = b ≫ target φ X := by
    simpa only [target, ← ι₁_comp_assoc] using congrArg (ι₁ ≫ ·) h₂
  rw [target_eq] at h₃
  refine (homotopyEqualizer.homEquiv _ _ _).injective (homotopyEqualizer.Family.ext _ _ ?_ ?_)
  · rw [homotopyEqualizer.homEquiv_apply_value, homotopyEqualizer.homEquiv_apply_value]
    exact CartesianMonoidalCategory.hom_ext _ _ ((Category.assoc _ _ _).trans (h₁.trans
      (Category.assoc _ _ _).symm)) ((Category.assoc _ _ _).trans (h₃.trans
      (Category.assoc _ _ _).symm))
  · rw [homEquiv_h, homEquiv_h, h₂]

/-- A map to the mapping path space is given by a map to `M(X)` and a homotopy starting at its
image in `N(X)`. -/
noncomputable def lift {X : C} {K : SSet.{v}} (a : K ⟶ M.obj X) (h : K ⊗ Δ[1] ⟶ N.obj X)
    (w : ι₀ ≫ h = a ≫ φ.app X) : K ⟶ φ.pathSpaceObj X :=
  (homotopyEqualizer.homEquiv _ _ _).symm
    { value := CartesianMonoidalCategory.lift a (ι₁ ≫ h)
      homotopy := .mk' h (by rw [w, lift_fst_assoc]) (by rw [lift_snd]) }

section

variable {X : C} {K : SSet.{v}} (a : K ⟶ M.obj X) (h : K ⊗ Δ[1] ⟶ N.obj X)
  (w : ι₀ ≫ h = a ≫ φ.app X)

@[reassoc (attr := simp)]
lemma lift_source : lift a h w ≫ source φ X = a := by
  rw [lift, source, homotopyEqualizer.homEquiv_symm_parameter_assoc, lift_fst]

@[reassoc (attr := simp)]
lemma lift_path : lift a h w ▷ Δ[1] ≫ path φ X = h := by
  rw [← homEquiv_h, lift, Equiv.apply_symm_apply, Homotopy.mk'_h]

@[reassoc (attr := simp)]
lemma lift_target : lift a h w ≫ target φ X = ι₁ ≫ h := by
  rw [target, ← ι₁_comp_assoc, lift_path]

end

/-- The homotopy defining the action on the mapping path space. -/
noncomputable def actPath (φ : Hom M N) (X Y : C) :
    (φ.pathSpaceObj X ⊗ (X ⟶[SSet] Y)) ⊗ Δ[1] ⟶ N.obj Y :=
  CartesianMonoidalCategory.lift (fst _ _ ▷ _ ≫ path φ X) (fst _ _ ≫ snd _ _) ≫ N.act X Y

private lemma ι₀_actPath (X Y : C) :
    ι₀ ≫ actPath φ X Y = (source φ X ▷ _ ≫ M.act X Y) ≫ φ.app Y := by
  rw [actPath, Category.assoc, φ.naturality, ← comp_whiskerRight_assoc, ← ι₀_path,
    ← Category.assoc]
  rfl

/-- The action on the mapping path space. -/
noncomputable def act (φ : Hom M N) (X Y : C) :
    φ.pathSpaceObj X ⊗ (X ⟶[SSet] Y) ⟶ φ.pathSpaceObj Y :=
  lift (source φ X ▷ _ ≫ M.act X Y) (actPath φ X Y) (ι₀_actPath X Y)

@[reassoc (attr := simp)]
lemma act_source (X Y : C) : act φ X Y ≫ source φ Y = source φ X ▷ _ ≫ M.act X Y :=
  lift_source _ _ _

@[reassoc (attr := simp)]
lemma act_path (X Y : C) : act φ X Y ▷ Δ[1] ≫ path φ Y = actPath φ X Y :=
  lift_path _ _ _

@[reassoc (attr := simp)]
lemma act_target (X Y : C) : act φ X Y ≫ target φ Y = target φ X ▷ _ ≫ N.act X Y := by
  rw [act, lift_target, actPath, target, ← Category.assoc]
  rfl

variable (φ) in
/-- The constant paths. -/
noncomputable def const (X : C) : M.obj X ⟶ φ.pathSpaceObj X :=
  lift (𝟙 _) (fst _ _ ≫ φ.app X) (Category.id_comp _).symm

variable (φ) in
@[reassoc]
lemma const_source (X : C) : const φ X ≫ source φ X = 𝟙 _ := lift_source _ _ _

variable (φ) in
@[reassoc]
lemma const_path (X : C) : const φ X ▷ Δ[1] ≫ path φ X = fst _ _ ≫ φ.app X := lift_path _ _ _

variable (φ) in
@[reassoc]
lemma const_target (X : C) : const φ X ≫ target φ X = φ.app X :=
  (lift_target _ _ _).trans rfl

lemma const_act (X Y : C) : M.act X Y ≫ const φ Y = const φ X ▷ _ ≫ act φ X Y := by
  refine pathSpaceObj.hom_ext ?_ ?_
  · rw [Category.assoc, const_source, Category.comp_id, Category.assoc, act_source,
      ← comp_whiskerRight_assoc, const_source, id_whiskerRight, Category.id_comp]
  · rw [comp_whiskerRight_assoc, const_path, comp_whiskerRight_assoc, act_path]
    ext n x
    refine (congrArg (fun f ↦ f.app n x.1) (φ.naturality X Y)).trans ?_
    exact congrArg (fun a ↦ (N.act X Y).app n (a, x.1.2))
      (congrArg (fun f ↦ f.app n (x.1.1, x.2)) (const_path φ X)).symm

end pathSpaceObj

open pathSpaceObj

/-- The **mapping path space** of a morphism `φ : M ⟶ N` of simplicial copresheaves. -/
@[expose, simps]
noncomputable def pathSpace : SimplicialCopresheaf C where
  obj := φ.pathSpaceObj
  act := pathSpaceObj.act φ
  act_id X := by
    refine pathSpaceObj.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, act_source, whisker_exchange_assoc,
        ← rightUnitor_inv_naturality_assoc, M.act_id, Category.comp_id, Category.id_comp]
    · rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, act_path, id_whiskerRight,
        Category.id_comp]
      ext n x
      exact congrArg (fun f ↦ f.app n ((path φ X).app n x)) (N.act_id X)
  act_comp X Y Z := by
    refine pathSpaceObj.hom_ext ?_ ?_
    · simp only [Category.assoc, act_source]
      rw [← comp_whiskerRight_assoc, act_source, comp_whiskerRight_assoc,
        ← associator_inv_naturality_left_assoc, M.act_comp, whisker_exchange_assoc]
    · simp only [comp_whiskerRight, Category.assoc, act_path]
      ext n x
      refine Eq.trans ?_ (congrArg (fun f ↦ f.app n
        ((path φ X).app n (x.1.1, x.2), x.1.2.1, x.1.2.2)) (N.act_comp X Y Z))
      exact congrArg (fun a ↦ (N.act Y Z).app n (a, x.1.2.2))
        (congrArg (fun f ↦ f.app n ((x.1.1, x.1.2.1), x.2)) (act_path (φ := φ) X Y))

namespace pathSpace

/-- The projection of the mapping path space to `M`. -/
@[expose, simps]
noncomputable def source : Hom (pathSpace φ) M where
  app := pathSpaceObj.source φ
  naturality := act_source

/-- The end point of the path, as a morphism from the mapping path space to `N`. -/
@[expose, simps]
noncomputable def target : Hom (pathSpace φ) N where
  app := pathSpaceObj.target φ
  naturality := act_target

/-- The inclusion of `M` into the mapping path space as the constant paths. -/
@[expose, simps]
noncomputable def const : Hom M φ.pathSpace where
  app := pathSpaceObj.const φ
  naturality := const_act

lemma const_app_source (X : C) : (const φ).app X ≫ (source φ).app X = 𝟙 _ :=
  const_source φ X

lemma const_app_target (X : C) : (const φ).app X ≫ (target φ).app X = φ.app X :=
  const_target φ X

variable {φ}

/-- **The projection of the mapping path space to `M` is a pointwise trivial fibration**, if `N`
takes values in Kan complexes. -/
theorem rlp_source (hN : ∀ X, SSet.KanComplex (N.obj X)) (X : C) :
    (monomorphisms SSet).rlp ((source φ).app X) := by
  intro A B i hi
  have : Mono i := hi
  have := hN X
  change HasLiftingProperty i (pathSpaceObj.source φ X)
  refine ⟨fun {a b} sq ↦ ?_⟩
  let p : N.obj X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have : Fibration p := (isFibrant_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance
  have w := sq.w
  obtain ⟨L, h₀, h₁, -⟩ := exists_lift_cylinder_ι₀_of_mono i p
    (stdSimplex.isTerminalObj₀.from _) (b ≫ φ.app X) (a ▷ Δ[1] ≫ path φ X)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by rw [ι₀_comp_assoc, ι₀_path, reassoc_of% w])
  refine ⟨⟨⟨pathSpaceObj.lift b L h₀, pathSpaceObj.hom_ext ?_ ?_, lift_source _ _ _⟩⟩⟩
  · rw [Category.assoc, lift_source, w]
  · rw [comp_whiskerRight_assoc, lift_path, h₁]

/-- **The end point of the path is a pointwise trivial fibration**, if `φ` is a pointwise weak
homotopy equivalence between copresheaves of Kan complexes. -/
theorem rlp_target (hM : ∀ X, SSet.KanComplex (M.obj X)) (hN : ∀ X, SSet.KanComplex (N.obj X))
    (h : ∀ X, IsWeakHomotopyEquivalence (φ.app X)) (X : C) :
    (monomorphisms SSet).rlp ((target φ).app X) := by
  have := hM X
  have := hN X
  have := h X
  change (monomorphisms SSet).rlp (pathSpaceObj.target φ X)
  have hs : IsWeakHomotopyEquivalence (pathSpaceObj.source φ X) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms (rlp_source (φ := φ) hN X)
  have : Fibration (pathSpaceObj.target φ X) := by
    have : Fibration (homotopyEqualizer.parameter (fst (M.obj X) (N.obj X) ≫ φ.app X) (snd _ _)) :=
      inferInstance
    have : Fibration (snd (M.obj X) (N.obj X)) :=
      (fibration_iff _).2 ((fibrations SSet).of_isPullback
        (IsPullback.of_is_product' (tensorProductIsBinaryProduct _ _) stdSimplex.isTerminalObj₀)
        ((fibration_iff _).1 ((isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from _)
          stdSimplex.isTerminalObj₀).1 inferInstance)))
    rw [target_eq]
    infer_instance
  let s : M.obj X ⟶ φ.pathSpaceObj X := (const φ).app X
  have : IsWeakHomotopyEquivalence (s ≫ pathSpaceObj.source φ X) := by
    rw [show s ≫ pathSpaceObj.source φ X = 𝟙 _ from const_app_source φ X]
    infer_instance
  exact rlp_monomorphisms_of_isWeakHomotopyEquivalence_comp
    (.of_postcomp s (pathSpaceObj.source φ X)) (const_app_target φ X)

end pathSpace

end CategoryTheory.SimplicialCopresheaf.Hom
