/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Relative
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Sweep
public import TauCeti.AlgebraicTopology.Quasicategory.FunctorFamily
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component

/-!
# Free extension of functors along a coreflection

Let `i : L ⟶ P` be a functor with a right adjoint `T : P ⟶ L`, and `β : P × Z ⟶ B` a family of
diagrams in the base of a coCartesian fibration `q : X ⟶ B`. Restriction along `i` sends functors
`M : P ⟶ X` over `β` to functors `L ⟶ X`. It has a left adjoint relative to `Z`, the free functor,
which sends `G` to `x ↦ β(ε_x)_! G (T x)`, where `ε_x : i T x ⟶ x` is the counit. If the
coreflection is constant on a part `K₀` of `L`, then the adjunction is relative to the functors on
`K₀`. This applies to modules over varying algebras with their free module functor.

All the structure is given by transport along simplices in families (`SSet.FreeExtension.sweep`).
One of the triangle identities is also of this form. The other one is only proved up to an
equivalence: the component `z` at `x` of the composite `F G ⟶ F i^* F G ⟶ F G` satisfies
`c ≫ z = c`, where `c : G (T x) ⟶ (F G) x` is the coCartesian transport. This follows from the
naturality of the transport and suffices, by `SSet.RelativeAdjunction.adjunction`.

## Main definitions

* `SSet.Coreflection`: a functor with a right adjoint, given by homotopies.
* `SSet.Coreflection.freeFunctor`: the free functor.
* `SSet.Coreflection.relativeAdjunction`: the free functor is left adjoint to restriction.

## Main results

* `SSet.Coreflection.isIso_zigzag_relativeAdjunction`: the remaining triangle is an equivalence.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {X B K₀ P L Z : SSet.{u}}

/-- A coreflection of simplicial sets: functors `i : L ⟶ P` and `T : P ⟶ L`, with a unit
`l ⟶ T i l` and a counit `i T x ⟶ x` which satisfy the triangle identities. The first one is
given by a homotopy, and the second one is only required objectwise. -/
structure Coreflection (i : L ⟶ P) where
  /-- The right adjoint. -/
  right : P ⟶ L
  /-- The unit. -/
  unit : Homotopy (𝟙 L) (i ≫ right)
  /-- The counit. -/
  counit : Homotopy (right ≫ i) (𝟙 P)
  /-- The triangle `i l ⟶ i T i l ⟶ i l`. -/
  triangle : L ⊗ Δ[2] ⟶ P
  δ_two_triangle : L ◁ stdSimplex.δ 2 ≫ triangle = unit.h ≫ i
  δ_zero_triangle : L ◁ stdSimplex.δ 0 ≫ triangle = i ▷ _ ≫ counit.h
  δ_one_triangle : L ◁ stdSimplex.δ 1 ≫ triangle = fst _ _ ≫ i
  nonempty_compStruct (x : P _⦋0⦌) : Nonempty (Edge.CompStruct (unit.component (right.app _ x))
    ((counit.component x).map right) (Edge.id (right.app _ x)))

/-- The structure of a coreflection is constant on `k₀ : K₀ ⟶ L`. -/
structure Coreflection.IsConstantOn {i : L ⟶ P} (R : Coreflection i) (k₀ : K₀ ⟶ L) : Prop where
  right : k₀ ≫ i ≫ R.right = k₀
  unit : k₀ ▷ _ ≫ R.unit.h = fst _ _ ≫ k₀
  counit : (k₀ ≫ i) ▷ _ ≫ R.counit.h = fst _ _ ≫ k₀ ≫ i
  triangle : k₀ ▷ _ ≫ R.triangle = fst _ _ ≫ k₀ ≫ i

namespace Coreflection

variable {i : L ⟶ P} (R : Coreflection i) {q : X ⟶ B} (c : UnitalCleavage q) (β : P ⊗ Z ⟶ B)

open FreeExtension

/-- The initial vertex of a simplex, as a constant map. -/
private abbrev zero (W : SSet.{u}) (n : ℕ) : W ⟶ Δ[n] := const (stdSimplex.obj₀Equiv.symm 0)

/-- The final vertex of a simplex, as a constant map. -/
private abbrev last (W : SSet.{u}) (n : ℕ) : W ⟶ Δ[n] :=
  const (stdSimplex.obj₀Equiv.symm (Fin.last n))

private lemma whiskerLeft_zero_comp {A W : SSet.{u}} {f g : A ⟶ P} (H : Homotopy f g) :
    A ◁ zero W 1 ≫ H.h = fst _ _ ≫ f := by
  refine Eq.trans ?_ (congrArg (fst A W ≫ ·) H.h₀)
  rw [← Category.assoc]
  congr 1

private lemma whiskerLeft_last_comp {A W : SSet.{u}} {f g : A ⟶ P} (H : Homotopy f g) :
    A ◁ last W 1 ≫ H.h = fst _ _ ≫ g := by
  refine Eq.trans ?_ (congrArg (fst A W ≫ ·) H.h₁)
  rw [← Category.assoc]
  congr 1

private lemma lift_last_comp {A : SSet.{u}} {f g : A ⟶ P} (H : Homotopy f g) :
    lift (𝟙 A) (last A 1) ≫ H.h = g :=
  H.h₁

private lemma lift_last_triangle :
    lift (𝟙 L) (last L 2) ≫ R.triangle = i := by
  have h : lift (𝟙 L) (last L 2) = lift (𝟙 L) (last L 1) ≫ L ◁ stdSimplex.δ 0 := by
    ext1
    · simp
    · rw [lift_snd, lift_whiskerLeft, lift_snd, const_comp]
      congr 1
  rw [h, Category.assoc, δ_zero_triangle, lift_whiskerRight_assoc, Category.id_comp]
  have := congrArg (i ≫ ·) (lift_last_comp R.counit)
  rw [Category.comp_id, comp_lift_assoc, comp_const, Category.comp_id] at this
  exact this

/-- The free functor: a functor `G` on `L` over `β` is sent to the functor `x ↦ β(ε_x)_! G (T x)`
on `P`, where `ε` is the counit of the coreflection. -/
noncomputable def freeFunctor : ihomFamily q (i ▷ Z ≫ β) ⟶ ihomFamily q β :=
  ihomFamily.lift (ihomFamily.π q _) (sweep c (β := β) (k := i) rfl (𝟙 _) (zero _ 1) R.counit.h
    (fst _ _ ≫ R.right) (by rw [whiskerLeft_zero_comp, Category.assoc])) (by
      rw [sweep_comp c rfl _ _ _ _ _ (lift_last_comp R.counit), id_whiskerRight, Category.id_comp,
        Category.id_comp])

@[reassoc (attr := simp)]
lemma freeFunctor_π : R.freeFunctor c β ≫ ihomFamily.π q β = ihomFamily.π q _ :=
  ihomFamily.lift_π _ _ _

private lemma whiskerLeft_freeFunctor_ev : P ◁ R.freeFunctor c β ≫ ihomFamily.ev q β =
    sweep c (β := β) (k := i) rfl (𝟙 _) (zero _ 1) R.counit.h (fst _ _ ≫ R.right)
      (by rw [whiskerLeft_zero_comp, Category.assoc]) :=
  ihomFamily.whiskerLeft_lift_ev _ _ _

private lemma ι₀_snd_δ_two (W : SSet.{u}) :
    ι₀ ≫ snd W Δ[1] ≫ stdSimplex.δ 2 = zero W 1 ≫ stdSimplex.δ 1 := by
  rw [ι₀_snd_assoc, const_comp, const_comp]
  congr 1

private lemma ι₁_snd_δ_two (W : SSet.{u}) :
    ι₁ ≫ snd W Δ[1] ≫ stdSimplex.δ 2 = zero W 1 ≫ stdSimplex.δ 0 := by
  rw [ι₁_snd_assoc, const_comp, const_comp]
  congr 1

private lemma whiskerLeft_ι₀_comp {A W : SSet.{u}} {f g : A ⟶ P} (H : Homotopy f g) :
    A ◁ (ι₀ : W ⟶ _) ≫ A ◁ snd _ _ ≫ H.h = fst _ _ ≫ f := by
  rw [← whiskerLeft_zero_comp H, ← whiskerLeft_comp_assoc]
  congr 1

private lemma whiskerLeft_ι₁_comp {A W : SSet.{u}} {f g : A ⟶ P} (H : Homotopy f g) :
    A ◁ (ι₁ : W ⟶ _) ≫ A ◁ snd _ _ ≫ H.h = fst _ _ ≫ g := by
  rw [← whiskerLeft_last_comp H, ← whiskerLeft_comp_assoc]
  congr 1

/-- The unit of the free functor. -/
noncomputable def freeUnit : Homotopy (𝟙 (ihomFamily q (i ▷ Z ≫ β)))
    (R.freeFunctor c β ≫ ihomFamily.restr q i rfl) :=
  .mk' (ihomFamily.lift (fst _ _ ≫ ihomFamily.π q _)
    (sweep c (β := β) (k := i) rfl (fst _ _) (snd _ _ ≫ stdSimplex.δ 2) R.triangle
      (L ◁ snd _ _ ≫ R.unit.h) (by simp [δ_two_triangle])) (by
        rw [sweep_comp c rfl _ _ _ _ _ R.lift_last_triangle, whisker_exchange_assoc]))
    (ihomFamily.hom_ext (by simp) (by
      rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_lift_ev, whiskerLeft_sweep]
      refine (sweep_congr c rfl _ (φ' := 𝟙 _) (by simp) (ι₀_snd_δ_two _) rfl
        (whiskerLeft_ι₀_comp _)).trans ?_
      rw [sweep_comp_simplex c rfl _ _ _ _ _ (by rfl)]
      refine (sweep_congr c rfl _ rfl rfl R.δ_one_triangle rfl).trans ?_
      rw [sweep_fst_comp c rfl _ _ _ _ _ (by simp)]
      simp)) (ihomFamily.hom_ext (by simp) (by
      have h : L ◁ (R.freeFunctor c β ≫ ihomFamily.restr q i rfl) ≫ ihomFamily.ev q (i ▷ Z ≫ β) =
          sweep c (β := β) (k := i) rfl (𝟙 _) (zero _ 1) (i ▷ _ ≫ R.counit.h)
            (i ▷ _ ≫ fst _ _ ≫ R.right) (by
              rw [whisker_exchange_assoc, whiskerLeft_zero_comp, Category.assoc,
                Category.assoc]) := by
        rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
          whiskerLeft_freeFunctor_ev, whiskerRight_sweep]
      rw [h, whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_lift_ev, whiskerLeft_sweep]
      refine (sweep_congr c rfl _ (φ' := 𝟙 _) (by simp) (ι₁_snd_δ_two _) rfl
        (v' := i ▷ _ ≫ fst _ _ ≫ R.right) ((whiskerLeft_ι₁_comp _).trans (by simp))).trans ?_
      rw [sweep_comp_simplex c rfl _ _ _ _ _ (by rfl)]
      exact sweep_congr c rfl _ rfl rfl R.δ_zero_triangle rfl))

/-- The counit of the free functor. -/
noncomputable def freeCounit : Homotopy (ihomFamily.restr q i rfl ≫ R.freeFunctor c β)
    (𝟙 (ihomFamily q β)) :=
  .mk' (ihomFamily.lift (fst _ _ ≫ ihomFamily.π q _)
    (sweep c (β := β) (k := 𝟙 P) (by simp) (fst _ _) (snd _ _) R.counit.h
      (P ◁ snd _ _ ≫ R.counit.h) (by simp)) (by
        rw [sweep_comp c _ _ _ _ _ _ (lift_last_comp R.counit)]; simp))
    (ihomFamily.hom_ext (by simp) (by
      have h : P ◁ (ihomFamily.restr q i rfl ≫ R.freeFunctor c β) ≫ ihomFamily.ev q β =
          sweep c (β := β) (k := i ≫ 𝟙 P) (by simp) (𝟙 _ ≫ ihomFamily.restr q i rfl)
            (zero _ 1) R.counit.h (fst _ _ ≫ R.right) (by rw [whiskerLeft_zero_comp]; simp) := by
        rw [whiskerLeft_comp_assoc, whiskerLeft_freeFunctor_ev, whiskerLeft_sweep]
        exact sweep_congr c rfl _ (by simp) (comp_const _ _) rfl (whiskerLeft_fst_assoc _ _ _)
      rw [h, whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_lift_ev, whiskerLeft_sweep,
        sweep_restr c (by simp)]
      refine sweep_congr c _ _ (by simp) rfl rfl ((whiskerLeft_ι₀_comp _).trans (by simp))))
    (ihomFamily.hom_ext (by simp) (by
      rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_lift_ev, whiskerLeft_sweep]
      refine (sweep_congr c _ _ (φ' := 𝟙 _) (a' := last _ 1)
        (v' := fst _ _) (by simp) rfl rfl ((whiskerLeft_ι₁_comp _).trans (by simp))).trans ?_
      rw [sweep_const]
      simp))

section RelativeAdjunction

@[reassoc]
lemma freeUnit_π : (R.freeUnit c β).h ≫ ihomFamily.π q _ = fst _ _ ≫ ihomFamily.π q _ :=
  ihomFamily.lift_π _ _ _

@[reassoc]
lemma freeCounit_π : (R.freeCounit c β).h ≫ ihomFamily.π q _ = fst _ _ ≫ ihomFamily.π q _ :=
  ihomFamily.lift_π _ _ _

private lemma whiskerLeft_freeUnit_ev : L ◁ (R.freeUnit c β).h ≫ ihomFamily.ev q _ =
    sweep c (β := β) (k := i) rfl (fst _ _) (snd _ _ ≫ stdSimplex.δ 2) R.triangle
      (L ◁ snd _ _ ≫ R.unit.h) (by simp [δ_two_triangle]) :=
  ihomFamily.whiskerLeft_lift_ev _ _ _

private lemma whiskerLeft_freeCounit_ev : P ◁ (R.freeCounit c β).h ≫ ihomFamily.ev q _ =
    sweep c (β := β) (k := 𝟙 P) (by simp) (fst _ _) (snd _ _) R.counit.h
      (P ◁ snd _ _ ≫ R.counit.h) (by simp) :=
  ihomFamily.whiskerLeft_lift_ev _ _ _

/-- The triangle identity for the restriction functor. -/
noncomputable def freeTriangle : ihomFamily q β ⊗ Δ[2] ⟶ ihomFamily q (i ▷ Z ≫ β) :=
  ihomFamily.lift (fst _ _ ≫ ihomFamily.π q _)
    (sweep c (β := β) (k := 𝟙 P) (by simp) (fst _ _) (snd _ _) R.triangle
      (L ◁ snd _ _ ≫ R.triangle) (by simp)) (by
        rw [sweep_comp c _ _ _ _ _ _ R.lift_last_triangle, whisker_exchange_assoc])

@[reassoc]
lemma freeTriangle_π :
    R.freeTriangle c β ≫ ihomFamily.π q _ = fst _ _ ≫ ihomFamily.π q _ :=
  ihomFamily.lift_π _ _ _

private lemma whiskerLeft_freeTriangle_ev : L ◁ R.freeTriangle c β ≫ ihomFamily.ev q _ =
    sweep c (β := β) (k := 𝟙 P) (by simp) (fst _ _) (snd _ _) R.triangle
      (L ◁ snd _ _ ≫ R.triangle) (by simp) :=
  ihomFamily.whiskerLeft_lift_ev _ _ _

private lemma δ_two_freeTriangle : _ ◁ stdSimplex.δ 2 ≫ R.freeTriangle c β =
    ihomFamily.restr q i rfl ▷ _ ≫ (R.freeUnit c β).h := by
  refine ihomFamily.hom_ext (by simp [freeTriangle_π, freeUnit_π]) ?_
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_freeTriangle_ev,
    whiskerLeft_freeUnit_ev, whiskerLeft_sweep, whiskerLeft_sweep]
  have h : L ◁ ihomFamily.restr q i rfl ▷ Δ[1] ≫ L ◁ snd _ _ ≫ R.unit.h =
      L ◁ snd (ihomFamily q β) Δ[1] ≫ R.unit.h := by
    rw [← whiskerLeft_comp_assoc, whiskerRight_snd]
  refine .trans ?_ (sweep_congr c rfl _ (φ' := fst _ _ ≫ ihomFamily.restr q i rfl)
    (by simp) (whiskerRight_snd_assoc _ _ _) rfl h).symm
  refine .trans ?_ (sweep_restr c (k := 𝟙 P) (by simp) _ _ _ i rfl _ (by
    simp [δ_two_triangle])).symm
  refine sweep_congr c _ _ (by simp) (by simp) rfl ?_
  rw [← whiskerLeft_comp_assoc, whiskerLeft_snd, whiskerLeft_comp_assoc, δ_two_triangle,
    Category.assoc]

private lemma δ_zero_freeTriangle : _ ◁ stdSimplex.δ 0 ≫ R.freeTriangle c β =
    (R.freeCounit c β).h ≫ ihomFamily.restr q i rfl := by
  refine ihomFamily.hom_ext (by simp [freeTriangle_π, freeCounit_π]) ?_
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_freeTriangle_ev,
    ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
    whiskerLeft_freeCounit_ev, whiskerLeft_sweep, whiskerRight_sweep]
  refine (sweep_congr c _ _ (φ' := fst _ _) (a' := snd _ _ ≫ stdSimplex.δ 0) (by simp) (by simp)
    rfl (v' := i ▷ _ ≫ P ◁ snd _ _ ≫ R.counit.h) ?_).trans ?_
  · rw [← whiskerLeft_comp_assoc, whiskerLeft_snd, whiskerLeft_comp_assoc, δ_zero_triangle,
      whisker_exchange_assoc]
  · rw [sweep_comp_simplex c _ _ _ _ _ _ (by rfl)]
    exact sweep_congr c _ _ rfl rfl R.δ_zero_triangle rfl

private lemma δ_one_freeTriangle : _ ◁ stdSimplex.δ 1 ≫ R.freeTriangle c β =
    fst _ _ ≫ ihomFamily.restr q i rfl := by
  refine ihomFamily.hom_ext (by simp [freeTriangle_π]) ?_
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_freeTriangle_ev,
    ihomFamily.whiskerLeft_restr_ev, whiskerLeft_sweep]
  refine (sweep_congr c _ _ (φ' := fst _ _) (a' := snd _ _ ≫ stdSimplex.δ 1) (by simp) (by simp)
    rfl (v' := fst _ _ ≫ i) ?_).trans ?_
  · rw [← whiskerLeft_comp_assoc, whiskerLeft_snd, whiskerLeft_comp_assoc, δ_one_triangle,
      whiskerLeft_fst_assoc]
  · rw [sweep_comp_simplex c _ _ _ _ _ _ (by rfl)]
    refine (sweep_congr c _ _ rfl rfl R.δ_one_triangle rfl).trans ?_
    rw [sweep_fst_comp c _ _ _ _ _ _ (by simp), whisker_exchange_assoc]

variable {k₀ : K₀ ⟶ L} (h₀ : R.IsConstantOn k₀)

/-- The free functor is left adjoint to restriction along the coreflective inclusion, relative to
the functors on a part `K₀` on which the coreflection is constant. -/
noncomputable def relativeAdjunction :
    RelativeAdjunction (ihomFamily.restr q k₀ rfl : ihomFamily q (i ▷ Z ≫ β) ⟶ _)
      (ihomFamily.restr q (k₀ ≫ i) (by simp) : ihomFamily q β ⟶ _) where
  left := R.freeFunctor c β
  right := ihomFamily.restr q i rfl
  left_comp := by
    refine ihomFamily.hom_ext (by simp) ?_
    rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_freeFunctor_ev, whiskerRight_sweep, ihomFamily.whiskerLeft_restr_ev]
    refine (sweep_congr c _ _ rfl rfl h₀.counit (v' := fst _ _ ≫ k₀) ?_).trans ?_
    · rw [whiskerRight_fst_assoc, Category.assoc, h₀.right]
    · rw [sweep_fst_comp c _ _ _ _ _ _ rfl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  right_comp := ihomFamily.restr_restr _ _ _ _ _
  unit := R.freeUnit c β
  counit := R.freeCounit c β
  unit_comp := by
    refine ihomFamily.hom_ext (by simp [freeUnit_π]) ?_
    rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_freeUnit_ev, whiskerRight_sweep]
    refine (sweep_congr c _ _ rfl rfl h₀.triangle (v' := fst _ _ ≫ k₀) ?_).trans ?_
    · rw [← whisker_exchange_assoc, h₀.unit, whiskerLeft_fst_assoc]
    · rw [sweep_fst_comp c _ _ _ _ _ _ rfl, whiskerLeft_comp_assoc,
        ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc]
  counit_comp := by
    refine ihomFamily.hom_ext (by simp [freeCounit_π]) ?_
    rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_freeCounit_ev, whiskerRight_sweep, whiskerLeft_comp_assoc,
      ihomFamily.whiskerLeft_restr_ev]
    refine (sweep_congr c _ _ rfl rfl h₀.counit (v' := fst _ _ ≫ k₀ ≫ i) ?_).trans ?_
    · rw [← whisker_exchange_assoc, h₀.counit, whiskerLeft_fst_assoc]
    · rw [sweep_fst_comp c _ _ _ _ _ _ (by simp), whisker_exchange_assoc]
  triangle := R.freeTriangle c β
  δ_two_triangle := R.δ_two_freeTriangle c β
  δ_zero_triangle := R.δ_zero_freeTriangle c β
  δ_one_triangle := R.δ_one_freeTriangle c β
  triangle_comp := by
    refine ihomFamily.hom_ext (by simp [freeTriangle_π]) ?_
    rw [whiskerLeft_comp_assoc, ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_freeTriangle_ev, whiskerRight_sweep, whiskerLeft_comp_assoc,
      ihomFamily.whiskerLeft_restr_ev]
    refine (sweep_congr c _ _ rfl rfl h₀.triangle (v' := fst _ _ ≫ k₀ ≫ i) ?_).trans ?_
    · rw [← whisker_exchange_assoc, h₀.triangle, whiskerLeft_fst_assoc]
    · rw [sweep_fst_comp c _ _ _ _ _ _ (by simp), whisker_exchange_assoc]

lemma relativeAdjunction_left : (R.relativeAdjunction c β h₀).left = R.freeFunctor c β := (rfl)

lemma relativeAdjunction_right :
    (R.relativeAdjunction c β h₀).right = ihomFamily.restr q i rfl := (rfl)

lemma relativeAdjunction_counit_component_edge (M : (ihomFamily q β) _⦋0⦌) :
    ((R.relativeAdjunction c β h₀).counit.component M).edge =
      ((R.freeCounit c β).component M).edge := (rfl)

end RelativeAdjunction

section Zigzag

open HomotopyCategory

/-- The transport homotopy from `(x, G) ↦ G (T x)` to `(x, G) ↦ (F G) x`. -/
noncomputable def freeHomotopy : Homotopy
    (lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β))
    (P ◁ R.freeFunctor c β ≫ ihomFamily.ev q β) :=
  .mk' (sweepLift c (β := β) (k := i) rfl (𝟙 _) (zero _ 1) R.counit.h (fst _ _ ≫ R.right)
    (by rw [whiskerLeft_zero_comp, Category.assoc])) (by simp)
    (by rw [ι₁_sweepLift, whiskerLeft_freeFunctor_ev])

/-- The transport homotopy lies over the counit of the coreflection. -/
lemma freeHomotopy_h_comp : (R.freeHomotopy c β).h ≫ q =
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ R.counit.h) (fst _ _ ≫ snd _ _ ≫ ihomFamily.π q _) ≫
      β := by
  rw [freeHomotopy, Homotopy.mk'_h, sweepLift_zero_comp, Category.id_comp]

/-- The components of the transport homotopy are coCartesian. -/
lemma isCoCartesian_freeHomotopy_component (x : (P ⊗ ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌) :
    ((R.freeHomotopy c β).component x).IsCoCartesian q := by
  refine (isCoCartesian_sweepLift c (β := β) (k := i) rfl (𝟙 _) (zero _ 1) R.counit.h
    (fst _ _ ≫ R.right) (by rw [whiskerLeft_zero_comp, Category.assoc]) x).of_edge_eq ?_
  rw [Homotopy.component_edge]
  rfl

/-- The transport homotopy which ends in the unit of the free functor. -/
private noncomputable def unitHomotopy : Homotopy
    (lift (L ◁ snd _ _ ≫ R.unit.h) (snd _ _ ≫ fst _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β))
    (L ◁ (R.freeUnit c β).h ≫ ihomFamily.ev q _) :=
  .mk' (sweepLift c (β := β) (k := i) rfl (fst _ _) (snd _ _ ≫ stdSimplex.δ 2) R.triangle
      (L ◁ snd _ _ ≫ R.unit.h) (by simp [δ_two_triangle])) (by simp)
    (by rw [ι₁_sweepLift, whiskerLeft_freeUnit_ev])

private lemma unitHomotopy_zero : (L ◁ ι₀) ▷ _ ≫ (R.unitHomotopy c β).h =
    fst _ _ ≫ ihomFamily.ev q (i ▷ Z ≫ β) := by
  rw [unitHomotopy, Homotopy.mk'_h, whiskerLeft_sweepLift]
  refine (sweepLift_congr c rfl _ (φ' := 𝟙 _) (by simp) (ι₀_snd_δ_two _) rfl
    (whiskerLeft_ι₀_comp _)).trans ?_
  rw [sweepLift_comp_simplex c rfl _ _ _ _ _ (by rfl)]
  refine (sweepLift_congr c rfl _ rfl rfl R.δ_one_triangle rfl).trans ?_
  rw [sweepLift_fst_comp c rfl _ _ _ _ _ (by simp)]
  simp

private lemma unitHomotopy_one : (L ◁ ι₁) ▷ _ ≫ (R.unitHomotopy c β).h =
    (i ▷ _) ▷ _ ≫ (R.freeHomotopy c β).h := by
  rw [unitHomotopy, Homotopy.mk'_h, whiskerLeft_sweepLift, freeHomotopy, Homotopy.mk'_h,
    whiskerRight_sweepLift]
  refine (sweepLift_congr c rfl _ (φ' := 𝟙 _) (by simp) (ι₁_snd_δ_two _) rfl
    (v' := i ▷ _ ≫ fst _ _ ≫ R.right) ((whiskerLeft_ι₁_comp _).trans (by simp))).trans ?_
  rw [sweepLift_comp_simplex c rfl _ _ _ _ _ (by rfl)]
  exact sweepLift_congr c rfl _ rfl rfl R.δ_zero_triangle rfl

/-- The transport homotopy which ends in the counit of the free functor. -/
private noncomputable def counitHomotopy : Homotopy
    (lift (P ◁ snd _ _ ≫ R.counit.h) (snd _ _ ≫ fst _ _) ≫ ihomFamily.ev q β)
    (P ◁ (R.freeCounit c β).h ≫ ihomFamily.ev q _) :=
  .mk' (sweepLift c (β := β) (k := 𝟙 P) (by simp) (fst _ _) (snd _ _) R.counit.h
      (P ◁ snd _ _ ≫ R.counit.h) (by simp)) (by simp)
    (by rw [ι₁_sweepLift, whiskerLeft_freeCounit_ev])

private lemma counitHomotopy_zero : (P ◁ ι₀) ▷ _ ≫ (R.counitHomotopy c β).h =
    (P ◁ ihomFamily.restr q i rfl) ▷ _ ≫ (R.freeHomotopy c β).h := by
  rw [counitHomotopy, Homotopy.mk'_h, whiskerLeft_sweepLift, freeHomotopy, Homotopy.mk'_h,
    whiskerLeft_sweepLift]
  refine .trans ?_ (sweepLift_congr c rfl _ (φ' := 𝟙 _ ≫ ihomFamily.restr q i rfl)
    (a' := zero _ 1) (v' := fst _ _ ≫ R.right) (by simp) (comp_const _ _) rfl
    (whiskerLeft_fst_assoc _ _ _)).symm
  refine .trans ?_ (sweepLift_restr c (k := 𝟙 P) (by simp) _ _ _ i rfl _ (by
    rw [whiskerLeft_zero_comp]; simp)).symm
  exact sweepLift_congr c _ _ (by simp) rfl rfl ((whiskerLeft_ι₀_comp _).trans (by simp))

private lemma counitHomotopy_one : (P ◁ ι₁) ▷ _ ≫ (R.counitHomotopy c β).h =
    fst _ _ ≫ ihomFamily.ev q β := by
  rw [counitHomotopy, Homotopy.mk'_h, whiskerLeft_sweepLift]
  refine (sweepLift_congr c _ _ (φ' := 𝟙 _) (a' := last _ 1)
    (v' := fst _ _) (by simp) rfl rfl ((whiskerLeft_ι₁_comp _).trans (by simp))).trans ?_
  rw [sweepLift_const]
  simp

/-- A commutative square in the homotopy category from a map out of `Δ[1] ⊗ Δ[1]`. -/
private lemma homMk_comp_homMk_eq_of_square {x y z w : X _⦋0⦌}
    (a : Edge x y) (b : Edge y w) (a' : Edge x z) (b' : Edge z w) (s : Δ[1] ⊗ Δ[1] ⟶ X)
    (ha : a.edge = yonedaEquiv (ι₀ ≫ s))
    (hb : b.edge = yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s))
    (ha' : a'.edge = yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s))
    (hb' : b'.edge = yonedaEquiv (ι₁ ≫ s)) :
    homMk a ≫ homMk b = homMk a' ≫ homMk b' := by
  let H : Homotopy (ι₀ ≫ s) (ι₁ ≫ s) := .mk' s rfl rfl
  let e : Edge (yonedaEquiv (stdSimplex.δ 1) : (Δ[1] : SSet.{u}) _⦋0⦌)
      (yonedaEquiv (stdSimplex.δ 0)) := Edge.mk (yonedaEquiv (𝟙 _))
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id])
  have h := H.homMk_component_naturality e
  have h₀ : (yonedaEquiv (stdSimplex.δ 1) : (Δ[1] : SSet.{u}) _⦋0⦌) =
    stdSimplex.obj₀Equiv.symm 0 := by ext j; fin_cases j; rfl
  have h₁ : (yonedaEquiv (stdSimplex.δ 0) : (Δ[1] : SSet.{u}) _⦋0⦌) =
    stdSimplex.obj₀Equiv.symm 1 := by ext j; fin_cases j; rfl
  have e₁ : (e.map (ι₀ ≫ s)).edge = a.edge := by
    rw [ha, Edge.map_edge]
    exact (yonedaEquiv_comp (𝟙 Δ[1]) (ι₀ ≫ s)).symm.trans (by rw [Category.id_comp])
  have e₂ : (H.component (yonedaEquiv (stdSimplex.δ 0))).edge = b.edge := by
    rw [hb, Homotopy.component_edge, h₁, Homotopy.mk'_h]
  have e₃ : (H.component (yonedaEquiv (stdSimplex.δ 1))).edge = a'.edge := by
    rw [ha', Homotopy.component_edge, h₀, Homotopy.mk'_h]
  have e₄ : (e.map (ι₁ ≫ s)).edge = b'.edge := by
    rw [hb', Edge.map_edge]
    exact (yonedaEquiv_comp (𝟙 Δ[1]) (ι₁ ≫ s)).symm.trans (by rw [Category.id_comp])
  obtain rfl : _ = x := by rw [← a.src_eq, ← e₁, Edge.src_eq]
  obtain rfl : _ = w := by rw [← b.tgt_eq, ← e₂, Edge.tgt_eq]
  exact homMk_comp_homMk_eq_comp_of_edge_eq e₁ e₂ e₃ e₄ h

private lemma isEquivalence_of_edge_eq_const {x y : X _⦋0⦌} {e : Edge x y}
    {v : X _⦋0⦌} (h : e.edge = yonedaEquiv (const v)) : e.IsEquivalence :=
  (Edge.isEquivalence_iff_of_edge_eq
    ((h.trans (σ_zero_eq_yonedaEquiv_const v).symm).trans (Edge.id_edge v).symm).symm).1
    (Edge.isEquivalence_id v)

private lemma isEquivalence_map_of_homMk_eq {Y : SSet.{u}} [Y.Quasicategory]
    (f : X ⟶ Y) {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z} {m : Edge x z}
    (hm : homMk m = homMk a ≫ homMk b) (ha : (a.map f).IsEquivalence)
    (hb : (b.map f).IsEquivalence) : (m.map f).IsEquivalence := by
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at ha hb ⊢
  have h : homMk (m.map f) = homMk (a.map f) ≫ homMk (b.map f) :=
    (congrArg (mapHomotopyCategory f).map hm).trans (Functor.map_comp _ _ _)
  rw [h]
  infer_instance

private lemma app_yonedaEquiv_pair {A W Y : SSet.{u}} {n : ℕ} (f : A ⊗ W ⟶ Y) (a : Δ[n] ⟶ A)
    (w : Δ[n] ⟶ W) : f.app _ (yonedaEquiv a, yonedaEquiv w) = yonedaEquiv (lift a w ≫ f) :=
  rfl

private lemma lift_const_zero_comp {A W : SSet.{u}} (a : A _⦋0⦌) (w : W _⦋0⦌) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      lift (const a) (lift (const w) (𝟙 Δ[1])) ▷ Δ[1] =
      lift (const (a, w)) (𝟙 Δ[1]) ≫ (A ◁ ι₀) ▷ _ := by
  rw [lift_whiskerRight, lift_whiskerRight]
  congr 1

private lemma lift_const_one_comp {A W : SSet.{u}} (a : A _⦋0⦌) (w : W _⦋0⦌) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫
      lift (const a) (lift (const w) (𝟙 Δ[1])) ▷ Δ[1] =
      lift (const (a, w)) (𝟙 Δ[1]) ≫ (A ◁ ι₁) ▷ _ := by
  rw [lift_whiskerRight, lift_whiskerRight]
  congr 1

/-- The counit of the free functor at `M` corresponds to the map `M (i T x) ⟶ M x` given by the
counit of the coreflection. -/
lemma homMk_freeHomotopy_component_comp (x : P _⦋0⦌) (M : (ihomFamily q β) _⦋0⦌)
    (v : Edge ((lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β)).app _
      (x, (ihomFamily.restr q i rfl).app _ M)) ((ihomFamily.ev q β).app _ (x, M)))
    (hv : v.edge = (((R.counit.component x).tensor (Edge.id M)).map (ihomFamily.ev q β)).edge) :
    homMk ((R.freeHomotopy c β).component (x, (ihomFamily.restr q i rfl).app _ M)) ≫
      homMk (((Edge.id x).tensor ((R.freeCounit c β).component M)).map (ihomFamily.ev q β)) =
        homMk v := by
  symm
  refine .trans ?_ (homMk_comp_homMk_eq_of_square v (Edge.id _) _ _
    (lift (const x) (lift (const M) (𝟙 _)) ▷ Δ[1] ≫ (R.counitHomotopy c β).h) ?_ ?_ ?_ ?_)
  · rw [homMk_id, Category.comp_id]
  · rw [ι₀_comp_assoc, (R.counitHomotopy c β).h₀, hv, Edge.map_edge, Edge.tensor_edge,
      Homotopy.component_edge, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
    refine (app_yonedaEquiv_pair _ _ _).trans (congrArg yonedaEquiv ?_)
    rw [comp_lift_assoc, lift_whiskerLeft_assoc]
    exact congrArg₂ (fun s t ↦ lift s t ≫ ihomFamily.ev q β) (by rw [lift_snd]) rfl
  · rw [← Category.assoc, lift_const_one_comp, Category.assoc, counitHomotopy_one,
      lift_fst_assoc, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
  · rw [← Category.assoc, lift_const_zero_comp, Category.assoc, counitHomotopy_zero,
      lift_whiskerRight_assoc, const_comp]
    exact Homotopy.component_edge _ _
  · rw [ι₁_comp_assoc, (R.counitHomotopy c β).h₁]
    change (ihomFamily.ev q β).app _ ((Edge.id x).edge, ((R.freeCounit c β).component M).edge) = _
    rw [Homotopy.component_edge, Edge.id_edge,
      σ_zero_eq_yonedaEquiv_const]
    refine (app_yonedaEquiv_pair _ _ _).trans (congrArg yonedaEquiv ?_)
    rw [lift_whiskerLeft_assoc]

/-- The chain of squares which shows that `c ≫ z₁ ≫ z₂ = c`. -/
private lemma homMk_comp_homMk_comp_homMk_eq {p₀ p₁ p₁' p₂ r₀ r₁ : X _⦋0⦌}
    (e : Edge p₀ r₀) (e₁ : Edge p₁ r₁) (e₂ : Edge p₂ p₁') (a : Edge p₀ p₁) (a' : Edge p₀ p₁')
    (v : Edge p₁' r₀) (v' : Edge p₁ r₀) (t : Edge p₀ p₂) (w : Edge p₂ p₀) (z₁ : Edge r₀ r₁)
    (z₂ : Edge r₁ r₀) (ha : a.edge = a'.edge) (hv : v.edge = v'.edge)
    (h₁ : homMk a ≫ homMk e₁ = homMk e ≫ homMk z₁) (h₂ : homMk t ≫ homMk e₂ = homMk a')
    (h₃ : homMk v' = homMk e₁ ≫ homMk z₂) (h₄ : homMk w ≫ homMk e = homMk e₂ ≫ homMk v)
    (h₅ : homMk t ≫ homMk w = 𝟙 _) :
    homMk e ≫ homMk z₁ ≫ homMk z₂ = homMk e := by
  obtain rfl : p₁ = p₁' := by rw [← a.tgt_eq, ha, a'.tgt_eq]
  obtain rfl := Edge.ext ha
  obtain rfl := Edge.ext hv
  rw [← reassoc_of% h₁, ← h₃, ← h₂, Category.assoc, ← h₄, reassoc_of% h₅]

/-- The free functor along a coreflection is left adjoint to restriction, relative to the functors
on a part where the coreflection is constant. -/
theorem isIso_zigzag_relativeAdjunction [B.Quasicategory] [Z.Quasicategory]
    [CoCartesianFibration q] {k₀ : K₀ ⟶ L} (h₀ : R.IsConstantOn k₀)
    (G : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌) : IsIso ((R.relativeAdjunction c β h₀).zigzag G) := by
  have := quasicategory_of_innerFibration q
  obtain ⟨m, hm⟩ := homMk_surjective ((R.relativeAdjunction c β h₀).zigzag G)
  rw [← hm, ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ihomFamily.isEquivalence_iff]
  rw [RelativeAdjunction.zigzag_def] at hm
  let u := (R.freeUnit c β).component G
  let ε := (R.freeCounit c β).component ((R.freeFunctor c β).app _ G)
  replace hm : homMk m = homMk (u.map (R.freeFunctor c β)) ≫ homMk ε := hm
  have hu : (ihomFamily.π q β).app _ (u.map (R.freeFunctor c β)).edge =
      yonedaEquiv (const ((ihomFamily.π q _).app _ G)) := by
    rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
      ← yonedaEquiv_comp, Category.assoc, Category.assoc, freeFunctor_π, freeUnit_π, lift_fst_assoc,
      const_comp]
  have hε : (ihomFamily.π q β).app _ ε.edge =
      yonedaEquiv (const ((ihomFamily.π q _).app _ G)) := by
    rw [Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, freeCounit_π,
      lift_fst_assoc, const_comp, ← NatTrans.comp_app_apply, freeFunctor_π]
  refine ⟨isEquivalence_map_of_homMk_eq _ hm (isEquivalence_of_edge_eq_const hu)
    (isEquivalence_of_edge_eq_const hε), fun x ↦ ?_⟩
  rw [ihomFamily.evalAt_eq]
  let f₀ := lift (fst P _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β)
  let f₁ := P ◁ R.freeFunctor c β ≫ ihomFamily.ev q β
  let evL := ihomFamily.ev q (i ▷ Z ≫ β)
  let evP := ihomFamily.ev q β
  let H := R.freeHomotopy c β
  let l := R.right.app _ x
  let G' := (R.freeFunctor c β ≫ ihomFamily.restr q i rfl).app _ G
  let e := H.component (x, G)
  let e₁ := H.component (x, G')
  let e₂ := H.component (i.app _ l, G)
  let a := ((Edge.id x).tensor u).map f₀
  let v := ((R.counit.component x).tensor (Edge.id G)).map f₁
  let t := ((R.unit.component l).tensor (Edge.id G)).map evL
  let w := ((R.counit.component x).tensor (Edge.id G)).map f₀
  let z₁ := ((Edge.id x).tensor u).map f₁
  let z₂ := ((Edge.id x).tensor ε).map evP
  have hp : f₀.app _ (x, G') = f₁.app _ (i.app _ l, G) :=
    congrArg (fun f ↦ f.app _ (l, (R.freeFunctor c β).app _ G))
      (ihomFamily.whiskerLeft_restr_ev (q := q) (f := β) i rfl)
  let a' : Edge (f₀.app _ (x, G)) (f₁.app _ (i.app _ l, G)) :=
    .mk a.edge a.src_eq (a.tgt_eq.trans hp)
  let v' : Edge (f₀.app _ (x, G')) (f₁.app _ (x, G)) :=
    .mk v.edge (v.src_eq.trans hp.symm) v.tgt_eq
  have h₁ : homMk a ≫ homMk e₁ = homMk e ≫ homMk z₁ :=
    H.homMk_component_naturality ((Edge.id x).tensor u)
  have h₂ : homMk t ≫ homMk e₂ = homMk a' := by
    refine (homMk_comp_homMk_eq_of_square t e₂ (Edge.id _) a'
      (lift (const l) (lift (const G) (𝟙 _)) ▷ Δ[1] ≫ (R.unitHomotopy c β).h) ?_ ?_ ?_ ?_).trans ?_
    · rw [ι₀_comp_assoc, (R.unitHomotopy c β).h₀]
      rw [Edge.map_edge, Edge.tensor_edge, Homotopy.component_edge, Edge.id_edge,
        σ_zero_eq_yonedaEquiv_const]
      refine (app_yonedaEquiv_pair _ _ _).trans (congrArg yonedaEquiv ?_)
      rw [comp_lift_assoc, lift_whiskerLeft_assoc, lift_snd, lift_snd_assoc, lift_fst]
    · rw [← Category.assoc, lift_const_one_comp, Category.assoc, unitHomotopy_one,
        lift_whiskerRight_assoc, const_comp]
      exact Homotopy.component_edge _ _
    · rw [← Category.assoc, lift_const_zero_comp, Category.assoc, unitHomotopy_zero,
        lift_fst_assoc, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
      rfl
    · rw [ι₁_comp_assoc, (R.unitHomotopy c β).h₁]
      change a.edge = _
      rw [Edge.map_edge, Edge.tensor_edge, Homotopy.component_edge, Edge.id_edge,
        σ_zero_eq_yonedaEquiv_const]
      refine (app_yonedaEquiv_pair _ _ _).trans (congrArg yonedaEquiv ?_)
      rw [lift_whiskerLeft_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd, const_comp]
    · exact (congrArg (· ≫ homMk a') (homMk_id _)).trans (Category.id_comp _)
  have h₃ : homMk v' = homMk e₁ ≫ homMk z₂ :=
    (R.homMk_freeHomotopy_component_comp c β x _ v' (congrArg
      (fun s ↦ evP.app _ ((R.counit.component x).edge, s))
        (σ_naturality_apply (R.freeFunctor c β) 0 G))).symm
  have h₄ : homMk w ≫ homMk e = homMk e₂ ≫ homMk v :=
    H.homMk_component_naturality ((R.counit.component x).tensor (Edge.id G))
  have h₅ : homMk t ≫ homMk w = 𝟙 _ := by
    obtain ⟨τ⟩ := R.nonempty_compStruct x
    refine (homMk_comp_homMk ((τ.tensor (.idComp (Edge.id G))).map evL)).trans ?_
    rw [← homMk_id]
    refine congrArg homMk (Edge.ext ?_)
    rw [Edge.map_edge, Edge.tensor_edge]
    exact (σ_naturality_apply evL 0 (l, G))
  have h := homMk_comp_homMk_comp_homMk_eq e e₁ e₂ a a' v v' t w z₁ z₂ rfl rfl h₁ h₂ h₃ h₄ h₅
  let n := ((Edge.id x).tensor m).map evP
  have hz : homMk n = homMk z₁ ≫ homMk z₂ := by
    obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hm.symm
    exact (homMk_comp_homMk (((Edge.CompStruct.idComp (Edge.id x)).tensor τ).map evP)).symm
  obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff e n e).1 ((congrArg (homMk e ≫ ·) hz).trans h)
  have hq (s : (ihomFamily q β) _⦋1⦌) : q.app _ (evP.app _ ((Edge.id x).edge, s)) =
      β.app _ (yonedaEquiv (const x), (ihomFamily.π q β).app _ s) := by
    rw [Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
    exact congrArg (fun f ↦ f.app _ (yonedaEquiv (const x), s)) (ihomFamily.ev_comp q β)
  have hc (g : Z _⦋0⦌) : β.app _ (yonedaEquiv (const (X := Δ[1]) x), yonedaEquiv (const g)) =
      yonedaEquiv (const (β.app _ (x, g))) :=
    (app_yonedaEquiv_pair _ _ _).trans (congrArg yonedaEquiv
      ((congrArg (· ≫ β) (show lift (const x) (const g) = const (x, g) from rfl)).trans
        (const_comp _ _)))
  refine (Edge.isEquivalence_iff_of_edge_eq (e := n) ?_).1
    ((Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ q).2
    ⟨(R.isCoCartesian_freeHomotopy_component c β (x, G)).right_of_compStruct
      (R.isCoCartesian_freeHomotopy_component c β (x, G)) τ,
      isEquivalence_map_of_homMk_eq _ hz
        (isEquivalence_of_edge_eq_const (v := β.app _ (x, (ihomFamily.π q _).app _ G)) ?_)
        (isEquivalence_of_edge_eq_const (v := β.app _ (x, (ihomFamily.π q _).app _ G)) ?_)⟩)
  · rw [Edge.map_edge, Edge.tensor_edge, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
    rfl
  · refine (hq _).trans ?_
    exact (congrArg (fun s ↦ β.app _ (yonedaEquiv (const x), s)) hu).trans (hc _)
  · refine (hq _).trans ?_
    exact (congrArg (fun s ↦ β.app _ (yonedaEquiv (const x), s)) hε).trans (hc _)

/-- **The adjunct of a map of functors, objectwise.** Let `η : G ⟶ i^* M`. The value at `x` of its
adjunct `F G ⟶ M` corresponds to the composite `G (T x) ⟶ M (i T x) ⟶ M x` under the transport
`G (T x) ⟶ (F G) x`. -/
lemma homMk_freeHomotopy_component_comp_adjunct [(ihomFamily q β).Quasicategory]
    {G : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌} {M : (ihomFamily q β) _⦋0⦌}
    (η : Edge G ((ihomFamily.restr q i rfl).app _ M)) (φ : Edge ((R.freeFunctor c β).app _ G) M)
    (hφ : homMk φ = homMk (η.map (R.freeFunctor c β)) ≫ homMk ((R.freeCounit c β).component M))
    (x : P _⦋0⦌)
    (v : Edge ((lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β)).app _
      (x, (ihomFamily.restr q i rfl).app _ M)) ((ihomFamily.ev q β).app _ (x, M)))
    (hv : v.edge = (((R.counit.component x).tensor (Edge.id M)).map (ihomFamily.ev q β)).edge) :
    homMk ((R.freeHomotopy c β).component (x, G)) ≫
      homMk (((Edge.id x).tensor φ).map (ihomFamily.ev q β)) =
        homMk (((Edge.id x).tensor η).map
          (lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β))) ≫ homMk v := by
  obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hφ.symm
  have h : homMk (((Edge.id x).tensor φ).map (ihomFamily.ev q β)) =
      homMk (((Edge.id x).tensor (η.map (R.freeFunctor c β))).map (ihomFamily.ev q β)) ≫
        homMk (((Edge.id x).tensor ((R.freeCounit c β).component M)).map (ihomFamily.ev q β)) :=
    (homMk_comp_homMk (((Edge.CompStruct.idComp (Edge.id x)).tensor τ).map
      (ihomFamily.ev q β))).symm
  refine (congrArg (homMk _ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans ?_)
  rw [← R.homMk_freeHomotopy_component_comp c β x M v hv]
  refine .trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ homMk _)
    ((R.freeHomotopy c β).homMk_component_naturality ((Edge.id x).tensor η)).symm

/-- **Universal maps of functors.** A map `η : G ⟶ i^* M` is universal if its adjunct
`F G ⟶ M` is an equivalence. -/
theorem isUniversalArrow_restr [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q]
    {k₀ : K₀ ⟶ L} (h₀ : R.IsConstantOn k₀) {G : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌}
    {M : (ihomFamily q β) _⦋0⦌} (η : Edge G ((ihomFamily.restr q i rfl).app _ M))
    (φ : Edge ((R.freeFunctor c β).app _ G) M)
    (hφ : homMk φ = homMk (η.map (R.freeFunctor c β)) ≫ homMk ((R.freeCounit c β).component M))
    (h : φ.IsEquivalence) :
    IsUniversalArrow (ihomFamily.restr q i rfl : ihomFamily q β ⟶ ihomFamily q (i ▷ Z ≫ β)) η :=
  (R.relativeAdjunction c β h₀).isUniversalArrow_of_isIso
    (R.isIso_zigzag_relativeAdjunction c β h₀) η
    (hφ ▸ (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk φ).1 h)

end Zigzag

end Coreflection

end SSet
