/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionMonoid
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.MarkedFamilyLift
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UnitModules

/-!
# Commutative algebras of coherent sections

Let `D_t` be a strict family of symmetric monoidal quasicategories, for `t` in a category `T`. A
commutative algebra in the symmetric monoidal quasicategory of coCartesian sections `t ↦ d_t` is a
coCartesian family of commutative algebras in `D_t`. It is given by a section of the
unstraightening over `N(Fin_* × T)`. We construct maps to the quasicategory of commutative algebras
from families of such sections.

## Main definitions and results

* `SSet.sectionMonoid.toCommAlgebras H`: the family of commutative algebras given by a family of
  sections `H`.

## References

* J. Lurie, *Higher Algebra*, §§2.1.3 and 3.3.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  Functor

open scoped Prod

namespace SSet

open InfinityOperad

variable {T : Type u} [SmallCategory T]

/-- The value of `sectionBase` on edges. -/
lemma sectionBase_app_edgeMk {t t' : T} {m n : FinPointed.{u}} (h : t ⟶ t') (g : m ⟶ n) :
    (sectionBase T).app (op ⦋1⦌) ((nerve.edgeMk h).edge, (nerve.edgeMk g).edge) =
      (nerve.edgeMk (g ×ₘ h)).edge := by
  rw [sectionBase_def]
  exact (congrArg ((nerve.prodIso FinPointed.{u} T).inv.app (op ⦋1⦌))
    (nerve.prodIso_hom_app_edgeMk_edge g h)).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (nerve.prodIso FinPointed.{u} T).hom_inv_id
        _) _)

namespace sectionMonoid

variable {X : FinPointed.{u} × T ⥤ SSet.{u}} {Z : SSet.{u}}

/-- A family of sections, with the variable in `T` in front. -/
noncomputable def reorder (H : nerve (FinPointed.{u} × T) ⊗ Z ⟶ X.weightedNerve) :
    nerve T ⊗ (nerve FinPointed.{u} ⊗ Z) ⟶ X.weightedNerve :=
  (α_ _ _ _).inv ≫ sectionBase T ▷ Z ≫ H

lemma reorder_def (H : nerve (FinPointed.{u} × T) ⊗ Z ⟶ X.weightedNerve) :
    reorder H = (α_ _ _ _).inv ≫ sectionBase T ▷ Z ≫ H := (rfl)

/-- The reordered family at a vertex of the parameters. -/
lemma whiskerLeft_lift_reorder (H : nerve (FinPointed.{u} × T) ⊗ Z ⟶ X.weightedNerve)
    (z : Z _⦋0⦌) : nerve T ◁ CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ reorder H =
      sectionBase T ≫ CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ H := by
  rw [reorder, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · have h : nerve T ◁ CartesianMonoidalCategory.lift (𝟙 (nerve FinPointed.{u})) (const z) ≫
        (α_ _ _ _).inv ≫ fst _ _ = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    simpa using congrArg (· ≫ sectionBase T) h
  · simp

lemma reorder_π {H : nerve (FinPointed.{u} × T) ⊗ Z ⟶ X.weightedNerve}
    (hH : H ≫ weightedNerve.π X = fst _ _) :
    reorder H ≫ weightedNerve.π X = nerve T ◁ fst _ _ ≫ sectionBase T := by
  rw [reorder, Category.assoc, Category.assoc, hH, whiskerRight_fst, ← Category.assoc]
  exact congrArg (· ≫ sectionBase T) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The value of the reordered family on edges. -/
lemma reorder_app_edge (H : nerve (FinPointed.{u} × T) ⊗ Z ⟶ X.weightedNerve) (z : Z _⦋0⦌)
    {t t' : T} {m n : FinPointed.{u}} (h : t ⟶ t') (g : m ⟶ n) :
    (reorder H).app (op ⦋1⦌) ((nerve.edgeMk h).edge, ((nerve.edgeMk g).edge, (Edge.id z).edge)) =
      (((nerve.edgeMk (g ×ₘ h)).tensor (Edge.id z)).map H).edge :=
  .trans (congrArg (fun e ↦ H.app (op ⦋1⦌) (e, (Edge.id z).edge)) (sectionBase_app_edgeMk h g))
    (Edge.map_edge ((nerve.edgeMk (g ×ₘ h)).tensor (Edge.id z)) H).symm

variable [∀ l, Quasicategory (X.obj l)] (H : nerve (FinPointed.{u} × T) ⊗ Z ⟶ X.weightedNerve)
  (hH : H ≫ weightedNerve.π X = fst _ _)
  (hT : ∀ (z : Z _⦋0⦌) (n : FinPointed.{u}) {t t' : T} (h : t ⟶ t'),
    (((nerve.edgeMk (𝟙 n ×ₘ h)).tensor (Edge.id z)).map H).IsCoCartesian (weightedNerve.π X))
  (hF : ∀ (z : Z _⦋0⦌) (t : T) {m n : FinPointed.{u}} (g : m ⟶ n), FinPointed.inert g →
    (((nerve.edgeMk (g ×ₘ 𝟙 t)).tensor (Edge.id z)).map H).IsCoCartesian (weightedNerve.π X))

/-- A family of coherent sections, as a map to the quasicategory of coherent sections. -/
noncomputable def sectionMap : nerve FinPointed.{u} ⊗ Z ⟶ sectionMonoid X :=
  markedFamily.lift (fst _ _) (reorder H) (reorder_π hH) (by
    rintro ⟨n, z⟩ t t' e -
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective n
    obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
    obtain ⟨t', rfl⟩ := nerveEquiv.symm.surjective t'
    obtain ⟨h, rfl⟩ := nerve.edgeMk_surjective e
    refine (hT z n h).of_edge_eq ((reorder_app_edge H z h (𝟙 n)).symm.trans ?_)
    rw [nerve.edgeMk_id]
    exact congrArg ((reorder H).app (op ⦋1⦌)) (lift_id_const_app_one
      (X := nerve FinPointed.{u} ⊗ Z) (nerveEquiv.symm n, z) (nerve.edgeMk h).edge).symm)

omit [∀ l, Quasicategory (X.obj l)] in
@[reassoc]
lemma sectionMap_π : sectionMap H hH hT ≫ sectionMonoid.π X = fst _ _ := by
  rw [sectionMap, markedFamily.lift_ι_assoc, ihomFamily.lift_π]

omit [∀ l, Quasicategory (X.obj l)] in
@[reassoc]
lemma whiskerLeft_sectionMap_ev : nerve T ◁ (sectionMap H hH hT ≫ markedFamily.ι _ _ _) ≫
    ihomFamily.ev (weightedNerve.π X) (sectionBase T) = reorder H := by
  rw [sectionMap, markedFamily.lift_ι, ihomFamily.whiskerLeft_lift_ev]

omit [∀ l, Quasicategory (X.obj l)] in
@[reassoc]
lemma sectionMap_evalAt (t : (nerve T) _⦋0⦌) : sectionMap H hH hT ≫ markedFamily.ι _ _ _ ≫
    ihomFamily.evalAt (weightedNerve.π X) (sectionBase T) t =
      CartesianMonoidalCategory.lift (const t) (𝟙 _) ≫ reorder H :=
  markedFamily.lift_evalAt _ t

omit [∀ l, Quasicategory (X.obj l)] in
/-- The value of the family of sections at a vertex and at an object of `T`. -/
lemma sectionMap_app_edge (z : Z _⦋0⦌) (t : T) {m n : FinPointed.{u}} (g : m ⟶ n) :
    (((nerve.edgeMk g).map (CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫
      sectionMap H hH hT)).map (markedFamily.ι _ _ _ ≫ ihomFamily.evalAt (weightedNerve.π X)
        (sectionBase T) (nerveEquiv.symm t : (nerve T) _⦋0⦌))).edge =
      (((nerve.edgeMk (g ×ₘ 𝟙 t)).tensor (Edge.id z)).map H).edge := by
  refine .trans ?_ (reorder_app_edge H z (𝟙 t) g)
  have h := congrArg (fun F ↦ F.app (op ⦋1⦌) (nerve.edgeMk g).edge)
    (congrArg (CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ ·)
      (sectionMap_evalAt H hH hT (nerveEquiv.symm t : (nerve T) _⦋0⦌)))
  refine h.trans (congrArg ((reorder H).app (op ⦋1⦌)) (Prod.ext ?_ (Prod.ext rfl ?_)))
  · rw [nerve.edgeMk_id]
    exact const_app_one (X := nerve T) (W := nerve FinPointed.{u} ⊗ Z)
      (nerveEquiv.symm t : (nerve T) _⦋0⦌)
      ((CartesianMonoidalCategory.lift (𝟙 _) (const z)).app (op ⦋1⦌) (nerve.edgeMk g).edge)
  · exact const_app_one (W := nerve FinPointed.{u}) z (nerve.edgeMk g).edge

/-- **The family of commutative algebras in coherent sections** given by a family of sections of
the unstraightening. -/
noncomputable def toCommAlgebras : Z ⟶ commAlgebras (sectionMonoid.π X) :=
  Subcomplex.lift (ihomOver.homEquiv.symm ⟨sectionMap H hH hT, by
    rw [sectionMap_π, Category.comp_id]⟩) (by
      rw [commAlgebras_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
      intro z m n e he
      obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective m
      obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective n
      obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
      have h : (ihomOver.obj₀Equiv ((ihomOver.homEquiv.symm ⟨sectionMap H hH hT, by
          rw [sectionMap_π, Category.comp_id]⟩ : Z ⟶ ihomOver (sectionMonoid.π X) (𝟙 _)).app _
            z)).val = CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ sectionMap H hH hT := by
        rw [ihomOver.obj₀Equiv_app_coe, Equiv.apply_symm_apply]
      rw [h]
      refine markedFamily.isCoCartesian_of_forall_evalAt _ fun t ↦ ?_
      obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
      exact (hF z t g he).of_edge_eq (sectionMap_app_edge H hH hT z t g).symm)

/-- The universal algebra over the family of commutative algebras. -/
lemma whiskerLeft_toCommAlgebras_univAlgebra :
    nerve FinPointed.{u} ◁ toCommAlgebras H hH hT hF ≫
      moduleFamily.univAlgebra (sectionMonoid.π X) = sectionMap H hH hT := by
  rw [← ihomOver.homEquiv_comp_coe, toCommAlgebras, Subcomplex.lift_ι, Equiv.apply_symm_apply]

/-- The commutative algebra at a vertex. -/
lemma algebraSection_toCommAlgebras (z : Z _⦋0⦌) :
    modulesOver.algebraSection ((toCommAlgebras H hH hT hF).app _ z) =
      CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ sectionMap H hH hT := by
  rw [← whiskerLeft_toCommAlgebras_univAlgebra H hH hT hF, lift_whiskerLeft_assoc, const_comp]

/-- The commutative algebra at a vertex is a unit algebra if its values on all maps of finite
pointed sets are coCartesian. -/
theorem isUnit_toCommAlgebras {z : Z _⦋0⦌} (h : ∀ (t : T) {m n : FinPointed.{u}} (g : m ⟶ n),
    (((nerve.edgeMk (g ×ₘ 𝟙 t)).tensor (Edge.id z)).map H).IsCoCartesian (weightedNerve.π X)) :
    modulesOver.IsUnit ((toCommAlgebras H hH hT hF).app _ z) := by
  intro m n e
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective m
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective n
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  rw [algebraSection_toCommAlgebras]
  refine markedFamily.isCoCartesian_of_forall_evalAt _ fun t ↦ ?_
  obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
  exact (h t g).of_edge_eq (sectionMap_app_edge H hH hT z t g).symm

end sectionMonoid

end SSet

end
