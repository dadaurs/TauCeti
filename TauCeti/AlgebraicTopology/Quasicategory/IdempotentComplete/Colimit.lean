/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Basic
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Op
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice

/-!
# Quasicategories with small colimits are idempotent complete

A homotopy-coherent idempotent of a quasicategory `C` is a functor to `C` from the nerve of the
walking idempotent, and a splitting is an extension to the nerve of its Karoubi envelope. The
walking idempotent is a full subcategory of its Karoubi envelope and all the simplicial sets
involved are small, so a right Kan extension provides a splitting when `C` has small limits. By
duality a quasicategory with small colimits is idempotent complete. The indexing simplicial sets
have finitely many simplices in each degree, so `κ`-small colimits for an uncountable cardinal `κ`
suffice.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.4.5.16.
-/

public section

open CategoryTheory Idempotents Simplicial

universe w v u

namespace CategoryTheory

/-- The nerve of a category with finitely many objects and finite sets of morphisms has finite sets
of simplices in each degree. -/
theorem finite_nerve_obj (C : Type u) [Category.{v} C] [Finite C] [∀ a b : C, Finite (a ⟶ b)]
    (n : ℕ) : Finite ((nerve C) _⦋n⦌) := by
  let φ (F : (nerve C) _⦋n⦌) (p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) :
      Σ a b : C, a ⟶ b := ⟨F.obj p.val.1, F.obj p.val.2, F.map (homOfLE p.property)⟩
  have hmap {a b a' b' : C} {f : a ⟶ b} {g : a' ⟶ b'}
      (h : (⟨a, b, f⟩ : Σ a b : C, a ⟶ b) = ⟨a', b', g⟩) : f ≍ g := by
    cases h
    rfl
  refine Finite.of_injective φ fun F G h ↦ ?_
  have h' (i j : Fin (n + 1)) (hij : i ≤ j) := congrFun h ⟨(i, j), hij⟩
  exact Functor.hext (fun i ↦ congrArg Sigma.fst (h' i i le_rfl)) fun i j f ↦
    hmap (h' i j (leOfHom f))

end CategoryTheory

namespace SSet

open WalkingIdempotent

instance : Finite WalkingIdempotent.{u} :=
  have : Subsingleton WalkingIdempotent.{u} := ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩
  inferInstance

instance (a b : WalkingIdempotent.{u}) : Finite (a ⟶ b) := by
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  refine Set.finite_univ_iff.1 ((Set.toFinite {𝟙 pt, idem}).subset fun f _ ↦ ?_)
  exact eq_id_or_eq_idem f

instance : Finite (Karoubi WalkingIdempotent.{u}) :=
  Finite.of_surjective splitObj exists_splitObj_eq

instance (a b : Karoubi WalkingIdempotent.{u}) : Finite (a ⟶ b) :=
  Finite.of_injective (fun f ↦ f.f) fun _ _ h ↦ Karoubi.hom_ext _ _ h

/-- Comma simplicial sets of simplicial sets with finitely many simplices in each degree have
finitely many simplices in each degree. -/
private lemma finite_comma_obj {A B : SSet.{u}} [∀ n : ℕ, Finite (A _⦋n⦌)]
    [∀ n : ℕ, Finite (B _⦋n⦌)] (i : A ⟶ B) (b : B _⦋0⦌) (n : ℕ) : Finite ((comma i b) _⦋n⦌) := by
  have : Finite ((coslice (const b : Δ[0] ⟶ B)) _⦋n⦌) := by
    rw [← yonedaEquiv_symm_zero]
    have : Finite ((SimplexCategory.vertexJoin.op ⋙ B) _⦋n⦌) :=
      inferInstanceAs (Finite (B _⦋n + 1⦌))
    exact Finite.of_injective
      (fun x ↦ (((cosliceModelIso b).hom.app _ x).val : (SimplexCategory.vertexJoin.op ⋙ B) _⦋n⦌))
      fun x y h ↦ (mono_iff_injective ((cosliceModelIso b).hom.app _)).1
        inferInstance (Subtype.ext h)
  refine Finite.of_injective (fun x : (comma i b) _⦋n⦌ ↦
    ((comma.π i b).app _ x, (comma.toCoslice i b).app _ x)) fun x y h ↦ ?_
  apply yonedaEquiv.symm.injective
  apply (comma.isPullback i b).hom_ext
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg _ (congrArg Prod.fst h)
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg _ (congrArg Prod.snd h)

/-- A quasicategory is idempotent complete if it has limits of the diagrams indexed by simplicial
sets with finitely many simplices in each degree. -/
theorem isIdempotentComplete_of_forall_exists_isLimit (C : SSet.{u}) [Quasicategory C]
    (h : ∀ ⦃K : SSet.{u}⦄, (∀ n : ℕ, Finite (K _⦋n⦌)) → ∀ p : K ⟶ C, ∃ c, slice.IsLimit p c) :
    IsIdempotentComplete C where
  exists_nerveMap_toKaroubi_comp_eq F := by
    let P : ObjectProperty (Karoubi WalkingIdempotent.{u}) := fun X ↦ X.p = 𝟙 X.X
    let r : P.FullSubcategory ⥤ WalkingIdempotent.{u} :=
      { obj X := X.obj.X
        map f := f.hom.f
        map_id X := X.property
        map_comp _ _ := rfl }
    have (n : ℕ) : Finite ((nerve (Karoubi WalkingIdempotent.{u})) _⦋n⦌) :=
      finite_nerve_obj _ n
    obtain ⟨G, hG, -⟩ := exists_forall_isLimit_pointwiseCone_fullEnhancedSubcategory_ι
      (F := P.nerveFullSubcategoryIso.inv ≫ nerveMap r ≫ F) fun b _ ↦ by
        have (Q) (n : ℕ) : Finite (((nerve (Karoubi WalkingIdempotent.{u})).fullEnhancedSubcategory
            Q : SSet) _⦋n⦌) := Finite.of_injective _ Subtype.val_injective
        exact h (finite_comma_obj _ b) _
    refine ⟨G, ?_⟩
    have h : nerveMap (toKaroubi WalkingIdempotent.{u}) =
        nerveMap (P.lift (toKaroubi _) fun _ ↦ rfl) ≫ P.nerveFullSubcategoryIso.hom ≫
          Subcomplex.ι _ := by
      rw [ObjectProperty.nerveFullSubcategoryIso_hom_ι]
      rfl
    rw [h, Category.assoc, Category.assoc, hG, Iso.hom_inv_id_assoc, ← Category.assoc,
      ← Functor.nerveMap_comp]
    exact Category.id_comp F

/-- A quasicategory with small limits is idempotent complete. -/
theorem isIdempotentComplete_of_hasLimitsOfSize (C : SSet.{max w u}) [Quasicategory C]
    [HasLimitsOfSize.{w, u} C] : IsIdempotentComplete C :=
  isIdempotentComplete_of_forall_exists_isLimit C fun _ _ p ↦
    HasLimitsOfSize.exists_isLimit_of_small.{w, u} p

/-- **A quasicategory with small colimits is idempotent complete.** -/
theorem isIdempotentComplete_of_hasColimitsOfSize (C : SSet.{max w u}) [Quasicategory C]
    [HasColimitsOfSize.{w, u} C] : IsIdempotentComplete C :=
  isIdempotentComplete_op_iff.1 (isIdempotentComplete_of_hasLimitsOfSize.{w, u} C.op)

/-- **A quasicategory with `κ`-small colimits for an uncountable cardinal `κ` is idempotent
complete.** -/
theorem HasCardinalSmallColimits.isIdempotentComplete (C : SSet.{u}) [Quasicategory C]
    {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 < κ) [C.HasCardinalSmallColimits κ] :
    IsIdempotentComplete C := by
  refine isIdempotentComplete_op_iff.1 (isIdempotentComplete_of_forall_exists_isLimit C.op
    fun K hK p ↦ ?_)
  have hN : HasCardinalLT K.N κ := by
    have : Countable K.N := (show Function.Injective
      (fun x : K.N ↦ (⟨x.dim, x.simplex⟩ : Σ n : ℕ, K _⦋n⦌)) from fun x y h ↦
        (N.ext_iff x y).2 (congrArg (fun z : Σ n : ℕ, K _⦋n⦌ ↦ S.mk z.2) h)).countable
    rw [HasCardinalLT]
    exact (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0 (α := K.N))).trans_lt
      (Cardinal.aleph0_lt_lift.2 hκ)
  rw [slice.exists_isLimit_iff_exists_isColimit_op]
  let e : C.op.op ⟶ C := opFunctorCompOpFunctorIso.hom.app C
  have : IsIso e := inferInstanceAs (IsIso (opFunctorCompOpFunctorIso.hom.app C))
  exact (coslice.exists_isColimit_iff_of_isIso (𝟙 _) e (Category.id_comp _)).1
    (HasCardinalSmallColimits.exists_isColimit κ ((hasCardinalLT_N_op_iff (K := K)).2 hN)
      (opFunctor.map p ≫ e))

end SSet
