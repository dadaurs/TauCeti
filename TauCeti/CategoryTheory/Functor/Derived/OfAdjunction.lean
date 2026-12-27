/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions

/-!
# A left adjoint of a functor induced on localizations is a left derived functor

Let `L ⊣ R` be an adjunction between categories `C₁` and `C₂`, let `Q₁ : C₁ ⥤ D₁` and
`Q₂ : C₂ ⥤ D₂` be localization functors, and suppose that `R` induces a functor `R' : D₂ ⥤ D₁`. If
`R'` has a left adjoint `L'`, then `L'` is the left derived functor of `L`
(`CategoryTheory.Adjunction.isLeftDerivedFunctor`), provided that the morphisms inverted in `C₂`
have a left calculus of fractions. In particular the left derived functor of `L` exists, although no
resolutions by objects acyclic for `L` are given.

Mathlib's `CategoryTheory.Adjunction.derived` is a converse: it constructs an adjunction from two
derived functors.

The proof shows that `L'(Y)` is the limit of the objects `Q₂(L(X))` over the morphisms
`Y ⟶ Q₁(X)`. The morphism to the limit from a cone is given by its component at a morphism of the
form `Y ⟶ Q₁(R(I))`, where `Q₂(I) ≅ L'(Y)`, followed by the counit `L(R(I)) ⟶ I`.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Adjunction

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  {L : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (adj : L ⊣ R) {L' : D₁ ⥤ D₂} {R' : D₂ ⥤ D₁} (adj' : L' ⊣ R')
  {Q₁ : C₁ ⥤ D₁} {Q₂ : C₂ ⥤ D₂} (e : R ⋙ Q₁ ≅ Q₂ ⋙ R')

/-- Let `L ⊣ R` be an adjunction, let `R'` be a functor induced by `R` on localizations, and let
`L'` be a left adjoint of `R'`. This is the comparison `L'(Q₁(X)) ⟶ Q₂(L(X))` of `L'` with `L`, the
transpose of the image of the unit `X ⟶ R(L(X))`. -/
def leftDerivedCounit : Q₁ ⋙ L' ⟶ L ⋙ Q₂ where
  app X := (adj'.homEquiv _ _).symm (Q₁.map (adj.unit.app X) ≫ e.hom.app (L.obj X))
  naturality X Y f := by
    apply (adj'.homEquiv _ _).injective
    have h := e.hom.naturality (L.map f)
    dsimp at h ⊢
    rw [← adj'.homEquiv_naturality_left_symm, Equiv.apply_symm_apply,
      adj'.homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc, ← h,
      ← Q₁.map_comp_assoc, ← Q₁.map_comp_assoc]
    simp

/-- The transpose of the comparison `L'(Q₁(X)) ⟶ Q₂(L(X))` is the image of the unit of `L ⊣ R`. -/
@[simp]
lemma homEquiv_leftDerivedCounit_app (X : C₁) :
    adj'.homEquiv _ _ ((leftDerivedCounit adj adj' e).app X) =
      Q₁.map (adj.unit.app X) ≫ e.hom.app (L.obj X) :=
  (adj'.homEquiv _ _).apply_symm_apply _

/-- The unit of `L' ⊣ R'` followed by the image of the comparison `L'(Q₁(X)) ⟶ Q₂(L(X))` is the
image of the unit of `L ⊣ R`. -/
@[reassoc (attr := simp)]
lemma unit_app_comp_map_leftDerivedCounit_app (X : C₁) :
    adj'.unit.app (Q₁.obj X) ≫ R'.map ((leftDerivedCounit adj adj' e).app X) =
      Q₁.map (adj.unit.app X) ≫ e.hom.app (L.obj X) :=
  (adj'.homEquiv_unit _ _ _).symm.trans (homEquiv_leftDerivedCounit_app adj adj' e X)

/-- The comparison `L'(Q₁(R(I))) ⟶ Q₂(L(R(I)))` followed by the counit of `L ⊣ R` is the counit
of `L' ⊣ R'`. -/
@[reassoc]
lemma leftDerivedCounit_app_comp_map_counit_app (I : C₂) :
    (leftDerivedCounit adj adj' e).app (R.obj I) ≫ Q₂.map (adj.counit.app I) =
      L'.map (e.hom.app I) ≫ adj'.counit.app (Q₂.obj I) := by
  apply (adj'.homEquiv _ _).injective
  have h := e.hom.naturality (adj.counit.app I)
  dsimp at h
  rw [adj'.homEquiv_naturality_right, homEquiv_leftDerivedCounit_app, Category.assoc]
  simp only [Functor.id_obj]
  rw [← h, ← Q₁.map_comp_assoc, adj.right_triangle_components, homEquiv_unit]
  simp

variable (W₂ : MorphismProperty C₂) [Q₂.IsLocalization W₂] [W₂.HasLeftCalculusOfFractions]

/-- The left adjoint `L'` of a functor induced by `R` on localizations is computed pointwise as a
limit of values of `L`: it is a pointwise right Kan extension of `L ⋙ Q₂` along `Q₁`. -/
noncomputable def isPointwiseRightKanExtensionLeftDerivedCounit :
    (Functor.RightExtension.mk L' (leftDerivedCounit adj adj' e)).IsPointwiseRightKanExtension :=
  fun Y ↦
  have := Localization.essSurj Q₂ W₂
  let I := Q₂.objPreimage (L'.obj Y)
  let i : Q₂.obj I ≅ L'.obj Y := Q₂.objObjPreimageIso (L'.obj Y)
  -- The morphism from `Y` to an object in the image of `R` that computes `L'(Y)`.
  let f₀ : StructuredArrow Y Q₁ := .mk (Y := R.obj I)
    (adj'.unit.app Y ≫ R'.map i.inv ≫ e.inv.app I)
  { lift s := s.π.app f₀ ≫ Q₂.map (adj.counit.app I) ≫ i.hom
    fac s f := by
      let α := leftDerivedCounit adj adj' e
      obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction Q₂ W₂
        (i.hom ≫ L'.map f.hom ≫ α.app f.right)
      have hs := Localization.inverts Q₂ W₂ φ.s φ.hs
      have hφ' : i.hom ≫ L'.map f.hom ≫ α.app f.right ≫ Q₂.map φ.s = Q₂.map φ.f := by
        have := φ.map_comp_map_s Q₂ (Localization.inverts Q₂ W₂)
        rwa [← hφ, Category.assoc, Category.assoc] at this
      -- Both `f₀` and `f` map to the transpose of the numerator `φ.f`.
      let f₁ : StructuredArrow Y Q₁ := .mk (Y := R.obj φ.Y')
        (f.hom ≫ Q₁.map (adj.unit.app f.right ≫ R.map φ.s))
      let a : f₀ ⟶ f₁ := StructuredArrow.homMk (R.map φ.f) (by
        have h₁ := e.inv.naturality φ.f
        have h₂ := e.inv.naturality φ.s
        dsimp at h₁ h₂
        have h₃ := adj'.unit.naturality_assoc f.hom (R'.map (α.app f.right ≫ Q₂.map φ.s) ≫
          e.inv.app φ.Y')
        dsimp at h₃
        dsimp [f₀, f₁]
        rw [Category.assoc, Category.assoc, ← h₁, ← R'.map_comp_assoc, ← hφ',
          Iso.inv_hom_id_assoc, R'.map_comp, Category.assoc, ← h₃, R'.map_comp, Category.assoc,
          unit_app_comp_map_leftDerivedCounit_app_assoc, h₂, Iso.hom_inv_id_app_assoc,
          Functor.map_comp])
      let b : f ⟶ f₁ := StructuredArrow.homMk (adj.unit.app f.right ≫ R.map φ.s) rfl
      have ha := s.w a
      have hb := s.w b
      rw [← cancel_mono (Q₂.map φ.s)]
      dsimp at ha hb ⊢
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hφ',
        ← Q₂.map_comp, ← adj.counit_naturality, Q₂.map_comp]
      rw [show R.map φ.f = a.right from rfl, reassoc_of% ha, ← hb, Category.assoc, ← Q₂.map_comp]
      simp [b]
    uniq s m hm := by
      have h : m ≫ L'.map (adj'.unit.app Y ≫ R'.map i.inv ≫ e.inv.app I) ≫
        (leftDerivedCounit adj adj' e).app (R.obj I) = s.π.app f₀ := hm f₀
      rw [← h, Category.assoc, Category.assoc,
        leftDerivedCounit_app_comp_map_counit_app_assoc, ← L'.map_comp_assoc]
      simp }

include W₂ in
/-- **A left adjoint of an induced functor is a left derived functor.** Let `L ⊣ R` be an
adjunction, let `Q₁` and `Q₂` be localization functors for `W₁` and `W₂`, where `W₂` has a left
calculus of fractions, and let `R'` be a functor induced by `R` on the localizations. If `R'` has a
left adjoint `L'`, then `L'` is the left derived functor of `L`. -/
lemma isLeftDerivedFunctor (W₁ : MorphismProperty C₁) [Q₁.IsLocalization W₁] :
    L'.IsLeftDerivedFunctor (leftDerivedCounit adj adj' e) W₁ :=
  ⟨(adj.isPointwiseRightKanExtensionLeftDerivedCounit adj' e W₂).isRightKanExtension⟩

end CategoryTheory.Adjunction
