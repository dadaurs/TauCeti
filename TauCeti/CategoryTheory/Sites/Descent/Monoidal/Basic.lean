/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorHom
public import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# The tensor product of descent data

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a monoidal pseudofunctor: its values are monoidal
categories, its pullback functors are strong monoidal and its composition isomorphisms are monoidal
(`Pseudofunctor.IsMonoidal`). This file equips the category `F.DescentData f` of descent data along
a family `f i : X i ⟶ S` with the componentwise monoidal structure:

* the tensor product of `D₁` and `D₂` has the components `D₁.obj i ⊗ D₂.obj i`, and its transition
  morphisms are the tensor products of those of `D₁` and `D₂`, transported by the tensor
  comparisons of the pullback functors (`DescentData.monoidalCategoryStruct_tensorObj_hom`);
* the unit has the components `𝟙_ _`, and its transition morphisms are the composites of the unit
  comparisons (`DescentData.monoidalCategoryStruct_tensorUnit_hom`);
* the structure isomorphisms and the tensor products of morphisms are computed componentwise.

The functor `F.toDescentData f` that sends an object over `S` to its canonical descent data is
strong monoidal, and so is the restriction `DescentData.pullFunctor F w` to another family, for
instance to a refinement. In particular, when `F.toDescentData f` is an equivalence, the object that
descends a tensor product of descent data is the tensor product of the descended objects. The unit
and tensor comparisons of both functors have the comparisons of the pullback functors of `F` as
components.

If the values of `F` are braided and its pullback functors are braided, then `F.DescentData f` and
the two functors are braided, and `F.DescentData f` is symmetric if the values of `F` are symmetric.

The componentwise structure follows that of Mathlib on products of monoidal categories
(`Mathlib.CategoryTheory.Pi.Monoidal`).

## References

* The Stacks Project, Chapter 8, *Stacks*, Section 8.3, *Descent data in fibred categories*, for
  descent data.
-/

public section

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor

variable {C : Type*} [Category* C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  [∀ X, MonoidalCategory (F.obj X)]

section Monoidal

variable [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]

namespace LocallyDiscreteOpToCat

/-- The composites `η ≫ ε : f₁^* 𝟙 ⟶ f₂^* 𝟙` of the unit comparisons are compatible with
pullback. -/
lemma pullHom_η_comp_ε {X₁ X₂ Y Y' : C} (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂) (g : Y' ⟶ Y)
    (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom (η (F.map f₁.op.toLoc).toFunctor ≫ ε (F.map f₂.op.toLoc).toFunctor) g gf₁ gf₂
        hgf₁ hgf₂ =
      η (F.map gf₁.op.toLoc).toFunctor ≫ ε (F.map gf₂.op.toLoc).toFunctor := by
  simp [pullHom, mapComp'_hom_app_tensorUnit, map_ε_comp_mapComp'_inv_app]

/-- The tensor product `f₁^* (M₁ ⊗ N₁) ⟶ f₂^* (M₂ ⊗ N₂)` of morphisms `f₁^* M₁ ⟶ f₂^* M₂` and
`f₁^* N₁ ⟶ f₂^* N₂` is compatible with pullback. -/
lemma pullHom_δ_comp_tensorHom_comp_μ {X₁ X₂ Y Y' : C} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    {M₁ N₁ : F.obj (.mk (op X₁))} {M₂ N₂ : F.obj (.mk (op X₂))}
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (F.map f₁.op.toLoc).toFunctor.obj N₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj N₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom (δ (F.map f₁.op.toLoc).toFunctor M₁ N₁ ≫ (φ ⊗ₘ ψ) ≫
        μ (F.map f₂.op.toLoc).toFunctor M₂ N₂) g gf₁ gf₂ hgf₁ hgf₂ =
      δ (F.map gf₁.op.toLoc).toFunctor M₁ N₁ ≫
        (pullHom φ g gf₁ gf₂ hgf₁ hgf₂ ⊗ₘ pullHom ψ g gf₁ gf₂ hgf₁ hgf₂) ≫
        μ (F.map gf₂.op.toLoc).toFunctor M₂ N₂ := by
  simp only [pullHom, mapComp'_hom_app_tensorObj, map_μ_comp_mapComp'_inv_app, map_tensor,
    Functor.map_comp, Category.assoc, μ_δ_map_assoc, μ_δ_assoc, tensorHom_comp_tensorHom_assoc]

end LocallyDiscreteOpToCat

namespace DescentData

open LocallyDiscreteOpToCat

variable {ι : Type*} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

section MonoidalCategory

/-- The componentwise tensor product of descent data for a monoidal pseudofunctor. -/
@[simps tensorObj_obj tensorObj_hom tensorUnit_obj tensorUnit_hom whiskerLeft_hom whiskerRight_hom
  tensorHom_hom]
instance monoidalCategoryStruct : MonoidalCategoryStruct (F.DescentData f) where
  tensorObj D₁ D₂ :=
    { obj i := D₁.obj i ⊗ D₂.obj i
      hom Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := δ (F.map f₁.op.toLoc).toFunctor _ _ ≫
        (D₁.hom q f₁ f₂ ⊗ₘ D₂.hom q f₁ f₂) ≫ μ (F.map f₂.op.toLoc).toFunctor _ _
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        rw [pullHom_δ_comp_tensorHom_comp_μ,
          D₁.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂,
          D₂.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂]
      hom_self := by simp [hom_self]
      hom_comp := by simp }
  tensorUnit :=
    { obj i := 𝟙_ _
      hom _ _ _ _ f₁ f₂ _ _ :=
        η (F.map f₁.op.toLoc).toFunctor ≫ ε (F.map f₂.op.toLoc).toFunctor
      pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := pullHom_η_comp_ε ..
      hom_self := by simp
      hom_comp := by simp }
  whiskerLeft D _ _ φ :=
    { hom i := D.obj i ◁ φ.hom i
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
        simpa using map_tensorHom_comp_δ_tensorHom_μ (a := 𝟙 (D.obj i₁)) (a' := 𝟙 (D.obj i₂))
          (by simp) (φ.comm q f₁ f₂ hf₁ hf₂) }
  whiskerRight φ D :=
    { hom i := φ.hom i ▷ D.obj i
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := by
        simpa using map_tensorHom_comp_δ_tensorHom_μ (b := 𝟙 (D.obj i₁)) (b' := 𝟙 (D.obj i₂))
          (φ.comm q f₁ f₂ hf₁ hf₂) (by simp) }
  tensorHom φ ψ :=
    { hom i := φ.hom i ⊗ₘ ψ.hom i
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := map_tensorHom_comp_δ_tensorHom_μ
        (φ.comm q f₁ f₂ hf₁ hf₂) (ψ.comm q f₁ f₂ hf₁ hf₂) }
  associator D₁ D₂ D₃ := isoMk (fun i ↦ α_ (D₁.obj i) (D₂.obj i) (D₃.obj i))
    fun _ _ _ _ _ _ _ _ ↦ map_associator_hom_comp_δ_tensorHom_μ ..
  leftUnitor D := isoMk (fun i ↦ λ_ (D.obj i))
    fun _ _ _ _ _ _ _ _ ↦ map_leftUnitor_hom_comp ..
  rightUnitor D := isoMk (fun i ↦ ρ_ (D.obj i))
    fun _ _ _ _ _ _ _ _ ↦ map_rightUnitor_hom_comp ..

/-- The associator of descent data is computed componentwise. -/
@[simp]
lemma associator_hom_hom (D₁ D₂ D₃ : F.DescentData f) (i : ι) :
    (α_ D₁ D₂ D₃).hom.hom i = (α_ (D₁.obj i) (D₂.obj i) (D₃.obj i)).hom := (rfl)

/-- The inverse of the associator of descent data is computed componentwise. -/
@[simp]
lemma associator_inv_hom (D₁ D₂ D₃ : F.DescentData f) (i : ι) :
    (α_ D₁ D₂ D₃).inv.hom i = (α_ (D₁.obj i) (D₂.obj i) (D₃.obj i)).inv := (rfl)

/-- The left unitor of descent data is computed componentwise. -/
@[simp]
lemma leftUnitor_hom_hom (D : F.DescentData f) (i : ι) :
    (λ_ D).hom.hom i = (λ_ (D.obj i)).hom := (rfl)

/-- The inverse of the left unitor of descent data is computed componentwise. -/
@[simp]
lemma leftUnitor_inv_hom (D : F.DescentData f) (i : ι) :
    (λ_ D).inv.hom i = (λ_ (D.obj i)).inv := (rfl)

/-- The right unitor of descent data is computed componentwise. -/
@[simp]
lemma rightUnitor_hom_hom (D : F.DescentData f) (i : ι) :
    (ρ_ D).hom.hom i = (ρ_ (D.obj i)).hom := (rfl)

/-- The inverse of the right unitor of descent data is computed componentwise. -/
@[simp]
lemma rightUnitor_inv_hom (D : F.DescentData f) (i : ι) :
    (ρ_ D).inv.hom i = (ρ_ (D.obj i)).inv := (rfl)

/-- Descent data for a monoidal pseudofunctor form a monoidal category. -/
instance monoidalCategory : MonoidalCategory (F.DescentData f) where
  tensorHom_def _ _ := by ext; simp [tensorHom_def]

end MonoidalCategory

section Comparison

variable {W₁ W₂ Z₁ Z₂ Y : LocallyDiscrete Cᵒᵖ} {h₁ : W₁ ⟶ Z₁} {g₁ : Z₁ ⟶ Y} {k₁ : W₁ ⟶ Y}
  {h₂ : W₂ ⟶ Z₂} {g₂ : Z₂ ⟶ Y} {k₂ : W₂ ⟶ Y} (e₁ : h₁ ≫ g₁ = k₁) (e₂ : h₂ ≫ g₂ = k₂)

/-- The tensor comparisons of the pullbacks `h₁^*` and `h₂^*` are compatible with a tensor product
of morphisms `(h₁ ≫ g₁)^* M₁ ⟶ (h₂ ≫ g₂)^* M₂`, viewed as morphisms between iterated pullbacks. -/
private lemma map_μ_comp_mapComp'_conj {M₁ N₁ : F.obj W₁} {M₂ N₂ : F.obj W₂}
    (φ : (F.map k₁).toFunctor.obj M₁ ⟶ (F.map k₂).toFunctor.obj M₂)
    (ψ : (F.map k₁).toFunctor.obj N₁ ⟶ (F.map k₂).toFunctor.obj N₂) :
    (F.map g₁).toFunctor.map (μ (F.map h₁).toFunctor M₁ N₁) ≫
        (F.mapComp' h₁ g₁ k₁ e₁).inv.toNatTrans.app (M₁ ⊗ N₁) ≫
          (δ (F.map k₁).toFunctor _ _ ≫ (φ ⊗ₘ ψ) ≫ μ (F.map k₂).toFunctor _ _) ≫
            (F.mapComp' h₂ g₂ k₂ e₂).hom.toNatTrans.app (M₂ ⊗ N₂) =
      (δ (F.map g₁).toFunctor _ _ ≫
        (((F.mapComp' h₁ g₁ k₁ e₁).inv.toNatTrans.app M₁ ≫ φ ≫
            (F.mapComp' h₂ g₂ k₂ e₂).hom.toNatTrans.app M₂) ⊗ₘ
          ((F.mapComp' h₁ g₁ k₁ e₁).inv.toNatTrans.app N₁ ≫ ψ ≫
            (F.mapComp' h₂ g₂ k₂ e₂).hom.toNatTrans.app N₂)) ≫
        μ (F.map g₂).toFunctor _ _) ≫
          (F.map g₂).toFunctor.map (μ (F.map h₂).toFunctor M₂ N₂) := by
  simp only [map_μ_comp_mapComp'_inv_app_assoc, mapComp'_hom_app_tensorObj, Category.assoc,
    μ_δ_assoc, tensorHom_comp_tensorHom_assoc]

/-- The unit comparisons of the pullbacks `h₁^*` and `h₂^*` are compatible with the morphism
`(h₁ ≫ g₁)^* 𝟙 ⟶ (h₂ ≫ g₂)^* 𝟙`, viewed as a morphism between iterated pullbacks. -/
private lemma map_ε_comp_mapComp'_conj :
    (F.map g₁).toFunctor.map (ε (F.map h₁).toFunctor) ≫
        (F.mapComp' h₁ g₁ k₁ e₁).inv.toNatTrans.app (𝟙_ _) ≫
          (η (F.map k₁).toFunctor ≫ ε (F.map k₂).toFunctor) ≫
            (F.mapComp' h₂ g₂ k₂ e₂).hom.toNatTrans.app (𝟙_ _) =
      (η (F.map g₁).toFunctor ≫ ε (F.map g₂).toFunctor) ≫
        (F.map g₂).toFunctor.map (ε (F.map h₂).toFunctor) := by
  simp only [map_ε_comp_mapComp'_inv_app_assoc, mapComp'_hom_app_tensorUnit, Category.assoc,
    ε_η_assoc]

end Comparison

section ToDescentData

/- In the proofs below, the components of the canonical descent data of `M` are the pullbacks
`(F.map (f i).op.toLoc).toFunctor.obj M` and their transition morphisms are composites of two
composition isomorphisms, both by definition. The objects occur in the types of all morphisms and
cannot be rewritten there, so `exact` compares the two forms by unfolding `F.toDescentData f`. -/

/-- The functor from objects over `S` to descent data is strong monoidal: pullback to the members of
a family commutes with tensor products, compatibly with the transition morphisms. -/
instance monoidalToDescentData : (F.toDescentData f).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := isoMk (fun i ↦ εIso (F.map (f i).op.toLoc).toFunctor)
    fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
      have h := map_ε_comp_mapComp'_conj (F := F) (h₁ := (f i₁).op.toLoc) (g₁ := f₁.op.toLoc)
        (k₁ := q.op.toLoc) (h₂ := (f i₂).op.toLoc) (g₂ := f₂.op.toLoc) (k₂ := q.op.toLoc)
        (by grind) (by grind)
      simp only [η_ε, Category.id_comp] at h
      exact h
  μIso M N := isoMk (fun i ↦ μIso (F.map (f i).op.toLoc).toFunctor M N)
    fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
      have h := map_μ_comp_mapComp'_conj (F := F) (h₁ := (f i₁).op.toLoc) (g₁ := f₁.op.toLoc)
        (k₁ := q.op.toLoc) (h₂ := (f i₂).op.toLoc) (g₂ := f₂.op.toLoc) (k₂ := q.op.toLoc)
        (by grind) (by grind) (𝟙 ((F.map q.op.toLoc).toFunctor.obj M))
        (𝟙 ((F.map q.op.toLoc).toFunctor.obj N))
      simp only [id_tensorHom_id, Category.id_comp, δ_μ] at h
      exact h
  μIso_hom_natural_left φ N := by
    ext i
    exact μ_natural_left (F.map (f i).op.toLoc).toFunctor φ N
  μIso_hom_natural_right M φ := by
    ext i
    exact μ_natural_right (F.map (f i).op.toLoc).toFunctor M φ
  associativity M N P := by
    ext i
    exact Functor.LaxMonoidal.associativity (F.map (f i).op.toLoc).toFunctor M N P
  left_unitality M := by
    ext i
    exact Functor.LaxMonoidal.left_unitality (F.map (f i).op.toLoc).toFunctor M
  right_unitality M := by
    ext i
    exact Functor.LaxMonoidal.right_unitality (F.map (f i).op.toLoc).toFunctor M }

/-- The components of the unit comparison of `F.toDescentData f` are those of the pullbacks. -/
@[simp]
lemma ε_toDescentData_hom (i : ι) :
    (ε (F.toDescentData f)).hom i = ε (F.map (f i).op.toLoc).toFunctor := (rfl)

/-- The components of the inverse unit comparison of `F.toDescentData f` are those of the
pullbacks. -/
@[simp]
lemma η_toDescentData_hom (i : ι) :
    (η (F.toDescentData f)).hom i = η (F.map (f i).op.toLoc).toFunctor := (rfl)

/-- The components of the tensor comparison of `F.toDescentData f` are those of the pullbacks. -/
@[simp]
lemma μ_toDescentData_hom (M N : F.obj (.mk (op S))) (i : ι) :
    (μ (F.toDescentData f) M N).hom i = μ (F.map (f i).op.toLoc).toFunctor M N := (rfl)

/-- The components of the inverse tensor comparison of `F.toDescentData f` are those of the
pullbacks. -/
@[simp]
lemma δ_toDescentData_hom (M N : F.obj (.mk (op S))) (i : ι) :
    (δ (F.toDescentData f) M N).hom i = δ (F.map (f i).op.toLoc).toFunctor M N := (rfl)

end ToDescentData

section PullFunctor

variable {S' : C} {p : S' ⟶ S} {ι' : Type*} {X' : ι' → C} {f' : ∀ j, X' j ⟶ S'} {α : ι' → ι}
  {p' : ∀ j, X' j ⟶ X (α j)} (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p)

/- In the proofs below, the components of the restriction of `D` are the pullbacks
`(F.map (p' j).op.toLoc).toFunctor.obj (D.obj (α j))` by definition, and `exact` compares the two
forms by unfolding `DescentData.pullFunctor`. -/

/-- The restriction of descent data to another family is a strong monoidal functor. -/
instance monoidalPullFunctor : (pullFunctor F w).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := isoMk (fun j ↦ εIso (F.map (p' j).op.toLoc).toFunctor)
    fun Y q j₁ j₂ f₁ f₂ hf₁ hf₂ ↦ by
      simp only [pullFunctor_obj_hom_eq w _ q f₁ f₂ (q ≫ p) (f₁ ≫ p' j₁) (f₂ ≫ p' j₂) hf₁ hf₂
        rfl rfl rfl, compIso_inv, compIso_hom]
      exact map_ε_comp_mapComp'_conj _ _
  μIso D₁ D₂ := isoMk (fun j ↦ μIso (F.map (p' j).op.toLoc).toFunctor _ _)
    fun Y q j₁ j₂ f₁ f₂ hf₁ hf₂ ↦ by
      simp only [monoidalCategoryStruct_tensorObj_hom, pullFunctor_obj_hom_eq w _ q f₁ f₂ (q ≫ p)
        (f₁ ≫ p' j₁) (f₂ ≫ p' j₂) hf₁ hf₂ rfl rfl rfl, compIso_inv, compIso_hom]
      exact map_μ_comp_mapComp'_conj _ _ _ _
  μIso_hom_natural_left φ D := by
    ext j
    exact μ_natural_left (F.map (p' j).op.toLoc).toFunctor (φ.hom _) (D.obj _)
  μIso_hom_natural_right D φ := by
    ext j
    exact μ_natural_right (F.map (p' j).op.toLoc).toFunctor (D.obj _) (φ.hom _)
  associativity _ _ _ := by
    ext j
    exact Functor.LaxMonoidal.associativity (F.map (p' j).op.toLoc).toFunctor _ _ _
  left_unitality _ := by
    ext j
    exact Functor.LaxMonoidal.left_unitality (F.map (p' j).op.toLoc).toFunctor _
  right_unitality _ := by
    ext j
    exact Functor.LaxMonoidal.right_unitality (F.map (p' j).op.toLoc).toFunctor _ }

/-- The components of the unit comparison of `DescentData.pullFunctor` are those of the
pullbacks. -/
@[simp]
lemma ε_pullFunctor_hom (j : ι') :
    (ε (pullFunctor F w)).hom j = ε (F.map (p' j).op.toLoc).toFunctor := (rfl)

/-- The components of the inverse unit comparison of `DescentData.pullFunctor` are those of the
pullbacks. -/
@[simp]
lemma η_pullFunctor_hom (j : ι') :
    (η (pullFunctor F w)).hom j = η (F.map (p' j).op.toLoc).toFunctor := (rfl)

/-- The components of the tensor comparison of `DescentData.pullFunctor` are those of the
pullbacks. -/
@[simp]
lemma μ_pullFunctor_hom (D₁ D₂ : F.DescentData f) (j : ι') :
    (μ (pullFunctor F w) D₁ D₂).hom j =
      μ (F.map (p' j).op.toLoc).toFunctor (D₁.obj (α j)) (D₂.obj (α j)) := (rfl)

/-- The components of the inverse tensor comparison of `DescentData.pullFunctor` are those of the
pullbacks. -/
@[simp]
lemma δ_pullFunctor_hom (D₁ D₂ : F.DescentData f) (j : ι') :
    (δ (pullFunctor F w) D₁ D₂).hom j =
      δ (F.map (p' j).op.toLoc).toFunctor (D₁.obj (α j)) (D₂.obj (α j)) := (rfl)

end PullFunctor

end DescentData

end Monoidal

namespace DescentData

variable {ι : Type*} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

section Braided

variable [∀ X, BraidedCategory (F.obj X)] [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Braided]
  [F.IsMonoidal]

/-- Descent data for a monoidal pseudofunctor with braided values and braided pullback functors form
a braided category, with the componentwise braiding. -/
instance braidedCategory : BraidedCategory (F.DescentData f) where
  braiding D₁ D₂ := isoMk (fun i ↦ β_ (D₁.obj i) (D₂.obj i))
    fun _ _ _ _ _ _ _ _ ↦ Functor.Braided.map_braiding_hom_comp_δ_tensorHom_μ ..

/-- The braiding of descent data is computed componentwise. -/
@[simp]
lemma braiding_hom_hom (D₁ D₂ : F.DescentData f) (i : ι) :
    (β_ D₁ D₂).hom.hom i = (β_ (D₁.obj i) (D₂.obj i)).hom := (rfl)

/-- The inverse of the braiding of descent data is computed componentwise. -/
@[simp]
lemma braiding_inv_hom (D₁ D₂ : F.DescentData f) (i : ι) :
    (β_ D₁ D₂).inv.hom i = (β_ (D₁.obj i) (D₂.obj i)).inv := (rfl)

/- In the next two proofs, `exact` compares the components of the canonical descent data and of a
restriction with pullbacks by unfolding `F.toDescentData f` and `DescentData.pullFunctor`, as in the
sections `ToDescentData` and `PullFunctor`: the objects occur in the types of all morphisms and
cannot be rewritten there. -/

/-- The functor from objects over `S` to descent data is braided. -/
instance braidedToDescentData : (F.toDescentData f).Braided where
  braided M N := by
    ext i
    exact Functor.LaxBraided.braided (F := (F.map (f i).op.toLoc).toFunctor) M N

/-- The restriction of descent data to another family is a braided functor. -/
instance braidedPullFunctor {S' : C} {p : S' ⟶ S} {ι' : Type*} {X' : ι' → C}
    {f' : ∀ j, X' j ⟶ S'} {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)}
    (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p) : (pullFunctor F w).Braided where
  braided _ _ := by
    ext j
    exact Functor.LaxBraided.braided (F := (F.map (p' j).op.toLoc).toFunctor) _ _

end Braided

/-- Descent data for a monoidal pseudofunctor with symmetric values and braided pullback functors
form a symmetric category. -/
instance symmetricCategory [∀ X, SymmetricCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Braided] [F.IsMonoidal] :
    SymmetricCategory (F.DescentData f) where
  symmetry _ _ := by ext; simp

end DescentData

end CategoryTheory.Pseudofunctor
