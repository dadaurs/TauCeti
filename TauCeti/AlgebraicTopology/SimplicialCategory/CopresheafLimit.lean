/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import TauCeti.AlgebraicTopology.SimplicialCategory.CollageLimit

/-!
# Fibre products of simplicial copresheaves

We construct fibre products of families of simplicial copresheaves on a simplicial category
objectwise, the terminal copresheaf, and the functoriality of the corepresentable copresheaves.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.point C`: the terminal copresheaf.
* `CategoryTheory.SimplicialCopresheaf.corepresentableMap f`: precomposition with `f`.
* `CategoryTheory.SimplicialCopresheaf.widePullback ψ`: the fibre product of the `ψ i : N i ⟶ P`,
  with its projections `widePullback.base ψ` and `widePullback.proj ψ i`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.isWidePullback_widePullback`: the objectwise fibre product
  is a fibre product of copresheaves.

## References

* J. Lurie, *Higher Topos Theory*, §A.3.3.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial

universe w v u

namespace CategoryTheory.SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

variable (C) in
/-- The terminal simplicial copresheaf. -/
def point : SimplicialCopresheaf C where
  obj _ := 𝟙_ SSet
  act _ _ := toUnit _
  act_id _ := toUnit_unique _ _
  act_comp _ _ _ := toUnit_unique _ _

/-- The map from a simplicial copresheaf to the terminal one. -/
def toPoint (M : SimplicialCopresheaf C) : Hom M (point C) where
  app _ := toUnit _
  naturality _ _ := toUnit_unique _ _

/-- Precomposition with `f : X ⟶ X'`, as a morphism from `Hom(X', -)` to `Hom(X, -)`. -/
@[simps]
noncomputable def corepresentableMap {X X' : C} (f : X ⟶ X') :
    Hom (corepresentable X') (corepresentable X) where
  app Y := eHomWhiskerRight SSet f Y
  naturality Y Z := eComp_eHomWhiskerRight SSet f Y Z

section

variable {I : Type w} [Limits.HasLimitsOfShape (Limits.WidePullbackShape I) SSet.{v}]
  {P : SimplicialCopresheaf C} {N : I → SimplicialCopresheaf C} (ψ : ∀ i, Hom (N i) P)

/-- The value at `X` of the fibre product of a family of morphisms of simplicial copresheaves. -/
noncomputable abbrev widePullbackObj (X : C) : SSet.{v} :=
  Limits.widePullback (P.obj X) (fun i ↦ (N i).obj X) fun i ↦ (ψ i).app X

/-- The action on the fibre product of a family of morphisms of simplicial copresheaves. -/
noncomputable def widePullbackAct (X Y : C) :
    widePullbackObj ψ X ⊗ (X ⟶[SSet] Y) ⟶ widePullbackObj ψ Y :=
  Limits.WidePullback.lift (Limits.WidePullback.base _ ▷ _ ≫ P.act X Y)
    (fun i ↦ Limits.WidePullback.π _ i ▷ _ ≫ (N i).act X Y) fun i ↦ by
      rw [Category.assoc, (ψ i).naturality, ← comp_whiskerRight_assoc, Limits.WidePullback.π_arrow]

@[reassoc (attr := simp)]
lemma widePullbackAct_base (X Y : C) :
    widePullbackAct ψ X Y ≫ Limits.WidePullback.base (fun i ↦ (ψ i).app Y) =
      Limits.WidePullback.base (fun i ↦ (ψ i).app X) ▷ _ ≫ P.act X Y :=
  Limits.WidePullback.lift_base _ _ _ _

@[reassoc (attr := simp)]
lemma widePullbackAct_π (X Y : C) (i : I) :
    widePullbackAct ψ X Y ≫ Limits.WidePullback.π (fun i ↦ (ψ i).app Y) i =
      Limits.WidePullback.π (fun i ↦ (ψ i).app X) i ▷ _ ≫ (N i).act X Y :=
  Limits.WidePullback.lift_π _ _ _ _ _

private lemma act_id_comp {A : SSet.{v}} (Q : SimplicialCopresheaf C) (X : C) (f : A ⟶ Q.obj X) :
    (ρ_ A).inv ≫ A ◁ eId SSet X ≫ f ▷ _ ≫ Q.act X X = f := by
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, Q.act_id, Category.comp_id]

private lemma act_comp_comp {A : SSet.{v}} (Q : SimplicialCopresheaf C) (X Y Z : C)
    (f : A ⟶ Q.obj X) :
    (α_ _ _ _).inv ≫ (f ▷ _ ≫ Q.act X Y) ▷ (Y ⟶[SSet] Z) ≫ Q.act Y Z =
      A ◁ eComp SSet X Y Z ≫ f ▷ _ ≫ Q.act X Z := by
  rw [comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc, Q.act_comp,
    whisker_exchange_assoc]

/-- The fibre product of a family of morphisms of simplicial copresheaves. -/
@[simps]
noncomputable def widePullback : SimplicialCopresheaf C where
  obj := widePullbackObj ψ
  act := widePullbackAct ψ
  act_id X := Limits.WidePullback.hom_ext _ _ _
    (fun i ↦ by simp only [Category.assoc, widePullbackAct_π, act_id_comp, Category.id_comp])
    (by simp only [Category.assoc, widePullbackAct_base, act_id_comp, Category.id_comp])
  act_comp X Y Z := Limits.WidePullback.hom_ext _ _ _
    (fun i ↦ by
      simp only [Category.assoc, widePullbackAct_π]
      rw [← comp_whiskerRight_assoc, widePullbackAct_π, act_comp_comp])
    (by
      simp only [Category.assoc, widePullbackAct_base]
      rw [← comp_whiskerRight_assoc, widePullbackAct_base, act_comp_comp])

/-- The projection of a fibre product to the base. -/
@[simps]
noncomputable def widePullback.base : Hom (widePullback ψ) P where
  app _ := Limits.WidePullback.base _
  naturality := widePullbackAct_base ψ

/-- The projections of a fibre product. -/
@[simps]
noncomputable def widePullback.proj (i : I) : Hom (widePullback ψ) (N i) where
  app _ := Limits.WidePullback.π _ i
  naturality X Y := widePullbackAct_π ψ X Y i

/-- **Fibre products of simplicial copresheaves are computed objectwise.** -/
theorem isWidePullback_widePullback :
    IsWidePullback (widePullback.base ψ) (widePullback.proj ψ) ψ where
  w i _ := Limits.WidePullback.π_arrow _ i
  existsUnique _ _ b a h :=
    ⟨Limits.WidePullback.lift b a h, ⟨fun _ ↦ Limits.WidePullback.lift_π _ _ _ _ _,
      Limits.WidePullback.lift_base _ _ _ _⟩, fun _ hl ↦ Limits.WidePullback.hom_ext _ _ _
        (fun i ↦ (hl.1 i).trans (Limits.WidePullback.lift_π _ _ _ _ _).symm)
        (hl.2.trans (Limits.WidePullback.lift_base _ _ _ _).symm)⟩

variable {ψ}

private lemma act_comp_lift {K : SimplicialCopresheaf C} (ω : Hom K P) (φ : ∀ i, Hom K (N i))
    (h : ∀ i X, (φ i).app X ≫ (ψ i).app X = ω.app X) (X Y : C) :
    K.act X Y ≫ Limits.WidePullback.lift (ω.app Y) (fun i ↦ (φ i).app Y) (fun i ↦ h i Y) =
      Limits.WidePullback.lift (ω.app X) (fun i ↦ (φ i).app X) (fun i ↦ h i X) ▷ _ ≫
        widePullbackAct ψ X Y := Limits.WidePullback.hom_ext _ _ _
  (fun i ↦ by
    simp only [Category.assoc, Limits.WidePullback.lift_π, widePullbackAct_π]
    rw [← comp_whiskerRight_assoc, Limits.WidePullback.lift_π, (φ i).naturality])
  (by
    simp only [Category.assoc, Limits.WidePullback.lift_base, widePullbackAct_base]
    rw [← comp_whiskerRight_assoc, Limits.WidePullback.lift_base, ω.naturality])

/-- A compatible family of morphisms of copresheaves induces a morphism to the fibre product. -/
@[simps]
noncomputable def widePullback.lift {K : SimplicialCopresheaf C} (ω : Hom K P)
    (φ : ∀ i, Hom K (N i)) (h : ∀ i X, (φ i).app X ≫ (ψ i).app X = ω.app X) :
    Hom K (widePullback ψ) where
  app X := Limits.WidePullback.lift (ω.app X) (fun i ↦ (φ i).app X) fun i ↦ h i X
  naturality X Y := by exact act_comp_lift ω φ h X Y

end

end CategoryTheory.SimplicialCopresheaf
