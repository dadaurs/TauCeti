/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtension
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.TransformationString

/-!
# Coreflections of nerves from adjunctions of categories

An adjunction `F ⊣ G` of categories, with `F : C ⥤ D`, gives a coreflection in the sense of
`SSet.Coreflection` of the nerve of `F`. It is constant on a functor `K : A ⥤ C` when the unit and
the counit are identities on the image of `K`.

## Main definitions

* `CategoryTheory.Adjunction.nerveCoreflection`: the coreflection.

## Main results

* `CategoryTheory.Adjunction.isConstantOn_nerveCoreflection`: constancy on a functor.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

universe u

namespace CategoryTheory.Adjunction

variable {C D : Type u} [Category.{u} C] [Category.{u} D] {F : C ⥤ D} {G : D ⥤ C}

private lemma nerveHomotopy_component {A : Type u} [Category.{u} A] {F' G' : C ⥤ A}
    (η : F' ⟶ G') {f g : nerve C ⟶ nerve A} (H : Homotopy f g) (h : H.h = η.nerveHomotopy.h)
    {x : (nerve C) _⦋0⦌} {c : C} (hx : x = nerveEquiv.symm c) :
    (H.component x).edge = (nerve.edgeMk (η.app c)).edge := by
  rw [← NatTrans.nerveHomotopy_h_app_verticalEdge, ← hx, Homotopy.component_edge, h]
  exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (yonedaEquiv_lift_const_id _))

private lemma nerveHomotopy_h_of_eq_eqToHom {A B : Type u} [Category.{u} A] [Category.{u} B]
    {F' G' : A ⥤ B} (h : F' = G') (η : F' ⟶ G') (hη : η = eqToHom h) :
    η.nerveHomotopy.h = fst _ _ ≫ nerveMap F' := by
  subst h hη
  exact NatTrans.nerveHomotopy_id_h F'

private lemma nerveFamily_of_eq_eqToHom {A B : Type u} [Category.{u} A] [Category.{u} B]
    (Φ : ComposableArrows (A ⥤ B) 2) (h : Φ.obj 0 = Φ.obj 1) (h' : Φ.obj 1 = Φ.obj 2)
    (hη : Φ.map' 0 1 = eqToHom h) (hθ : Φ.map' 1 2 = eqToHom h') :
    Φ.nerveFamily = fst _ _ ≫ nerveMap (Φ.obj 0) := by
  have hΦ : Φ = (Functor.const _).obj (Φ.obj 0) :=
    ComposableArrows.ext₂ rfl h.symm (h.trans h').symm (by simpa using hη) (by simpa using hθ)
  refine (congrArg ComposableArrows.nerveFamily hΦ).trans ?_
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [ComposableArrows.nerveFamily_app]
  refine Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
  refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  simp
  rfl

/-- **The coreflection of nerves given by an adjunction of categories.** -/
noncomputable def nerveCoreflection (adj : F ⊣ G) : Coreflection (nerveMap F) where
  right := nerveMap G
  unit := Homotopy.mk' adj.unit.nerveHomotopy.h
    (adj.unit.nerveHomotopy.h₀.trans (TauCeti.nerveMap_id C)) adj.unit.nerveHomotopy.h₁
  counit := Homotopy.mk' adj.counit.nerveHomotopy.h
    adj.counit.nerveHomotopy.h₀ (adj.counit.nerveHomotopy.h₁.trans (TauCeti.nerveMap_id D))
  triangle := (ComposableArrows.mk₂ (Functor.whiskerRight adj.unit F)
    (Functor.whiskerLeft F adj.counit)).nerveFamily
  δ_two_triangle := by
    rw [ComposableArrows.whiskerLeft_δ_two_nerveFamily, NatTrans.nerveHomotopy_whiskerRight_h]
    rfl
  δ_zero_triangle := by
    rw [ComposableArrows.whiskerLeft_δ_zero_nerveFamily]
    exact NatTrans.nerveHomotopy_whiskerLeft_h _ _
  δ_one_triangle := by
    rw [ComposableArrows.whiskerLeft_δ_one_nerveFamily]
    have h : Functor.whiskerRight adj.unit F ≫ Functor.whiskerLeft F adj.counit = 𝟙 F := by
      ext
      simp
    exact (congrArg (fun η ↦ (NatTrans.nerveHomotopy η).h) h).trans (NatTrans.nerveHomotopy_id_h F)
  nonempty_compStruct x := by
    obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff _ _ _).2 (adj.right_triangle_components d)
    refine ⟨.mk s.simplex
      (s.d₂.trans (nerveHomotopy_component adj.unit _ rfl (c := G.obj d) ?_).symm)
      (s.d₀.trans ?_) (s.d₁.trans ?_)⟩
    · exact nerveMap_app_nerveEquiv_symm G d
    · refine .trans ?_ (congrArg ((nerveMap G).app _)
        (nerveHomotopy_component adj.counit _ rfl (c := d) rfl)).symm
      have h := congrArg Edge.edge (nerve.edgeMk_map_nerveMap G (adj.counit.app d))
      exact (h.trans (Edge.ofEq_edge _ _ _)).symm
    · exact (congrArg Edge.edge (nerve.edgeMk_id _)).trans (congrArg (fun y ↦ (Edge.id y).edge)
        (nerveMap_app_nerveEquiv_symm G d).symm)

lemma nerveCoreflection_right (adj : F ⊣ G) : adj.nerveCoreflection.right = nerveMap G :=
  (rfl)

lemma nerveCoreflection_counit_h (adj : F ⊣ G) :
    adj.nerveCoreflection.counit.h = adj.counit.nerveHomotopy.h :=
  (rfl)

lemma nerveCoreflection_triangle (adj : F ⊣ G) : adj.nerveCoreflection.triangle =
    ComposableArrows.nerveFamily (n := 2) (ComposableArrows.mk₂ (Functor.whiskerRight adj.unit F)
      (Functor.whiskerLeft F adj.counit)) :=
  (rfl)

lemma nerveCoreflection_unit_h (adj : F ⊣ G) :
    adj.nerveCoreflection.unit.h = adj.unit.nerveHomotopy.h :=
  (rfl)

lemma nerveCoreflection_unit_component_edge (adj : F ⊣ G) (c : C) :
    (adj.nerveCoreflection.unit.component (nerveEquiv.symm c)).edge =
      (nerve.edgeMk (adj.unit.app c)).edge :=
  nerveHomotopy_component adj.unit _ rfl rfl

/-- The coreflection of an adjunction `F ⊣ G` is constant on a functor `K` on whose image the unit
is an identity: here `K ⋙ F ⋙ G = K`, the unit is `𝟙` along this equality, and the counit is the
identity of `K ⋙ F`. -/
lemma isConstantOn_nerveCoreflection (adj : F ⊣ G) {A : Type u} [Category.{u} A] (K : A ⥤ C)
    (h : K ⋙ F ⋙ G = K) (hu : ∀ a, adj.unit.app (K.obj a) = eqToHom (Functor.congr_obj h a).symm)
    (hc : ∀ a, adj.counit.app (F.obj (K.obj a)) =
      eqToHom (congrArg F.obj (Functor.congr_obj h a))) :
    adj.nerveCoreflection.IsConstantOn (nerveMap K) where
  right := by
    rw [nerveCoreflection_right]
    exact congrArg nerveMap h
  unit := by
    rw [nerveCoreflection_unit_h, ← NatTrans.nerveHomotopy_whiskerLeft_h]
    exact nerveHomotopy_h_of_eq_eqToHom h.symm _ (by ext a; simp [hu, eqToHom_app])
  counit := by
    rw [nerveCoreflection_counit_h]
    have h' : (K ⋙ F) ⋙ G ⋙ F = K ⋙ F := congrArg (· ⋙ F) h
    exact ((NatTrans.nerveHomotopy_whiskerLeft_h (K ⋙ F) adj.counit).symm.trans
      (nerveHomotopy_h_of_eq_eqToHom h' _ (by ext a; simp [hc, eqToHom_app]))).trans
        (congrArg (fst _ _ ≫ nerveMap ·) h')
  triangle := by
    rw [nerveCoreflection_triangle, ComposableArrows.nerveMap_whiskerRight_nerveFamily]
    have h' : K ⋙ F ⋙ G ⋙ F = K ⋙ F := congrArg (· ⋙ F) h
    exact nerveFamily_of_eq_eqToHom _ h'.symm h' (by ext a; simp [hu, eqToHom_app, eqToHom_map])
      (by ext a; simp [hc, eqToHom_app])

end CategoryTheory.Adjunction
