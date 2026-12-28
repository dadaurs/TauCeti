/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.Inverted
public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.Telescope
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.AddMarks
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.ProductFunctor

/-!
# Functors that invert the addition of marked maps

Let `Φ` be a functor from the category of simplicial sets with marked maps to a quasicategory, which
preserves cell attachments and inverts the ends of the cylinders and the morphism that marks the
degenerate edge of a point. Then the image of a morphism in the homotopy category does not depend on
the values at the labels, if the degenerate edges of the target are marked. We deduce a criterion
for `Φ` to invert a morphism whose underlying map of simplicial sets is an isomorphism, and which
adds marked maps.

## Main results

* `SSet.ShapeMarked.PreservesCellAttachments.nerveInverted_cylinderι`: the ends of all cylinders
  are inverted if those of the cylinders of cells are.
* `SSet.ShapeMarked.PreservesCellAttachments.nerveInverted_addMarksι`.
* `SSet.ShapeMarked.PreservesCellAttachments.nerveHoFunctor_map_eq_of_right_eq`.
* `SSet.ShapeMarked.PreservesCellAttachments.nerveInverted_of_isIso_right`.
-/

public section

open CategoryTheory Limits Simplicial Opposite CategoryTheory.nerve MonoidalCategory
  CartesianMonoidalCategory

universe w

attribute [local instance] uliftCategory

namespace SSet.ShapeMarked

variable {ι : Type w} {T : ι → SSet.{w}} {i₀ : ι} (e₀ : T i₀ ≅ Δ[1])

/-- The ends of the cylinders are natural. -/
@[expose, simps]
def cylinderιNat (v : Δ[1] _⦋0⦌) : 𝟭 (ShapeMarked T) ⟶ prodFunctor (single e₀.hom) where
  app A := cylinderι e₀ A v
  naturality A B f := hom_ext (by
    refine (CartesianMonoidalCategory.comp_lift _ _ _).trans ?_
    refine .trans ?_ (lift_whiskerRight _ _ _).symm
    exact congrArg₂ lift ((Category.comp_id _).trans (Category.id_comp _).symm)
      (comp_const _ _)) fun _ _ ↦ rfl

/-- The map that marks the degenerate edge of a point. -/
@[expose]
def pointMark (T : ι → SSet.{w}) (i₀ : ι) : T i₀ ⟶ (unmarked T Δ[0]).right :=
  const (stdSimplex.obj₀Equiv.symm 0)

variable {D : SSet.{w + 1}} [Quasicategory D] {Φ : nerve (ShapeMarked T) ⟶ D}

namespace PreservesCellAttachments

variable (hΦ : PreservesCellAttachments Φ)

include hΦ

/-- A functor that preserves cell attachments and directed colimits inverts the ends of all
cylinders if it inverts the ends of the cylinders of the cells. -/
theorem nerveInverted_cylinderι
    (hΦ' : ∀ {J : Type w} [Preorder J] [IsDirectedOrder J] [Nonempty J] {F : J ⥤ ShapeMarked T}
      {c : Cocone F}, IsColimit c → IsColimitCocone (smallCocone (WithTerminal.ofCocone c) ≫ Φ))
    (v : Δ[1] _⦋0⦌) (h : ∀ a, cells T a → nerveInverted Φ (cylinderι e₀ a v))
    (A : ShapeMarked T) : nerveInverted Φ (cylinderι e₀ A v) :=
  hΦ.nerveInverted_app_of_cells hΦ' (IsMono.prodMap _) (cylinderιNat e₀ v) h A

/-- A functor that preserves cell attachments inverts the addition of marked maps if they come from
objects where it does. -/
theorem nerveInverted_addMarksι (A : ShapeMarked T) (I : ι → Type w)
    (c : ∀ i, I i → (T i ⟶ A.right))
    (h : ∀ i (x : I i), ∃ (B : ShapeMarked T) (b : T i ⟶ B.right) (g : B ⟶ A),
      b ≫ g.right = c i x ∧ nerveInverted Φ (addMarkι b)) :
    nerveInverted Φ (A.addMarksι I c) := by
  choose B b g hg hb using h
  exact hΦ.nerveInverted_of_isPushout (isPushout_addMarks A I c (B := fun x ↦ B x.1 x.2)
    (fun x ↦ b x.1 x.2) (fun x ↦ g x.1 x.2) fun x ↦ hg x.1 x.2)
    (.sigmaMap _ fun x ↦ isMono_addMarkι _) (hΦ.nerveInverted_sigmaMap _ fun x ↦ hb x.1 x.2)

variable (hc : ∀ A v, nerveInverted Φ (cylinderι e₀ A v))
  (hp : nerveInverted Φ (addMarkι (pointMark T i₀)))

include hc hp

/-- The image of a morphism in the homotopy category does not depend on its values at the labels if
the degenerate edges of the target are marked. -/
theorem nerveHoFunctor_map_eq_of_right_eq {A B : ShapeMarked T} {f g : A ⟶ B}
    (h : f.right = g.right)
    (hB : ∀ x : A.right _⦋0⦌, ∃ m : B.Label i₀, B.marked m = const (f.right.app _ x)) :
    (nerveHoFunctor Φ).map f = (nerveHoFunctor Φ).map g := by
  let I (i : ι) : Type w := A.right _⦋0⦌ × (single e₀.hom).Label i
  let c (i : ι) (x : I i) : T i ⟶ A.right := const x.1
  have hj : nerveInverted Φ (A.addMarksι I c) := hΦ.nerveInverted_addMarksι A I c fun i x ↦ by
    obtain ⟨x, ⟨⟨hi⟩⟩⟩ := x
    subst hi
    exact ⟨_, pointMark T i, unmarkedDesc (const x), comp_const _ _, hp⟩
  let p : cylinder e₀ A ⟶ A.addMarks I c :=
    homMk (fst _ _) (fun i ↦ Sum.elim (fun m ↦ .inl m.1) .inr) fun i ↦ by
      rintro (m | m)
      · exact lift_fst _ _
      · exact lift_fst _ _
  have hιp (v) : cylinderι e₀ A v ≫ p = A.addMarksι I c :=
    hom_ext (lift_fst _ _) fun _ _ ↦ rfl
  have hp' : nerveInverted Φ p := MorphismProperty.of_precomp _ _ _
    (hc A (stdSimplex.obj₀Equiv.symm 0)) ((congrArg (fun a ↦ nerveInverted Φ a) (hιp _)).mpr hj)
  have hι (v) : (nerveHoFunctor Φ).map (cylinderι e₀ A v) =
      (nerveHoFunctor Φ).map (cylinderι e₀ A (stdSimplex.obj₀Equiv.symm 0)) := by
    have := (isIso_nerveHoFunctor_map_iff Φ _).2 hp'
    rw [← cancel_mono ((nerveHoFunctor Φ).map p), ← Functor.map_comp, ← Functor.map_comp, hιp, hιp]
  -- The homotopy between the two morphisms.
  choose m hm using hB
  have hfg (i) (l : A.Label i) : A.marked l ≫ f.right = B.marked (g.left.app ⟨i⟩ l) := by
    rw [h, marked_comp]
  let q : cylinder e₀ A ⟶ B :=
    homMk (fst _ _ ≫ f.right) (fun i ↦ Sum.elim
      (fun l ↦ open Classical in if l.2 = stdSimplex.obj₀Equiv.symm 0 then f.left.app ⟨i⟩ l.1
        else g.left.app ⟨i⟩ l.1)
      fun l ↦ (show i = i₀ from l.2.down.down) ▸ m l.1) fun i ↦ by
      rintro (⟨l, v⟩ | ⟨x, ⟨⟨hi⟩⟩⟩)
      · refine (lift_fst_assoc _ _ _).trans ?_
        dsimp only [Sum.elim_inl]
        split_ifs
        exacts [marked_comp f l, hfg i l]
      · subst hi
        exact (lift_fst_assoc _ _ _).trans ((const_comp _ _).trans (hm x).symm)
  have h₀ : cylinderι e₀ A (stdSimplex.obj₀Equiv.symm 0) ≫ q = f :=
    hom_ext (lift_fst_assoc _ _ _ |>.trans (Category.id_comp _)) fun _ _ ↦ ite_eq_left rfl
  have h₁ : cylinderι e₀ A (stdSimplex.obj₀Equiv.symm 1) ≫ q = g :=
    hom_ext (lift_fst_assoc _ _ _ |>.trans ((Category.id_comp _).trans h)) fun _ _ ↦
      ite_eq_right fun h ↦ by simpa using stdSimplex.obj₀Equiv.symm.injective h
  rw [← h₀, ← h₁, Functor.map_comp, Functor.map_comp, hι (stdSimplex.obj₀Equiv.symm 1)]

/-- **Adding all marked maps.** Let `u : A ⟶ B` be a morphism whose underlying map of simplicial
sets is an isomorphism, such that the degenerate edges of `B` are marked. If the marked maps of `B`
come from objects over `A` where `Φ` inverts the addition of a marked map, then `Φ` inverts
`u`. -/
theorem nerveInverted_of_isIso_right {A B : ShapeMarked T} (u : A ⟶ B) [IsIso u.right]
    (hB : ∀ x : B.right _⦋0⦌, ∃ m : B.Label i₀, B.marked m = const x)
    (hu : ∀ i (m : B.Label i), ∃ (C : ShapeMarked T) (b : T i ⟶ C.right) (g : C ⟶ A),
      b ≫ g.right ≫ u.right = B.marked m ∧ nerveInverted Φ (addMarkι b)) :
    nerveInverted Φ u := by
  let v : B.right ⟶ A.right := inv u.right
  have hv : v ≫ u.right = 𝟙 _ := IsIso.inv_hom_id _
  have hv' : u.right ≫ v = 𝟙 _ := IsIso.hom_inv_id _
  let c (i : ι) (m : B.Label i) : T i ⟶ A.right := B.marked m ≫ v
  let A' := A.addMarks B.Label c
  have hj : nerveInverted Φ (A.addMarksι B.Label c) :=
    hΦ.nerveInverted_addMarksι A _ c fun i m ↦ by
      obtain ⟨C, b, g, hg, hb⟩ := hu i m
      refine ⟨C, b, g, ?_, hb⟩
      rw [← cancel_mono u.right, Category.assoc, hg]
      exact ((Category.assoc _ _ _).trans ((congrArg (B.marked m ≫ ·) hv).trans
        (Category.comp_id _))).symm
  let r : A' ⟶ B := addMarksDesc u (fun _ m ↦ m) fun i m ↦
    (Category.assoc _ _ _).trans ((congrArg (B.marked m ≫ ·) hv).trans
      (Category.comp_id _))
  let s : B ⟶ A' := homMk v (fun _ ↦ .inr) fun _ _ ↦ rfl
  have hsr : s ≫ r = 𝟙 B := hom_ext hv fun _ _ ↦ rfl
  have hrs : (nerveHoFunctor Φ).map (r ≫ s) = 𝟙 _ := by
    refine (hΦ.nerveHoFunctor_map_eq_of_right_eq e₀ hc hp (g := 𝟙 _) hv'
      fun x ↦ ?_).trans (CategoryTheory.Functor.map_id _ _)
    obtain ⟨m, hm⟩ := hB (u.right.app _ x)
    refine ⟨.inr m, ?_⟩
    refine (congrArg (· ≫ v) hm).trans ((const_comp _ _).trans (congrArg const ?_))
    rfl
  have hr : nerveInverted Φ r := by
    rw [← isIso_nerveHoFunctor_map_iff]
    exact ⟨(nerveHoFunctor Φ).map s, by rw [← Functor.map_comp, hrs],
      by rw [← Functor.map_comp, hsr, CategoryTheory.Functor.map_id]⟩
  have hu' : A.addMarksι B.Label c ≫ r = u := addMarksι_desc _ _ _
  exact hu' ▸ MorphismProperty.comp_mem _ _ _ hj hr

end PreservesCellAttachments

end SSet.ShapeMarked
