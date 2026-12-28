/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Nerve.Cone
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.BicartesianSquare
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SquareInterchange

/-!
# Squares in the nerve of a category and diagrams on it

Let `D` be a category and `M : N(D) ⟶ C` a diagram in a simplicial set `C`. It induces a functor
from `D` to the homotopy category of `C` (`SSet.HomotopyCategory.ofNerveMap`). A commutative square
in `D` defines a square in `N(D)` (`CategoryTheory.nerve.exists_square_hasEdges`), and hence one in
`C`.

If a square in `D` depends functorially on an object of a category `A`, we show that the objects for
which `M` takes the square to a pullback square are closed under the limits in `A` that are
preserved at every vertex of the square (`CategoryTheory.nerve.isPullbackSquare_of_isLimitCone`).

## Main definitions and results

* `CategoryTheory.nerve.prodMap`: pairs of simplices in two nerves as simplices in the nerve of the
  product category.
* `CategoryTheory.nerve.isPullbackSquare_of_isLimitCone`: limits of pullback squares.
* `SSet.HomotopyCategory.ofNerveMap`: the functor to the homotopy category.
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace SSet

/-- The edges of the image of a square. -/
lemma square.HasEdges.map {X Y : SSet.{u}} {τ : Δ[1] ⊗ Δ[1] ⟶ X} {w x y v : X _⦋0⦌}
    {a : X.Edge w x} {b : X.Edge w y} {f : X.Edge x v} {g : X.Edge y v}
    (h : square.HasEdges τ a b f g) (F : X ⟶ Y) :
    square.HasEdges (τ ≫ F) (a.map F) (b.map F) (f.map F) (g.map F) where
  edgeFst_zero := by
    rw [Edge.map_edge, ← h.edgeFst_zero, square.edgeFst_edge, square.edgeFst_edge,
      ← yonedaEquiv_comp, Category.assoc]
  edgeSnd_zero := by
    rw [Edge.map_edge, ← h.edgeSnd_zero, square.edgeSnd_edge, square.edgeSnd_edge,
      ← yonedaEquiv_comp, Category.assoc]
  edgeSnd_one := by
    rw [Edge.map_edge, ← h.edgeSnd_one, square.edgeSnd_edge, square.edgeSnd_edge,
      ← yonedaEquiv_comp, Category.assoc]
  edgeFst_one := by
    rw [Edge.map_edge, ← h.edgeFst_one, square.edgeFst_edge, square.edgeFst_edge,
      ← yonedaEquiv_comp, Category.assoc]

namespace HomotopyCategory

variable {C : SSet.{max u v}} {D : Type u} [Category.{v} D]

/-- The functor from a category `D` to the homotopy category of a simplicial set `C` given by a map
from the nerve of `D` to `C`. -/
@[expose]
def ofNerveMap (M : nerve D ⟶ C) : D ⥤ C.HomotopyCategory where
  obj X := mk (M.app _ (nerveEquiv.symm X))
  map f := homMk ((nerve.edgeMk f).map M)
  map_id X := by
    rw [nerve.edgeMk_id]
    exact (congrArg homMk (Edge.map_id _ M)).trans (homMk_id _)
  map_comp f g := by
    obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
    exact (homMk_comp_homMk (s.map M)).symm

/-- The functor given by `M` sends a morphism to the class of the edge given by `M`. -/
lemma ofNerveMap_map (M : nerve D ⟶ C) {X Y : D} (f : X ⟶ Y) :
    (ofNerveMap M).map f = homMk ((nerve.edgeMk f).map M) := rfl

end HomotopyCategory

end SSet

namespace CategoryTheory.nerve

variable {A B D J : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} D] [Category.{v} J]

/-- A commutative square in a category defines a square in its nerve. -/
lemma exists_square_hasEdges {W X Y V : D} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ V} {g : Y ⟶ V}
    (h : a ≫ f = b ≫ g) : ∃ τ : (Δ[1] ⊗ Δ[1] : SSet.{max u v}) ⟶ nerve D,
      square.HasEdges τ (edgeMk a) (edgeMk b) (edgeMk f) (edgeMk g) := by
  obtain ⟨s⟩ := (nonempty_compStruct_iff a f (a ≫ f)).2 rfl
  obtain ⟨t⟩ := (nonempty_compStruct_iff b g (a ≫ f)).2 h.symm
  obtain ⟨τ, -, -, h₁, h₂, h₃, h₄⟩ := s.exists_square t
  exact ⟨τ, h₁, h₃, h₂, h₄⟩

/-- The edges of the image of a square under a functor. -/
lemma hasEdges_comp_nerveMap {τ : (Δ[1] ⊗ Δ[1] : SSet.{max u v}) ⟶ nerve B} {W X Y V : B}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ V} {g : Y ⟶ V}
    (h : square.HasEdges τ (edgeMk a) (edgeMk b) (edgeMk f) (edgeMk g)) (F : B ⥤ D) :
    square.HasEdges (τ ≫ nerveMap F) (edgeMk (F.map a)) (edgeMk (F.map b)) (edgeMk (F.map f))
      (edgeMk (F.map g)) := by
  have hF {X Y : B} (k : X ⟶ Y) :
      ((edgeMk k).map (nerveMap F)).edge = (edgeMk (F.map k)).edge :=
    (Edge.map_edge _ _).trans (nerveMap_app_mk₁ F k)
  have h' := h.map (nerveMap F)
  exact ⟨h'.edgeFst_zero.trans (hF a), h'.edgeSnd_zero.trans (hF b), h'.edgeSnd_one.trans (hF f),
    h'.edgeFst_one.trans (hF g)⟩

variable (A B) in
/-- A pair of simplices in the nerves of two categories as a simplex in the nerve of the product. -/
@[expose]
def prodMap : nerve B ⊗ nerve A ⟶ nerve (B × A) where
  app _ := ↾fun p ↦ Functor.prod' p.1 p.2

private lemma const_app_eq (b : B) {n : SimplexCategoryᵒᵖ} (x : (nerve A).obj n) :
    (const (nerveEquiv.symm b) : nerve A ⟶ nerve B).app n x =
      (Functor.const (Fin (n.unop.len + 1))).obj b :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ by
    refine Eq.trans ?_ (.trans (eqToHom_refl _ rfl).symm
      ((eqToHom_trans _ _).symm.trans (congrArg _ (Category.id_comp _).symm)))
    rfl

/-- Restricting `prodMap` to an object of the first category. -/
lemma lift_const_prodMap (b : B) :
    lift (const (nerveEquiv.symm b)) (𝟙 (nerve A)) ≫ prodMap A B = nerveMap (Prod.sectR b A) :=
  NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (Functor.prod' · x) (const_app_eq b x)

/-- Restricting `prodMap` to an object of the second category. -/
lemma lift_const_prodMap' (a : A) :
    lift (𝟙 (nerve B)) (const (nerveEquiv.symm a)) ≫ prodMap A B = nerveMap (Prod.sectL B a) :=
  NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (Functor.prod' x ·) (const_app_eq a x)

/-- **Limits of pullback squares.** Let `Φ : B × A ⥤ D` be a functor, let `S` be a square in the
nerve of `B` and `s` a cone in `A`. Suppose that `M` takes the image of `s` in `D` to a limit cone
for every object of `B`. If `M` takes the square `Φ(S, a)` to a pullback square for all objects `a`
of the diagram of `s`, then it does so for the cone point of `s`. -/
theorem isPullbackSquare_of_isLimitCone {C : SSet.{max u v}} [Quasicategory C] (Φ : B × A ⥤ D)
    (M : nerve D ⟶ C) (S : Δ[1] ⊗ Δ[1] ⟶ nerve B) {G : J ⥤ A} (s : Cone G)
    (h₁ : ∀ b : B, IsLimitCone ((slice.objEquiv (coneVertex s)).val ≫
      nerveMap (Prod.sectR b A ⋙ Φ) ≫ M))
    (h₂ : ∀ j, IsPullbackSquare (S ≫ nerveMap (Prod.sectL B (G.obj j) ⋙ Φ) ≫ M)) :
    IsPullbackSquare (S ≫ nerveMap (Prod.sectL B s.pt ⋙ Φ) ≫ M) := by
  let Θ := S ▷ nerve A ≫ prodMap A B ≫ nerveMap Φ ≫ M
  have hA (a : A) : lift (𝟙 _) (const (nerveEquiv.symm a)) ≫ Θ =
      S ≫ nerveMap (Prod.sectL B a ⋙ Φ) ≫ M := by
    rw [Functor.nerveMap_comp, ← lift_const_prodMap']
    have h : S ≫ (const (nerveEquiv.symm a) : nerve B ⟶ nerve A) = const (nerveEquiv.symm a) :=
      comp_const S _
    simp only [Θ, lift_whiskerRight_assoc, Category.id_comp, Category.assoc, comp_lift_assoc,
      Category.comp_id, h]
  rw [← hA, ← π_app_coneVertex]
  refine SSet.isPullbackSquare_of_isLimitCone Θ _ (fun x ↦ ?_) fun j ↦ ?_
  · obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective (S.app _ x)
    have h := h₁ b
    rw [Functor.nerveMap_comp, ← lift_const_prodMap, hb] at h
    simpa only [Θ, lift_whiskerRight_assoc, const_comp, Category.assoc] using h
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective j
    rw [nerveMap_app_nerveEquiv_symm, hA]
    exact h₂ j

end CategoryTheory.nerve
