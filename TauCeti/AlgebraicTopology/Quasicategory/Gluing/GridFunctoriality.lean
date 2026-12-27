/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.CartesianGrid
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Square

/-!
# Functoriality of simplicial sets of grids

A map `f : C ⟶ D` of simplicial sets which sends a class of squares `R` of `C` into a class `R'` of
`D` induces a map on the simplicial sets of grids, `squareNerve R ⟶ squareNerve R'`. Similarly it
induces a map `gridBase E₀ P ⟶ gridBase E₀' P'` if it is compatible with the classes of edges and
of vertices. Both are compatible with restriction to the diagonal.

We also describe the simplices of these simplicial sets as maps from nerves of partial orders: a
simplex of `gridBase E₀ P` is a map from the nerve of `{0, …, n}`, and a grid is a map from the
nerve of `{0, …, n} × {0, …, n}`.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  CategoryTheory.nerve

namespace TauCeti

variable {C D : SSet.{u}}

section Map

variable {R : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)} {R' : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D)}

/-- The map on simplicial sets of square grids induced by a map which preserves the classes of
squares. -/
noncomputable def squareNerveMap (f : C ⟶ D) (h : ∀ σ ∈ R, σ ≫ f ∈ R') :
    squareNerve R ⟶ squareNerve R' where
  app _ := TypeCat.ofHom fun φ ↦ ⟨φ.val ≫ f, fun a b ↦ by
    simpa only [Category.assoc] using h _ (φ.property a b)⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (Category.assoc _ _ _)

lemma diagonalSimplex_comp (f : C ⟶ D) {n : SimplexCategoryᵒᵖ}
    (φ : (SSet.stdSimplex.obj n.unop ⊗ SSet.stdSimplex.obj n.unop : SSet.{u}) ⟶ C) :
    diagonalSimplex (φ ≫ f) = f.app _ (diagonalSimplex φ) := by
  rw [diagonalSimplex, diagonalSimplex, ← Category.assoc, SSet.yonedaEquiv_comp]

/-- The induced maps on grids are compatible with restriction to the diagonal. -/
lemma squareNerveMap_comp_toBase (f : C ⟶ D) (h : ∀ σ ∈ R, σ ≫ f ∈ R') :
    squareNerveMap f h ≫ squareNerveToBase R' = squareNerveToBase R ≫ f :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ diagonalSimplex_comp f φ.val)

variable {E₀ : Set (C _⦋1⦌)} {P : C _⦋0⦌ → Prop} {E₀' : Set (D _⦋1⦌)} {P' : D _⦋0⦌ → Prop}

lemma range_ι_comp_le_gridBase (f : C ⟶ D) (hE : ∀ e ∈ E₀, f.app _ e ∈ E₀')
    (hP : ∀ x, P x → P' (f.app _ x)) :
    Subcomplex.range ((gridBase E₀ P).ι ≫ f) ≤ gridBase E₀' P' := by
  have h := (range_le_gridBase_iff (E₀ := E₀) (P := P) (gridBase E₀ P).ι).1
    (Subfunctor.range_ι _).le
  exact (range_le_gridBase_iff _).2 ⟨fun e ↦ hE _ (h.1 e), fun x ↦ hP _ (h.2 x)⟩

/-- The map induced on the simplices with edges and vertices in prescribed classes. -/
noncomputable def gridBaseMap (f : C ⟶ D) (hE : ∀ e ∈ E₀, f.app _ e ∈ E₀')
    (hP : ∀ x, P x → P' (f.app _ x)) : (gridBase E₀ P : SSet) ⟶ gridBase E₀' P' :=
  Subcomplex.lift ((gridBase E₀ P).ι ≫ f) (range_ι_comp_le_gridBase f hE hP)

end Map

section Nerve

variable {n : ℕ}

/-- A simplex given by a map from the nerve of `{0, …, n}` lies in `gridBase E₀ P` if and only if
its edges lie in `E₀` and its vertices satisfy `P`. -/
lemma yonedaEquiv_isoNerve_comp_mem_gridBase_iff {E₀ : Set (C _⦋1⦌)} {P : C _⦋0⦌ → Prop}
    (G : nerve (ULift.{u} (Fin (n + 1))) ⟶ C) :
    SSet.yonedaEquiv ((SSet.stdSimplex.isoNerve n).hom ≫ G) ∈ (gridBase E₀ P).obj (op ⦋n⦌) ↔
      (∀ w, P (G.app _ (vert w))) ∧
        ∀ ⦃w w' : ULift.{u} (Fin (n + 1))⦄ (h : w ≤ w'), G.app _ (leEdge h).edge ∈ E₀ := by
  rw [← Subcomplex.ofSimplex_le_iff, ← Subcomplex.range_eq_ofSimplex, Subcomplex.range_comp,
    Subcomplex.range_eq_top, Subcomplex.image_top, range_le_gridBase_iff, and_comm]
  refine and_congr ⟨fun h w ↦ h _, fun h y ↦ ?_⟩ ⟨fun h w w' hw ↦ h _, fun h e ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    exact h y
  · obtain ⟨h', e'⟩ := edge_eq_leEdge (Edge.mk' e) rfl rfl
    rw [show e = _ from e']
    exact h h'

/-- The squares of a grid, given by a map from the nerve of `{0, …, n} × {0, …, n}`. -/
lemma map_tensorHom_map_comp_isoNerve (a b : ⦋1⦌ ⟶ ⦋n⦌) :
    (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ (prodStdSimplex.isoNerve.{u} n n).hom =
      square (P := ULift.{u} (Fin (n + 1) × Fin (n + 1)))
        (d := ⟨(a.toOrderHom 0, b.toOrderHom 0)⟩) (a := ⟨(a.toOrderHom 1, b.toOrderHom 0)⟩)
        (b := ⟨(a.toOrderHom 0, b.toOrderHom 1)⟩) (c := ⟨(a.toOrderHom 1, b.toOrderHom 1)⟩)
        (ULift.up_le.2 ⟨a.toOrderHom.monotone (Fin.zero_le _), le_rfl⟩)
        (ULift.up_le.2 ⟨le_rfl, b.toOrderHom.monotone (Fin.zero_le _)⟩)
        (ULift.up_le.2 ⟨le_rfl, b.toOrderHom.monotone (Fin.zero_le _)⟩)
        (ULift.up_le.2 ⟨a.toOrderHom.monotone (Fin.zero_le _), le_rfl⟩) := by
  refine eq_square _ _ _ _ ?_ ?_ ?_ ?_ <;> rw [square.vertex_def] <;> rfl

/-- A grid given by a map from the nerve of `{0, …, n} × {0, …, n}` consists of pullback squares
with edges in `E₁` and `E₂` and vertices satisfying `P` if and only if its vertices satisfy `P`, its
edges in the two directions lie in `E₁` and `E₂`, and its squares are pullback squares. -/
lemma isoNerve_comp_mem_cartesianSquaresOn_iff {E₁ E₂ : Set (C _⦋1⦌)} {P : C _⦋0⦌ → Prop}
    (G : nerve (ULift.{u} (Fin (n + 1) × Fin (n + 1))) ⟶ C) :
    (∀ a b : ⦋1⦌ ⟶ ⦋n⦌, (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫
        (prodStdSimplex.isoNerve n n).hom ≫ G ∈ cartesianSquaresOn E₁ E₂ P) ↔
      (∀ w, P (G.app _ (vert w))) ∧
      (∀ ⦃w w' : ULift.{u} (Fin (n + 1) × Fin (n + 1))⦄ (h : w ≤ w'), w.down.2 = w'.down.2 →
        G.app _ (leEdge h).edge ∈ E₁) ∧
      (∀ ⦃w w' : ULift.{u} (Fin (n + 1) × Fin (n + 1))⦄ (h : w ≤ w'), w.down.1 = w'.down.1 →
        G.app _ (leEdge h).edge ∈ E₂) ∧
      ∀ ⦃t x y z : ULift.{u} (Fin (n + 1) × Fin (n + 1))⦄ (htx : t ≤ x) (hty : t ≤ y) (hxz : x ≤ z)
        (hyz : y ≤ z), t.down.2 = x.down.2 → t.down.1 = y.down.1 → x.down.1 = z.down.1 →
        y.down.2 = z.down.2 → IsPullbackSquare (square htx hty hxz hyz ≫ G) := by
  let e {i i' : Fin (n + 1)} (h : i ≤ i') : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe i i' h
  constructor
  · intro H
    replace H {i i' j j' : Fin (n + 1)} (hi : i ≤ i') (hj : j ≤ j') :
        square (P := ULift.{u} (Fin (n + 1) × Fin (n + 1))) (d := ⟨(i, j)⟩) (a := ⟨(i', j)⟩)
          (b := ⟨(i, j')⟩) (c := ⟨(i', j')⟩) (ULift.up_le.2 ⟨hi, le_rfl⟩)
          (ULift.up_le.2 ⟨le_rfl, hj⟩) (ULift.up_le.2 ⟨le_rfl, hj⟩) (ULift.up_le.2 ⟨hi, le_rfl⟩) ≫
            G ∈ cartesianSquaresOn E₁ E₂ P := by
      have := H (e hi) (e hj)
      rw [← Category.assoc, map_tensorHom_map_comp_isoNerve] at this
      exact this
    refine ⟨fun w ↦ ?_, ?_, ?_, ?_⟩
    · have := (mem_cartesianSquaresOn_iff.1 (H (le_refl w.down.1) (le_refl w.down.2))).2 0 0
      rw [square.vertex_comp] at this
      refine Set.mem_of_eq_of_mem (s := {v | P v}) (congrArg (G.app _) (nerveEquiv.injective ?_))
        this
      exact (Equiv.apply_symm_apply _ _).trans (nerveEquiv_vertex_square _ _ _ _ 0 0).symm
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h rfl
      have := (mem_cartesianSquaresOn_iff.1 (H h.1 (le_refl j))).1.1.1 0
      rwa [square.edgeFst_comp_edge, edgeFst_square_zero] at this
    · rintro ⟨i, j⟩ ⟨i', j'⟩ h rfl
      have := (mem_cartesianSquaresOn_iff.1 (H (le_refl i) h.2)).1.1.2 0
      rwa [square.edgeSnd_comp_edge, edgeSnd_square_zero] at this
    · rintro ⟨i, j⟩ ⟨i', _⟩ ⟨_, j'⟩ ⟨_, _⟩ htx hty hxz hyz rfl rfl rfl rfl
      exact (mem_cartesianSquaresOn_iff.1 (H htx.1 hty.2)).1.2
  · rintro ⟨hP, h₁, h₂, h⟩ a b
    rw [← Category.assoc, map_tensorHom_map_comp_isoNerve]
    refine mem_cartesianSquaresOn_iff.2
      ⟨⟨⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩,
      h _ _ _ _ rfl rfl rfl rfl⟩, fun i j ↦ ?_⟩
    · rw [square.edgeFst_comp_edge, edgeFst_square_zero]; exact h₁ _ rfl
    · rw [square.edgeFst_comp_edge, edgeFst_square_one]; exact h₁ _ rfl
    · rw [square.edgeSnd_comp_edge, edgeSnd_square_zero]; exact h₂ _ rfl
    · rw [square.edgeSnd_comp_edge, edgeSnd_square_one]; exact h₂ _ rfl
    · rw [square.vertex_comp]
      generalize square.vertex _ i j = v
      obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective v
      exact hP v

end Nerve

end TauCeti
