/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.CartesianTransformation
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Square
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.ExactDiagram

/-!
# Diagrams on products of partial orders

Let `f : A × W → B` be a monotone map of partial orders, and `F` a diagram on `B` in a simplicial
set `C`. It gives a family `sliceDiagram f F` of diagrams on `A` indexed by the nerve of `W`. We
compute the values of this family on vertices and edges, and its squares, in terms of `F`.

If `f` is an isomorphism, every such family comes from a unique diagram on `B`
(`SSet.sliceDiagramEquiv`).
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed
  CategoryTheory.nerve

namespace SSet

variable {A W B : Type u} [PartialOrder A] [PartialOrder W] [PartialOrder B] {C : SSet.{u}}

/-- The map from a product of nerves of partial orders to the nerve of a partial order given by a
monotone map of two variables. -/
def pairing (f : A × W →o B) : (nerve A ⊗ nerve W : SSet.{u}) ⟶ nerve B :=
  homOfVertex (fun x ↦ f (nerveEquiv x.1, nerveEquiv x.2)) fun _ _ e ↦
    f.monotone ⟨le_of_edge (fst (nerve A) (nerve W)) e, le_of_edge (snd (nerve A) (nerve W)) e⟩

lemma nerveEquiv_pairing_app (f : A × W →o B) (x : (nerve A ⊗ nerve W : SSet.{u}) _⦋0⦌) :
    nerveEquiv ((pairing f).app _ x) = f (nerveEquiv x.1, nerveEquiv x.2) :=
  nerveEquiv_homOfVertex_app _ _ x

lemma nerveEquiv_const_vert_app {X : SSet.{u}} (a : A) (x : X _⦋0⦌) :
    nerveEquiv ((const (vert a) : X ⟶ nerve A).app _ x) = a :=
  (congrArg nerveEquiv (const_app_zero_apply (vert a) x)).trans (Equiv.apply_symm_apply _ _)

/-- The family of diagrams on `A` indexed by `W` given by a diagram on `B` and a monotone map
`A × W → B`. -/
noncomputable def sliceDiagram (f : A × W →o B) (F : nerve B ⟶ C) :
    nerve W ⟶ (ihom (nerve A)).obj C :=
  curry (pairing f ≫ F)

section

variable (f : A × W →o B) (F : nerve B ⟶ C)

lemma monotone_mk_right (w : W) : Monotone fun a : A ↦ f (a, w) :=
  fun _ _ h ↦ f.monotone ⟨h, le_rfl⟩

/-- The members of the family are the restrictions of the diagram. -/
lemma ihomObj₀Equiv_sliceDiagram_app (w : W) :
    ihomObj₀Equiv _ C ((sliceDiagram f F).app _ (vert w)) =
      nerveMap (monotone_mk_right f w).functor ≫ F := by
  rw [ihomObj₀Equiv_app, sliceDiagram, uncurry_curry, ← Category.assoc]
  refine congrArg (· ≫ F) (hom_ext_of_preorder fun x ↦ ?_)
  refine (nerveEquiv_pairing_app f _).trans ?_
  refine congrArg (fun w ↦ f (nerveEquiv x, w)) ?_
  exact nerveEquiv_const_vert_app w x

/-- The values of the members of the family on edges. -/
lemma ihomObj₀Equiv_sliceDiagram_app_leEdge (w : W) {a a' : A} (h : a ≤ a') :
    (ihomObj₀Equiv _ C ((sliceDiagram f F).app _ (vert w))).app _ (leEdge h).edge =
      F.app _ (leEdge (f.monotone (⟨h, le_rfl⟩ : (a, w) ≤ (a', w)))).edge := by
  rw [ihomObj₀Equiv_sliceDiagram_app]
  exact congrArg (F.app _) (edge_eq_of_eq
    ((leEdge h).map (nerveMap (monotone_mk_right f w).functor)) _ rfl rfl)

/-- The squares of the members of the family. -/
lemma square_comp_ihomObj₀Equiv_sliceDiagram (w : W) {a b c d : A} (hda : d ≤ a) (hdb : d ≤ b)
    (hac : a ≤ c) (hbc : b ≤ c) :
    square hda hdb hac hbc ≫ ihomObj₀Equiv _ C ((sliceDiagram f F).app _ (vert w)) =
      square (f.monotone (⟨hda, le_rfl⟩ : (d, w) ≤ (a, w)))
        (f.monotone (⟨hdb, le_rfl⟩ : (d, w) ≤ (b, w)))
        (f.monotone (⟨hac, le_rfl⟩ : (a, w) ≤ (c, w)))
        (f.monotone (⟨hbc, le_rfl⟩ : (b, w) ≤ (c, w))) ≫ F := by
  rw [ihomObj₀Equiv_sliceDiagram_app, ← Category.assoc,
    square_comp_nerveMap (monotone_mk_right f w)]

/-- The components of the transformations of the family. -/
lemma evalAt_sliceDiagram_app {w w' : W} (h : w ≤ w') (a : A) :
    (evalAt (vert a) C).app _ ((sliceDiagram f F).app _ (leEdge h).edge) =
      F.app _ (leEdge (f.monotone (⟨le_rfl, h⟩ : (a, w) ≤ (a, w')))).edge := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, sliceDiagram, curry_evalAt,
    ← Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine congrArg (F.app _) (edge_eq_of_eq
    ((leEdge h).map (lift (const (vert a)) (𝟙 (nerve W)) ≫ pairing f)) _ ?_ ?_) <;>
    refine nerveEquiv.injective ((nerveEquiv_pairing_app f _).trans
      ((congrArg₂ (fun a w ↦ f (a, w)) ?_ (Equiv.apply_symm_apply _ _)).trans
        (Equiv.apply_symm_apply _ _).symm))
  exacts [nerveEquiv_const_vert_app a (vert w), nerveEquiv_const_vert_app a (vert w')]

lemma nerveEquiv_vertex_tensorHom {a a' : A} (h : a ≤ a') {w w' : W} (h' : w ≤ w') (i j : Fin 2) :
    nerveEquiv (square.vertex
      ((yonedaEquiv.symm (leEdge h).edge ⊗ₘ yonedaEquiv.symm (leEdge h').edge) ≫ pairing f) i j) =
      f (![a, a'] i, ![w, w'] j) := by
  have hv : square.vertex (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) i j =
      (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) := by
    rw [square.vertex_def, Category.comp_id]
    fin_cases i <;> fin_cases j <;>
      exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
  have key {P : Type u} [PartialOrder P] {p p' : P} (h : p ≤ p') (i : Fin 2) :
      nerveEquiv ((yonedaEquiv.symm (leEdge h).edge).app _ (stdSimplex.obj₀Equiv.symm i)) =
        ![p, p'] i := by
    refine (congrArg nerveEquiv (a₂ := vert (![p, p'] i)) ?_).trans (Equiv.apply_symm_apply _ _)
    fin_cases i
    · exact Edge.yonedaEquiv_symm_edge_app_zero (leEdge h)
    · exact Edge.yonedaEquiv_symm_edge_app_one (leEdge h)
  rw [square.vertex_comp, nerveEquiv_pairing_app, ← Category.id_comp (_ ⊗ₘ _),
    square.vertex_comp, hv]
  exact congrArg₂ (fun a w ↦ f (a, w)) (key h i) (key h' j)

/-- The naturality squares of the transformations of the family. -/
lemma naturalitySquare_sliceDiagram_app {a a' : A} (h : a ≤ a') {w w' : W} (h' : w ≤ w') :
    naturalitySquare (leEdge h).edge ((sliceDiagram f F).app _ (leEdge h').edge) =
      square (f.monotone (⟨h, le_rfl⟩ : (a, w) ≤ (a', w)))
        (f.monotone (⟨le_rfl, h'⟩ : (a, w) ≤ (a, w')))
        (f.monotone (⟨le_rfl, h'⟩ : (a', w) ≤ (a', w')))
        (f.monotone (⟨h, le_rfl⟩ : (a, w') ≤ (a', w'))) ≫ F := by
  have e : naturalitySquare (leEdge h).edge ((sliceDiagram f F).app _ (leEdge h').edge) =
      ((yonedaEquiv.symm (leEdge h).edge ⊗ₘ yonedaEquiv.symm (leEdge h').edge) ≫ pairing f) ≫
        F := by
    rw [naturalitySquare, ← yonedaEquiv_symm_comp, Category.assoc, ← uncurry_curry (pairing f ≫ F),
      uncurry_eq, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [sliceDiagram]
  rw [e]
  refine congrArg (· ≫ F) (eq_square _ _ _ _ ?_ ?_ ?_ ?_)
  exacts [nerveEquiv_vertex_tensorHom f h h' 0 0, nerveEquiv_vertex_tensorHom f h h' 1 0,
    nerveEquiv_vertex_tensorHom f h h' 0 1, nerveEquiv_vertex_tensorHom f h h' 1 1]

/-- The squares of the family. -/
lemma square_comp_sliceDiagram_evalAt {t x y z : W} (htx : t ≤ x) (hty : t ≤ y) (hxz : x ≤ z)
    (hyz : y ≤ z) (a : A) :
    square htx hty hxz hyz ≫ sliceDiagram f F ≫ evalAt (vert a) C =
      square (f.monotone (⟨le_rfl, htx⟩ : (a, t) ≤ (a, x)))
        (f.monotone (⟨le_rfl, hty⟩ : (a, t) ≤ (a, y)))
        (f.monotone (⟨le_rfl, hxz⟩ : (a, x) ≤ (a, z)))
        (f.monotone (⟨le_rfl, hyz⟩ : (a, y) ≤ (a, z))) ≫ F := by
  rw [sliceDiagram, curry_evalAt, ← Category.assoc, ← Category.assoc]
  have h (i j : Fin 2) : nerveEquiv (square.vertex ((square htx hty hxz hyz ≫
      lift (const (vert a)) (𝟙 _)) ≫ pairing f) i j) = f (a, ![![t, y], ![x, z]] i j) := by
    rw [square.vertex_comp, square.vertex_comp, nerveEquiv_pairing_app]
    refine congrArg₂ (fun a w ↦ f (a, w)) ?_ (nerveEquiv_vertex_square _ _ _ _ i j)
    exact nerveEquiv_const_vert_app a (square.vertex (square htx hty hxz hyz) i j)
  exact congrArg (· ≫ F) (eq_square _ _ _ _ (h 0 0) (h 1 0) (h 0 1) (h 1 1))

/-- Families of diagrams are natural in the partial orders. -/
lemma sliceDiagram_nerveMap {A' W' B' : Type u} [PartialOrder A'] [PartialOrder W']
    [PartialOrder B'] (f : A × W →o B) (f' : A' × W' →o B') {a : A → A'} {w : W → W'} {b : B → B'}
    (ha : Monotone a) (hw : Monotone w) (hb : Monotone b)
    (h : ∀ x y, b (f (x, y)) = f' (a x, w y)) (F : nerve B' ⟶ C) :
    sliceDiagram f (nerveMap hb.functor ≫ F) =
      nerveMap hw.functor ≫ sliceDiagram f' F ≫ (pre (nerveMap ha.functor)).app C := by
  have e : pairing f ≫ nerveMap hb.functor =
      nerveMap ha.functor ▷ _ ≫ _ ◁ nerveMap hw.functor ≫ pairing f' := by
    refine hom_ext_of_preorder fun x ↦ ?_
    refine Eq.trans ?_ (nerveEquiv_pairing_app f' _).symm
    exact (congrArg b (nerveEquiv_pairing_app f x)).trans (h _ _)
  rw [sliceDiagram, sliceDiagram, curry_pre_app, ← curry_natural_left, ← Category.assoc, e,
    whisker_exchange_assoc]
  simp only [Category.assoc]

end

/-- The product of the nerves of two partial orders is the nerve of any partial order isomorphic to
their product. -/
def pairingIso (e : A × W ≃o B) : (nerve A ⊗ nerve W : SSet.{u}) ≅ nerve B where
  hom := pairing (OrderHom.ofClass e)
  inv := lift (nerveMap (show Monotone fun b ↦ (e.symm b).1 from
      fun _ _ h ↦ (e.symm.monotone h).1).functor)
    (nerveMap (show Monotone fun b ↦ (e.symm b).2 from fun _ _ h ↦ (e.symm.monotone h).2).functor)
  hom_inv_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ (hom_ext_of_preorder fun x ↦ ?_)
      (hom_ext_of_preorder fun x ↦ ?_)
    · exact congrArg Prod.fst ((congrArg e.symm
        (nerveEquiv_pairing_app (OrderHom.ofClass e) x)).trans
        (e.symm_apply_apply _))
    · exact congrArg Prod.snd ((congrArg e.symm
        (nerveEquiv_pairing_app (OrderHom.ofClass e) x)).trans
        (e.symm_apply_apply _))
  inv_hom_id := hom_ext_of_preorder fun x ↦
    (nerveEquiv_pairing_app (OrderHom.ofClass e) _).trans (e.apply_symm_apply (nerveEquiv x))

/-- Diagrams on a product of two partial orders are families of diagrams on the first one indexed by
the second one. -/
noncomputable def sliceDiagramEquiv (e : A × W ≃o B) :
    (nerve B ⟶ C) ≃ (nerve W ⟶ (ihom (nerve A)).obj C) :=
  (pairingIso e).symm.homFromEquiv.trans ((ihom.adjunction (nerve A)).homEquiv _ _)

lemma sliceDiagramEquiv_apply (e : A × W ≃o B) (F : nerve B ⟶ C) :
    sliceDiagramEquiv e F = sliceDiagram (OrderHom.ofClass e) F := rfl

end SSet
