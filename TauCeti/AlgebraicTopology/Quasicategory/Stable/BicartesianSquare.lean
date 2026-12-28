/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PullbackOverTerminal
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic

/-!
# Bicartesian squares in the homotopy category of a stable quasicategory

Let `C` be a stable quasicategory. A commutative square in the homotopy category of `C` is
*bicartesian* if it is isomorphic to the image of a pullback square of `C`, or equivalently of a
pushout square of `C` (`SSet.HomotopyCategory.IsBicartesian`). Such a square is in general neither a
pullback square nor a pushout square of the homotopy category: morphisms into its first corner exist
(`IsBicartesian.exists_lift`), and so do morphisms out of its last corner
(`IsBicartesian.exists_desc`), but they need not be unique. They are unique if the opposite corner
is a zero object (`IsBicartesian.hom_ext`, `IsBicartesian.hom_ext'`).

The point of the definition is that these squares can be handled inside the homotopy category. They
are invariant under isomorphism, every cospan and every span can be completed to a bicartesian
square (`IsBicartesian.exists_of_cospan`, `IsBicartesian.exists_of_span`), and they can be pasted
(`IsBicartesian.paste_horiz`).

A square of `C` need not be bicartesian just because its image in the homotopy category is. The
comparison of an arbitrary square of `C` with the pullback of its cospan is
`SSet.HomotopyCategory.exists_isBicartesian_isPullbackSquare_iff`.

## References

* J. Lurie, *Higher Algebra*, §1.1.2.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory

namespace SSet

variable {C : SSet.{u}}

/-- A square of a simplicial set with the four given edges: `a` from `(0, 0)` to `(1, 0)`, `b` from
`(0, 0)` to `(0, 1)`, `f` from `(1, 0)` to `(1, 1)` and `g` from `(0, 1)` to `(1, 1)`. -/
structure square.HasEdges (τ : Δ[1] ⊗ Δ[1] ⟶ C) {w x y v : C _⦋0⦌} (a : C.Edge w x)
    (b : C.Edge w y) (f : C.Edge x v) (g : C.Edge y v) : Prop where
  edgeFst_zero : (square.edgeFst τ 0).edge = a.edge
  edgeSnd_zero : (square.edgeSnd τ 0).edge = b.edge
  edgeSnd_one : (square.edgeSnd τ 1).edge = f.edge
  edgeFst_one : (square.edgeFst τ 1).edge = g.edge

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

/-- A square in the homotopy category of `C` is *bicartesian* if it is isomorphic to the image of a
pullback square of `C`. We use this notion for stable quasicategories, where pullback squares and
pushout squares agree. The square is
```
W --a--> X
|b       |f
v        v
Y --g--> V
```
-/
def IsBicartesian {W X Y V : C.HomotopyCategory} (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ V)
    (g : Y ⟶ V) : Prop :=
  ∃ (w x y v : C _⦋0⦌) (a' : C.Edge w x) (b' : C.Edge w y) (f' : C.Edge x v) (g' : C.Edge y v)
    (τ : Δ[1] ⊗ Δ[1] ⟶ C) (iw : mk w ≅ W) (ix : mk x ≅ X) (iy : mk y ≅ Y) (iv : mk v ≅ V),
    IsPullbackSquare τ ∧ square.HasEdges τ a' b' f' g' ∧ homMk a' ≫ ix.hom = iw.hom ≫ a ∧
      homMk b' ≫ iy.hom = iw.hom ≫ b ∧ homMk f' ≫ iv.hom = ix.hom ≫ f ∧
        homMk g' ≫ iv.hom = iy.hom ≫ g

lemma _root_.SSet.IsPullbackSquare.isBicartesian {τ : Δ[1] ⊗ Δ[1] ⟶ C} (hτ : IsPullbackSquare τ)
    {w x y v : C _⦋0⦌} {a : C.Edge w x} {b : C.Edge w y} {f : C.Edge x v} {g : C.Edge y v}
    (h : square.HasEdges τ a b f g) :
    IsBicartesian (homMk a) (homMk b) (homMk f) (homMk g) :=
  ⟨w, x, y, v, a, b, f, g, τ, Iso.refl _, Iso.refl _, Iso.refl _, Iso.refl _, hτ, h, by simp,
    by simp, by simp, by simp⟩

namespace IsBicartesian

variable {W X Y V W' X' Y' V' Z : C.HomotopyCategory} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ V}
  {g : Y ⟶ V}

/-- Bicartesian squares commute. -/
lemma w (h : IsBicartesian a b f g) : a ≫ f = b ≫ g := by
  obtain ⟨w, x, y, v, a', b', f', g', τ, iw, ix, iy, iv, -, e, ha, hb, hf, hg⟩ := h
  have := square.homMk_comp_homMk_eq_of_edge_eq τ e.edgeFst_zero e.edgeSnd_one e.edgeSnd_zero
    e.edgeFst_one
  rw [← cancel_epi iw.hom, ← reassoc_of% ha, ← reassoc_of% hb, ← hf, ← hg, reassoc_of% this]

/-- Bicartesian squares are invariant under isomorphism. -/
lemma of_iso (h : IsBicartesian a b f g) (iw : W ≅ W') (ix : X ≅ X') (iy : Y ≅ Y') (iv : V ≅ V')
    {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ V'} {g' : Y' ⟶ V'} (ha : a ≫ ix.hom = iw.hom ≫ a')
    (hb : b ≫ iy.hom = iw.hom ≫ b') (hf : f ≫ iv.hom = ix.hom ≫ f')
    (hg : g ≫ iv.hom = iy.hom ≫ g') : IsBicartesian a' b' f' g' := by
  obtain ⟨w, x, y, v, a₁, b₁, f₁, g₁, τ, jw, jx, jy, jv, hτ, e, ha₁, hb₁, hf₁, hg₁⟩ := h
  exact ⟨w, x, y, v, a₁, b₁, f₁, g₁, τ, jw ≪≫ iw, jx ≪≫ ix, jy ≪≫ iy, jv ≪≫ iv, hτ, e,
    by simp [reassoc_of% ha₁, ha], by simp [reassoc_of% hb₁, hb], by simp [reassoc_of% hf₁, hf],
    by simp [reassoc_of% hg₁, hg]⟩

/-- A map which preserves pullback squares preserves bicartesian squares. -/
lemma map {D : SSet.{u}} {F : C ⟶ D}
    (hF : ∀ τ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare τ → IsPullbackSquare (τ ≫ F))
    (h : IsBicartesian a b f g) : IsBicartesian ((mapHomotopyCategory F).map a)
      ((mapHomotopyCategory F).map b) ((mapHomotopyCategory F).map f)
        ((mapHomotopyCategory F).map g) := by
  obtain ⟨w, x, y, v, a', b', f', g', τ, iw, ix, iy, iv, hτ, e, ha, hb, hf, hg⟩ := h
  refine ⟨_, _, _, _, a'.map F, b'.map F, f'.map F, g'.map F, τ ≫ F,
    (mapHomotopyCategory F).mapIso iw, (mapHomotopyCategory F).mapIso ix,
    (mapHomotopyCategory F).mapIso iy, (mapHomotopyCategory F).mapIso iv, hF τ hτ, e.map F, ?_⟩
  have key {p q : C _⦋0⦌} {P R : C.HomotopyCategory} {i : mk p ≅ P} {j : mk q ≅ R}
      {t : C.Edge p q} {t' : P ⟶ R} (h : homMk t ≫ j.hom = i.hom ≫ t') :
      homMk (t.map F) ≫ ((mapHomotopyCategory F).mapIso j).hom =
        ((mapHomotopyCategory F).mapIso i).hom ≫ (mapHomotopyCategory F).map t' := by
    rw [← mapHomotopyCategory_map_homMk]
    exact ((mapHomotopyCategory F).map_comp _ _).symm.trans
      ((congrArg (mapHomotopyCategory F).map h).trans ((mapHomotopyCategory F).map_comp _ _))
  exact ⟨key ha, key hb, key hf, key hg⟩

/-- The transpose of a bicartesian square is bicartesian. -/
lemma flip (h : IsBicartesian a b f g) : IsBicartesian b a g f := by
  obtain ⟨w, x, y, v, a', b', f', g', τ, iw, ix, iy, iv, hτ, e, ha, hb, hf, hg⟩ := h
  exact ⟨w, y, x, v, b', a', g', f', (β_ _ _).hom ≫ τ, iw, iy, ix, iv,
    (square.isPullbackSquare_flip_iff τ).2 hτ, ⟨by simp [e.edgeSnd_zero], by simp [e.edgeFst_zero],
      by simp [e.edgeFst_one], by simp [e.edgeSnd_one]⟩, hb, ha, hg, hf⟩

end IsBicartesian

variable [C.Quasicategory]

/-- Two pairs of edges with equal composites in the homotopy category are the edges of a square. -/
lemma exists_square_hasEdges {w x y v : C _⦋0⦌} {a : C.Edge w x} {b : C.Edge w y} {f : C.Edge x v}
    {g : C.Edge y v} (h : homMk a ≫ homMk f = homMk b ≫ homMk g) :
    ∃ τ, square.HasEdges τ a b f g := by
  obtain ⟨d, ⟨s⟩⟩ := a.exists_compStruct f
  obtain ⟨t⟩ := (homMk_comp_homMk_eq_iff b g d).1 (h.symm.trans (homMk_comp_homMk s))
  obtain ⟨τ, -, -, h₁, h₂, h₃, h₄⟩ := s.exists_square t
  exact ⟨τ, h₁, h₃, h₂, h₄⟩

/-- A vertex of a stable quasicategory is a zero vertex if and only if it is a zero object of the
homotopy category. -/
lemma isZeroVertex_iff_isZero_mk [C.IsStable] {x : C _⦋0⦌} : C.IsZeroVertex x ↔ IsZero (mk x) := by
  refine ⟨IsZeroVertex.isZero_mk, fun h ↦ ?_⟩
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 ⟨h.iso (IsStable.isZeroVertex_zeroVertex C).isZero_mk⟩
  exact (isZeroVertex_iff_of_isEquivalence e he).2 (IsStable.isZeroVertex_zeroVertex C)

/-- Rows can be pasted strictly. -/
private lemma exists_paste {w x x' y v v' : C _⦋0⦌} {a : C.Edge w x} {b : C.Edge w y}
    {f : C.Edge x v} {g : C.Edge y v} {a' : C.Edge x x'} {f' : C.Edge x' v'} {g' : C.Edge v v'}
    {σ τ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ) (hτ : IsPullbackSquare τ)
    (eσ : square.HasEdges σ a b f g) (eτ : square.HasEdges τ a' f f' g') :
    ∃ (ρ : Δ[1] ⊗ Δ[1] ⟶ C) (c : C.Edge w x') (d : C.Edge y v'), IsPullbackSquare ρ ∧
      square.HasEdges ρ c b f' d ∧ homMk c = homMk a ≫ homMk a' ∧
        homMk d = homMk g ≫ homMk g' := by
  obtain ⟨p, hp₂, hp₀⟩ := rectangle.exists_of_squares σ τ
    ((square.δ_rev_tensorHom_id_comp_eq_iff σ τ 1 0).2 (eσ.edgeSnd_one.trans eτ.edgeSnd_zero.symm))
  have hv (j : Fin 2) : square.vertex (rectangle.face 1 ≫ p) 0 j = square.vertex σ 0 j := by
    rw [rectangle.vertex_face_one_zero, hp₂]
  have hv' (j : Fin 2) : square.vertex (rectangle.face 1 ≫ p) 1 j = square.vertex τ 1 j := by
    rw [rectangle.vertex_face_one_one, hp₀]
  let c : C.Edge w x' := (square.edgeFst (rectangle.face 1 ≫ p) 0).ofEq
    (by rw [hv, ← (square.edgeFst σ 0).src_eq, eσ.edgeFst_zero, a.src_eq])
    (by rw [hv', ← (square.edgeFst τ 0).tgt_eq, eτ.edgeFst_zero, a'.tgt_eq])
  let d : C.Edge y v' := (square.edgeFst (rectangle.face 1 ≫ p) 1).ofEq
    (by rw [hv, ← (square.edgeFst σ 1).src_eq, eσ.edgeFst_one, g.src_eq])
    (by rw [hv', ← (square.edgeFst τ 1).tgt_eq, eτ.edgeFst_one, g'.tgt_eq])
  refine ⟨rectangle.face 1 ≫ p, c, d,
    (rectangle.isPullbackSquare_paste_horiz_iff p (hp₀ ▸ hτ)).1 (hp₂ ▸ hσ), ⟨rfl, ?_, ?_, rfl⟩,
    (homMk_comp_homMk (rectangle.compStruct p 0 (f := a) (g := a') (h := c)
      (by rw [hp₂, eσ.edgeFst_zero])
      (by rw [hp₀, eτ.edgeFst_zero]) rfl)).symm,
    (homMk_comp_homMk (rectangle.compStruct p 1 (f := g) (g := g') (h := d)
      (by rw [hp₂, eσ.edgeFst_one])
      (by rw [hp₀, eτ.edgeFst_one]) rfl)).symm⟩
  · rw [rectangle.edgeSnd_face_one_zero_edge, hp₂, eσ.edgeSnd_zero]
  · rw [rectangle.edgeSnd_face_one_one_edge, hp₀, eτ.edgeSnd_one]

namespace IsBicartesian

variable {W X Y V W' X' Y' V' Z : C.HomotopyCategory} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ V}
  {g : Y ⟶ V}

/-- A commutative square whose two horizontal morphisms are isomorphisms is bicartesian. -/
lemma of_isIso (h : a ≫ f = b ≫ g) [IsIso a] [IsIso g] : IsBicartesian a b f g := by
  induction W with | mk w => ?_
  induction X with | mk x => ?_
  induction Y with | mk y => ?_
  induction V with | mk v => ?_
  obtain ⟨a, rfl⟩ := homMk_surjective a
  obtain ⟨b, rfl⟩ := homMk_surjective b
  obtain ⟨f, rfl⟩ := homMk_surjective f
  obtain ⟨g, rfl⟩ := homMk_surjective g
  obtain ⟨τ, e⟩ := exists_square_hasEdges h
  refine IsPullbackSquare.isBicartesian ((square.isPullbackSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq e.edgeFst_one).2 ?_)).2
      ((Edge.isEquivalence_iff_of_edge_eq e.edgeFst_zero).2 ?_)) e
  · exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk g).2 inferInstance
  · exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk a).2 inferInstance

/-- Base change of an isomorphism. -/
lemma isIso_of_isIso (h : IsBicartesian a b f g) [IsIso g] : IsIso a := by
  obtain ⟨w, x, y, v, a', b', f', g', τ, iw, ix, iy, iv, hτ, e, ha, -, -, hg⟩ := h
  have hg' : IsIso (homMk g') := by
    rw [← isIso_comp_right_iff _ iv.hom, hg]
    infer_instance
  have ha' := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk a').1
    ((Edge.isEquivalence_iff_of_edge_eq e.edgeFst_zero).1
      ((square.isPullbackSquare_iff_isEquivalence_edgeFst
        ((Edge.isEquivalence_iff_of_edge_eq e.edgeFst_one).2
          ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk g').2 hg'))).1 hτ))
  rw [← isIso_comp_left_iff iw.hom, ← ha]
  infer_instance

/-- **Pasting of bicartesian squares.** -/
lemma paste_horiz (h : IsBicartesian a b f g) {a' : X ⟶ X'} {f' : X' ⟶ V'} {g' : V ⟶ V'}
    (h' : IsBicartesian a' f f' g') : IsBicartesian (a ≫ a') b f' (g ≫ g') := by
  obtain ⟨w, x, y, v, a₁, b₁, f₁, g₁, σ, iw, ix, iy, iv, hσ, e, ha, hb, hf, hg⟩ := h
  obtain ⟨x₂, x', v₂, v', a₂, f₂, f₂', g₂, τ, jx, jx', jv, jv', hτ, e', ha', hf', hf₂, hg'⟩ := h'
  -- A square connecting the two representatives of the middle edge.
  obtain ⟨c, hc⟩ := homMk_surjective (ix ≪≫ jx.symm).hom
  obtain ⟨d, hd⟩ := homMk_surjective (iv ≪≫ jv.symm).hom
  obtain ⟨κ, eκ⟩ := exists_square_hasEdges (a := c) (b := f₁) (f := f₂) (g := d) (by
    rw [hc, hd, ← cancel_mono jv.hom]
    simp [hf', hf])
  have hκ : IsPullbackSquare κ := (square.isPullbackSquare_iff_isEquivalence_edgeFst
    ((Edge.isEquivalence_iff_of_edge_eq eκ.edgeFst_one).2
      ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk d).2 (hd ▸ inferInstance)))).2
        ((Edge.isEquivalence_iff_of_edge_eq eκ.edgeFst_zero).2
          ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk c).2 (hc ▸ inferInstance)))
  obtain ⟨ρ, a₃, g₃, hρ, eρ, ha₃, hg₃⟩ := exists_paste hσ hκ e eκ
  obtain ⟨ρ', a₄, g₄, hρ', eρ', ha₄, hg₄⟩ := exists_paste hρ hτ eρ e'
  refine ⟨_, _, _, _, _, _, _, _, ρ', iw, jx', iy, jv', hρ', eρ', ?_, hb, hf₂, ?_⟩
  · rw [ha₄, ha₃, hc]
    simp [ha', reassoc_of% ha]
  · rw [hg₄, hg₃, hd]
    simp [hg', reassoc_of% hg]

/-- **Morphisms into a bicartesian square.** -/
lemma exists_lift (h : IsBicartesian a b f g) {p : Z ⟶ X} {q : Z ⟶ Y} (hpq : p ≫ f = q ≫ g) :
    ∃ l : Z ⟶ W, l ≫ a = p ∧ l ≫ b = q := by
  obtain ⟨w, x, y, v, a', b', f', g', τ, iw, ix, iy, iv, hτ, e, ha, hb, hf, hg⟩ := h
  induction Z with | mk z => ?_
  obtain ⟨p', hp⟩ := homMk_surjective (p ≫ ix.inv)
  obtain ⟨q', hq⟩ := homMk_surjective (q ≫ iy.inv)
  obtain ⟨σ, eσ⟩ := exists_square_hasEdges (a := p') (b := q') (f := f') (g := g') (by
    rw [hp, hq, ← cancel_mono iv.hom]
    simp [hf, hg, hpq])
  obtain ⟨l, ⟨s⟩, ⟨t⟩⟩ := hτ.exists_compStruct (eσ.edgeFst_one.trans e.edgeFst_one.symm)
    (eσ.edgeSnd_one.trans e.edgeSnd_one.symm) eσ.edgeFst_zero eσ.edgeSnd_zero e.edgeFst_zero
      e.edgeSnd_zero
  refine ⟨homMk l ≫ iw.hom, ?_, ?_⟩
  · rw [Category.assoc, ← ha, reassoc_of% homMk_comp_homMk s, hp]
    simp
  · rw [Category.assoc, ← hb, reassoc_of% homMk_comp_homMk t, hq]
    simp

/-- **Morphisms out of a bicartesian square.** -/
lemma exists_desc [C.IsStable] (h : IsBicartesian a b f g) {p : X ⟶ Z} {q : Y ⟶ Z}
    (hpq : a ≫ p = b ≫ q) : ∃ l : V ⟶ Z, f ≫ l = p ∧ g ≫ l = q := by
  obtain ⟨w, x, y, v, a', b', f', g', τ, iw, ix, iy, iv, hτ, e, ha, hb, hf, hg⟩ := h
  induction Z with | mk z => ?_
  obtain ⟨p', hp⟩ := homMk_surjective (ix.hom ≫ p)
  obtain ⟨q', hq⟩ := homMk_surjective (iy.hom ≫ q)
  obtain ⟨σ, eσ⟩ := exists_square_hasEdges (a := a') (b := b') (f := p') (g := q') (by
    rw [hp, hq, reassoc_of% ha, reassoc_of% hb, hpq])
  obtain ⟨l, ⟨s⟩, ⟨t⟩⟩ := ((IsStable.isPullbackSquare_iff_isPushoutSquare τ).1
    hτ).exists_compStruct (eσ.edgeFst_zero.trans e.edgeFst_zero.symm)
      (eσ.edgeSnd_zero.trans e.edgeSnd_zero.symm) eσ.edgeSnd_one eσ.edgeFst_one e.edgeSnd_one
        e.edgeFst_one
  refine ⟨iv.inv ≫ homMk l, ?_, ?_⟩
  · rw [← cancel_epi ix.hom, ← reassoc_of% hf, Iso.hom_inv_id_assoc, homMk_comp_homMk s, hp]
  · rw [← cancel_epi iy.hom, ← reassoc_of% hg, Iso.hom_inv_id_assoc, homMk_comp_homMk t, hq]

/-- **A bicartesian square over a zero object exhibits a product**: a morphism into its first corner
is determined by its two components. -/
lemma hom_ext [C.IsStable] (h : IsBicartesian a b f g) (hV : IsZero V) {φ ψ : Z ⟶ W}
    (h₁ : φ ≫ a = ψ ≫ a) (h₂ : φ ≫ b = ψ ≫ b) : φ = ψ := by
  obtain ⟨w, x, y, v, a', b', f', g', τ, iw, ix, iy, iv, hτ, e, ha, hb, -, -⟩ := h
  induction Z with | mk z => ?_
  obtain ⟨φ', hφ⟩ := homMk_surjective (φ ≫ iw.inv)
  obtain ⟨ψ', hψ⟩ := homMk_surjective (ψ ≫ iw.inv)
  have hv : square.vertex τ 1 1 = v := by
    rw [← (square.edgeFst τ 1).tgt_eq, e.edgeFst_one, g'.tgt_eq]
  have := hτ.homMk_eq_of_isTerminalVertex
    (hv ▸ (isZeroVertex_iff_isZero_mk.2 (hV.of_iso iv)).isTerminalVertex) (φ := φ') (ψ := ψ')
      e.edgeFst_zero e.edgeSnd_zero
      (by rw [← cancel_mono ix.hom, hφ, hψ]; simp [ha, h₁])
      (by rw [← cancel_mono iy.hom, hφ, hψ]; simp [hb, h₂])
  rwa [hφ, hψ, cancel_mono] at this

/-- **A bicartesian square under a zero object exhibits a coproduct**: a morphism out of its last
corner is determined by its two components. -/
lemma hom_ext' [C.IsStable] (h : IsBicartesian a b f g) (hW : IsZero W) {φ ψ : V ⟶ Z}
    (h₁ : f ≫ φ = f ≫ ψ) (h₂ : g ≫ φ = g ≫ ψ) : φ = ψ := by
  obtain ⟨w, x, y, v, a', b', f', g', τ, iw, ix, iy, iv, hτ, e, -, -, hf, hg⟩ := h
  induction Z with | mk z => ?_
  obtain ⟨φ', hφ⟩ := homMk_surjective (iv.hom ≫ φ)
  obtain ⟨ψ', hψ⟩ := homMk_surjective (iv.hom ≫ ψ)
  have hw : square.vertex τ 0 0 = w := by
    rw [← (square.edgeFst τ 0).src_eq, e.edgeFst_zero, a'.src_eq]
  have := ((IsStable.isPullbackSquare_iff_isPushoutSquare τ).1 hτ).homMk_eq_of_isInitialVertex
    (hw ▸ (isZeroVertex_iff_isZero_mk.2 (hW.of_iso iw)).isInitialVertex) (φ := φ') (ψ := ψ')
      e.edgeSnd_one e.edgeFst_one
      (by rw [hφ, hψ, reassoc_of% hf, reassoc_of% hf, h₁])
      (by rw [hφ, hψ, reassoc_of% hg, reassoc_of% hg, h₂])
  rwa [hφ, hψ, cancel_epi] at this

/-- The cobase change of an isomorphism is an isomorphism. -/
lemma isIso_of_isIso' [C.IsStable] (h : IsBicartesian a b f g) [IsIso a] : IsIso g := by
  obtain ⟨w, x, y, v, a', b', f', g', τ, iw, ix, iy, iv, hτ, e, ha, -, -, hg⟩ := h
  have ha' : IsIso (homMk a') := by
    rw [← isIso_comp_right_iff _ ix.hom, ha]
    infer_instance
  have hg' := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk g').1
    ((Edge.isEquivalence_iff_of_edge_eq e.edgeFst_one).1
      ((square.isPushoutSquare_iff_isEquivalence_edgeFst
        ((Edge.isEquivalence_iff_of_edge_eq e.edgeFst_zero).2
          ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk a').2 ha'))).1
            ((IsStable.isPullbackSquare_iff_isPushoutSquare τ).1 hτ)))
  rw [← isIso_comp_left_iff iy.hom, ← hg]
  infer_instance

/-- Every cospan in the homotopy category of a stable quasicategory can be completed to a
bicartesian square. -/
lemma exists_of_cospan [C.IsStable] (f : X ⟶ V) (g : Y ⟶ V) :
    ∃ (W : C.HomotopyCategory) (a : W ⟶ X) (b : W ⟶ Y), IsBicartesian a b f g := by
  induction X with | mk x => ?_
  induction Y with | mk y => ?_
  induction V with | mk v => ?_
  obtain ⟨f, rfl⟩ := homMk_surjective f
  obtain ⟨g, rfl⟩ := homMk_surjective g
  obtain ⟨τ, h₁, h₂, hτ⟩ := f.exists_isPullbackSquare g fun q _ ↦ IsStable.exists_isLimit q
  exact ⟨_, _, _, hτ.isBicartesian (a := (square.edgeFst τ 0).ofEq rfl
    (by rw [← (square.edgeSnd τ 1).src_eq, h₁, f.src_eq])) (b := (square.edgeSnd τ 0).ofEq rfl
      (by rw [← (square.edgeFst τ 1).src_eq, h₂, g.src_eq])) ⟨rfl, rfl, h₁, h₂⟩⟩

/-- Every span in the homotopy category of a stable quasicategory can be completed to a
bicartesian square. -/
lemma exists_of_span [C.IsStable] (a : W ⟶ X) (b : W ⟶ Y) :
    ∃ (V : C.HomotopyCategory) (f : X ⟶ V) (g : Y ⟶ V), IsBicartesian a b f g := by
  induction W with | mk w => ?_
  induction X with | mk x => ?_
  induction Y with | mk y => ?_
  obtain ⟨a, rfl⟩ := homMk_surjective a
  obtain ⟨b, rfl⟩ := homMk_surjective b
  obtain ⟨τ, h₁, h₂, hτ⟩ := a.exists_isPushoutSquare b IsStable.exists_isColimit
  exact ⟨_, _, _, ((IsStable.isPullbackSquare_iff_isPushoutSquare τ).2 hτ).isBicartesian
    (f := (square.edgeSnd τ 1).ofEq (by rw [← (square.edgeFst τ 0).tgt_eq, h₁, a.tgt_eq]) rfl)
      (g := (square.edgeFst τ 1).ofEq (by rw [← (square.edgeSnd τ 0).tgt_eq, h₂, b.tgt_eq]) rfl)
        ⟨h₁, h₂, rfl, rfl⟩⟩

end IsBicartesian

/-- **Comparison of a square with a pullback.** Let `τ` be any square in `C`. There is a bicartesian
square on the same cospan together with a morphism `l` from the first corner of `τ` to its first
corner which is compatible with the two projections, and `τ` is a pullback square if and only if `l`
is an isomorphism. -/
theorem exists_isBicartesian_isPullbackSquare_iff [C.IsStable] {τ : Δ[1] ⊗ Δ[1] ⟶ C}
    {w x y v : C _⦋0⦌} {a : C.Edge w x} {b : C.Edge w y} {f : C.Edge x v} {g : C.Edge y v}
    (e : square.HasEdges τ a b f g) :
    ∃ (P : C.HomotopyCategory) (p : P ⟶ mk x) (q : P ⟶ mk y) (l : mk w ⟶ P),
      IsBicartesian p q (homMk f) (homMk g) ∧ l ≫ p = homMk a ∧ l ≫ q = homMk b ∧
        (IsPullbackSquare τ ↔ IsIso l) := by
  obtain ⟨σ, hq, hσ, -⟩ := IsStable.exists_isPullbackSquare (square.cospan τ)
  have h₁ : (square.edgeFst σ 1).edge = (square.edgeFst τ 1).edge := by
    rw [square.edgeFst_edge, square.edgeFst_edge, ← square.ι_zero_comp_cospan,
      ← square.ι_zero_comp_cospan, hq]
  have h₂ : (square.edgeSnd σ 1).edge = (square.edgeSnd τ 1).edge := by
    rw [square.edgeSnd_edge, square.edgeSnd_edge, ← square.ι_one_comp_cospan,
      ← square.ι_one_comp_cospan, hq]
  let p : C.Edge (square.vertex σ 0 0) x := (square.edgeFst σ 0).ofEq rfl
    (by rw [← (square.edgeSnd σ 1).src_eq, h₂, e.edgeSnd_one, f.src_eq])
  let q : C.Edge (square.vertex σ 0 0) y := (square.edgeSnd σ 0).ofEq rfl
    (by rw [← (square.edgeFst σ 1).src_eq, h₁, e.edgeFst_one, g.src_eq])
  let d : (slice (square.cospan σ)) _⦋0⦌ := slice.objEquiv.symm
    ⟨square.coneIso.hom ≫ τ, (square.cospan_def τ).symm.trans hq.symm⟩
  have := slice.quasicategory (square.cospan σ)
  have hσ' := (isPullbackSquare_iff σ).1 hσ
  obtain ⟨η⟩ := slice.IsLimit.nonempty_edge hσ' d
  obtain ⟨l, hl, ⟨s⟩, ⟨t⟩⟩ := square.exists_compStruct_of_edge (u := a) (u' := b) (p := p) (p' := q)
    η (square.objEquiv_cone σ) (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) e.edgeFst_zero
      e.edgeSnd_zero rfl rfl
  refine ⟨_, homMk p, homMk q, homMk l, hσ.isBicartesian ⟨rfl, rfl, h₂.trans e.edgeSnd_one,
    h₁.trans e.edgeFst_one⟩, homMk_comp_homMk s, homMk_comp_homMk t, ?_⟩
  rw [isPullbackSquare_iff_isLimit hq.symm, ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
    Edge.isEquivalence_iff_of_edge_eq hl, Edge.isEquivalence_map_iff_of_rightFibration,
    slice.isLimit_iff]
  have hc := (slice.isLimit_iff _).1 hσ'
  refine ⟨fun hd ↦ ?_, fun hη ↦ (isTerminalVertex_iff_of_isEquivalence η hη).2 hc⟩
  have := isIso_of_isTerminal hd.isTerminalMk hc.isTerminalMk (homMk η)
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk η).2 this

end HomotopyCategory

end SSet
