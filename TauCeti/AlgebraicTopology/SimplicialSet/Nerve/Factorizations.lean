/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeaklyContractible
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Filtered.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.HeteroMap
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible

/-!
# Factorizations through strict colimits

Let `F : W ⥤ Over x` be a cocone with vertex `x` in a category `C`, and let `y : a ⟶ x` be a
morphism. The factorizations of `y` through the cocone form the category `StructuredArrow y F`. We
show that its nerve is weakly contractible in the following cases.

* The cocone is a coproduct, or more generally any cocone on a discrete category, and `y` factors
  uniquely through one of the summands.
* The cocone is a commutative square, one of whose legs induces an injection on morphisms from `a`,
  and which morphisms from `a` see as a pushout of sets.
* The cocone is a filtered colimit over a thin category, and morphisms from `a` see it as a filtered
  colimit of sets.

These are the conditions under which left Kan extensions preserve the cocone, see
`SSet.isColimit_map_overCocone`.

## Main results

* `CategoryTheory.StructuredArrow.isWeaklyContractible_nerve_of_unique`: coproducts.
* `CategoryTheory.StructuredArrow.isWeaklyContractible_nerve_of_span`: pushouts.
* `CategoryTheory.isWeaklyContractible_nerve_of_isFiltered`: filtered thin categories.
-/

public section

open CategoryTheory Limits SSet

universe v v' u u'

namespace CategoryTheory

/-- A copy of a type, for a second category structure. -/
private structure Copy (C : Type u) where
  /-- The underlying element. -/
  val : C

/-- The nerve of a filtered thin category is weakly contractible. -/
theorem isWeaklyContractible_nerve_of_isFiltered (C : Type (max u v)) [Category.{v} C]
    [IsFiltered C] [∀ a b : C, Subsingleton (a ⟶ b)] : IsWeaklyContractible (nerve C) := by
  -- We compare `C` with the preorder in which `x ≤ y` if there is a morphism from `x` to `y`.
  let _ : Preorder (Copy C) :=
    { le x y := Nonempty (x.val ⟶ y.val)
      le_refl _ := ⟨𝟙 _⟩
      le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩ }
  let F : C ⥤ Copy C := { obj := .mk, map f := homOfLE ⟨f⟩ }
  let G : Copy C ⥤ C :=
    { obj := Copy.val
      map f := (leOfHom f).some
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  have h₁ : F ⋙ G = 𝟭 C := Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have h₂ : G ⋙ F = 𝟭 (Copy C) := Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  let e : nerve (Copy C) ≅ nerve C :=
    { hom := nerveMapHetero.{max u v, v, u} G
      inv := nerveMapHetero.{v, max u v, u} F
      hom_inv_id := (nerveMapHetero_comp_nerveMapHetero G F).trans (by rw [h₂]; rfl)
      inv_hom_id := (nerveMapHetero_comp_nerveMapHetero F G).trans (by rw [h₁]; rfl) }
  have : (nerve (Copy C)).IsCardinalFiltered Cardinal.aleph0.{0} :=
    isCardinalFiltered_nerve_iff.2 fun s hs ↦ by
      classical
      have : Finite s := (hasCardinalLT_aleph0_iff _).1 hs
      have := Fintype.ofFinite s
      obtain ⟨b, hb⟩ := IsFiltered.sup_objs_exists (s.toFinset.image Copy.val)
      exact ⟨⟨b⟩, fun a ha ↦ hb (Finset.mem_image_of_mem _ (Set.mem_toFinset.2 ha))⟩
  have : IsWeaklyContractible (nerve (Copy C)) :=
    IsCardinalFiltered.isWeaklyContractible (κ := Cardinal.aleph0.{0}) le_rfl
  exact IsWeaklyContractible.of_iso e

namespace StructuredArrow

variable {W : Type u} [Category.{v} W] {E : Type u'} [Category.{v'} E]

/-- If there is only one factorization through a diagram, and it has no endomorphisms, then the
category of factorizations is weakly contractible. -/
theorem isWeaklyContractible_nerve_of_unique {C : Type u} [Category.{v} C] (c : C)
    (hc : ∀ d : C, d = c) (hc' : Subsingleton (c ⟶ c)) : IsWeaklyContractible (nerve C) := by
  refine IsTerminal.isWeaklyContractible_nerve (t := c) (.ofUniqueHom (fun d ↦ eqToHom (hc d)) ?_)
  intro d m
  obtain rfl := hc d
  exact Subsingleton.elim _ _

variable (F : W ⥤ E) (y : E)

/-- **Factorizations through a pushout.** Let `F` be a diagram on a thin category with objects `n`,
`b` and `d` and arrows `i : n ⟶ b` and `j : n ⟶ d`, and suppose that every morphism of the category
is one of these or an identity. Suppose that `i` induces an injection on morphisms from `y`. The
factorizations of `y` form a weakly contractible category if either there is only one morphism to
`F.obj d` and all morphisms to `F.obj b` come from `F.obj n`, or there are no morphisms to `F.obj d`
and only one to `F.obj b`. -/
theorem isWeaklyContractible_nerve_of_span [∀ a b : W, Subsingleton (a ⟶ b)] {n b d : W} (i : n ⟶ b)
    (j : n ⟶ d) (hW : ∀ w, w = n ∨ w = b ∨ w = d)
    (hbn : IsEmpty (b ⟶ n)) (hdn : IsEmpty (d ⟶ n)) (hbd : IsEmpty (b ⟶ d)) (hdb : IsEmpty (d ⟶ b))
    (hi : Function.Injective fun f : y ⟶ F.obj n ↦ f ≫ F.map i)
    (h : (Nonempty (Unique (y ⟶ F.obj d)) ∧ ∀ g : y ⟶ F.obj b, ∃ f, f ≫ F.map i = g) ∨
      (IsEmpty (y ⟶ F.obj d) ∧ Nonempty (Unique (y ⟶ F.obj b)))) :
    IsWeaklyContractible (nerve (StructuredArrow y F)) := by
  have hnb : n ≠ b := fun h ↦ hbn.false (eqToHom h.symm)
  have hnd : n ≠ d := fun h ↦ hdn.false (eqToHom h.symm)
  have hdb' : d ≠ b := fun h ↦ hdb.false (eqToHom h)
  have hthin (A B : StructuredArrow y F) : Subsingleton (A ⟶ B) :=
    ⟨fun f g ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
  obtain ⟨⟨u⟩, hb⟩ | ⟨hd, ⟨u⟩⟩ := h
  · let D : StructuredArrow y F := .mk (Y := d) u.default
    have hD (g : y ⟶ F.obj d) : g = u.default := u.uniq g
    -- The vertex over `n` that factors a vertex over `b`.
    have hP (A : StructuredArrow y F) : ∃ B : StructuredArrow y F, Nonempty (B ⟶ A) ∧
        Nonempty (B ⟶ D) ∧ ∀ A' : StructuredArrow y F, (A' ⟶ A) → A' = A ∨ Nonempty (A' ⟶ B) := by
      obtain ⟨⟨⟨⟩⟩, w, g⟩ := A
      obtain rfl | rfl | rfl := hW w
      · refine ⟨.mk g, ⟨𝟙 _⟩, ⟨StructuredArrow.homMk j (hD _)⟩, fun A' f ↦ .inr ⟨f⟩⟩
      · obtain ⟨f, rfl⟩ := hb g
        refine ⟨.mk f, ⟨StructuredArrow.homMk i rfl⟩, ⟨StructuredArrow.homMk j (hD _)⟩, ?_⟩
        rintro ⟨⟨⟨⟩⟩, w', g'⟩ k
        obtain rfl | rfl | rfl := hW w'
        · have hk : g' ≫ F.map i = f ≫ F.map i :=
            (congrArg (g' ≫ F.map ·) (Subsingleton.elim _ _)).trans (StructuredArrow.w k)
          exact .inr ⟨StructuredArrow.homMk (𝟙 _) (by simpa using hi hk)⟩
        · refine .inl ?_
          have hk : k.right = 𝟙 _ := Subsingleton.elim _ _
          have := StructuredArrow.w k
          rw [hk, F.map_id, Category.comp_id] at this
          exact congrArg (StructuredArrow.mk (Y := w')) this
        · exact (hdb.false k.right).elim
      · exact ⟨.mk g, ⟨𝟙 _⟩, ⟨StructuredArrow.homMk (𝟙 _) (hD _)⟩, fun A' f ↦ .inr ⟨f⟩⟩
    choose P p q r using hP
    let G : StructuredArrow y F ⥤ StructuredArrow y F :=
      { obj := P
        map {A A'} f := Classical.choice <| by
          obtain rfl | ⟨⟨g⟩⟩ := r A' A f
          · exact ⟨𝟙 _⟩
          · exact ⟨(p A).some ≫ g⟩
        map_id _ := Subsingleton.elim _ _
        map_comp _ _ := Subsingleton.elim _ _ }
    let α : G ⟶ 𝟭 _ := { app A := (p A).some, naturality _ _ _ := Subsingleton.elim _ _ }
    let β : G ⟶ (Functor.const _).obj D :=
      { app A := (q A).some, naturality _ _ _ := Subsingleton.elim _ _ }
    exact Zigzag.isWeaklyContractible_nerve ((Zigzag.of_inv α).trans (.of_hom β))
  · refine isWeaklyContractible_nerve_of_unique (.mk (Y := b) u.default) ?_ (hthin _ _)
    rintro ⟨⟨⟨⟩⟩, w, g⟩
    obtain rfl | rfl | rfl := hW w
    · exact (hd.false (g ≫ F.map j)).elim
    · exact congrArg (StructuredArrow.mk (Y := w)) (u.uniq g)
    · exact (hd.false g).elim

end StructuredArrow

end CategoryTheory
