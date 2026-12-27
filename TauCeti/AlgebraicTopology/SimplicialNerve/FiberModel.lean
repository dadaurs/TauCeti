/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Types.Filtered
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Finite

/-!
# A model for the fibres of the elements of a simplicial copresheaf

Let `M` be a simplicial copresheaf on a simplicial category `C`. An `n`-simplex of the fibre over
`X` of the elements of `M` is a simplicial functor from `C[Δ^{n+1}]` to the collage of `M` which
sends `0` to the cone point and is constant at `X` on the other vertices. It amounts to maps from
the posets of paths from `0` to `i + 1` to `M X`, compatible with the composition of paths. We
describe the simplicial set of such families of maps with values in a simplicial set `A`. It is a
functor of `A` which preserves filtered colimits, because the posets of paths are finite.

A path from `0` to `i + 1` in `{0, …, n + 1}` is recorded by the set of the `j` such that `j + 1` is
one of its vertices, which is a set with greatest element `i`.

## Main definitions

* `SSet.TopSet i`: the poset of sets with greatest element `i`.
* `SSet.CoherentFamily A n`: the compatible families of maps.
* `SSet.fiberModel`: the simplicial set of such families, as a functor of `A`.

## Main results

* `SSet.preservesColimitsOfShape_fiberModel`: it preserves filtered colimits.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.2, where the simplicial set of such families is denoted
  `Sing_{Q^•}`.
-/

public section

open CategoryTheory Limits Simplicial Opposite

universe t v

namespace SSet

section TopSet

variable {L L' L'' : Type v} [LinearOrder L] [LinearOrder L'] [LinearOrder L'']

/-- The sets with greatest element `i`, ordered by inclusion. -/
abbrev TopSet (i : L) : Type v := {S : Set L // i ∈ S ∧ ∀ k ∈ S, k ≤ i}

namespace TopSet

/-- The image of a set with greatest element `i` under a monotone map `f` has greatest element
`f i`. -/
@[expose]
def map (f : L →o L') (i : L) : TopSet i →o TopSet (f i) where
  toFun S := ⟨f '' S.val, ⟨i, S.property.1, rfl⟩, by
    rintro _ ⟨k, hk, rfl⟩
    exact f.monotone (S.property.2 k hk)⟩
  monotone' _ _ h := Set.image_mono h

/-- The part up to `i` of a set containing `i`. -/
@[expose]
def trunc (i j : L) : {S : TopSet j // i ∈ S.val} →o TopSet i where
  toFun S := ⟨S.val.val ∩ Set.Iic i, ⟨S.property, le_rfl⟩, fun _ hk ↦ hk.2⟩
  monotone' _ _ h := Set.inter_subset_inter_left _ h

/-- The inclusion of the sets that contain `i`. -/
@[expose]
def incl (i j : L) : {S : TopSet j // i ∈ S.val} →o TopSet j := OrderHom.Subtype.val _

/-- The image under a monotone map of the sets that contain `i`. -/
private def mapMem (f : L →o L') (i j : L) :
    {S : TopSet j // i ∈ S.val} →o {S : TopSet (f j) // f i ∈ S.val} where
  toFun S := ⟨map f j S.val, ⟨i, S.property, rfl⟩⟩
  monotone' _ _ h := Set.image_mono h

private lemma trunc_mapMem (f : L →o L') (i j : L) :
    (trunc (f i) (f j)).comp (mapMem f i j) = (map f i).comp (trunc i j) := by
  ext S x
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hki⟩
    obtain h | h := le_total k i
    · exact ⟨k, ⟨hk, h⟩, rfl⟩
    · exact ⟨i, ⟨S.property, le_rfl⟩, le_antisymm (f.monotone h) hki⟩
  · rintro ⟨k, ⟨hk, hki⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, f.monotone hki⟩

private lemma map_id (i : L) : map OrderHom.id i = OrderHom.id := by
  ext S x
  exact Set.ext_iff.1 (Set.image_id S.val) x

private lemma map_comp (f : L →o L') (g : L' →o L'') (i : L) :
    map (g.comp f) i = (map g (f i)).comp (map f i) := by
  ext S x
  exact Set.ext_iff.1 (Set.image_comp g f S.val) x

end TopSet

/-- The map of nerves given by a monotone map. -/
abbrev nerveMapOrderHom {P Q : Type v} [Preorder P] [Preorder Q] (f : P →o Q) :
    nerve P ⟶ nerve Q := nerveMap f.monotone.functor

end TopSet

/-- The linear order indexing the vertices of `Δ[n]`, in the universe `v`. -/
abbrev Vertices (n : SimplexCategoryᵒᵖ) : Type v := ULift.{v} (Fin (n.unop.len + 1))

/-- The families of maps from the nerves of the posets of sets with greatest element `i` to a
simplicial set `A`, such that the maps for `i` and `j` agree on the sets containing `i`. -/
@[ext]
structure CoherentFamily (A : SSet.{v}) (n : SimplexCategoryᵒᵖ) where
  /-- The maps of a coherent family. -/
  app (i : Vertices.{v} n) : nerve (TopSet i) ⟶ A
  comp (i j : Vertices.{v} n) (h : i ≤ j) : nerveMapOrderHom (TopSet.incl i j) ≫ app j =
    nerveMapOrderHom (TopSet.trunc i j) ≫ app i

namespace CoherentFamily

variable {A B : SSet.{v}} {n m : SimplexCategoryᵒᵖ}

/-- The action of maps of simplicial sets on coherent families. -/
@[expose, simps]
def postcomp (a : CoherentFamily A n) (φ : A ⟶ B) : CoherentFamily B n where
  app i := a.app i ≫ φ
  comp i j h := by rw [reassoc_of% a.comp i j h]

/-- The restriction of coherent families along maps of simplices. -/
@[expose, simps]
def restrict (a : CoherentFamily A n) (θ : n ⟶ m) : CoherentFamily A m where
  app i := nerveMapOrderHom (TopSet.map θ.unop.toOrderHom.uliftMap i) ≫
    a.app (θ.unop.toOrderHom.uliftMap i)
  comp i j h := by
    have h₁ := a.comp _ _ (θ.unop.toOrderHom.uliftMap.monotone h)
    have h₂ := congrArg (fun f ↦ nerveMapOrderHom f ≫ a.app _)
      (TopSet.trunc_mapMem θ.unop.toOrderHom.uliftMap i j)
    exact (congrArg (nerveMapOrderHom (TopSet.mapMem _ i j) ≫ ·) h₁).trans h₂

end CoherentFamily

/-- The simplicial set of coherent families of maps to `A`, as a functor of `A`. -/
@[expose]
def fiberModel : SSet.{v} ⥤ SSet.{max t v} where
  obj A :=
    { obj n := ULift.{t} (CoherentFamily A n)
      map θ := ↾fun a ↦ ⟨a.down.restrict θ⟩
      map_id n := by
        ext a : 3
        refine ULift.ext (CoherentFamily.ext (funext fun i ↦ ?_))
        exact congrArg (fun f ↦ nerveMapOrderHom f ≫ a.down.app i) (TopSet.map_id i)
      map_comp θ θ' := by
        ext a : 3
        refine ULift.ext (CoherentFamily.ext (funext fun i ↦ ?_))
        exact congrArg (fun f ↦ nerveMapOrderHom f ≫ a.down.app _)
          (TopSet.map_comp θ'.unop.toOrderHom.uliftMap θ.unop.toOrderHom.uliftMap i) }
  map φ := { app n := ↾fun a ↦ ⟨a.down.postcomp φ⟩ }

section Filtered

variable {J : Type v} [SmallCategory J] [IsFiltered J]

/-- Finitely many conditions on the morphisms with source `j` that are stable under composition and
can be satisfied separately can be satisfied simultaneously. -/
private lemma exists_forall_of_finite {ι : Type*} [Finite ι] {j : J}
    (P : ι → ∀ k : J, (j ⟶ k) → Prop) (hP : ∀ i k f, P i k f → ∀ l (g : k ⟶ l), P i l (f ≫ g))
    (h : ∀ i, ∃ k f, P i k f) : ∃ k f, ∀ i, P i k f := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ k f, ∀ i ∈ s, P i k f by
    obtain ⟨k, f, hf⟩ := H Finset.univ
    exact ⟨k, f, fun i ↦ hf i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨j, 𝟙 j, by simp⟩
  | insert a s _ ih =>
    obtain ⟨k, f, hf⟩ := ih
    obtain ⟨k', f', hf'⟩ := h a
    obtain ⟨l, g, g', hg⟩ := IsFiltered.span f f'
    refine ⟨l, f ≫ g, fun i hi ↦ ?_⟩
    obtain rfl | hi := Finset.mem_insert.1 hi
    · exact hg ▸ hP _ _ _ hf' _ _
    · exact hP _ _ _ (hf i hi) _ _

variable {F : J ⥤ SSet.{v}} {c : Cocone F} (hc : IsColimit c) (n : SimplexCategoryᵒᵖ)

include hc

private lemma exists_postcomp_eq (a : CoherentFamily c.pt n) :
    ∃ (j : J) (b : CoherentFamily (F.obj j) n), a = b.postcomp (c.ι.app j) := by
  classical
  have := (CategoryTheory.isCardinalFiltered_aleph0_iff.{v} J).2 inferInstance
  choose j₀ b₀ hb₀ using fun i ↦
    IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{v} hc (a.app i)
  obtain ⟨j, hj⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j₀)
  let f (i) : j₀ i ⟶ j := (hj (Finset.mem_image_of_mem j₀ (Finset.mem_univ i))).some
  obtain ⟨k, g, hg⟩ := exists_forall_of_finite (j := j)
    (fun (x : {x : Vertices.{v} n × Vertices.{v} n // x.1 ≤ x.2}) k g ↦
      nerveMapOrderHom (TopSet.incl x.val.1 x.val.2) ≫ b₀ x.val.2 ≫ F.map (f _) ≫ F.map g =
        nerveMapOrderHom (TopSet.trunc x.val.1 x.val.2) ≫ b₀ x.val.1 ≫ F.map (f _) ≫ F.map g)
    (fun x k g h l g' ↦ by
      simpa only [Functor.map_comp, Category.assoc] using congrArg (· ≫ F.map g') h)
    (fun x ↦ by
      obtain ⟨k, g, hg⟩ := IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{v} hc
        (nerveMapOrderHom (TopSet.incl x.val.1 x.val.2) ≫ b₀ x.val.2 ≫ F.map (f _))
        (nerveMapOrderHom (TopSet.trunc x.val.1 x.val.2) ≫ b₀ x.val.1 ≫ F.map (f _)) (by
          simp only [Category.assoc, c.w, hb₀]
          exact a.comp _ _ x.property)
      exact ⟨k, g, by simpa only [Category.assoc] using hg⟩)
  refine ⟨k, ⟨fun i ↦ b₀ i ≫ F.map (f i) ≫ F.map g, fun i i' h ↦ hg ⟨(i, i'), h⟩⟩, ?_⟩
  ext1
  funext i
  simp only [CoherentFamily.postcomp_app, Category.assoc, c.w, hb₀]

private lemma exists_postcomp_eq_postcomp {j : J} (a b : CoherentFamily (F.obj j) n)
    (h : a.postcomp (c.ι.app j) = b.postcomp (c.ι.app j)) :
    ∃ (k : J) (f : j ⟶ k), a.postcomp (F.map f) = b.postcomp (F.map f) := by
  have := (CategoryTheory.isCardinalFiltered_aleph0_iff.{v} J).2 inferInstance
  obtain ⟨k, f, hf⟩ := exists_forall_of_finite (j := j)
    (fun (i : Vertices.{v} n) k f ↦ a.app i ≫ F.map f = b.app i ≫ F.map f)
    (fun i k g h l g' ↦ by
      simpa only [Functor.map_comp, Category.assoc] using congrArg (· ≫ F.map g') h)
    (fun i ↦ IsCardinalPresentable.exists_eq_of_isColimit' Cardinal.aleph0.{v} hc _ _
      (congrFun (congrArg CoherentFamily.app h) i))
  exact ⟨k, f, CoherentFamily.ext (funext hf)⟩

omit hc in
/-- **The model for the fibres preserves filtered colimits.** -/
instance preservesColimitsOfShape_fiberModel :
    PreservesColimitsOfShape J fiberModel.{t, v} where
  preservesColimit {F} := by
    refine ⟨fun {c} hc ↦ ⟨evaluationJointlyReflectsColimits _ fun n ↦
      Types.FilteredColimit.isColimitOf' _ _ (fun a ↦ ?_) fun j a b hab ↦ ?_⟩⟩
    · let a' : ULift.{t} (CoherentFamily c.pt n) := a
      obtain ⟨j, b, hb⟩ := exists_postcomp_eq hc n a'.down
      exact ⟨j, (ULift.up b : ULift.{t} (CoherentFamily (F.obj j) n)), ULift.ext hb⟩
    · let a' : ULift.{t} (CoherentFamily (F.obj j) n) := a
      let b' : ULift.{t} (CoherentFamily (F.obj j) n) := b
      obtain ⟨k, f, hf⟩ := exists_postcomp_eq_postcomp hc n a'.down b'.down
        (congrArg ULift.down hab)
      exact ⟨k, f, ULift.ext hf⟩

end Filtered

end SSet
