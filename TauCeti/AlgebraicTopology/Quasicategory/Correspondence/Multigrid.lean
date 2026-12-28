/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Universal
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Multinerve
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.MultigridSquares

/-!
# Correspondences from cartesian multigrids

Let `P` and `I` be classes of edges of a quasicategory `C`, and let `T` be the cartesian multinerve
of `C` whose first two directions are given by `P` and `I` and all of whose other directions are
reversed. We construct the map `Tw(T) ⟶ corr C I` which describes how a functor on the
correspondences in `C` with second leg in `I` extends to `T` by passage to right adjoints in the
direction of `P`.

For a multigrid `F` of size `n` let `W` be the poset of multi-indices with the first direction
reversed and the others in their original order. Then `F` defines a map `N(W) ⟶ corr C I`
(`SSet.multigridCorr`): it is covariant in the direction of `I`, and contravariant in the directions
of `P` and in the reversed directions. The twisted arrow `[i, j]` is sent to the multi-index with
value `j` in the first direction and value `i` in all other directions
(`SSet.multigridTwistedArrow`).
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CategoryTheory.nerve TauCeti Opposite

namespace SSet

open corr

variable {C : SSet.{u}} {κ : Type u} {n : ℕ} {m : SimplexCategory}

/-- The multi-indices of size `n` with the first direction reversed, instead of the ones in `κ`. -/
abbrev CorrIndex (κ : Type u) (n : ℕ) := MultiIndex ({none} : Set (Option (Option κ))) n

/-- A chain of multi-indices of `CorrIndex κ n` gives a map from intervals to multi-indices: the
coordinate in the second direction is taken at the lower endpoint of the interval, and the other
ones are taken at the upper endpoint. -/
def corrIndexMap (w : (nerve (CorrIndex κ n)).obj (op m)) :
    Index.{u} m →o MultiIndex (some '' (some '' (Set.univ : Set κ))) n where
  toFun J := fun
    | none => w.obj (OrderDual.ofDual J.down).snd none
    | some none => w.obj (OrderDual.ofDual J.down).fst (some none)
    | some (some k) => w.obj (OrderDual.ofDual J.down).snd (some (some k))
  monotone' J J' h := by
    have hl := (w.monotone h.1 : w.obj _ ≤ w.obj _)
    have hu := (w.monotone h.2 : w.obj _ ≤ w.obj _)
    rintro (_ | _ | k)
    · exact ⟨fun _ ↦ (hu none).2 rfl, fun h ↦ by simp at h⟩
    · exact ⟨fun _ ↦ (hl (some none)).1 (by simp), fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ by simp at h, fun _ ↦ (hu (some (some k))).1 (by simp)⟩

/-- The map of nerves given by `SSet.corrIndexMap`. -/
def corrIndexDiagram (w : (nerve (CorrIndex κ n)).obj (op m)) :
    shape.{u}.obj m ⟶ nerve (MultiIndex (some '' (some '' (Set.univ : Set κ))) n) :=
  nerveMap (corrIndexMap w).monotone.functor

variable [Quasicategory C] [Finite κ] {P I : Set (C _⦋1⦌)} {E : κ → Set (C _⦋1⦌)}
  {F : nerve (MultiIndex (some '' (some '' (Set.univ : Set κ))) n) ⟶ C}

lemma IsCartesianMultigrid.isSimplex
    (hF : IsCartesianMultigrid (fun i : Option (Option κ) ↦ i.elim P fun j ↦ j.elim I E) F)
    (w : (nerve (CorrIndex κ n)).obj (op m)) :
    IsSimplex I (corrIndexDiagram w ≫ F) where
  mem α j h := by
    rw [← Category.assoc, yonedaEquiv_comp]
    refine Set.mem_of_eq_of_mem (congrArg (F.app _) ?_) (hF.mem (some none)
      (x := corrIndexMap w (interval (α.toOrderHom 0) j
        ((α.toOrderHom.monotone (Fin.zero_le 1)).trans h)))
      (y := corrIndexMap w (interval (α.toOrderHom 1) j h))
      ((corrIndexMap w).monotone ⟨α.toOrderHom.monotone (Fin.zero_le 1), le_rfl⟩) ?_)
    · exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
    · rintro (_ | _ | k) hk
      exacts [rfl, (hk rfl).elim, rfl]
  cartesian α β h := by
    have h₀ := α.toOrderHom.monotone (Fin.zero_le 1)
    have h₁ := β.toOrderHom.monotone (Fin.zero_le 1)
    have := hF.isPullbackSquare_of_eq (i := some none) (by simp)
      (w := corrIndexMap w (interval (α.toOrderHom 0) (β.toOrderHom 1) ((h₀.trans h).trans h₁)))
      (x := corrIndexMap w (interval (α.toOrderHom 1) (β.toOrderHom 1) (h.trans h₁)))
      (y := corrIndexMap w (interval (α.toOrderHom 0) (β.toOrderHom 0) (h₀.trans h)))
      (z := corrIndexMap w (interval (α.toOrderHom 1) (β.toOrderHom 0) h))
      ((corrIndexMap w).monotone ⟨h₀, le_rfl⟩) ((corrIndexMap w).monotone ⟨le_rfl, h₁⟩)
      ((corrIndexMap w).monotone ⟨le_rfl, h₁⟩) ((corrIndexMap w).monotone ⟨h₀, le_rfl⟩)
      (by rintro (_ | _ | k) hk; exacts [rfl, (hk rfl).elim, rfl])
      (by rintro (_ | _ | k) hk; exacts [rfl, (hk rfl).elim, rfl]) rfl rfl
    rw [← Category.assoc]
    convert! this using 2
    exact eq_square _ _ _ _ (by rw [square.vertex_def]; rfl) (by rw [square.vertex_def]; rfl)
      (by rw [square.vertex_def]; rfl) (by rw [square.vertex_def]; rfl)

variable (F) in
/-- The correspondences given by a cartesian multigrid, covariant in the direction of `I` and
contravariant in the other directions. -/
def multigridCorr
    (hF : IsCartesianMultigrid (fun i : Option (Option κ) ↦ i.elim P fun j ↦ j.elim I E) F) :
    nerve (CorrIndex κ n) ⟶ corr C I where
  app m := ↾fun w ↦ ⟨_, hF.isSimplex (m := m.unop) w⟩
  naturality _ _ _ := rfl

/-- The multi-index given by an interval `[i, j]`: its value is `j` in the first direction and `i`
in the other ones. -/
def intervalCorrIndex (κ : Type u) (m : SimplexCategory) : Index.{u} m →o CorrIndex κ m.len where
  toFun J := fun
    | none => (OrderDual.ofDual J.down).snd
    | some _ => (OrderDual.ofDual J.down).fst
  monotone' J J' h := by
    rintro (_ | j)
    · exact ⟨fun h ↦ (h rfl).elim, fun _ ↦ h.2⟩
    · exact ⟨fun _ ↦ h.1, fun h ↦ by simp at h⟩

@[inherit_doc intervalCorrIndex]
def intervalCorrDiagram (κ : Type u) (m : SimplexCategory) :
    shape.{u}.obj m ⟶ nerve (CorrIndex κ m.len) :=
  nerveMap (intervalCorrIndex κ m).monotone.functor

variable (P I E) in
/-- The map from the twisted arrows of the cartesian multinerve to correspondences. The interval
`[i, j]` of a multigrid is sent to its value on the multi-index with value `j` in the first
direction and `i` in the other ones. -/
def multigridTwistedArrow :
    twistedArrow.obj (cartesianMultinerve C
      (fun i : Option (Option κ) ↦ i.elim P fun j ↦ j.elim I E)
      (some '' (some '' Set.univ))) ⟶ corr C I :=
  ofDiagrams (fun m t ↦ intervalCorrDiagram κ m ≫ multigridCorr t.val t.property) fun _ _ _ t ↦
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.val) (hom_ext_of_preorder fun _ ↦
        funext fun i ↦ by rcases i with _ | _ | _ <;> rfl))))

lemma diagram_multigridTwistedArrow
    (t : (cartesianMultinerve C (fun i : Option (Option κ) ↦ i.elim P fun j ↦ j.elim I E)
      (some '' (some '' Set.univ))).obj (op m)) :
    diagram (multigridTwistedArrow P I E) t =
      intervalCorrDiagram κ m ≫ multigridCorr t.val t.property :=
  diagram_ofDiagrams _ _ _

end SSet
