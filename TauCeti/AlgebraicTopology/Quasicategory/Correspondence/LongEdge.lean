/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Composition
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# The long edge of an interval triangle

The two endpoints of an interval can be reindexed by different ordinal
maps. This operation preserves the rectangle and admissibility conditions.
In particular the shape of a correspondence triangle retracts onto the
shape of its long edge by collapsing the middle square to the apex.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet.corr

variable {m n : SimplexCategory} {C : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- Use two pointwise ordered maps for the two endpoints. -/
def splitShape (p q : m ⟶ n) (h : ∀ i, p.toOrderHom i ≤ q.toOrderHom i) :
    shape.{u}.obj m ⟶ shape.obj n :=
  nerveMap (Monotone.functor
    (show Monotone (fun i : Index m ↦ interval (n := n)
      (p.toOrderHom (OrderDual.ofDual i.down).fst)
      (q.toOrderHom (OrderDual.ofDual i.down).snd)
      ((h _).trans (q.toOrderHom.monotone (OrderDual.ofDual i.down).fst_le_snd))) from
      fun _ _ e ↦ ⟨p.toOrderHom.monotone e.1, q.toOrderHom.monotone e.2⟩))

lemma IsSimplex.split {f : shape.obj n ⟶ C} (hf : IsSimplex E f)
    (p q : m ⟶ n) (h : ∀ i, p.toOrderHom i ≤ q.toOrderHom i) :
    IsSimplex E (splitShape p q h ≫ f) where
  mem a j ha := hf.mem (a ≫ p) (q.toOrderHom j) ((h _).trans (q.toOrderHom.monotone ha))
  cartesian a b hab := hf.cartesian (a ≫ p) (b ≫ q) ((h _).trans (q.toOrderHom.monotone hab))

namespace factorization

/-- Inclusion of the long edge in the shape of a triangle. -/
abbrev long : shape.{u}.obj ⦋1⦌ ⟶ shape.obj ⦋2⦌ :=
  shape.map (SimplexCategory.δ 1)

/-- Collapse the square [0,2], [0,1], [1,2], [1,1] to the apex [0,1]. -/
def collapse : shape.{u}.obj ⦋2⦌ ⟶ shape.obj ⦋1⦌ :=
  splitShape (SimplexCategory.σ 0) (SimplexCategory.σ 1) (by decide)

lemma collapse_simplex {f : shape.obj ⦋1⦌ ⟶ C} (hf : IsSimplex E f) :
    IsSimplex E (collapse ≫ f) := hf.split _ _ _

/-- At time zero enlarge the interval to its image on the long edge. -/
def push (t : Fin 2) (v : Index.{u} ⦋2⦌) : Index.{u} ⦋2⦌ :=
  if t = 0 then
    let i := (OrderDual.ofDual v.down).fst
    let j := (OrderDual.ofDual v.down).snd
    interval (n := ⦋2⦌) ((SimplexCategory.δ 1).toOrderHom ((SimplexCategory.σ 0).toOrderHom i))
      ((SimplexCategory.δ 1).toOrderHom ((SimplexCategory.σ 1).toOrderHom j))
      ((SimplexCategory.δ 1).toOrderHom.monotone
        (((by decide : ∀ k : Fin 3, (SimplexCategory.σ 0).toOrderHom k ≤
          (SimplexCategory.σ 1).toOrderHom k) i).trans
            ((SimplexCategory.σ 1).toOrderHom.monotone (OrderDual.ofDual v.down).fst_le_snd)))
  else v

lemma push_mono {s t : Fin 2} {v w : Index.{u} ⦋2⦌}
    (h : s ≤ t) (e : v ≤ w) : push s v ≤ push t w := by
  have hw : push 0 v ≤ v :=
    ⟨(by decide : ∀ i : Fin 3, (SimplexCategory.δ 1).toOrderHom
        ((SimplexCategory.σ 0).toOrderHom i) ≤ i) _,
     (by decide : ∀ j : Fin 3, j ≤ (SimplexCategory.δ 1).toOrderHom
        ((SimplexCategory.σ 1).toOrderHom j)) _⟩
  fin_cases s <;> fin_cases t
  · exact ⟨(SimplexCategory.δ 1).toOrderHom.monotone
      ((SimplexCategory.σ 0).toOrderHom.monotone e.1),
      (SimplexCategory.δ 1).toOrderHom.monotone ((SimplexCategory.σ 1).toOrderHom.monotone e.2)⟩
  · exact hw.trans e
  · exact False.elim (by revert h; decide)
  · exact e


/-- The collapse fixes the long edge. -/
@[reassoc (attr := simp)]
lemma long_collapse : long.{u} ≫ collapse = 𝟙 _ := by
  apply leg_ext <;> apply nerve.hom_ext_of_preorder <;> intro z <;>
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z <;> fin_cases j <;> rfl

/-- Deform the collapsed triangle back to the original one. -/
def slide : shape.{u}.obj ⦋2⦌ ⊗ Δ[1] ⟶ shape.obj ⦋2⦌ where
  app _ := ↾fun s ↦ (show Monotone (fun i ↦ push (s.2.down.toOrderHom i) (s.1.obj i))
    from fun _ _ e ↦ push_mono (s.2.down.toOrderHom.monotone e) (s.1.monotone e)).functor
  naturality _ _ _ := rfl

/-- The strong deformation retraction to the long edge. -/
noncomputable def deformation : Homotopy (collapse.{u} ≫ long) (𝟙 _) :=
  .mk' slide rfl rfl

lemma slide_long : long.{u} ▷ Δ[1] ≫ slide = fst _ _ ≫ long := by
  apply nerve.hom_ext_of_preorder
  rintro ⟨z, t⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  rcases joint_surjective z with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y <;>
    fin_cases j <;> fin_cases k <;> rfl

lemma deformation_long : long.{u} ▷ Δ[1] ≫ deformation.h = fst _ _ ≫ long := by
  erw [deformation, Homotopy.mk'_h, slide_long]

end factorization

end SSet.corr
