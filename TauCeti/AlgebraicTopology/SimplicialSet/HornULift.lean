/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift

/-!
# Universe lifts of horns

The universe lift of a horn is the horn in the larger universe (`SSet.hornUliftIso`), compatibly
with the inclusions in the standard simplex (`SSet.hornUliftIso_hom_ι`). Consequently horns in a
universe lift are the horns of the original simplicial set, with the same edges
(`SSet.hornUliftIso_inv_app_edge`).
-/

public section

open CategoryTheory Simplicial Opposite

universe v u

namespace SSet

/-- The universe lift of a horn is the horn in the larger universe. -/
@[expose]
def hornUliftIso (n : ℕ) (k : Fin (n + 1)) :
    uliftFunctor.{v, u}.obj (Λ[n, k] : SSet.{u}) ≅ (Λ[n, k] : SSet.{max u v}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun x := ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun x := ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- The universe lift of the inclusion of a horn is the inclusion of the horn. -/
@[reassoc]
lemma hornUliftIso_hom_ι (n : ℕ) (k : Fin (n + 1)) :
    (hornUliftIso.{v, u} n k).hom ≫ Λ[n, k].ι =
      uliftFunctor.{v, u}.map Λ[n, k].ι ≫ stdSimplexUliftIso.{u, v}.hom.app ⦋n⦌ := by
  ext m x
  exact (stdSimplexUliftIso_hom_app_app_apply.{u, v} ⦋n⦌ m
    ((uliftFunctor.{v, u}.map Λ[n, k].ι).app m x)).symm

@[reassoc]
lemma hornUliftIso_inv_ι (n : ℕ) (k : Fin (n + 1)) :
    (hornUliftIso.{v, u} n k).inv ≫ uliftFunctor.{v, u}.map Λ[n, k].ι =
      Λ[n, k].ι ≫ stdSimplexUliftIso.{u, v}.inv.app ⦋n⦌ := by
  rw [Iso.inv_comp_eq, hornUliftIso_hom_ι_assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- The inclusion of a horn is isomorphic to its universe lift, as an arrow. -/
def hornιUliftIso (n : ℕ) (k : Fin (n + 1)) :
    Arrow.mk (uliftFunctor.{v, u}.map Λ[n, k].ι) ≅ Arrow.mk (Λ[n, k] : Subcomplex.{max u v} _).ι :=
  Arrow.isoMk (hornUliftIso n k) (stdSimplexUliftIso.app ⦋n⦌) (hornUliftIso_hom_ι n k)

lemma hornUliftIso_inv_app_edge (n : ℕ) (k a b : Fin (n + 1)) (hab : a ≤ b)
    (H : Finset.card {k, a, b} ≤ n) :
    (hornUliftIso.{v, u} n k).inv.app _ (horn.edge n k a b hab H) =
      ULift.up (horn.edge n k a b hab H) :=
  rfl

end SSet
