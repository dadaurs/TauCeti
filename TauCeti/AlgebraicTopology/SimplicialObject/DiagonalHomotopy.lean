/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial
public import TauCeti.AlgebraicTopology.SimplicialObject.Homotopy

/-!
# Passing simplicial homotopies to the diagonal

An outer simplicial homotopy of maps of bisimplicial objects gives a simplicial homotopy
on the diagonal. Its `i`-th map in degree `n` combines the outer homotopy map with the inner
`i`-th degeneracy. This applies, in particular, to the contraction of a simplicial diagram
of polynomial resolutions after forgetting to sets.
-/

public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace Homotopy

private def simultaneous {M N : SimplicialObject C} (f : M ⟶ N)
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) : M.obj n ⟶ N.obj m :=
  f.app n ≫ N.map θ

private lemma simultaneous_comp {M N L : SimplicialObject C} (f : M ⟶ N) (g : N ⟶ L)
    {n m k : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (η : m ⟶ k) :
    simultaneous f θ ≫ simultaneous g η = simultaneous (f ≫ g) (θ ≫ η) := by
  simp only [simultaneous, NatTrans.comp_app, Functor.map_comp, Category.assoc,
    NatTrans.naturality_assoc]

private lemma simultaneous_id {M N : SimplicialObject C} (f : M ⟶ N)
    (n : SimplexCategoryᵒᵖ) : simultaneous f (𝟙 n) = f.app n := by
  simp [simultaneous]

private abbrev unitSimplex : SimplicialObject SimplexCategoryᵒᵖ := 𝟭 _

private abbrev unitHomotopy := Homotopy.refl (𝟙 unitSimplex)

variable {X Y : SimplicialObject (SimplicialObject C)} {f g : X ⟶ Y}

/-- The homotopy on the diagonal induced by a homotopy in the outer simplicial direction. -/
def diag (H : Homotopy f g) :
    Homotopy ((SimplicialObject.diag C).map f) ((SimplicialObject.diag C).map g) where
  h i := simultaneous (H.h i) (unitHomotopy.h i)
  h_zero_comp_δ_zero n := by
    change simultaneous (H.h (0 : Fin (n + 1))) (unitHomotopy.h 0) ≫
      simultaneous (Y.δ 0) (unitSimplex.δ 0) = (g.app _).app _
    rw [simultaneous_comp, H.h_zero_comp_δ_zero, unitHomotopy.h_zero_comp_δ_zero,
      NatTrans.id_app, simultaneous_id]
  h_last_comp_δ_last n := by
    change simultaneous (H.h (Fin.last n)) (unitHomotopy.h (Fin.last n)) ≫
      simultaneous (Y.δ (Fin.last (n + 1))) (unitSimplex.δ (Fin.last (n + 1))) =
        (f.app _).app _
    rw [simultaneous_comp, H.h_last_comp_δ_last, unitHomotopy.h_last_comp_δ_last,
      NatTrans.id_app, simultaneous_id]
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    change simultaneous (H.h j.succ) (unitHomotopy.h j.succ) ≫
      simultaneous (Y.δ i.castSucc) (unitSimplex.δ i.castSucc) =
      simultaneous (X.δ i) (unitSimplex.δ i) ≫ simultaneous (H.h j) (unitHomotopy.h j)
    rw [simultaneous_comp, simultaneous_comp, H.h_succ_comp_δ_castSucc_of_lt i j hij,
      unitHomotopy.h_succ_comp_δ_castSucc_of_lt i j hij]
  h_succ_comp_δ_castSucc_succ j := by
    change simultaneous (H.h j.succ) (unitHomotopy.h j.succ) ≫
      simultaneous (Y.δ j.castSucc.succ) (unitSimplex.δ j.castSucc.succ) =
      simultaneous (H.h j.castSucc) (unitHomotopy.h j.castSucc) ≫
        simultaneous (Y.δ j.castSucc.succ) (unitSimplex.δ j.castSucc.succ)
    rw [simultaneous_comp, simultaneous_comp, H.h_succ_comp_δ_castSucc_succ,
      unitHomotopy.h_succ_comp_δ_castSucc_succ]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    change simultaneous (H.h j.castSucc) (unitHomotopy.h j.castSucc) ≫
      simultaneous (Y.δ i.succ) (unitSimplex.δ i.succ) =
      simultaneous (X.δ i) (unitSimplex.δ i) ≫ simultaneous (H.h j) (unitHomotopy.h j)
    rw [simultaneous_comp, simultaneous_comp, H.h_castSucc_comp_δ_succ_of_lt i j hji,
      unitHomotopy.h_castSucc_comp_δ_succ_of_lt i j hji]
  h_comp_σ_castSucc_of_le i j hij := by
    change simultaneous (H.h j) (unitHomotopy.h j) ≫
      simultaneous (Y.σ i.castSucc) (unitSimplex.σ i.castSucc) =
      simultaneous (X.σ i) (unitSimplex.σ i) ≫
        simultaneous (H.h j.succ) (unitHomotopy.h j.succ)
    rw [simultaneous_comp, simultaneous_comp, H.h_comp_σ_castSucc_of_le i j hij,
      unitHomotopy.h_comp_σ_castSucc_of_le i j hij]
  h_comp_σ_succ_of_lt i j hji := by
    change simultaneous (H.h j) (unitHomotopy.h j) ≫
      simultaneous (Y.σ i.succ) (unitSimplex.σ i.succ) =
      simultaneous (X.σ i) (unitSimplex.σ i) ≫
        simultaneous (H.h j.castSucc) (unitHomotopy.h j.castSucc)
    rw [simultaneous_comp, simultaneous_comp, H.h_comp_σ_succ_of_lt i j hji,
      unitHomotopy.h_comp_σ_succ_of_lt i j hji]

@[simp]
lemma diag_h (H : Homotopy f g) {n : ℕ} (i : Fin (n + 1)) :
    H.diag.h i = (H.h i).app (op ⦋n⦌) ≫ (Y _⦋n + 1⦌).σ i := by
  change (H.h i).app _ ≫ (Y _⦋n + 1⦌).map (unitSimplex.σ i ≫ 𝟙 _) = _
  rw [Category.comp_id]
  rfl

end Homotopy

namespace HomotopyEquiv

variable {X Y : SimplicialObject (SimplicialObject C)}

/-- The diagonal carries outer simplicial homotopy equivalences to simplicial homotopy
equivalences. -/
def diag (e : HomotopyEquiv X Y) :
    HomotopyEquiv ((SimplicialObject.diag C).obj X) ((SimplicialObject.diag C).obj Y) where
  hom := (SimplicialObject.diag C).map e.hom
  inv := (SimplicialObject.diag C).map e.inv
  homotopyHomInvId := (e.homotopyHomInvId.diag.congrLeft
    ((SimplicialObject.diag C).map_comp e.hom e.inv)).congrRight
      ((SimplicialObject.diag C).map_id X)
  homotopyInvHomId := (e.homotopyInvHomId.diag.congrLeft
    ((SimplicialObject.diag C).map_comp e.inv e.hom)).congrRight
      ((SimplicialObject.diag C).map_id Y)

@[simp]
lemma diag_hom (e : HomotopyEquiv X Y) :
    e.diag.hom = (SimplicialObject.diag C).map e.hom := (rfl)

@[simp]
lemma diag_inv (e : HomotopyEquiv X Y) :
    e.diag.inv = (SimplicialObject.diag C).map e.inv := (rfl)

end HomotopyEquiv

end CategoryTheory.SimplicialObject
