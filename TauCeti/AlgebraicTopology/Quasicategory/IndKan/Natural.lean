/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Fiber

/-!
# Extending natural transformations from a generating subcategory

Suppose that restriction of a subquasicategory of functors is a trivial fibration.
Between any two functors in it, a natural transformation of their restrictions lifts
with strict agreement on the given subcategory. Equivalences lift to equivalences.
-/

public section

universe u

open CategoryTheory MonoidalClosed MorphismProperty Simplicial

namespace SSet

variable {A C D : SSet.{u}} {S : ((ihom C).obj D).Subcomplex} [Quasicategory (S : SSet)]
  {i : A ⟶ C} {F G : C ⟶ D}

/-- A prescribed edge of restricted functors extends to an edge of the original functors.
The lift can be taken to be an equivalence exactly when the input is one. -/
theorem exists_edge_pre_app_of_rlp
    (h : (monomorphisms SSet.{u}).rlp (S.ι ≫ (pre i).app D))
    (hF : (ihomObj₀Equiv C D).symm F ∈ S.obj _)
    (hG : (ihomObj₀Equiv C D).symm G ∈ S.obj _)
    (α : Edge ((ihomObj₀Equiv A D).symm (i ≫ F)) ((ihomObj₀Equiv A D).symm (i ≫ G))) :
    ∃ β : Edge ((ihomObj₀Equiv C D).symm F) ((ihomObj₀Equiv C D).symm G),
      (β.map ((pre i).app D)).edge = α.edge ∧ (β.IsEquivalence ↔ α.IsEquivalence) := by
  let p := S.ι ≫ (pre i).app D
  let x : (S : SSet) _⦋0⦌ := ⟨_, hF⟩
  let y : (S : SSet) _⦋0⦌ := ⟨_, hG⟩
  have hx : p.app _ x = (ihomObj₀Equiv A D).symm (i ≫ F) :=
    pre_app_app_ihomObj₀Equiv_symm i F
  have hy : p.app _ y = (ihomObj₀Equiv A D).symm (i ≫ G) :=
    pre_app_app_ihomObj₀Equiv_symm i G
  obtain ⟨e, he⟩ := exists_edge_map_eq_of_rlp_monomorphisms (p := p) h
    (α.ofEq hx.symm hy.symm)
  have ee : ((e.map S.ι).map ((pre i).app D)).edge = α.edge :=
    (e.map_map_edge_of_comp_eq (rfl : S.ι ≫ (pre i).app D = p)).trans
      ((congrArg Edge.edge he).trans (α.ofEq_edge _ _))
  refine ⟨e.map S.ι, ee, fun hβ ↦ (Edge.isEquivalence_iff_of_edge_eq ee).1 (hβ.map _), ?_⟩
  intro hα
  have := ((rlp_monomorphisms_iff (p := p)).1 h).1
  have he' : (e.map p).IsEquivalence := by
    rw [he, Edge.isEquivalence_ofEq_iff]
    exact hα
  exact ((Edge.isEquivalence_map_iff_of_rightFibration p e).1 he').map _

/-- If restriction of a class of functors is a trivial fibration, natural isomorphisms
on the restricted functors suffice to compare members of the class. -/
theorem QCat.nonempty_iso_of_rlp_pre_app {A C D : QCat.{u}}
    {S : ((ihom C.obj).obj D.obj).Subcomplex} [Quasicategory (S : SSet)] {i : A ⟶ C}
    {F G : C ⟶ D} (h : (monomorphisms SSet.{u}).rlp (S.ι ≫ (pre i.hom).app D.obj))
    (hF : (ihomObj₀Equiv C.obj D.obj).symm F.hom ∈ S.obj _)
    (hG : (ihomObj₀Equiv C.obj D.obj).symm G.hom ∈ S.obj _) (e : i ≫ F ≅ i ≫ G) :
    Nonempty (F ≅ G) := by
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e
  obtain ⟨β, -, hβ⟩ := exists_edge_pre_app_of_rlp h hF hG α
  exact nonempty_iso_of_isEquivalence (hβ.2 hα)

end SSet
