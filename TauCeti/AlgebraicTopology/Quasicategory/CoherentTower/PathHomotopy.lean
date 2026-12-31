/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Realization
public import TauCeti.AlgebraicTopology.Quasicategory.MapCategory

/-!
# Homotopies from coherent paths

A map `p : K ⟶ Fun(J, X)`, where `J` is the walking coherent isomorphism, is a coherent path between
two maps `K ⟶ X`. By restriction to the generating edge of `J` it yields a homotopy which represents
a natural equivalence, and every homotopy with this property arises in this way.

## Main definitions and results

* `SSet.coherentIso.pathHomotopy`: the homotopy given by a coherent path.
* `SSet.coherentIso.isIso_cls_pathHomotopy`: it represents a natural equivalence.
* `SSet.coherentIso.exists_pathHomotopy_h_eq`: homotopies which represent natural equivalences come
  from coherent paths.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet.coherentIso

variable {K L X : SSet.{u}}

private lemma ihomSwapEquiv_app (p : K ⟶ (ihom coherentIso).obj X) (x : coherentIso.{u} _⦋0⦌) :
    (ihomSwapEquiv coherentIso K X p).app _ x = (ihomObj₀Equiv K X).symm (p ≫ evalAt x X) := by
  apply (ihomObj₀Equiv K X).injective
  rw [Equiv.apply_symm_apply]
  exact ihomObj₀Equiv_ihomSwapEquiv_app p x

/-- The homotopy given by a coherent path of maps. -/
noncomputable def pathHomotopy (p : K ⟶ (ihom coherentIso).obj X) :
    Homotopy (p ≫ evalAt x₀ X) (p ≫ evalAt x₁ X) :=
  ihomEdgeEquiv _ _ ((hom.map (ihomSwapEquiv coherentIso K X p)).ofEq (ihomSwapEquiv_app p x₀)
    (ihomSwapEquiv_app p x₁))

lemma pathHomotopy_h (p : K ⟶ (ihom coherentIso).obj X) :
    (pathHomotopy p).h = uncurry (edgeInclusion ≫ ihomSwapEquiv coherentIso K X p) := by
  rw [pathHomotopy, ihomEdgeEquiv_apply_h]
  refine congrArg uncurry (yonedaEquiv.injective ?_)
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_edgeInclusion]
  exact Edge.ofEq_edge _ _ _

private lemma ihomSwapEquiv_naturality (k : L ⟶ K) (p : K ⟶ (ihom coherentIso).obj X) :
    ihomSwapEquiv coherentIso L X (k ≫ p) =
      ihomSwapEquiv coherentIso K X p ≫ (pre k).app X :=
  ihomSwapEquiv_comp k p

/-- Coherent paths are compatible with restriction. -/
lemma pathHomotopy_comp_h (k : L ⟶ K) (p : K ⟶ (ihom coherentIso).obj X) :
    (pathHomotopy (k ≫ p)).h = k ▷ _ ≫ (pathHomotopy p).h := by
  rw [pathHomotopy_h, pathHomotopy_h, ihomSwapEquiv_naturality, ← Category.assoc, uncurry_pre_app]

variable [Quasicategory X]

/-- The homotopy given by a coherent path represents a natural equivalence. -/
lemma isIso_cls_pathHomotopy (p : K ⟶ (ihom coherentIso).obj X) :
    IsIso (MapCategory.cls (pathHomotopy p)) := by
  rw [MapCategory.isIso_cls_iff_isEquivalence, pathHomotopy, Equiv.symm_apply_apply]
  exact (Edge.isEquivalence_ofEq_iff _ _).2
    (invStructHom.map (ihomSwapEquiv coherentIso K X p)).isEquivalence

/-- Every homotopy which represents a natural equivalence comes from a coherent path. -/
theorem exists_pathHomotopy_h_eq {f g : K ⟶ X} (H : Homotopy f g)
    (hH : IsIso (MapCategory.cls H)) : ∃ p : K ⟶ (ihom coherentIso).obj X,
      p ≫ evalAt x₀ X = f ∧ p ≫ evalAt x₁ X = g ∧ (pathHomotopy p).h = H.h := by
  let α := (ihomEdgeEquiv _ _).symm H
  obtain ⟨q, hq⟩ := (exists_extension_coherentIso_iff (yonedaEquiv.symm α.edge)).2 (by
    rw [Equiv.apply_symm_apply, Edge.isEquivalence_mk'_edge_iff]
    exact (MapCategory.isIso_cls_iff_isEquivalence H).1 hH)
  obtain ⟨p, rfl⟩ := (ihomSwapEquiv coherentIso K X).surjective q
  have hp : (pathHomotopy p).h = H.h := by
    rw [pathHomotopy_h, hq, ihomEdgeEquiv_symm_apply_edge, Equiv.symm_apply_apply, uncurry_curry]
  refine ⟨p, ?_, ?_, hp⟩
  · rw [← (pathHomotopy p).h₀, hp, H.h₀]
  · rw [← (pathHomotopy p).h₁, hp, H.h₁]

end SSet.coherentIso

end
