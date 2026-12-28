/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic

/-!
# The cylinder of a cocone

A morphism of cocones under a diagram `K ⟶ C` is a map `K ⋆ Δ[1] ⟶ C`. It gives a homotopy between
the two cocones which is constant on `K`, by composition with the collapse
`SSet.join.coneCylinder : (K ⋆ Δ[0]) ⊗ Z ⟶ K ⋆ Z` for `Z = Δ[1]`.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.join

variable (K Z : SSet.{u})

/-- The join data of the collapse `(K ⋆ Δ[0]) ⊗ Z ⟶ K ⋆ Z`. -/
private noncomputable def coneCylinderData : JoinData (join K Δ[0] ⊗ Z) K Z :=
  ⟨((univ K Δ[0]).precomp (fst _ Z)).p, ((univ K Δ[0]).precomp (fst _ Z)).left,
    (joinFiber _ _).ι ≫ snd _ _⟩

private lemma coneCylinderData_p :
    (coneCylinderData K Z).p = fst (join K Δ[0]) Z ≫ π K Δ[0] := by
  rw [coneCylinderData, JoinData.precomp_p, univ_p]

/-- The collapse `(K ⋆ Δ[0]) ⊗ Z ⟶ K ⋆ Z` which is the projection to `K` on `K ⊗ Z` and the
projection to `Z` over the cone point. -/
noncomputable def coneCylinder : join K Δ[0] ⊗ Z ⟶ join K Z :=
  homEquiv.symm (coneCylinderData K Z)

variable {K Z}

/-- The collapse is the inclusion of `K` on `K ⊗ Z`. -/
@[reassoc]
lemma lift_inl_coneCylinder {X : SSet.{u}} (f : X ⟶ K) (g : X ⟶ Z) :
    lift (f ≫ inl _ _) g ≫ coneCylinder K Z = f ≫ inl _ _ := by
  have h : Subcomplex.range (lift (f ≫ inl K Δ[0]) g) ≤ joinFiber (coneCylinderData K Z).p 0 :=
    (range_le_joinFiber_iff _ _ _).2 (by simp [coneCylinderData_p])
  rw [coneCylinder, comp_homEquiv_symm_left _ h, ← Category.assoc]
  refine congrArg (· ≫ inl K Z) ?_
  ext n x
  exact (JoinData.precomp_left_app _ _ _ _).trans (univ_left_app_inl_app (f.app _ x) _)

/-- The collapse is the projection to `Z` over the cone point. -/
@[reassoc]
lemma lift_inr_coneCylinder {X : SSet.{u}} (f : X ⟶ Δ[0]) (g : X ⟶ Z) :
    lift (f ≫ inr _ _) g ≫ coneCylinder K Z = g ≫ inr _ _ := by
  have h : Subcomplex.range (lift (f ≫ inr K Δ[0]) g) ≤ joinFiber (coneCylinderData K Z).p 1 :=
    (range_le_joinFiber_iff _ _ _).2 (by simp [coneCylinderData_p])
  rw [coneCylinder, comp_homEquiv_symm_right _ h, ← Category.assoc]
  exact congrArg (· ≫ inr K Z) ((Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))

/-- The ends of the cylinder of a cocone are the two cocones. -/
@[reassoc]
lemma lift_id_const_coneCylinder (z : Δ[0] ⟶ Z) :
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ z) ≫ coneCylinder K Z = map (𝟙 K) z := by
  apply homEquiv.injective
  have h : map (𝟙 K) z = 𝟙 _ ≫ map (𝟙 K) z := (Category.id_comp _).symm
  rw [homEquiv_comp, h, homEquiv_comp_map, coneCylinder, Equiv.apply_symm_apply, homEquiv_id]
  refine JoinData.ext (by simp [coneCylinderData_p]) (fun _ _ _ _ ↦ ?_) (fun _ _ _ _ ↦ ?_)
  · rw [JoinData.precomp_left_app, JoinData.postcomp_left_app]
    exact JoinData.precomp_left_app _ _ _ _
  · rw [JoinData.precomp_right_app, JoinData.postcomp_right_app]
    exact congrArg (z.app _) (stdSimplex.ext _ _ fun _ ↦ Fin.ext (by lia))

end SSet.join
