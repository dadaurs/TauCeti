/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FiniteProducts
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Inert

/-!
# Tuples in a quasicategory with finite products

Let `C` be a quasicategory with finite products. Then every map of finite pointed sets has Cartesian
lifts to tuples of objects of `C` (`SSet.tuple.exists_isCartesian_lift_of_hasFiniteProducts`): the
lift of `α : ⟨n⟩ ⟶ ⟨m⟩` with target `(Yⱼ)` is `(∏_{α(j) = i} Yⱼ)ᵢ`. Consequently, for a geometric
setup `(C, E)`, the projection `Corr(C, E)^⊗ ⟶ N(Fin_*)` is a coCartesian fibration
(`SSet.corrOperad.coCartesianFibration_proj`).

## References

* J. Lurie, *Higher Algebra*, Proposition 2.4.3.3 and Remark 2.4.3.4.
* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace SSet

/-- A map which preserves finite products sends the limit cones over finite sets to limit cones. -/
lemma PreservesFiniteProducts.isLimitCone_comp {C D : SSet.{u}} (F : C ⟶ D)
    [PreservesFiniteProducts F] {J : Type u} [Finite J]
    {p : (Functor.const SimplexCategoryᵒᵖ).obj J ⟶ C} {c : (slice p) _⦋0⦌}
    (hc : slice.IsLimit p c) : IsLimitCone ((slice.objEquiv c).val ≫ F) := by
  have h := (slice.isLimit_iff_isLimitCone _).1 (isLimit_map (F := F) rfl hc)
  rw [slice.objEquiv_map_app_coe] at h
  simpa using h

namespace tuple

open finPointedOp

variable {C : SSet.{u}}

/-- The preimages of an element under a map of pointed sets. -/
abbrev Preimage {k k' : finPointedOp.{u} _⦋0⦌} (e : finPointedOp.Edge k k') (x : ℕ) : Type u :=
  ULift.{u} {a : ℕ // IsValid k' a ∧ edgeAct e.edge a = x}

instance {k k' : finPointedOp.{u} _⦋0⦌} (e : finPointedOp.Edge k k') (x : ℕ) :
    Finite (Preimage e x) := by
  have : Finite {a : ℕ // IsValid k' a ∧ edgeAct e.edge a = x} :=
    Set.Finite.subset (Set.finite_lt_nat _) (t := {a | IsValid k' a ∧ edgeAct e.edge a = x})
      fun a (ha : IsValid k' a ∧ edgeAct e.edge a = x) ↦
        (ha.1.symm.trans_lt (FinPointed.Hom.act_lt _ _) :)
  infer_instance

private lemma inr_edgeCone_app_edge {k k' : finPointedOp.{u} _⦋0⦌} (e : finPointedOp.Edge k k')
    (s : Δ[0] _⦋1⦌) : (join.inr Δ[0] Δ[0] ≫ edgeCone e.edge).app _ s = finPointedOp.σ 0 k' := by
  obtain rfl : s = Δ[0].σ 0 (stdSimplex.obj₀Equiv.symm 0) :=
    stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
  rw [σ_naturality_apply, NatTrans.comp_app, ConcreteCategory.comp_apply, edgeCone_app_inr]

/-- The coordinate of a map of pointed sets at an element `x`, whose shape is the set of preimages
of `x`. -/
noncomputable def coordinateOfPreimages {k k' : finPointedOp.{u} _⦋0⦌} (e : finPointedOp.Edge k k')
    {x : ℕ} (hx : IsElement (edgeCone e.edge) x) : Coordinate (edgeCone e.edge) x where
  shape := (Functor.const SimplexCategoryᵒᵖ).obj (Preimage e x)
  map := stdSimplex.isTerminalObj₀.from _
  num a := a.down.val
  compatible :=
    { left := fun f ↦ by
        rw [join.inl_map_assoc, Category.id_comp]
        obtain rfl : f = stdSimplex.edge 0 0 0 le_rfl :=
          stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
        exact hx
      right := fun (a : Preimage e x) ↦ by
        rw [join.inr_map_assoc, NatTrans.comp_app, ConcreteCategory.comp_apply,
          inr_edgeCone_app_edge]
        refine ⟨a.down.property.1, fun h ↦ hx.2 ?_⟩
        rw [← a.down.property.2]
        exact (congrArg (edgeAct e.edge) h).trans (edgeAct_zero _)
      mixed := fun p (l : Preimage e x) ↦ by
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, join.map_mixed, edgeCone_app_mixed]
        exact l.down.property.2 }
  existsUnique {Z} r z hz hr := by
    have hz' (f : Z _⦋1⦌) : edgeAct (finPointedOp.σ 0 k') (z (Z.δ 0 f)) = z (Z.δ 1 f) := by
      have h := (hz f).1
      rwa [NatTrans.comp_app, ConcreteCategory.comp_apply, inr_edgeCone_app_edge] at h
    have hv (v : Z _⦋0⦌) : IsValid k' (z v) := by
      have h := hz' (Z.σ 0 v)
      have h₀ : Z.δ 0 (Z.σ 0 v) = v := δ_comp_σ_self_apply 0 v
      have h₁ : Z.δ 1 (Z.σ 0 v) = v := δ_comp_σ_succ_apply 0 v
      rwa [h₀, h₁] at h
    have hx (v : Z _⦋0⦌) : edgeAct e.edge (z v) = x := by
      have h := hr (stdSimplex.obj₀Equiv.symm 0) v
      rwa [edgeCone_app_mixed] at h
    let t : π₀ Z → Preimage e x := π₀.lift (fun v ↦ ⟨z v, hv v, hx v⟩) fun x₀ x₁ f ↦ by
      have h := hz' f.edge
      rw [f.src_eq, f.tgt_eq, hv x₁] at h
      exact ULift.ext (Subtype.ext h.symm)
    refine ⟨(homConstEquiv _ _).symm t, ⟨stdSimplex.isTerminalObj₀.hom_ext _ _, fun v ↦ ?_⟩,
      fun s hs ↦ ?_⟩
    · have h := homConstEquiv_apply_mk (Preimage e x) ((homConstEquiv _ _).symm t) v
      rw [Equiv.apply_symm_apply] at h
      exact (congrArg (fun a : Preimage e x ↦ a.down.val) h).symm
    · refine (homConstEquiv _ _).injective (funext (π₀.rec fun v ↦ ?_))
      rw [Equiv.apply_symm_apply, homConstEquiv_apply_mk]
      exact ULift.ext (Subtype.ext (hs.2 v))

/-- If `C` has finite products, then every map of pointed sets has Cartesian lifts to tuples. These
lifts are preserved by the maps `C ⟶ D` which preserve finite products. -/
theorem exists_isCartesian_lift_of_hasFiniteProducts [HasFiniteProducts C]
    {k : finPointedOp.{u} _⦋0⦌} (y : (tuple C) _⦋0⦌) (e : finPointedOp.Edge k ((proj C).app _ y)) :
    ∃ (w : (tuple C) _⦋0⦌) (f : (tuple C).Edge w y), f.IsCartesian (proj C) ∧
      (proj C).app _ f.edge = e.edge ∧ ∀ {D : SSet.{u}} (φ : C ⟶ D) [PreservesFiniteProducts φ],
        (f.map (map φ)).IsCartesian (proj D) := by
  have hq : yonedaEquiv.symm y ≫ proj C = join.inr _ _ ≫ edgeCone e.edge := by
    rw [inr_edgeCone, yonedaEquiv_symm_comp]
  choose γ hγ using fun (x : ℕ) (hx : IsElement (edgeCone e.edge) x) ↦
    HasFiniteProducts.exists_isLimit (J := Preimage e x)
      ((coordinateOfPreimages e hx).diagram _ hq)
  obtain ⟨w, f, hf, hfe, -, hf'⟩ := exists_isCartesian_lift y e hq
    (fun x hx ↦ coordinateOfPreimages e hx) (fun x hx ↦ (slice.objEquiv (γ x hx)).val)
    (fun x hx ↦ (slice.objEquiv (γ x hx)).property)
    fun x hx ↦ (slice.isLimit_iff_isLimitCone _).1 (hγ x hx)
  exact ⟨w, f, hf, hfe, fun φ _ ↦ hf' φ fun x hx ↦
    PreservesFiniteProducts.isLimitCone_comp (J := Preimage e x) φ (hγ x hx)⟩

end tuple

namespace corrOperad

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} [Quasicategory C]

/-- For a geometric setup `(C, E)` such that `C` has finite products, the projection from
correspondences of tuples to finite pointed sets is a coCartesian fibration. -/
theorem coCartesianFibration_proj [HasFiniteProducts C] (hE : IsGeometricSetup C E) :
    CoCartesianFibration (proj C E) :=
  haveI := innerFibration_proj hE
  { exists_isCoCartesian_lift := fun {x _} e ↦ by
      obtain ⟨w, f, hf, hfe, -⟩ :=
        tuple.exists_isCartesian_lift_of_hasFiniteProducts (corr.obj x) (edgeOp e)
      obtain ⟨y, g, hg, hge, -⟩ := exists_isCoCartesian_lift_of_isCartesian hE e f hf hfe
      exact ⟨y, g, hg, hge⟩ }

end corrOperad

end SSet
