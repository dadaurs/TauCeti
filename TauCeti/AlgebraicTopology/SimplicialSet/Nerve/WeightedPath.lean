/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.OverMap
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeightedHom
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Lifts to the weighted nerve of a diagram of exponentials

Let `Ψ : B ⥤ SSet` be a diagram and `K` a simplicial set. For `p : V ⟶ N(B)`, the simplicial set
of lifts of `p` to the weighted nerve of the diagram of the simplicial sets `Fun(K, Ψ b)` is
isomorphic to `Fun(K, Z)`, where `Z` is the simplicial set of lifts of `p` to the weighted nerve
of `Ψ`. For `K = Δ[1]`, an edge between lifts of `p` is a lift of `p` to the weighted nerve of the
diagram of arrows.

## Main definitions and results

* `CategoryTheory.Functor.weightedNerve.toPath`: the comparison map, an isomorphism by
  `isIso_toPath`.
* `CategoryTheory.Functor.weightedNerve.toPath_evalAt`: its compatibility with evaluation.
-/

public section

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SSet

namespace CategoryTheory.Functor.weightedNerve

variable {B : Type u} [Category.{v} B] {Ψ : B ⥤ SSet.{max u v}} {K V T : SSet.{max u v}}
  (p : V ⟶ nerve B)

/-- The exchange of the first two factors of a triple product. -/
private noncomputable def swap (V K T : SSet.{w}) : V ⊗ (K ⊗ T) ⟶ K ⊗ (V ⊗ T) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

private lemma swap_swap (V K T : SSet.{w}) : swap V K T ≫ swap K V T = 𝟙 _ := by
  unfold swap
  ext1
  · simp [comp_lift]
  · ext1 <;> simp [comp_lift]

private lemma swap_naturality (V K : SSet.{w}) {T T' : SSet.{w}} (f : T ⟶ T') :
    V ◁ K ◁ f ≫ swap V K T' = swap V K T ≫ K ◁ V ◁ f := by
  unfold swap
  ext1
  · simp [comp_lift]
  · ext1 <;> simp [comp_lift]

variable (Ψ K) in
/-- The comparison map from the simplicial set of lifts to the weighted nerve of a diagram of
exponentials to the exponential of the simplicial set of lifts. -/
noncomputable def toPath : (ihomOver (π (Ψ ⋙ ihom K)) p : SSet) ⟶
    (ihom K).obj (ihomOver (π Ψ) p : SSet) :=
  MonoidalClosed.curry (ihomOver.homEquiv.symm
    ⟨swap _ _ _ ≫ K ◁ (ihomOver.homEquiv (𝟙 _)).val ≫ ev Ψ K, by
      rw [Category.assoc, Category.assoc, ev_π, whiskerLeft_snd_assoc,
        (ihomOver.homEquiv _).property, swap, lift_snd_assoc, lift_fst_assoc]⟩)

private lemma homEquiv_uncurry_comp_toPath (φ : T ⟶ ihomOver (π (Ψ ⋙ ihom K)) p) :
    (ihomOver.homEquiv (MonoidalClosed.uncurry (φ ≫ toPath Ψ K p))).val =
      swap _ _ _ ≫ K ◁ (ihomOver.homEquiv φ).val ≫ ev Ψ K := by
  rw [toPath, ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry,
    ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply, reassoc_of% swap_naturality,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← ihomOver.homEquiv_comp_coe, Category.comp_id]

instance isIso_toPath : IsIso (toPath Ψ K p) := by
  refine isIso_of_yoneda_map_bijective _ fun T ↦ ⟨fun φ φ' h ↦ ?_, fun χ ↦ ?_⟩
  · refine ihomOver.hom_ext (hom_ext_ev ?_ ?_)
    · rw [(ihomOver.homEquiv _).property, (ihomOver.homEquiv _).property]
    · have h₁ := homEquiv_uncurry_comp_toPath p φ
      replace h : φ ≫ toPath Ψ K p = φ' ≫ toPath Ψ K p := h
      rw [h, homEquiv_uncurry_comp_toPath] at h₁
      have h₂ := congrArg (swap _ _ _ ≫ ·) h₁
      rw [reassoc_of% swap_swap, reassoc_of% swap_swap] at h₂
      exact h₂.symm
  · have hg : (swap _ _ _ ≫ (ihomOver.homEquiv (MonoidalClosed.uncurry χ)).val) ≫ π Ψ =
        snd _ _ ≫ fst _ _ ≫ p := by
      rw [Category.assoc, (ihomOver.homEquiv _).property, swap, lift_fst_assoc, Category.assoc]
    refine ⟨ihomOver.homEquiv.symm ⟨curry _ _ hg, curry_π _ _ hg⟩,
      MonoidalClosed.uncurry_injective (ihomOver.hom_ext ?_)⟩
    refine (homEquiv_uncurry_comp_toPath p _).trans ?_
    rw [Equiv.apply_symm_apply, whiskerLeft_curry_ev, reassoc_of% swap_swap]

variable (Ψ) in
/-- Evaluation at a vertex, as a natural transformation of diagrams. -/
@[expose, simps]
noncomputable def evalAtDiagram (k : K _⦋0⦌) : Ψ ⋙ ihom K ⟶ Ψ where
  app b := evalAt k (Ψ.obj b)
  naturality _ _ f := ihom_map_evalAt k (Ψ.map f)

lemma map_evalAtDiagram (k : K _⦋0⦌) :
    map (evalAtDiagram Ψ k) = lift (SSet.const k) (𝟙 _) ≫ ev Ψ K := by
  refine hom_ext_push (by rw [map_π, Category.assoc, ev_π, lift_snd_assoc, Category.id_comp])
    fun n v b t ht ↦ ?_
  rw [map_π] at ht
  rw [← push_comp_app _ _ ht, evalAtDiagram_app, evalAt_eq, ← Category.assoc, comp_lift, comp_const]
  refine (congrArg (fun w ↦ lift (SSet.const k) w ≫ (ihom.ev K).app (Ψ.obj b))
    (Category.comp_id (push v t ht))).trans ?_
  refine (push_comp_ev _ _ _ ht).symm.trans (push_congr ?_ _ _)
  rw [comp_lift_assoc, comp_const, Category.comp_id]

lemma toPath_evalAt (k : K _⦋0⦌) :
    toPath Ψ K p ≫ evalAt k _ = ihomOver.map (map (evalAtDiagram Ψ k)) (map_π _) p := by
  refine ihomOver.hom_ext ?_
  rw [toPath, curry_evalAt, ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply,
    ← Category.id_comp (ihomOver.map _ _ _), ihomOver.homEquiv_comp_map_coe, map_evalAtDiagram,
    comp_lift_assoc, Category.comp_id, comp_const]
  have h : _ ◁ lift (SSet.const k) (𝟙 _) ≫ swap V K (ihomOver (π (Ψ ⋙ ihom K)) p) =
      lift (SSet.const k) (𝟙 _) := by
    unfold swap
    ext1
    · simp [comp_lift]
    · ext1 <;> simp [comp_lift]
  rw [reassoc_of% h, lift_whiskerLeft_assoc, Category.id_comp]

/-- The value of the comparison map at the vertex given by a lift `t`: it is the map obtained by
evaluating the paths of `t`. -/
lemma toPath_app_obj₀Equiv_symm (t : {t : V ⟶ (Ψ ⋙ ihom K).weightedNerve // t ≫ π _ = p}) :
    (toPath Ψ K p).app _ (ihomOver.obj₀Equiv.symm t) = (ihomObj₀Equiv _ _).symm
      (ihomOver.homEquiv.symm ⟨lift (snd V K) (fst V K ≫ t.val) ≫ ev Ψ K, by
        rw [Category.assoc, ev_π, lift_snd_assoc, Category.assoc, t.property]⟩) := by
  refine (ihomObjEquiv K _).injective ?_
  rw [ihomObjEquiv_ihomObj₀Equiv_symm, ihomObjEquiv_apply, ← yonedaEquiv_symm_comp]
  refine ihomOver.hom_ext ?_
  rw [homEquiv_uncurry_comp_toPath, ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply,
    yonedaEquiv_symm_zero, ihomOver.homEquiv_const_coe, ← Category.assoc, ← Category.assoc]
  congr 1

end CategoryTheory.Functor.weightedNerve

end
