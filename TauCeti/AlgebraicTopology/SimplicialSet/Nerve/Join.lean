/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice

/-!
# Joins over the nerve of a preorder

Two maps `f : K ⟶ nerve P` and `g : L ⟶ nerve P` such that every value of `f` is at most every
value of `g` assemble to a map from the join of `K` and `L`. We determine when this map is a
monomorphism and describe its image: a chain lifts to the join as soon as its part below a cut
of `P` lifts to `K` and the remaining part lifts to `L`.

## Main declarations

* `CategoryTheory.nerve.joinDesc`: the map from the join.
* `CategoryTheory.nerve.mono_joinDesc`, `CategoryTheory.nerve.exists_comp_joinDesc`.
-/

@[expose] public section

universe u

open SSet Simplicial Opposite

namespace CategoryTheory.nerve

variable {K L : SSet.{u}} {P : Type u} [Preorder P]

/-- A vertex of a join is a vertex of one of the two factors. -/
lemma _root_.SSet.join.vertex_cases (v : (join K L) _⦋0⦌) :
    (∃ k, (join.inl K L).app _ k = v) ∨ ∃ l, (join.inr K L).app _ l = v := by
  by_cases hv : v ∈ (joinFiber (join.univ K L).p 0).obj _
  · exact .inl ⟨_, join.inl_app_univ_left_app v hv⟩
  · exact .inr ⟨_, join.inr_app_univ_right_app v ((notMem_joinFiber_zero_iff_mem_one _).1 hv)⟩

/-- The map from a join to the nerve of a preorder determined by its restrictions. -/
noncomputable def joinDesc (f : K ⟶ nerve P) (g : L ⟶ nerve P)
    (h : ∀ (k : K _⦋0⦌) (l : L _⦋0⦌), nerveEquiv (f.app _ k) ≤ nerveEquiv (g.app _ l)) :
    join K L ⟶ nerve P :=
  (coslice.homEquiv (homOfVertex
    (P := upperBounds (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (f.app _ k)))
    (fun l ↦ ⟨nerveEquiv (g.app _ l), by rintro _ ⟨k, rfl⟩; exact h k l⟩)
    (fun _ _ e ↦ le_of_edge g e) ≫ (upperBoundsCosliceIso f).hom)).val

section

variable (f : K ⟶ nerve P) (g : L ⟶ nerve P)
  (h : ∀ (k : K _⦋0⦌) (l : L _⦋0⦌), nerveEquiv (f.app _ k) ≤ nerveEquiv (g.app _ l))

@[reassoc (attr := simp)]
lemma inl_joinDesc : join.inl K L ≫ joinDesc f g h = f :=
  (coslice.homEquiv _).property

@[reassoc (attr := simp)]
lemma inr_joinDesc : join.inr K L ≫ joinDesc f g h = g := by
  unfold joinDesc
  rw [← coslice.comp_π]
  refine hom_ext_of_preorder fun x ↦ ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← nerveEquiv_upperBoundsCosliceIso_inv_app_coe,
    ← types_comp_apply, ← NatTrans.comp_app, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    nerveEquiv_homOfVertex_app]

@[simp]
lemma joinDesc_app_inl_app {n : SimplexCategoryᵒᵖ} (k : K.obj n) :
    (joinDesc f g h).app n ((join.inl K L).app n k) = f.app n k :=
  congrArg (fun F ↦ F.app n k) (inl_joinDesc f g h)

@[simp]
lemma joinDesc_app_inr_app {n : SimplexCategoryᵒᵖ} (l : L.obj n) :
    (joinDesc f g h).app n ((join.inr K L).app n l) = g.app n l :=
  congrArg (fun F ↦ F.app n l) (inr_joinDesc f g h)

variable {f g} in
/-- A map from a join is determined by its restrictions. -/
lemma eq_joinDesc {F : join K L ⟶ nerve P} (hf : join.inl K L ≫ F = f)
    (hg : join.inr K L ≫ F = g) : F = joinDesc f g h :=
  join_hom_ext_of_preorder (by rw [hf, inl_joinDesc]) (by rw [hg, inr_joinDesc])

variable (χ : P ⥤ Fin 2)

/-- If a cut of `P` separates the two maps, it recovers the projection of the join. -/
@[reassoc]
lemma joinDesc_toStdSimplex (h₀ : ∀ k : K _⦋0⦌, χ.obj (nerveEquiv (f.app _ k)) = 0)
    (h₁ : ∀ l : L _⦋0⦌, χ.obj (nerveEquiv (g.app _ l)) = 1) :
    joinDesc f g h ≫ toStdSimplex χ = join.π K L := by
  refine join.hom_ext_stdSimplex ?_ ?_
  · rw [inl_joinDesc_assoc, join.inl_π]
    refine stdSimplex.hom_ext fun k ↦ stdSimplex.ext _ _ fun i ↦ ?_
    obtain rfl := Fin.fin_one_eq_zero i
    exact (toStdSimplex_app_apply χ (f.app _ k) 0).trans (h₀ k)
  · rw [inr_joinDesc_assoc, join.inr_π]
    refine stdSimplex.hom_ext fun l ↦ stdSimplex.ext _ _ fun i ↦ ?_
    obtain rfl := Fin.fin_one_eq_zero i
    exact (toStdSimplex_app_apply χ (g.app _ l) 0).trans (h₁ l)

/-- If a cut of `P` separates two monomorphisms, the map from the join is a monomorphism. -/
lemma mono_joinDesc (h₀ : ∀ k : K _⦋0⦌, χ.obj (nerveEquiv (f.app _ k)) = 0)
    (h₁ : ∀ l : L _⦋0⦌, χ.obj (nerveEquiv (g.app _ l)) = 1) [Mono f] [Mono g] :
    Mono (joinDesc f g h) :=
  join.mono_of_mono_inl_of_mono_inr _ (toStdSimplex χ) (joinDesc_toStdSimplex f g h χ h₀ h₁)
    (by rw [inl_joinDesc]; infer_instance) (by rw [inr_joinDesc]; infer_instance)

/-- A map to the nerve of a preorder lifts to the join if its restrictions to the two sides of a
cut lift to the factors. -/
lemma exists_comp_joinDesc {X : SSet.{u}} (s : X ⟶ nerve P)
    (a : (joinFiber (s ≫ toStdSimplex χ) 0 : SSet) ⟶ K) (ha : a ≫ f = Subcomplex.ι _ ≫ s)
    (b : (joinFiber (s ≫ toStdSimplex χ) 1 : SSet) ⟶ L) (hb : b ≫ g = Subcomplex.ι _ ≫ s) :
    ∃ t : X ⟶ join K L, t ≫ joinDesc f g h = s := by
  refine ⟨join.homEquiv.symm ⟨s ≫ toStdSimplex χ, a, b⟩, hom_ext_of_preorder fun x ↦ ?_⟩
  by_cases hx : x ∈ (joinFiber (s ≫ toStdSimplex χ) 0).obj _
  · have e := join.joinFiber_zero_ι_comp_homEquiv_symm ⟨s ≫ toStdSimplex χ, a, b⟩ =≫
      joinDesc f g h
    rw [Category.assoc, Category.assoc, inl_joinDesc, ha] at e
    exact congrArg (fun F ↦ nerveEquiv (F.app _ ⟨x, hx⟩)) e
  · have hx' := (notMem_joinFiber_zero_iff_mem_one _).1 hx
    have e := join.joinFiber_one_ι_comp_homEquiv_symm ⟨s ≫ toStdSimplex χ, a, b⟩ =≫
      joinDesc f g h
    rw [Category.assoc, Category.assoc, inr_joinDesc, hb] at e
    exact congrArg (fun F ↦ nerveEquiv (F.app _ ⟨x, hx'⟩)) e

end

end CategoryTheory.nerve
