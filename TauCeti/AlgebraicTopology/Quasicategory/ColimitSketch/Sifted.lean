/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Sifted
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pi
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Interchange
import TauCeti.AlgebraicTopology.Quasicategory.Product

/-!
# Functors that preserve sifted colimits in each variable

Let `K` be a sifted quasicategory. A functor of finitely many variables that preserves colimits of
shape `K` in each variable preserves them in all variables simultaneously: it sends a cocone in the
product whose components are colimit cocones to a colimit cocone. For two variables this holds
since the diagonal of `K` is final (`SSet.coslice.isColimit_diag`), and the general case follows by
induction on the number of variables. This is Lurie, *Higher Topos Theory*, Proposition 5.5.8.6.

## Main results

* `SSet.isColimitCocone_diag`: the diagonal of a functor of two variables in cones on a sifted
  shape.
* `SSet.isColimitCocone_comp_of_isContinuous_pi`: functors of finitely many variables.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.8.6.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {K C D : SSet.{u}}

/-- **Colimits over the diagonal of a sifted shape.** Let `G` be a functor of two variables in cones
on a sifted quasicategory `K`, such that all `G(s, -)` and all `G(-, k)` are colimit cocones. Then
the diagonal `G(s, s)` is a colimit cocone. -/
theorem isColimitCocone_diag [K.Quasicategory] [IsSifted K] [C.Quasicategory]
    (G : join K Δ[0] ⊗ join K Δ[0] ⟶ C) (h₁ : ∀ s, IsColimitCocone (lift (const s) (𝟙 _) ≫ G))
    (h₂ : ∀ k : K _⦋0⦌, IsColimitCocone (lift (𝟙 _) (const ((join.inl K Δ[0]).app _ k)) ≫ G)) :
    IsColimitCocone (lift (𝟙 _) (𝟙 _) ≫ G) := by
  have : Mono (lift (𝟙 K) (𝟙 K)) := (SplitMono.mk (fst _ _) (lift_fst _ _)).mono
  exact coslice.isColimit_diag ((isFinal_iff_rightAnodyneExtensions _).1 IsSifted.isFinal_diag) G
    h₁ h₂

variable {ι : Type w'} {S : ι → SSet.{u}} {J : Type} [Finite J] {A : J → SSet.{u}}

/-- **Sifted colimits in several variables.** Let `F` be a functor of finitely many variables that
preserves colimits of a sifted shape `S i` in each variable. Then it sends a cocone in the product
whose components are colimit cocones to a colimit cocone. The hypothesis `h₀` on constant cocones
holds for all sifted shapes; it is only used for functors of no variables. -/
theorem isColimitCocone_comp_of_isContinuous_pi {i : ι} [(S i).Quasicategory] [IsSifted (S i)]
    [D.Quasicategory] (h₀ : ∀ d : D _⦋0⦌, IsColimitCocone (const d : join (S i) Δ[0] ⟶ D))
    {F : piObj A ⟶ D} (hF : (ColimitSketch.pi fun j ↦ .ofSSet S (A j)).IsContinuous F)
    {ψ : join (S i) Δ[0] ⟶ piObj A} (hψ : ∀ j, IsColimitCocone (ψ ≫ piObj.proj A j)) :
    IsColimitCocone (ψ ≫ F) := by
  classical
  have := Fintype.ofFinite J
  replace hF (φ : join (S i) Δ[0] ⟶ piObj A) (a : J) (h : IsColimitCocone (φ ≫ piObj.proj A a))
      (h' : ∀ j ≠ a, ∃ x, φ ≫ piObj.proj A j = const x) : IsColimitCocone (φ ≫ F) :=
    hF i φ ⟨a, h, h'⟩
  suffices H : ∀ (T : Finset J) (ψ : join (S i) Δ[0] ⟶ piObj A),
      (∀ j ∈ T, IsColimitCocone (ψ ≫ piObj.proj A j)) →
      (∀ j ∉ T, ∃ x, ψ ≫ piObj.proj A j = const x) → IsColimitCocone (ψ ≫ F) from
    H Finset.univ ψ (fun j _ ↦ hψ j) fun j hj ↦ (hj (Finset.mem_univ j)).elim
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro ψ _ h
    choose x hx using fun j ↦ h j (Finset.notMem_empty j)
    let z : (piObj A) _⦋0⦌ := x
    have : ψ = const z := by
      refine piObj.hom_ext fun j ↦ ?_
      rw [hx, const_comp]
      rfl
    rw [this, const_comp]
    exact h₀ _
  | insert a T ha ih =>
    intro ψ h h'
    let G : join (S i) Δ[0] ⊗ join (S i) Δ[0] ⟶ piObj A := piObj.lift fun j ↦
      (if j = a then fst _ _ else snd _ _) ≫ ψ ≫ piObj.proj A j
    have hG : lift (𝟙 _) (𝟙 _) ≫ G = ψ := by
      refine piObj.hom_ext fun j ↦ ?_
      rw [Category.assoc, piObj.lift_proj]
      split_ifs <;> simp
    rw [← hG, Category.assoc]
    refine isColimitCocone_diag _ (fun s ↦ ?_) fun k ↦ ?_
    · rw [← Category.assoc]
      refine ih _ (fun j hj ↦ ?_) fun j hj ↦ ?_
      · have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
        rw [Category.assoc, piObj.lift_proj, ite_eq_right hja, lift_snd_assoc, Category.id_comp]
        exact h j (Finset.mem_insert_of_mem hj)
      · rw [Category.assoc, piObj.lift_proj]
        split_ifs with hja
        · rw [lift_fst_assoc, const_comp]
          exact ⟨_, rfl⟩
        · rw [lift_snd_assoc, Category.id_comp]
          exact h' j (by simp [hja, hj])
    · rw [← Category.assoc]
      refine hF _ a ?_ fun j hj ↦ ?_
      · rw [Category.assoc, piObj.lift_proj, ite_eq_left rfl, lift_fst_assoc, Category.id_comp]
        exact h a (Finset.mem_insert_self a T)
      · rw [Category.assoc, piObj.lift_proj, ite_eq_right hj, lift_snd_assoc, const_comp]
        exact ⟨_, rfl⟩

end SSet
