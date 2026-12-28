/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Interchange
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise

/-!
# Colimit sketches

Let `K i` be a family of simplicial sets. A *colimit sketch* is a simplicial set `X` with a class of
distinguished cocones `K i ⋆ Δ[0] ⟶ X`. A functor from `X` to a quasicategory `D` is *continuous* if
it sends the distinguished cocones to colimit cocones. For the sketch given by a quasicategory with
all its colimit cocones, the continuous functors are those that preserve colimits.

If `D` has colimits of the shapes `K i`, then so does the quasicategory of continuous functors from
`X` to `D`, and these colimits are computed objectwise.

## Main definitions

* `SSet.ColimitSketch K`: simplicial sets with distinguished cocones.
* `SSet.ColimitSketch.ofSSet K X`: the sketch of all colimit cocones in `X`.
* `SSet.ColimitSketch.functors X D`: the continuous functors, as a full subcategory of `Fun(X, D)`.

## Main results

* `SSet.ColimitSketch.isColimitCocone_functors_iff`: colimits of continuous functors are computed
  objectwise.
* `SSet.ColimitSketch.hasColimitsOfShapes_functors`.

## References

* J. Lurie, *Higher Topos Theory*, §5.3.6.
* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

variable {ι : Type w'} (K : ι → SSet.{u})

/-- A simplicial set with a class of distinguished cocones of the shapes `K i`. -/
structure ColimitSketch where
  /-- The underlying simplicial set. -/
  carrier : SSet.{u}
  /-- The distinguished cocones. -/
  rel (i : ι) (φ : join (K i) Δ[0] ⟶ carrier) : Prop

namespace ColimitSketch

/-- The sketch of all colimit cocones of the given shapes. -/
@[expose, simps]
def ofSSet (X : SSet.{u}) : ColimitSketch K where
  carrier := X
  rel _ φ := IsColimitCocone φ

variable {K} (X : ColimitSketch K) (D : SSet.{u})

/-- A functor from a sketch to `D` is continuous if it sends the distinguished cocones to colimit
cocones. -/
@[expose]
def IsContinuous {D : SSet.{u}} (f : X.carrier ⟶ D) : Prop :=
  ∀ i φ, X.rel i φ → IsColimitCocone (φ ≫ f)

lemma isContinuous_ofSSet_iff {X D : SSet.{u}} (f : X ⟶ D) :
    (ofSSet K X).IsContinuous f ↔ PreservesColimitsOfShapes K f := Iff.rfl

/-- The full subcategory of `Fun(X, D)` on the continuous functors. -/
abbrev functors : ((ihom X.carrier).obj D).Subcomplex :=
  ((ihom X.carrier).obj D).fullEnhancedSubcategory fun F ↦ X.IsContinuous (ihomObj₀Equiv _ D F)

variable {X D}

lemma isContinuous_functors (F : (X.functors D : SSet) _⦋0⦌) :
    X.IsContinuous (ihomObj₀Equiv _ D F.val) :=
  (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 F.property

variable [D.Quasicategory] {L : SSet.{u}}

/-- Let `t` be a cocone under a diagram of continuous functors which is a colimit cocone at every
vertex. Then its apex is continuous. -/
private lemma isContinuous_apex {p : L ⟶ (X.functors D : SSet)}
    (t : (coslice (p ≫ (X.functors D).ι)) _⦋0⦌)
    (ht : ∀ s, coslice.IsColimit ((p ≫ (X.functors D).ι) ≫ evalAt s D)
      ((coslice.map (𝟙 L) (evalAt s D) (Category.id_comp _)).app _ t)) :
    X.IsContinuous (ihomObj₀Equiv _ D ((coslice.π _).app _ t)) := fun i φ hφ ↦ by
  have h := coslice.isColimit_map_of_forall_isColimit t ht (coslice.objEquiv.symm ⟨φ, rfl⟩)
    (fun k ↦ ?_) (Category.id_comp _)
  · rwa [← isColimitCocone_comp_iff, Equiv.apply_symm_apply] at h
  · rw [← isColimitCocone_comp_iff, Equiv.apply_symm_apply]
    exact isContinuous_functors (p.app _ k) i φ hφ

/-- **Objectwise colimits of continuous functors are continuous.** Let `φ` be a cocone of functors
which is a colimit cocone at every vertex. If the functors in the diagram are continuous, then so is
the vertex of the cocone. -/
theorem isContinuous_of_isColimitCocone (φ : join L Δ[0] ⟶ (ihom X.carrier).obj D)
    (h : ∀ s, IsColimitCocone (φ ≫ evalAt s D))
    (hφ : ∀ l : L _⦋0⦌, X.IsContinuous (ihomObj₀Equiv _ D ((join.inl _ _ ≫ φ).app _ l)))
    {F : ((ihom X.carrier).obj D) _⦋0⦌} (hF : join.inr _ _ ≫ φ = const F) :
    X.IsContinuous (ihomObj₀Equiv _ D F) := by
  let p : L ⟶ (X.functors D : SSet) := Subcomplex.lift (join.inl _ _ ≫ φ)
    ((range_le_fullEnhancedSubcategory_iff _ _).2 hφ)
  have hp : join.inl _ _ ≫ φ = p ≫ (X.functors D).ι := (Subcomplex.lift_ι _ _).symm
  let t : (coslice (p ≫ (X.functors D).ι)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, hp⟩
  have ht : (coslice.objEquiv t).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have := isContinuous_apex t fun s ↦ by
    rw [← isColimitCocone_comp_iff, ht]
    exact h s
  have hF' : φ.app (op ⦋0⦌) (SSet.yonedaEquiv (join.inr L Δ[0])) = F :=
    (yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hF).trans
      (yonedaEquiv_const F))
  rw [← coslice.objEquiv_coe_app_inr, ht] at this
  exact hF' ▸ this

/-- **Objectwise colimits of continuous functors.** If a diagram of continuous functors has a
colimit at every vertex, then a cocone under it is a colimit cocone exactly when it is one at every
vertex. -/
theorem isColimitCocone_functors_iff (φ : join L Δ[0] ⟶ (X.functors D : SSet))
    (h : ∀ s : X.carrier _⦋0⦌, ∃ ψ : join L Δ[0] ⟶ D,
      join.inl _ _ ≫ ψ = join.inl _ _ ≫ φ ≫ (X.functors D).ι ≫ evalAt s D ∧ IsColimitCocone ψ) :
    IsColimitCocone φ ↔ ∀ s, IsColimitCocone (φ ≫ (X.functors D).ι ≫ evalAt s D) := by
  let p := join.inl _ _ ≫ φ
  have h' (s) : ∃ c, coslice.IsColimit ((p ≫ (X.functors D).ι) ≫ evalAt s D) c :=
    (exists_isColimitCocone_iff _).1 (by simpa [p] using h s)
  obtain ⟨t, ht⟩ := coslice.exists_forall_isColimit_evalAt h'
  let c : (coslice p) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, rfl⟩
  have hc : (coslice.objEquiv c).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h₁ := coslice.isColimit_map_fullEnhancedSubcategory_ι_iff _ p t
    (coslice.isColimit_of_forall_evalAt t ht) (isContinuous_apex t ht) c
  rw [← isColimitCocone_comp_iff, ← isColimitCocone_iff, hc] at h₁
  rw [← h₁]
  exact ⟨fun h₂ s ↦ by simpa using h₂.comp_evalAt (fun s ↦ by simpa using h s) s,
    fun h₂ ↦ isColimitCocone_of_forall_evalAt _ fun s ↦ by simpa using h₂ s⟩

/-- The quasicategory of continuous functors has the colimits of the target. -/
theorem hasColimitsOfShapes_functors (hD : HasColimitsOfShapes K D) :
    HasColimitsOfShapes K (X.functors D) := fun i p ↦ by
  obtain ⟨t, ht⟩ := coslice.exists_forall_isColimit_evalAt
    (p := p ≫ (X.functors D).ι) fun s ↦ (exists_isColimitCocone_iff _).1 (hD i _)
  obtain ⟨d, hd, -⟩ := coslice.exists_isColimit_map_fullEnhancedSubcategory_ι_eq _ p t
    (coslice.isColimit_of_forall_evalAt t ht) (isContinuous_apex t ht)
  exact (exists_isColimitCocone_iff p).2 ⟨d, hd⟩

/-- A cocone of continuous functors is a colimit cocone exactly when it is one at every vertex. -/
theorem isColimitCocone_iff_forall_evalAt (hD : HasColimitsOfShapes K D) {i : ι}
    (φ : join (K i) Δ[0] ⟶ (X.functors D : SSet)) :
    IsColimitCocone φ ↔ ∀ s, IsColimitCocone (φ ≫ (X.functors D).ι ≫ evalAt s D) :=
  isColimitCocone_functors_iff φ fun _ ↦ hD i _

end ColimitSketch

end SSet

end
