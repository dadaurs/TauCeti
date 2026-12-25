import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal.Basic
import TauCeti.Algebra.Homology.Monoidal.Tensor.MonoidalFunctor
import TauCeti.CategoryTheory.Localization.Monoidal.Functor
import Batteries.Tactic.Lint
import Mathlib.Tactic.Linter
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/


/-!
# The left derived functor of a monoidal functor is monoidal

Let `F : C ⥤ D` be an additive monoidal functor between abelian monoidal categories that preserves
the coproducts in the tensor products of cochain complexes, and suppose that `F` sends K-flat
complexes to K-flat complexes. For example, `F` is the extension of scalars along a homomorphism of
commutative rings. Let `G : DerivedCategory C ⥤ DerivedCategory D` be a functor with a natural
transformation `α : Q ⋙ G ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ Q` that is an isomorphism on K-flat
complexes, that is, a left derived functor of `F` that is computed by K-flat complexes. Then `G` is
monoidal for the derived tensor products, and braided if `F` is.

The structure on `G` is the one for which `α` is a monoidal natural transformation. The functors
`Q` are only lax monoidal, but on K-flat complexes they are monoidal, and there `α` identifies `G`
with the monoidal functor induced by `F`.

## Main declarations

* `CategoryTheory.Functor.leftDerivedMonoidal`, `CategoryTheory.Functor.leftDerivedBraided`: the
  monoidal and the braided structure on `G`.
* `CategoryTheory.Functor.isMonoidal_leftDerivedMonoidal`: `α` is monoidal.

## References

* The Stacks Project, Cohomology on Sites, Section 21.18, in particular Tag 07A4, for the
  compatibility of the derived pullback with the derived tensor product.
-/


noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory CochainComplex
open scoped MonoidalCategory

universe w₁ w₂

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C] [(KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory D] [(KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₂} D]
  (F : C ⥤ D) [F.Additive]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  (hF : ∀ (K : CochainComplex C ℤ) [K.IsKFlat],
    IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj K))
  {G : DerivedCategory C ⥤ DerivedCategory D}
  (α : Q ⋙ G ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ Q)
  (hα : ∀ (K : CochainComplex C ℤ) [K.IsKFlat], IsIso (α.app K))

local notation "Fᶜ" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- The functor `G` lifts the functor on K-flat complexes induced by `F`. -/
@[instance_reducible]
private def liftingKFlat :
    Localization.Lifting (KFlat.ι C ⋙ Q) (KFlat.quasiIso C) (KFlat.ι C ⋙ Fᶜ ⋙ Q) G where
  iso := NatIso.ofComponents (fun K ↦ have := hα K.obj; asIso (α.app K.obj))
    fun f ↦ α.naturality f.hom

section Monoidal

variable [F.Monoidal]

include hF in
/-- The functor on K-flat complexes induced by `F` is monoidal. -/
@[instance_reducible]
private def monoidalKFlatMap : (KFlat.ι C ⋙ Fᶜ ⋙ Q).Monoidal :=
  have : IsIso (LaxMonoidal.ε (KFlat.ι C ⋙ Fᶜ ⋙ Q)) := by
    rw [LaxMonoidal.comp_ε, LaxMonoidal.comp_ε]
    infer_instance
  have (K L : KFlat C) : IsIso (LaxMonoidal.μ (KFlat.ι C ⋙ Fᶜ ⋙ Q) K L) := by
    have : IsKFlat ((Fᶜ).obj ((KFlat.ι C).obj K)) := hF K.obj
    rw [LaxMonoidal.comp_μ, LaxMonoidal.comp_μ, ObjectProperty.ι_μ, Functor.map_id]
    infer_instance
  .ofLaxMonoidal _

/-- Let `F` be a monoidal functor that preserves K-flat complexes, and let `G` be a left derived
functor of `F`, with comparison `α`, that is computed by K-flat complexes. This is the monoidal
structure on `G` for which `α` is monoidal, see
`CategoryTheory.Functor.isMonoidal_leftDerivedMonoidal`. -/
@[instance_reducible]
def leftDerivedMonoidal : G.Monoidal :=
  letI := monoidalKFlatMap F hF
  letI := liftingKFlat F α hα
  Localization.Monoidal.functorMonoidalOfComp (KFlat.ι C ⋙ Q) (KFlat.quasiIso C) G
    (KFlat.ι C ⋙ Fᶜ ⋙ Q)

private lemma μ_comp_app_of_isKFlat (K L : CochainComplex C ℤ) [K.IsKFlat] [L.IsKFlat] :
    letI := leftDerivedMonoidal F hF α hα
    LaxMonoidal.μ (Q ⋙ G) K L ≫ α.app (K ⊗ L) =
      (α.app K ⊗ₘ α.app L) ≫ LaxMonoidal.μ (Fᶜ ⋙ Q) K L := by
  let := monoidalKFlatMap F hF
  let := liftingKFlat F α hα
  let := leftDerivedMonoidal F hF α hα
  have h := (Localization.Monoidal.lifting_isMonoidal (KFlat.ι C ⋙ Q) (KFlat.quasiIso C) G
    (KFlat.ι C ⋙ Fᶜ ⋙ Q)).tensor ⟨K, (kFlat_iff _).2 inferInstance⟩
      ⟨L, (kFlat_iff _).2 inferInstance⟩
  rw [LaxMonoidal.comp_μ, LaxMonoidal.comp_μ, LaxMonoidal.comp_μ, ObjectProperty.ι_μ] at h
  simp only [Functor.map_id, Category.comp_id] at h
  exact h

/-- The comparison `α` of a left derived functor of a monoidal functor is monoidal. -/
theorem isMonoidal_leftDerivedMonoidal :
    letI := leftDerivedMonoidal F hF α hα
    α.IsMonoidal := by
  let := monoidalKFlatMap F hF
  let := liftingKFlat F α hα
  let := leftDerivedMonoidal F hF α hα
  constructor
  · have h := (Localization.Monoidal.lifting_isMonoidal (KFlat.ι C ⋙ Q) (KFlat.quasiIso C) G
      (KFlat.ι C ⋙ Fᶜ ⋙ Q)).unit
    rw [LaxMonoidal.comp_ε, LaxMonoidal.comp_ε, LaxMonoidal.comp_ε, ObjectProperty.ι_ε] at h
    simp only [Functor.map_id, Category.comp_id] at h
    exact h
  · intro K L
    -- By naturality, it is enough to consider K-flat complexes.
    obtain ⟨K', p, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions K
    obtain ⟨L', q, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions L
    have : IsIso ((Q ⋙ G).map p) := inferInstanceAs (IsIso (G.map (Q.map p)))
    have : IsIso ((Q ⋙ G).map q) := inferInstanceAs (IsIso (G.map (Q.map q)))
    rw [← cancel_epi ((Q ⋙ G).map p ⊗ₘ (Q ⋙ G).map q), LaxMonoidal.μ_natural_assoc, α.naturality,
      reassoc_of% μ_comp_app_of_isKFlat F hF α hα, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      α.naturality, α.naturality, ← LaxMonoidal.μ_natural,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]

end Monoidal

variable [F.Braided]

private lemma braided_leftDerivedMonoidal (X Y : DerivedCategory C) :
    letI := leftDerivedMonoidal F hF α hα
    LaxMonoidal.μ G X Y ≫ G.map (β_ X Y).hom =
      (β_ (G.obj X) (G.obj Y)).hom ≫ LaxMonoidal.μ G Y X :=
  letI : (KFlat.ι C ⋙ Fᶜ ⋙ Q).Braided :=
    { toMonoidal := monoidalKFlatMap F hF
      braided := LaxBraided.braided (F := KFlat.ι C ⋙ Fᶜ ⋙ Q) }
  letI := liftingKFlat F α hα
  (Localization.Monoidal.functorBraidedOfComp (KFlat.ι C ⋙ Q) (KFlat.quasiIso C) G
    (KFlat.ι C ⋙ Fᶜ ⋙ Q)).braided X Y

-- The body is exposed so that the underlying monoidal structure is `leftDerivedMonoidal` for
-- instance resolution in other files.
/-- The monoidal structure `CategoryTheory.Functor.leftDerivedMonoidal` on the left derived functor
of a braided functor is braided. -/
@[instance_reducible]
def leftDerivedBraided : G.Braided where
  toMonoidal := leftDerivedMonoidal F hF α hα
  braided := by exact braided_leftDerivedMonoidal F hF α hα

end CategoryTheory.Functor

#lint
