/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Limit
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Basic

/-!
# Small models of essentially small quasicategories with `κ`-small colimits

An object of the quasicategory `RexCardinal κ` is only required to be essentially small. We show
that it is categorically equivalent to the universe lift of a small quasicategory, which is again an
object of `RexCardinal κ`.

## Main results

* `SSet.IsRexObject.of_isCategoricalEquivalence`: the objects of `RexCardinal κ` are closed under
  categorical equivalences.
* `SSet.IsRexObject.exists_small_model`: small models.
* `SSet.exists_isEquivalence_rexCardinal`: a vertex of `RexCardinal κ` is equivalent to a small
  model.
-/

public section

open CategoryTheory Simplicial

universe w u

namespace SSet

open QCat

variable {κ : Cardinal.{w}}

/-- Categorical equivalences preserve `κ`-small colimits. -/
lemma QCat.IsCategoricalEquivalence.preservesCardinalSmallColimits {X Y : QCat.{u}} {F : X ⟶ Y}
    (hF : IsCategoricalEquivalence F) : QCat.preservesCardinalSmallColimits.{w} κ F := by
  obtain ⟨_, _, ⟨a⟩, _⟩ := hF.exists_mutual_adjunction
  refine ⟨fun K _ p q h c hc ↦ ?_⟩
  rw [Category.id_comp] at h
  subst h
  exact a.leftAdjoint_isColimit_map hc

/-- A categorical equivalence between objects of `RexCardinal κ` is an equivalence there. -/
lemma isEquivalence_edgeEquiv_rexCardinal {X Y : QCat.{u}} {F : X ⟶ Y}
    (hF : IsCategoricalEquivalence F) (hX : IsRexObject.{w} κ X) (hY : IsRexObject.{w} κ Y) :
    ((CatInftyΔ.edgeEquiv (IsRexObject.{w} κ) (QCat.preservesCardinalSmallColimits.{w} κ) hX
      hY).symm ⟨F, hF.preservesCardinalSmallColimits⟩).IsEquivalence :=
  CatInftyΔ.isEquivalence_edgeEquiv_symm _ _ hX hY hF hF.preservesCardinalSmallColimits
    fun _ h ↦ h.preservesCardinalSmallColimits

/-- A quasicategory that is categorically equivalent to an object of `RexCardinal κ` is an object of
`RexCardinal κ`. -/
theorem IsRexObject.of_isCategoricalEquivalence {X Y : QCat.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) (hY : IsRexObject.{w} κ Y) : IsRexObject.{w} κ X := by
  have := hY.isLocallySmall
  have := hY.essentiallySmall
  have := hY.hasCardinalSmallColimits
  have := hf.isEquivalence_mapHomotopyCategory
  refine ⟨⟨fun a b ↦ ?_⟩,
    (essentiallySmall_congr (mapHomotopyCategory f.hom).asEquivalence).2 inferInstance,
    hf.isIdempotentComplete_iff.2 hY.isIdempotentComplete, hf.hasCardinalSmallColimits⟩
  have := ((isCategoricalEquivalence_iff f).1 hf).1 a b
  exact (TauCeti.hasSmallSpaceModel_iff_of_isWeakHomotopyEquivalence
    (rightMappingSpace.map a b f.hom)).2
    (IsLocallySmall.hasSmallSpaceModel _ _)

/-- **Small models.** An object of `RexCardinal κ` is categorically equivalent to the universe lift
of a small quasicategory. -/
theorem IsRexObject.exists_small_model {A : QCat.{max w u}} (hA : IsRexObject κ A) :
    ∃ (L : SSet.{w}) (_ : Quasicategory (uliftFunctor.{u, w}.obj L))
      (f : (⟨uliftFunctor.{u, w}.obj L, inferInstance⟩ : QCat.{max w u}) ⟶ A),
      IsCategoricalEquivalence f ∧
        IsRexObject κ (⟨uliftFunctor.{u, w}.obj L, inferInstance⟩ : QCat.{max w u}) := by
  have := hA.isLocallySmall
  have := hA.essentiallySmall
  obtain ⟨L, _, f, hf⟩ := exists_isCategoricalEquivalence_of_essentiallySmall.{w, u} A.obj
  exact ⟨L, inferInstance, ObjectProperty.homMk f, hf, .of_isCategoricalEquivalence hf hA⟩

/-- Every vertex of `RexCardinal κ` is the vertex of a quasicategory. -/
lemma exists_vertex_eq (x : RexCardinal.{w, u} κ _⦋0⦌) :
    ∃ (A : QCat.{u}) (hA : IsRexObject.{w} κ A), CatInftyΔ.vertex _ _ A hA = x := by
  let E := CatInftyΔ.objEquiv (IsRexObject.{w, u} κ) (QCat.preservesCardinalSmallColimits.{w} κ)
  exact ⟨(E x).val, (E x).property, E.injective (CatInftyΔ.objEquiv_vertex _ _ _ _)⟩

/-- Every vertex of `RexCardinal κ` is equivalent to the vertex given by the universe lift of a
small quasicategory. -/
theorem exists_isEquivalence_rexCardinal (x : RexCardinal.{w, max w u} κ _⦋0⦌) :
    ∃ (L : SSet.{w}) (_ : Quasicategory (uliftFunctor.{u, w}.obj L))
      (hL : IsRexObject κ (⟨uliftFunctor.{u, w}.obj L, inferInstance⟩ : QCat.{max w u}))
      (e : Edge (CatInftyΔ.vertex _ _ _ hL) x), e.IsEquivalence := by
  obtain ⟨A, hA, rfl⟩ := exists_vertex_eq x
  obtain ⟨L, _, f, hf, hL⟩ := IsRexObject.exists_small_model.{w, u} hA
  exact ⟨L, inferInstance, hL, _, isEquivalence_edgeEquiv_rexCardinal hf hL hA⟩

end SSet
