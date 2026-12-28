/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.LocalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactGenerators
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactObjects
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULift

/-!
# Compactness of quasicategories with few generators and relations

Let `κ` be an uncountable regular cardinal. An object of `RexCardinal κ` which is presented, under
`κ`-small colimits, by a quasicategory with fewer than `κ` nondegenerate simplices and fewer than
`κ` colimit relations is `κ`-compact.

## Main definitions

* `SSet.markedSketch`: the sketch given by a simplicial set with marked cocones.

## Main results

* `SSet.isCardinalCompact_of_isLocalEquivalence`: the criterion for compactness.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Proposition 2.11.
-/

public section

open CategoryTheory SimplicialCategory SimplicialNerve MonoidalCategory
  CartesianMonoidalCategory Opposite Simplicial

universe w u

namespace SSet

open CatInftyΔ QCat ColimitSketch HomotopyCategory

section Presented

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{max w u}} {T : ι → SSet.{w}}
  (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))

/-- The sketch given by a simplicial set with marked cocones. -/
@[expose]
def markedSketch (A : ShapeMarked T) : ColimitSketch K where
  carrier := uliftFunctor.{u}.obj A.right
  rel i φ := ∃ m : A.Label i, (e i).hom ≫ uliftFunctor.{u}.map (A.marked m) = φ

/-- A cellular saturated replacement is presented by the marked cocones. -/
lemma isLocalEquivalence_cellular {A B : ShapeMarked T} {q : A ⟶ B}
    (hq : IsColimitCellular e q) (hB : saturated e B) :
    IsLocalEquivalence (X := markedSketch e A) (Y := ofSSet K (uliftFunctor.{u}.obj B.right))
      (uliftFunctor.{u}.map q.right) := by
  have h := (IsSaturated.isColimitPresentation (B := (ShapeMarked.uliftFunctor.{w, u} e).obj B) hB
    ((ShapeMarked.uliftFunctor.{w, u} e).map q) hq)
  refine IsColimitPresentation.isLocalEquivalence (X := markedSketch e A)
    ((congrArg (fun r ↦ IsColimitPresentation K r _) (funext fun i ↦ funext fun φ ↦
      propext ⟨?_, ?_⟩)).mp h)
  · rintro ⟨m, rfl⟩
    exact ⟨m.down, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨⟨m⟩, rfl⟩

/-- A small sketch with a small set of relations is given by a simplicial set with marked cocones in
the small universe. -/
private lemma exists_iso_markedSketch (X : ColimitSketch K)
    [Small.{w} (Σ n : ℕ, X.carrier _⦋n⦌)]
    [Small.{w} {p : Σ i, join (K i) Δ[0] ⟶ X.carrier // X.rel p.1 p.2}] :
    ∃ (A : ShapeMarked T) (a : X.carrier ≅ (markedSketch e A).carrier),
      IsLocalEquivalence (X := X) (Y := markedSketch e A) a.hom ∧
        Nonempty ((Σ i, A.Label i) ≃ {p : Σ i, join (K i) Δ[0] ⟶ X.carrier // X.rel p.1 p.2}) := by
  obtain ⟨L, ⟨a⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} X.carrier
  have (i : ι) : Small.{w} {φ : join (K i) Δ[0] ⟶ X.carrier // X.rel i φ} :=
    small_of_injective (β := {p : Σ i, join (K i) Δ[0] ⟶ X.carrier // X.rel p.1 p.2})
      (f := fun φ ↦ ⟨⟨i, φ.val⟩, φ.property⟩) fun φ ψ h ↦
        Subtype.ext (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2)
  let E (i : ι) := equivShrink.{w} {φ : join (K i) Δ[0] ⟶ X.carrier // X.rel i φ}
  let A : ShapeMarked T := .mk L (fun i ↦ Shrink.{w} {φ : join (K i) Δ[0] ⟶ X.carrier // X.rel i φ})
    fun i m ↦ uliftFunctor.{u}.preimage ((e i).inv ≫ ((E i).symm m).val ≫ a.inv)
  have hA (i) (m : A.Label i) : (e i).hom ≫ uliftFunctor.{u}.map (A.marked m) =
      ((E i).symm m).val ≫ a.inv := by
    refine (congrArg ((e i).hom ≫ ·) (uliftFunctor.{u}.map_preimage _)).trans ?_
    exact (e i).hom_inv_id_assoc _
  refine ⟨A, a.symm, .of_iso (X := X) (Y := markedSketch e A) a.symm (fun i φ hφ ↦ ?_)
    fun i φ hφ ↦ ?_, ⟨?_⟩⟩
  · exact ⟨E i ⟨φ, hφ⟩, (hA _ _).trans
      (congrArg (fun ψ ↦ ψ.val ≫ a.inv) ((E i).symm_apply_apply ⟨φ, hφ⟩))⟩
  · obtain ⟨m, rfl⟩ := hφ
    refine (congrArg (X.rel i) ?_).mpr ((E i).symm m).property
    exact (congrArg (· ≫ a.hom) (hA i m)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a.inv_hom_id).trans (Category.comp_id _)))
  · exact {
      toFun := fun x ↦ ⟨⟨x.1, ((E x.1).symm x.2).val⟩, ((E x.1).symm x.2).property⟩
      invFun := fun p ↦ ⟨p.val.1, E _ ⟨p.val.2, p.property⟩⟩
      left_inv := fun ⟨i, x⟩ ↦ congrArg (Sigma.mk i) ((E i).apply_symm_apply x)
      right_inv := fun ⟨⟨i, φ⟩, hφ⟩ ↦ Subtype.ext
        (congrArg (fun ψ ↦ (⟨i, ψ.val⟩ : Σ i, join (K i) Δ[0] ⟶ X.carrier))
          ((E i).symm_apply_apply ⟨φ, hφ⟩)) }

end Presented

/-- **Few generators and relations give compact objects.** Let `κ` be an uncountable regular
cardinal, and let `E` be an object of `RexCardinal κ` presented by a sketch whose underlying
quasicategory has fewer than `κ` nondegenerate simplices, and which has fewer than `κ` relations.
Then `E` is a `κ`-compact object of `RexCardinal κ`. -/
theorem isCardinalCompact_of_isLocalEquivalence {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) {ι : Type w} {K : ι → SSet.{max w u}}
    (hK : IsCardinalShapeFamily κ K) (X : ColimitSketch K) [hX₀ : X.carrier.Quasicategory]
    [Small.{w} (Σ n : ℕ, X.carrier _⦋n⦌)] (hX : HasCardinalLT X.carrier.N κ)
    (hX' : HasCardinalLT {p : Σ i, join (K i) Δ[0] ⟶ X.carrier // X.rel p.1 p.2} κ)
    {E : QCat.{max w u}} (hE : IsRexObject κ E) {k : X.carrier ⟶ E.obj}
    (hk : IsLocalEquivalence (X := X) (Y := ofSSet K E.obj) k) :
    IsCardinalCompact (C := RexCardinal.{w, max w u} κ) ((vertexEquiv _).symm (rexMk E hE)) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  obtain ⟨S, e, R, η, hR, hη, hR'⟩ := exists_rexPresentationData.{w, u} hκ' hK
  have := isCardinalPresentable_shape e hκ' hK
  obtain ⟨-, hc, -⟩ := isCardinalAccessible_rexCardinal_and e hκ' hK η hR hη hR'
  have : Small.{w} {p : Σ i, join (K i) Δ[0] ⟶ X.carrier // X.rel p.1 p.2} := hX'.small
  obtain ⟨A, a, ha, ⟨t⟩⟩ := exists_iso_markedSketch e X
  have : IsCardinalPresentable A κ := (ShapeMarked.isCardinalPresentable_iff hκ' _).2
    ⟨(hasCardinalLT_N_uliftFunctor_obj_iff A.right).1 ((hasCardinalLT_N_iff_of_iso a).1 hX),
      (hasCardinalLT_iff_of_equiv t κ).2 hX'⟩
  let V : (saturated e).FullSubcategory := ⟨R.obj A, (hR A).saturated⟩
  have hV := isRexObject_saturatedQCat hκ' hK V
  have h := ha.comp (isLocalEquivalence_cellular e (hη A) V.property)
  have hE' := (hK.hasColimitsOfShapes_iff _).2 hE.hasCardinalSmallColimits
  have hV' : HasColimitsOfShapes K (saturatedQCat e V).obj := V.property.hasColimitsOfShapes
  obtain ⟨f, hf, -⟩ := IsLocalEquivalence.exists_isCategoricalEquivalence (X := X) (X' := X)
    (T := saturatedQCat e V) (T' := E) hV' hE' (k := ObjectProperty.homMk _) h
    (k' := ObjectProperty.homMk _) hk (𝟙 _) (𝟙 _)
    (hk.isContinuous_comp hE' (f := 𝟙 _) fun _ _ hφ ↦ hφ)
    (h.isContinuous_comp hV' (f := 𝟙 _) fun _ _ hφ ↦ hφ) ⟨.refl _⟩ ⟨.refl _⟩
  have : IsCardinalCompact (C := RexCardinal.{w, max w u} κ)
    (vertex (IsRexObject κ) (preservesCardinalSmallColimits κ) (saturatedQCat e V) hV) κ := hc A
  exact .of_retract (.ofIso
    (nonempty_iso_mk_iff.2 ⟨_, isEquivalence_edgeEquiv_rexCardinal hf hV hE⟩).some.symm)

end SSet

end
