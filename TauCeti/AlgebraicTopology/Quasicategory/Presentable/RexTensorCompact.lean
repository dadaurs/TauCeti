/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactGenerators
public import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.TensorHom
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Product
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Existence
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.LocalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pi
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactObjects
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel

/-!
# Tensor products of compact objects of `RexCardinal κ`

Let `κ` be an uncountable regular cardinal. We prove that the tensor product of two `κ`-compact
objects of `RexCardinal κ` is `κ`-compact. If `A` and `B` are presented, under `κ`-small colimits,
by `κ`-small generators and relations, then their tensor product is presented by the product of the
generators, with the relations in each variable. In general `κ`-compact objects are retracts of
such objects, and the tensor product with a fixed object is a functor.

## Main results

* `SSet.exists_isLocalEquivalence_presented`: the tensor product of two presented objects is
  presented by the product of the presentations.
* `SSet.isCardinalCompact_tensor`: the tensor product of two `κ`-compact objects is `κ`-compact.
* `SSet.exists_isCardinalCompact_unit`: the unit is `κ`-compact.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Lecture III.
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
private def markedSketch (A : ShapeMarked T) : ColimitSketch K where
  carrier := uliftFunctor.{u}.obj A.right
  rel i φ := ∃ m : A.Label i, (e i).hom ≫ uliftFunctor.{u}.map (A.marked m) = φ

private lemma isLocalEquivalence_cellular {A B : ShapeMarked T} {q : A ⟶ B}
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

/-- Universe lifts preserve products. -/
private def uliftProdIso (X Y : SSet.{w}) :
    uliftFunctor.{u}.obj X ⊗ uliftFunctor.{u}.obj Y ≅ uliftFunctor.{u}.obj (X ⊗ Y) where
  hom := { app _ := ↾fun x ↦ ⟨(x.1.down, x.2.down)⟩ }
  inv := { app _ := ↾fun x ↦ (⟨x.down.1⟩, ⟨x.down.2⟩) }

private lemma uliftFunctor_map_lift {L : SSet.{max w u}} {S X Y : SSet.{w}}
    (a : L ⟶ uliftFunctor.{u}.obj S) (p : S ⟶ X) (q : S ⟶ Y) :
    lift (a ≫ uliftFunctor.{u}.map p) (a ≫ uliftFunctor.{u}.map q) ≫ (uliftProdIso X Y).hom =
      a ≫ uliftFunctor.{u}.map (lift p q) := by
  ext n x
  rfl

private lemma uliftFunctor_map_const {L : SSet.{max w u}} {S X : SSet.{w}}
    (a : L ⟶ uliftFunctor.{u}.obj S) (x : X _⦋0⦌) :
    a ≫ uliftFunctor.{u}.map (const x) = const (X := L) (Y := uliftFunctor.{u}.obj X) ⟨x⟩ := by
  ext n y
  rfl

/-- The sketch of the product is the product of the sketches. -/
private lemma isLocalEquivalence_uliftProdIso (A B : ShapeMarked T) :
    IsLocalEquivalence (X := (markedSketch e A).prod (markedSketch e B))
      (Y := markedSketch e (.prod A B)) (uliftProdIso A.right B.right).hom := by
  refine .of_iso (X := (markedSketch e A).prod (markedSketch e B))
    (Y := markedSketch e (.prod A B)) (uliftProdIso A.right B.right) (fun i φ hφ ↦ ?_)
    fun i φ hφ ↦ ?_
  · obtain ⟨⟨m, hm⟩, ⟨x⟩, hx⟩ | ⟨⟨⟨x⟩, hx⟩, m, hm⟩ := hφ
    · refine ⟨.inl (m, x), (uliftFunctor_map_lift _ _ _).symm.trans ?_⟩
      rw [uliftFunctor_map_const]
      refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · exact (lift_fst _ _).trans hm
      · exact (lift_snd _ _).trans hx.symm
    · refine ⟨.inr (x, m), (uliftFunctor_map_lift _ _ _).symm.trans ?_⟩
      rw [uliftFunctor_map_const]
      refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · exact (lift_fst _ _).trans hx.symm
      · exact (lift_snd _ _).trans hm
  · obtain ⟨⟨m, x⟩ | ⟨x, m⟩, rfl⟩ := hφ
    · exact .inl ⟨⟨m, rfl⟩, ⟨x⟩, by ext n y; rfl⟩
    · exact .inr ⟨⟨⟨x⟩, by ext n y; rfl⟩, m, rfl⟩

variable (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)

variable {e} in
/-- **Tensor products of presented objects.** Let `A` and `B` be quasicategories with marked
cocones, and let `A'`, `B'` and `P` be the quasicategories with `κ`-small colimits presented by `A`,
`B` and `A × B`. Then `P` is a tensor product of `A'` and `B'`. -/
theorem exists_isLocalEquivalence_presented {A B : ShapeMarked T} [Quasicategory A.right]
    [Quasicategory B.right] {A' B' P : (saturated e).FullSubcategory} {a : A ⟶ A'.obj}
    {b : B ⟶ B'.obj} {p : ShapeMarked.prod A B ⟶ P.obj} (ha : IsColimitCellular e a)
    (hb : IsColimitCellular e b) (hp : IsColimitCellular e p) :
    ∃ (E : QCat.{max w u}) (hE : IsRexObject κ E)
      (k : (saturatedQCat e A').obj ⊗ (saturatedQCat e B').obj ⟶ E.obj),
      IsLocalEquivalence (X := (ofSSet K (saturatedQCat e A').obj).prod
        (ofSSet K (saturatedQCat e B').obj)) (Y := ofSSet K E.obj) k ∧
      Nonempty (mk (saturatedVertex e hκ hK P) ≅ mk ((vertexEquiv _).symm (rexMk E hE))) := by
  have := hK.small
  let c : Fin 2 → (saturated e).FullSubcategory := ![A', B']
  obtain ⟨E, k, hE, hE', hk⟩ := ColimitSketch.exists_isLocalEquivalence_pi.{w, u} K
    (fun j ↦ (saturatedQCat e (c j)).obj) (RexTensor.uliftPiIso fun j ↦ (c j).obj.right)
  have := (hK.hasColimitsOfShapes_iff _).1 hE'
  let E₁ : QCat.{max w u} := ⟨uliftFunctor.{u}.obj E, hE⟩
  have hE₁ : IsRexObject κ E₁ := isRexObject_uliftFunctor.{w, u} hκ E
  let k₁ := (piObj.finTwoIso fun j ↦ (saturatedQCat e (c j)).obj).hom ≫ k
  have hk₁ : IsLocalEquivalence (X := (ofSSet K (saturatedQCat e A').obj).prod
        (ofSSet K (saturatedQCat e B').obj)) (Y := ofSSet K E₁.obj) k₁ :=
    (isLocalEquivalence_finTwo fun j ↦ ofSSet K (saturatedQCat e (c j)).obj).comp hk
  refine ⟨E₁, hE₁, k₁, hk₁, ?_⟩
  -- Both quasicategories are presented by the product of the sketches.
  let X := (markedSketch e A).prod (markedSketch e B)
  have hX : X.carrier.Quasicategory := inferInstanceAs
    (Quasicategory (uliftFunctor.{u}.obj A.right ⊗ uliftFunctor.{u}.obj B.right))
  have h₁ := (((isLocalEquivalence_cellular e ha A'.property).prodRight (markedSketch e B)).comp
    ((isLocalEquivalence_cellular e hb B'.property).prod _)).comp hk₁
  have h₂ := (isLocalEquivalence_uliftProdIso e A B).comp
    (isLocalEquivalence_cellular e hp P.property)
  have hP := isRexObject_saturatedQCat hκ hK P
  have hP' : HasColimitsOfShapes K (saturatedQCat e P).obj := P.property.hasColimitsOfShapes
  obtain ⟨f, hf, -⟩ := IsLocalEquivalence.exists_isCategoricalEquivalence (X := X) (X' := X)
    (T := saturatedQCat e P) (T' := E₁) hP' hE' (k := ObjectProperty.homMk _) h₂
    (k' := ObjectProperty.homMk _) h₁ (𝟙 _) (𝟙 _)
    (h₁.isContinuous_comp hE' (f := 𝟙 _) fun _ _ hφ ↦ hφ)
    (h₂.isContinuous_comp hP' (f := 𝟙 _) fun _ _ hφ ↦ hφ) ⟨.refl _⟩ ⟨.refl _⟩
  exact nonempty_iso_mk_iff.2 ⟨_, isEquivalence_edgeEquiv_rexCardinal hf hP hE₁⟩

end Presented

variable {κ : Cardinal.{w}}

/-- The braiding of the product of two sketches. -/
private lemma isLocalEquivalence_braiding {ι : Type*} {K : ι → SSet.{u}} {A T E : SSet.{u}}
    {k : A ⊗ T ⟶ E} (hk : IsLocalEquivalence (X := (ofSSet K A).prod (ofSSet K T))
      (Y := ofSSet K E) k) : IsLocalEquivalence (X := (ofSSet K T).prod (ofSSet K A))
        (Y := ofSSet K E) ((β_ T A).hom ≫ k) := by
  refine .comp (.of_iso (X := (ofSSet K T).prod (ofSSet K A))
    (Y := (ofSSet K A).prod (ofSSet K T)) (β_ T A) ?_ ?_) hk
  all_goals
    rintro i φ (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [.inr ⟨h₂, h₁⟩, .inl ⟨h₂, h₁⟩]

/-- **Tensor products of compact objects.** Let `κ` be an uncountable regular cardinal. The tensor
product of two `κ`-compact objects of `RexCardinal κ` is `κ`-compact. -/
theorem isCardinalCompact_tensor (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    {A T E : QCat.{w + 1}} (hA : IsRexObject κ A) (hT : IsRexObject κ T) (hE : IsRexObject κ E)
    [IsCardinalCompact (C := RexCardinal.{w, w + 1} κ) ((vertexEquiv _).symm (rexMk A hA)) κ]
    [IsCardinalCompact (C := RexCardinal.{w, w + 1} κ) ((vertexEquiv _).symm (rexMk T hT)) κ]
    {k : A.obj ⊗ T.obj ⟶ E.obj} (hk : IsLocalEquivalence
      (X := (ofSSet (RexTensor.shape.{w, w + 1} κ) A.obj).prod (ofSSet _ T.obj))
      (Y := ofSSet _ E.obj) k) :
    IsCardinalCompact (C := RexCardinal.{w, w + 1} κ) ((vertexEquiv _).symm (rexMk E hE)) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have hK := RexTensor.isCardinalShapeFamily_shape.{w, w + 1} κ
  obtain ⟨S, e, R, η, hR, hη, hR'⟩ := exists_rexPresentationData.{w, w + 1} hκ' hK
  have := isCardinalPresentable_shape e hκ' hK
  obtain ⟨-, hc, -⟩ := isCardinalAccessible_rexCardinal_and e hκ' hK η hR hη hR'
  -- Tensor products with a fixed object preserve retracts.
  have key {A T T' E : QCat.{w + 1}} (hA : IsRexObject κ A) (hT : IsRexObject κ T)
      (hT' : IsRexObject κ T') (hE : IsRexObject κ E)
      (r : Retract (mk (X := RexCardinal.{w, w + 1} κ) ((vertexEquiv _).symm (rexMk T hT)))
        (mk (X := RexCardinal.{w, w + 1} κ) ((vertexEquiv _).symm (rexMk T' hT'))))
      {k : A.obj ⊗ T.obj ⟶ E.obj} (hk : IsLocalEquivalence
        (X := (ofSSet (RexTensor.shape.{w, w + 1} κ) A.obj).prod (ofSSet _ T.obj))
        (Y := ofSSet _ E.obj) k)
      {E' : QCat.{w + 1}} (hE' : IsRexObject κ E') {k' : A.obj ⊗ T'.obj ⟶ E'.obj}
      (hk' : IsLocalEquivalence
        (X := (ofSSet (RexTensor.shape.{w, w + 1} κ) A.obj).prod (ofSSet _ T'.obj))
        (Y := ofSSet _ E'.obj) k')
      (_ : IsCardinalCompact (C := RexCardinal.{w, w + 1} κ)
        ((vertexEquiv _).symm (rexMk E' hE')) κ) :
      IsCardinalCompact (C := RexCardinal.{w, w + 1} κ) ((vertexEquiv _).symm (rexMk E hE)) κ := by
    obtain ⟨L, -, hL⟩ := exists_adjunction_rexIhom.{w, w} (hκ := hκ) (hA := hA) hκ'
    obtain ⟨a, ha⟩ := hL hK hT hE hk
    obtain ⟨b, hb⟩ := hL hK hT' hE' hk'
    exact .of_retract ((Retract.ofIso (nonempty_iso_mk_iff.2 ⟨a, ha⟩).some.symm).trans
      ((r.map (mapHomotopyCategory L.hom)).trans
        (Retract.ofIso (nonempty_iso_mk_iff.2 ⟨b, hb⟩).some)))
  obtain ⟨a, _, _, ⟨r⟩⟩ := IsCardinalCompact.exists_retract_saturatedVertex e hκ' hK η hR hη hR'
    ((vertexEquiv (RexSimplicial.{w, w + 1} κ)).symm (rexMk A hA))
  obtain ⟨b, _, _, ⟨s⟩⟩ := IsCardinalCompact.exists_retract_saturatedVertex e hκ' hK η hR hη hR'
    ((vertexEquiv (RexSimplicial.{w, w + 1} κ)).symm (rexMk T hT))
  let V (a : ShapeMarked S) : (saturated e).FullSubcategory := ⟨R.obj a, (hR a).saturated⟩
  have hV (a) := isRexObject_saturatedQCat hκ' hK (V a)
  obtain ⟨E₁, hE₁, k₁, hk₁⟩ := (hV a).exists_isLocalEquivalence_prod hκ' hT
  have := ShapeMarked.isCardinalPresentable_prod hκ' a b
  obtain ⟨E', hE', k', hk', ⟨i⟩⟩ := exists_isLocalEquivalence_presented hκ' hK
    (A := a) (B := b) (A' := V a) (B' := V b) (P := V (.prod a b)) (hη a) (hη b) (hη _)
  have := hc (.prod a b)
  have h₁ := key (hV a) hT (hV b) hE₁ s hk₁ hE' hk' (.of_retract (.ofIso i.symm))
  exact key hT hA (hV a) hE r (isLocalEquivalence_braiding hk) hE₁
    (isLocalEquivalence_braiding hk₁) h₁

/-- **The unit is compact.** The quasicategory with `κ`-small colimits freely generated by one object
is a `κ`-compact object of `RexCardinal κ`. -/
theorem exists_isCardinalCompact_unit (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ) :
    ∃ (E : QCat.{w + 1}) (hE : IsRexObject κ E) (k : Δ[0] ⟶ E.obj),
      IsLocalEquivalence (X := ⟨Δ[0], fun _ _ ↦ False⟩)
        (Y := ofSSet (RexTensor.shape.{w, w + 1} κ) E.obj) k ∧
      IsCardinalCompact (C := RexCardinal.{w, w + 1} κ) ((vertexEquiv _).symm (rexMk E hE)) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have hK := RexTensor.isCardinalShapeFamily_shape.{w, w + 1} κ
  obtain ⟨S, e, R, η, hR, hη, hR'⟩ := exists_rexPresentationData.{w, w + 1} hκ' hK
  have := isCardinalPresentable_shape e hκ' hK
  obtain ⟨-, hc, -⟩ := isCardinalAccessible_rexCardinal_and e hκ' hK η hR hη hR'
  let A : ShapeMarked S := .mk Δ[0] (fun _ ↦ PEmpty) fun _ ↦ nofun
  have : IsCardinalPresentable A κ := (ShapeMarked.isCardinalPresentable_iff hκ' _).2
    ⟨hasCardinalLT_of_finite (Δ[0] : SSet.{w}).N κ hκ'.le,
      have : IsEmpty (Σ i, A.Label i) := ⟨fun x ↦ nomatch x.2⟩
      hasCardinalLT_of_finite _ κ hκ'.le⟩
  let V : (saturated e).FullSubcategory := ⟨R.obj A, (hR A).saturated⟩
  let i : (Δ[0] : SSet.{w + 1}) ≅ uliftFunctor.{w + 1}.obj (Δ[0] : SSet.{w}) :=
    { hom := const ⟨stdSimplex.const 0 0 _⟩
      inv := const (stdSimplex.const 0 0 _)
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        ext n x
        exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app
          (stdSimplex.isTerminalObj₀.hom_ext (const (stdSimplex.const 0 0 _)) (𝟙 _)) n) x.down) }
  exact ⟨saturatedQCat e V, isRexObject_saturatedQCat hκ' hK V, _,
    (IsLocalEquivalence.of_iso (X := ⟨Δ[0], fun _ _ ↦ False⟩) (Y := markedSketch e A) i
      (fun _ _ ↦ False.elim) (by rintro _ _ ⟨m, -⟩; exact nomatch m)).comp
        (isLocalEquivalence_cellular e (hη A) V.property), hc A⟩

end SSet

end
