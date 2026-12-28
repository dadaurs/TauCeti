/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexExtension
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.SimplicialNerve.Equivalence
import TauCeti.AlgebraicTopology.SimplicialNerve.EquivalenceCriterion

/-!
# The relations of `Rex_κ` hold in `Rex_κ`

The functor `SSet.replacementToRex` sends a simplicial set with marked cocones to the quasicategory
with `κ`-small colimits that it generates. We show that this functor inverts the relations
`SSet.InvertsRexRelations`.

A morphism `f : A ⟶ B` of simplicial sets with marked cocones is inverted if, for every
quasicategory `Y` with `κ`-small colimits, restriction along `f` is bijective on equivalence classes
of the functors to `Y` that send marked cocones to colimit cocones.

## Main results

* `SSet.nerveInverted_replacementToRex`: the criterion.
* `SSet.invertsRexRelations_replacementToRex`: the relations are inverted.
-/

public section

open CategoryTheory Limits Simplicial Opposite SimplicialCategory SimplicialNerve MonoidalClosed
  MonoidalCategory CartesianMonoidalCategory
  EnrichedCategory

universe w

namespace SSet

open CatInftyΔ QCat

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{w}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{w}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
  {L : ShapeMarked T ⥤ (saturated e).FullSubcategory} (η : 𝟭 _ ⟶ L ⋙ (saturated e).ι)
  (hη : ∀ A, IsColimitCellular e (η.app A))

private lemma eHomWhiskerRight_app_homEquiv' {C : Type*} [Category* C] [SimplicialCategory C]
    {x y z : C} (f : x ⟶ y) (g : y ⟶ z) : (eHomWhiskerRight SSet f z).app _ (homEquiv' y z g) =
      homEquiv' x z (f ≫ g) := by
  rw [homEquiv'_comp]
  rfl

section Cylinder

variable {X Y : SSet.{w}} [Quasicategory Y]

/-- A functor on a cylinder that sends the edges in the direction of the interval to equivalences is
equivalent to the constant family given by its restriction to one end. -/
private lemma equivalentFunctors_fst_comp (ψ : X ⊗ Δ[1] ⟶ Y)
    (h : ∀ x : X _⦋0⦌, (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 _) ≫ ψ))).IsEquivalence) :
    EquivalentFunctors ψ (fst _ _ ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ ψ) := by
  let H := stdSimplex.contractionLast.{w} 1
  let G : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] := lift (fst _ _ ≫ fst _ _) (snd _ _ ▷ Δ[1] ≫ H.h)
  have h₀ : ι₀ ≫ G = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₀_fst_assoc, Category.id_comp]
    · rw [Category.assoc, lift_snd, ι₀_comp_assoc, H.h₀, Category.id_comp, Category.comp_id]
  have h₁ : ι₁ ≫ G = fst _ _ ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ι₁_fst_assoc, Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, ι₁_comp_assoc, H.h₁, Category.assoc, lift_snd, comp_const,
        comp_const]
      rfl
  let H' : Homotopy ψ (fst _ _ ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ ψ) :=
    .mk' (G ≫ ψ) (by rw [← Category.assoc, h₀, Category.id_comp])
      (by rw [← Category.assoc, h₁, Category.assoc])
  refine EquivalentFunctors.iff_exists_edge.2 ⟨(ihomEdgeEquiv _ _).symm H',
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun ⟨x, t⟩ ↦ ?_⟩
  have hG : lift (const (x, t) : Δ[1] ⟶ X ⊗ Δ[1]) (𝟙 Δ[1]) ≫ G =
      lift (const x) (lift (const t) (𝟙 _) ≫ H.h) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst_assoc, lift_fst, const_comp]
      rfl
    · rw [Category.assoc, lift_snd, lift_snd, ← Category.assoc, lift_whiskerRight, const_comp]
      rfl
  have key : (Edge.mk' (yonedaEquiv (lift (const x) (lift (const t) (𝟙 _) ≫ H.h) ≫ ψ))
      ).IsEquivalence := by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j
    · refine (congrArg (fun a ↦ (Edge.mk' (yonedaEquiv (lift (const x) a ≫ ψ))).IsEquivalence)
        ?_).mpr (h x)
      ext ⟨⟨m⟩⟩ z i
      refine congrArg Fin.val ((stdSimplex.contractionLast_h_app_apply _ _ i).trans ?_)
      change (if z i = 0 then (0 : Fin 2) else Fin.last 1) = z i
      split_ifs with hi
      · exact hi.symm
      · exact (Fin.eq_one_of_ne_zero _ hi).symm
    · refine (congrArg (fun a ↦ (Edge.mk' (yonedaEquiv (lift (const x) a ≫ ψ))).IsEquivalence)
        (stdSimplex.lift_const_last_contractionLast_h 1 (𝟙 _))).mpr ?_
      have hc : lift (const x) (const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) ≫ ψ =
          (const (ψ.app _ (x, stdSimplex.obj₀Equiv.symm (Fin.last 1))) : Δ[1] ⟶ Y) := by
        rw [← const_comp]
        rfl
      rw [hc]
      exact (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _)
        ((Edge.id_edge _).trans (σ_zero_eq_yonedaEquiv_const _))).1 (Edge.isEquivalence_id _)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 key
  refine .trans ?_ (ihomEdgeEquiv_symm_map_evalAt_edge _ H' _).symm
  rw [Edge.mk'_edge, ← hG, Category.assoc]
  rfl

end Cylinder

section Functors

variable {A : ShapeMarked T} {Y : QCat.{w}}

/-- The functors that send marked cocones to colimit cocones. -/
@[expose]
def IsMarkedFunctor (A : ShapeMarked T) {Y : SSet.{w}} (φ : A.right ⟶ Y) : Prop :=
  ∀ i (m : A.Label i), IsColimitCocone ((selfModel e i).hom ≫ A.marked m ≫ φ)

/-- The functor given by a vertex of the simplicial set of marked maps. -/
private noncomputable def functorOf {hY : IsRexObject.{w, w} κ Y}
    (a : ((markedMaps e hK A).obj (rexMk Y hY)) _⦋0⦌) : A.right ⟶ Y.obj :=
  uliftFunctorTrivial.{w, w}.inv.app A.right ≫
    ihomObj₀Equiv (uliftFunctor.{w}.obj A.right) Y.obj ((relationMapsι hK hY).app _ a)

private lemma selfModel_hom_marked_comp (φ : uliftFunctor.{w}.obj A.right ⟶ Y.obj) {i : ι}
    (m : ((ShapeMarked.uliftFunctor.{w, w} e).obj A).Label i) :
    (selfModel e i).hom ≫ A.marked (ShapeMarked.uliftLabelEquiv e A i m) ≫
      uliftFunctorTrivial.{w, w}.inv.app A.right ≫ φ =
        ((ShapeMarked.uliftFunctor.{w, w} e).obj A).marked m ≫ φ := by
  have h := congrArg (· ≫ φ)
    (selfModel_hom_comp e (A.marked (ShapeMarked.uliftLabelEquiv e A i m)))
  simp only [Category.assoc] at h
  refine h.trans (Eq.trans ?_ (congrArg (· ≫ φ) (ShapeMarked.marked_uliftFunctor e A m).symm))
  exact (Category.assoc _ _ _).symm

private lemma isMarkedFunctor_functorOf {hY : IsRexObject.{w, w} κ Y}
    (a : ((markedMaps e hK A).obj (rexMk Y hY)) _⦋0⦌) :
    IsMarkedFunctor e A (functorOf e hK a) := fun i m ↦
  (congrArg IsColimitCocone (selfModel_hom_marked_comp e _
    ((ShapeMarked.uliftLabelEquiv e A i).symm m))).mpr
      ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 a.property.1 i _ ⟨_, rfl⟩)

private lemma exists_functorOf_eq (hY : IsRexObject.{w, w} κ Y) {φ : A.right ⟶ Y.obj}
    (hφ : IsMarkedFunctor e A φ) :
    ∃ a : ((markedMaps e hK A).obj (rexMk Y hY)) _⦋0⦌, functorOf e hK a = φ := by
  let φ' : uliftFunctor.{w}.obj A.right ⟶ Y.obj := uliftFunctorTrivial.{w, w}.hom.app A.right ≫ φ
  have hφ' : uliftFunctorTrivial.{w, w}.inv.app A.right ≫ φ' = φ :=
    Iso.inv_hom_id_app_assoc uliftFunctorTrivial.{w, w} _ _
  let v := (ihomObj₀Equiv _ _).symm φ'
  have hv : ihomObj₀Equiv _ _ v = φ' := Equiv.apply_symm_apply _ _
  refine ⟨⟨v, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 ?_, ?_⟩, ?_⟩
  · rintro i _ ⟨m, rfl⟩
    refine (congrArg (fun a ↦ IsColimitCocone
      (((ShapeMarked.uliftFunctor.{w, w} e).obj A).marked m ≫ a)) hv).mpr ?_
    refine (congrArg IsColimitCocone (selfModel_hom_marked_comp e φ' m)).mp ?_
    rw [hφ']
    exact hφ i _
  · exact mem_core_obj_zero _
  · exact (congrArg (_ ≫ ·) hv).trans hφ'

private lemma functorOf_restrict {B : ShapeMarked T} (f : A ⟶ B) {hY : IsRexObject.{w, w} κ Y}
    (b : ((markedMaps e hK B).obj (rexMk Y hY)) _⦋0⦌) :
    functorOf e hK (((markedMapsRestrict e hK f).app _).app _ b) =
      f.right ≫ functorOf e hK b := by
  have h' : ihomObj₀Equiv (uliftFunctor.{w}.obj A.right) Y.obj ((relationMapsι hK hY).app _
      (((markedMapsRestrict e hK f).app _).app _ b)) = uliftFunctor.{w}.map f.right ≫
        ihomObj₀Equiv _ Y.obj ((relationMapsι hK hY).app _ b) :=
    ihomObj₀Equiv_app_of_eq _ _ _ (markedMapsRestrict_app_ι e hK f hY) b
  refine (congrArg (_ ≫ ·) h').trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (uliftFunctorTrivial.{w, w}.inv.naturality f.right).symm).trans (Category.assoc _ _ _))

private lemma nonempty_edge_iff {hY : IsRexObject.{w, w} κ Y}
    (a b : ((markedMaps e hK A).obj (rexMk Y hY)) _⦋0⦌) :
    Nonempty (Edge a b) ↔ EquivalentFunctors (functorOf e hK a) (functorOf e hK b) := by
  have := Y.property
  constructor
  · rintro ⟨ε⟩
    refine EquivalentFunctors.comp_left ?_ _
    let ε₀ := ε.map (relationMapsι hK hY)
    let ε' : Edge ((ihomObj₀Equiv _ _).symm (ihomObj₀Equiv _ _ ((relationMapsι hK hY).app _ a)))
        ((ihomObj₀Equiv _ _).symm (ihomObj₀Equiv _ _ ((relationMapsι hK hY).app _ b))) :=
      ε₀.ofEq (Equiv.symm_apply_apply _ _).symm (Equiv.symm_apply_apply _ _).symm
    exact EquivalentFunctors.iff_exists_edge.2 ⟨ε', (Edge.isEquivalence_iff_of_edge_eq
      (e := ε₀) (e' := ε') rfl).1 ((Edge.edge_mem_core_iff ε₀).1 ε.edge.property.2)⟩
  · intro h
    have h' := h.comp_left (uliftFunctorTrivial.{w, w}.hom.app A.right)
    rw [functorOf, functorOf, Iso.hom_inv_id_app_assoc uliftFunctorTrivial.{w, w},
      Iso.hom_inv_id_app_assoc uliftFunctorTrivial.{w, w}] at h'
    obtain ⟨ε, hε⟩ := EquivalentFunctors.iff_exists_edge.1 h'
    let ε' : Edge ((relationMapsι hK hY).app _ a) ((relationMapsι hK hY).app _ b) :=
      ε.ofEq (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
    have hε' : ε'.IsEquivalence :=
      (Edge.isEquivalence_iff_of_edge_eq (e := ε) (e' := ε') rfl).1 hε
    exact ⟨⟨⟨ε'.edge, (Edge.mem_fullEnhancedSubcategory_obj_iff _ ε').2
      ⟨(mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 a.property.1,
        (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 b.property.1⟩,
      (Edge.edge_mem_core_iff ε').2 hε'⟩, Subtype.ext ε'.src_eq, Subtype.ext ε'.tgt_eq⟩⟩

end Functors

include η hη

/-- A morphism is inverted by the functor to `Rex_κ` if restriction along it is bijective on marked
maps up to edges. -/
private lemma nerveInverted_replacementToRex_of_edges {A B : ShapeMarked T} (f : A ⟶ B)
    (h₁ : ∀ Y (a : ((markedMaps e hK A).obj Y) _⦋0⦌), ∃ b : ((markedMaps e hK B).obj Y) _⦋0⦌,
      Nonempty (Edge (((markedMapsRestrict e hK f).app Y).app _ b) a))
    (h₂ : ∀ Y (b b' : ((markedMaps e hK B).obj Y) _⦋0⦌),
      Edge (((markedMapsRestrict e hK f).app Y).app _ b)
        (((markedMapsRestrict e hK f).app Y).app _ b') → Nonempty (Edge b b')) :
    nerveInverted (replacementToRex e hκ hK L) f := by
  let S := saturatedToRex e hκ hK
  let g : S.obj (L.obj A) ⟶ S.obj (L.obj B) := S.map (L.map f)
  let tA (Y) := (toMarkedMaps e hκ hK (η.app A)).app Y
  let tB (Y) := (toMarkedMaps e hκ hK (η.app B)).app Y
  have hA Y : (MorphismProperty.monomorphisms SSet).rlp (tA Y) :=
    rlp_toMarkedMaps_app e hκ hK _ (hη A) Y
  have hB Y : (MorphismProperty.monomorphisms SSet).rlp (tB Y) :=
    rlp_toMarkedMaps_app e hκ hK _ (hη B) Y
  have hc Y : tB Y ≫ (markedMapsRestrict e hK f).app Y = eHomWhiskerRight SSet g Y ≫ tA Y :=
    toMarkedMaps_app_comp e hκ hK f (η.app A) (η.app B) (L.map f) (η.naturality f) Y
  have hc' Y (v : (sHom (S.obj (L.obj B)) Y) _⦋0⦌) :
      ((markedMapsRestrict e hK f).app Y).app _ ((tB Y).app _ v) =
        (tA Y).app _ ((eHomWhiskerRight SSet g Y).app _ v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hc Y) (op ⦋0⦌)) v
  have key : (edgeMk g).IsEquivalence := by
    obtain ⟨b, ⟨ε⟩⟩ := h₁ _ ((tA _).app _ (homEquiv' _ _ (𝟙 _)))
    obtain ⟨v, rfl⟩ := app_surjective_of_rlp_monomorphisms (hB _) (op ⦋0⦌) b
    obtain ⟨v, rfl⟩ := (homEquiv' _ _).surjective v
    obtain ⟨ε', -⟩ := exists_edge_map_eq_of_rlp (hA _)
      (a := homEquiv' _ _ (g ≫ v)) (b := homEquiv' _ _ (𝟙 _))
      (ε.ofEq ((hc' _ _).trans (congrArg _ (eHomWhiskerRight_app_homEquiv' _ _))) rfl)
    refine isEquivalence_edgeMk_of_edges ε' fun k k' ⟨ε⟩ ↦ ?_
    obtain ⟨ε₁⟩ := h₂ _ ((tB _).app _ (homEquiv' _ _ k)) ((tB _).app _ (homEquiv' _ _ k'))
      ((ε.map (tA _)).ofEq
        ((hc' _ _).trans (congrArg _ (eHomWhiskerRight_app_homEquiv' _ _))).symm
        ((hc' _ _).trans (congrArg _ (eHomWhiskerRight_app_homEquiv' _ _))).symm)
    obtain ⟨ε₂, -⟩ := exists_edge_map_eq_of_rlp (hB _) ε₁
    exact ⟨ε₂⟩
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 key
  refine (edgeMk_edge _).trans
    ((congrArg ((fromNerve _).app (op ⦋1⦌)) (nerveMap_app_mk₁ (L ⋙ S) f).symm).trans ?_)
  exact congrArg (fun F ↦ F.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (replacementToRex_eq e hκ hK L).symm

/-- **A morphism of simplicial sets with marked cocones is inverted by the functor to `Rex_κ`** if
restriction along it is bijective on equivalence classes of functors that send marked cocones to
colimit cocones. -/
theorem nerveInverted_replacementToRex {A B : ShapeMarked T} (f : A ⟶ B)
    (h₁ : ∀ (Y : QCat.{w}) (φ : A.right ⟶ Y.obj), IsMarkedFunctor e A φ →
      ∃ ψ : B.right ⟶ Y.obj, IsMarkedFunctor e B ψ ∧ EquivalentFunctors (f.right ≫ ψ) φ)
    (h₂ : ∀ (Y : QCat.{w}) (ψ ψ' : B.right ⟶ Y.obj), IsMarkedFunctor e B ψ →
      IsMarkedFunctor e B ψ' → EquivalentFunctors (f.right ≫ ψ) (f.right ≫ ψ') →
        EquivalentFunctors ψ ψ') :
    nerveInverted (replacementToRex e hκ hK L) f := by
  refine nerveInverted_replacementToRex_of_edges e hκ hK η hη f (fun Y a ↦ ?_) fun Y b b' ε ↦ ?_
  · obtain ⟨Y, hY, rfl⟩ : ∃ (Y' : QCat.{w}) (hY : IsRexObject κ Y'), Y = rexMk Y' hY :=
      ⟨_, Y.property, rfl⟩
    obtain ⟨ψ, hψ, h⟩ := h₁ Y _ (isMarkedFunctor_functorOf e hK a)
    obtain ⟨b, rfl⟩ := exists_functorOf_eq e hK hY hψ
    exact ⟨b, (nonempty_edge_iff e hK _ _).2
      ((EquivalentFunctors.of_eq (functorOf_restrict e hK f b)).trans h)⟩
  · obtain ⟨Y, hY, rfl⟩ : ∃ (Y' : QCat.{w}) (hY : IsRexObject κ Y'), Y = rexMk Y' hY :=
      ⟨_, Y.property, rfl⟩
    exact (nonempty_edge_iff e hK b b').2 (h₂ Y _ _ (isMarkedFunctor_functorOf e hK b)
      (isMarkedFunctor_functorOf e hK b')
      ((EquivalentFunctors.of_eq (functorOf_restrict e hK f b)).symm.trans
        (((nonempty_edge_iff e hK _ _).1 ⟨ε⟩).trans
          (.of_eq (functorOf_restrict e hK f b')))))

/-- The functor to `Rex_κ` inverts the cellular morphisms. -/
theorem nerveInverted_replacementToRex_of_cellular {A B : ShapeMarked T} (q : A ⟶ B)
    (hq : IsColimitCellular e q) : nerveInverted (replacementToRex e hκ hK L) q := by
  let S := saturatedToRex e hκ hK
  have hq' : IsColimitCellular e (q ≫ η.app B) := fun M N p hp ↦ by
    have := hq p hp
    have := hη B p hp
    rw [CategoryTheory.Functor.map_comp]
    infer_instance
  let t (Y) := (toMarkedMaps e hκ hK (S := L.obj B) (q ≫ η.app B)).app Y
  let t' (Y) := (toMarkedMaps e hκ hK (S := L.obj B) (η.app B)).app Y
  have ht Y : (MorphismProperty.monomorphisms SSet).rlp (t Y) :=
    rlp_toMarkedMaps_app e hκ hK _ hq' Y
  have ht' Y : (MorphismProperty.monomorphisms SSet).rlp (t' Y) :=
    rlp_toMarkedMaps_app e hκ hK _ (hη B) Y
  have hc Y : t' Y ≫ (markedMapsRestrict e hK q).app Y = t Y := by
    refine (toMarkedMaps_app_comp e hκ hK q (q ≫ η.app B) (η.app B) (𝟙 (L.obj B))
      (Category.comp_id _).symm Y).trans ?_
    rw [CategoryTheory.Functor.map_id, eHomWhiskerRight_id]
    exact Category.id_comp _
  have hc' Y v : ((markedMapsRestrict e hK q).app Y).app _ ((t' Y).app (op ⦋0⦌) v) =
      (t Y).app _ v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hc Y) (op ⦋0⦌)) v
  refine nerveInverted_replacementToRex_of_edges e hκ hK η hη q (fun Y a ↦ ?_) fun Y b b' ε ↦ ?_
  · obtain ⟨v, rfl⟩ := app_surjective_of_rlp_monomorphisms (ht Y) (op ⦋0⦌) a
    exact ⟨(t' Y).app _ v, ⟨(Edge.id _).ofEq (hc' Y v).symm rfl⟩⟩
  · obtain ⟨v, rfl⟩ := app_surjective_of_rlp_monomorphisms (ht' Y) (op ⦋0⦌) b
    obtain ⟨v', rfl⟩ := app_surjective_of_rlp_monomorphisms (ht' Y) (op ⦋0⦌) b'
    obtain ⟨ε', -⟩ := exists_edge_map_eq_of_rlp (ht Y) (ε.ofEq (hc' Y v) (hc' Y v'))
    exact ⟨ε'.map (t' Y)⟩

/-- The functor to `Rex_κ` inverts the addition of a marked cocone if this cocone is a colimit
cocone for all the functors in question. -/
theorem nerveInverted_replacementToRex_addMarkι {A : ShapeMarked T} {i : ι} (c : T i ⟶ A.right)
    (h : ∀ (Y : QCat.{w}) (φ : A.right ⟶ Y.obj), IsMarkedFunctor e A φ →
      IsColimitCocone ((selfModel e i).hom ≫ c ≫ φ)) :
    nerveInverted (replacementToRex e hκ hK L) (ShapeMarked.addMarkι c) := by
  refine nerveInverted_replacementToRex e hκ hK η hη _ (fun Y φ hφ ↦ ⟨φ, ?_, ?_⟩)
    fun Y ψ ψ' _ _ h ↦ h
  · rintro j (m | ⟨⟨⟨hj⟩⟩⟩)
    · exact hφ j m
    · change j = i at hj
      subst hj
      refine (congrArg IsColimitCocone (congrArg (_ ≫ ·) ?_)).mpr (h Y φ hφ)
      exact congrArg (· ≫ φ) (Category.id_comp c)
  · exact .of_eq (Category.id_comp _)

/-- The functor to `Rex_κ` inverts the inclusions of the ends of the cylinders. -/
theorem nerveInverted_replacementToRex_cylinderι {i₀ : ι} (k : K i₀ ≅ Δ[0]) (e₀ : T i₀ ≅ Δ[1])
    (A : ShapeMarked T) (v : Δ[1] _⦋0⦌) :
    nerveInverted (replacementToRex e hκ hK L) (ShapeMarked.cylinderι e₀ A v) := by
  let i₁ : A.right ⟶ A.right ⊗ Δ[1] := lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1))
  have h₁ (Y : QCat.{w}) (ψ : A.right ⊗ Δ[1] ⟶ Y.obj)
      (hψ : IsMarkedFunctor e (ShapeMarked.cylinder e₀ A) ψ) :
      EquivalentFunctors ψ (fst _ _ ≫ i₁ ≫ ψ) := by
    have := Y.property
    refine equivalentFunctors_fst_comp ψ fun x ↦ ?_
    refine (isColimitCocone_iff_isEquivalence k (selfModel e i₀ ≪≫ e₀) _).1 ?_
    refine (congrArg IsColimitCocone ?_).mp (hψ i₀ (.inr (x, ShapeMarked.singleLabel e₀.hom)))
    refine (congrArg (fun a ↦ _ ≫ a ≫ ψ) (ShapeMarked.marked_cylinder_inr e₀ A x)).trans ?_
    simp only [Iso.trans_hom, Category.assoc]
  have hι : (ShapeMarked.cylinderι e₀ A v).right ≫ fst _ _ = 𝟙 A.right := lift_fst _ _
  refine nerveInverted_replacementToRex e hκ hK η hη _ (fun Y φ hφ ↦ ⟨fst _ _ ≫ φ, ?_, ?_⟩)
    fun Y ψ ψ' hψ hψ' h ↦ ?_
  · have := Y.property
    rintro j (⟨m, v⟩ | ⟨x, ⟨⟨hj⟩⟩⟩)
    · refine (congrArg IsColimitCocone (congrArg (_ ≫ ·) ?_)).mpr (hφ j m)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ) (lift_fst _ _))
    · change j = i₀ at hj
      subst hj
      refine (congrArg IsColimitCocone (congrArg (_ ≫ ·) ?_)).mpr
        (isColimitCocone_selfModel_const e k e₀ (φ.app _ x))
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) (lift_fst _ _)).trans
        (const_comp _ _))
  · exact .of_eq ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) hι).trans
      (Category.id_comp _)))
  · have h₂ (ψ : A.right ⊗ Δ[1] ⟶ Y.obj)
        (hψ : IsMarkedFunctor e (ShapeMarked.cylinder e₀ A) ψ) :
        EquivalentFunctors ((ShapeMarked.cylinderι e₀ A v).right ≫ ψ) (i₁ ≫ ψ) :=
      ((h₁ Y ψ hψ).comp_left _).trans (.of_eq ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ i₁ ≫ ψ) hι).trans (Category.id_comp _))))
    exact (h₁ Y ψ hψ).trans ((((h₂ ψ hψ).symm.trans (h.trans (h₂ ψ' hψ'))).comp_left _).trans
      (h₁ Y ψ' hψ').symm)

/-- **The functor to `Rex_κ` inverts the relations of `Rex_κ`.** -/
theorem invertsRexRelations_replacementToRex {i₀ : ι} (k : K i₀ ≅ Δ[0]) (e₀ : T i₀ ≅ Δ[1]) :
    InvertsRexRelations e e₀ (replacementToRex e hκ hK L) where
  preservesCellAttachments :=
    { span hH hm := isColimitCocone_smallCocone_comp_replacementToRex_span e hκ hK η hη hH
        hm.mono_right
      sigma hH := isColimitCocone_smallCocone_comp_replacementToRex_sigma e hκ hK η hη hH }
  cylinder := nerveInverted_replacementToRex_cylinderι e hκ hK η hη k e₀
  point := nerveInverted_replacementToRex_addMarkι e hκ hK η hη _ fun Y φ _ ↦ by
    have := Y.property
    refine (congrArg IsColimitCocone (congrArg (_ ≫ ·) ?_)).mpr
      (isColimitCocone_selfModel_const e k e₀ (φ.app _ (stdSimplex.obj₀Equiv.symm 0)))
    exact const_comp _ _
  closure i := nerveInverted_replacementToRex_addMarkι e hκ hK η hη _ fun Y φ hφ ↦ by
    have := Y.property
    have hc (b : Bool) : (selfModel e i).hom ≫ closureCone e i b ≫ φ =
        isoCellCone (K i) b ≫ φ :=
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Iso.hom_inv_id_assoc _ _)
    refine (congrArg IsColimitCocone (hc true)).mpr (isColimitCocone_isoCellCone_comp φ ?_)
    refine (congrArg IsColimitCocone ?_).mp (hφ i (ShapeMarked.addMarkLabel _))
    exact (congrArg (fun a ↦ _ ≫ a ≫ φ) (ShapeMarked.marked_addMarkLabel _)).trans (hc false)
  cellular q hq := nerveInverted_replacementToRex_of_cellular e hκ hK η hη q hq

end SSet
