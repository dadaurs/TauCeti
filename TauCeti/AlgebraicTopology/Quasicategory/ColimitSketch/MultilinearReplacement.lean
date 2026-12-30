/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearSection
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearPoints
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Core
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.AssociationTransport

/-!
# Equivalent multilinear diagrams

Let `M` be a diagram of quasicategories `M l` with projections to factors `M l ⟶ A l i`. Consider a
second diagram `S'` with a natural equivalence `θ : S' ⟶ M`, and projections `S' l ⟶ A' l i` which
agree with those of `M` up to equivalences `A' l i ≃ A l i`. We show that `S'` is multilinear if
`M` is, and that the functors to the simplicial nerve of the category of multilinear functors which
are associated with `M` and with `S'` are the same.

## Main definitions

* `SSet.MultilinearDiagram.replace`: the second diagram.
* `SSet.MultilinearDiagram.IsReplacement`: the comparison of the projections.

## Main results

* `SSet.MultilinearDiagram.IsReplacement.isMultilinear`
* `SSet.MultilinearDiagram.IsReplacement.isAssociated`

## References

* J. Lurie, *Higher Algebra*, Proposition 2.4.2.5 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve TauCeti

namespace SSet

open MultilinearOperators HomotopyCategory QCat ColimitSketch

/-- An inverse of an equivalence is an equivalence. -/
lemma QCat.IsCategoricalEquivalence.exists_inverse {X Y : QCat.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) :
    ∃ g : Y ⟶ X, IsCategoricalEquivalence g ∧ EquivalentFunctors (f.hom ≫ g.hom) (𝟙 _) := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_equivalentFunctors
  obtain ⟨e₁, he₁⟩ := EquivalentFunctors.iff_exists_edge.1 h₁
  obtain ⟨e₂, he₂⟩ := EquivalentFunctors.iff_exists_edge.1 h₂
  exact ⟨ObjectProperty.homMk g, isCategoricalEquivalence_of_isEquivalence_comp f he₂ he₁, h₁⟩

section over

variable {ι : Type w'} {K : ι → SSet.{u}} {I : Type} {A A' : I → SSet.{u}} {T T' D : SSet.{u}}
  {q : ∀ i, T ⟶ A i} {q' : ∀ i, T' ⟶ A' i} {θ : T' ⟶ T} [_hs : ∀ i, Quasicategory (A i)]

/-- Restriction of multilinear functors along a map which is compatible with the families up to
functors that preserve colimits. -/
lemma IsMultilinearOver.precomp_of_equivalentFunctors {a : ∀ i, A' i ⟶ A i}
    (ha : ∀ i, PreservesColimitsOfShapes K (a i))
    (h : ∀ i, EquivalentFunctors (q' i ≫ a i) (θ ≫ q i)) {F : T ⟶ D}
    (hF : IsMultilinearOver K q F) : IsMultilinearOver K q' (θ ≫ F) := by
  obtain ⟨g, hg, hF⟩ := hF
  refine ⟨piObj.map a ≫ g, isContinuous_piObjMap_comp ha hg, ?_⟩
  exact ((show EquivalentFunctors _ _ from hF).comp_left θ).trans
    ((EquivalentFunctors.piObjLift h).symm.comp_right g)

/-- Restriction of multilinear functors, as a map of spaces. -/
def multilinearOverPre [Quasicategory D] (θ : T' ⟶ T) {a : ∀ i, A' i ⟶ A i}
    (ha : ∀ i, PreservesColimitsOfShapes K (a i))
    (h : ∀ i, EquivalentFunctors (q' i ≫ a i) (θ ≫ q i)) :
    (multilinearOver K D q : SSet) ⟶ multilinearOver K D q' :=
  Subcomplex.lift (Subcomplex.ι _ ≫ (pre θ).app D) (by
    rintro n _ ⟨x, rfl⟩
    refine app_mem_inf_core (f := (pre θ).app D) (fun F hF ↦ ?_) x.property
    rw [ihomObj₀Equiv_pre_app]
    exact hF.precomp_of_equivalentFunctors ha h)

lemma multilinearOverPre_ι [Quasicategory D] {a : ∀ i, A' i ⟶ A i}
    (ha : ∀ i, PreservesColimitsOfShapes K (a i))
    (h : ∀ i, EquivalentFunctors (q' i ≫ a i) (θ ≫ q i)) :
    multilinearOverPre (D := D) θ ha h ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre θ).app D :=
  Subcomplex.lift_ι _ _

/-- If the maps are equivalences, restriction is an equivalence of the spaces of multilinear
functors. -/
lemma isWeakHomotopyEquivalence_multilinearOver_pre [Quasicategory D] [Quasicategory T]
    [Quasicategory T'] [∀ i, Quasicategory (A' i)] {a : ∀ i, A' i ⟶ A i}
    (ha : ∀ i, IsCategoricalEquivalence (X := ⟨A' i, inferInstance⟩) (Y := ⟨A i, inferInstance⟩)
      (ObjectProperty.homMk (a i)))
    (hθ : IsCategoricalEquivalence (X := ⟨T', inferInstance⟩) (Y := ⟨T, inferInstance⟩)
      (ObjectProperty.homMk θ))
    (h : ∀ i, EquivalentFunctors (q' i ≫ a i) (θ ≫ q i))
    (ha' : ∀ i, PreservesColimitsOfShapes K (a i)) :
    IsWeakHomotopyEquivalence (multilinearOverPre (D := D) θ ha' h) := by
  refine isWeakHomotopyEquivalence_of_inf_core (f := (pre θ).app D)
    (fun x y ↦ (hθ.pre_app D).isWeakHomotopyEquivalence_rightMappingSpace_map x y)
    (multilinearOverPre_ι ha' h)
    (fun F hF ↦ ?_) fun F hF ↦ ?_
  · rw [ihomObj₀Equiv_pre_app]
    exact hF.precomp_of_equivalentFunctors ha' h
  · obtain ⟨g, hg, hF⟩ := hF
    choose b hb hb' using fun i ↦ (ha i).exists_inverse
    refine ⟨(ihomObj₀Equiv _ _).symm (piObj.lift q ≫ piObj.map (fun i ↦ (b i).hom) ≫ g),
      (congrArg _ (Equiv.apply_symm_apply _ _)).mpr ⟨_, isContinuous_piObjMap_comp
        (fun i ↦ (hb i).preservesColimitsOfShapes K) hg, EquivalentFunctors.refl _⟩, ?_⟩
    have h₁ (i) : EquivalentFunctors (θ ≫ q i ≫ (b i).hom) (q' i) :=
      (((h i).comp_right (b i).hom).symm.trans ((hb' i).comp_left (q' i)))
    have h₂ : EquivalentFunctors (θ ≫ piObj.lift q ≫ piObj.map (fun i ↦ (b i).hom) ≫ g)
        (ihomObj₀Equiv _ _ F) :=
      ((EquivalentFunctors.piObjLift h₁).comp_right g).trans (.symm hF)
    obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1 h₂
    exact ⟨e.ofEq (pre_app_app_ihomObj₀Equiv_symm _ _).symm (Equiv.symm_apply_apply _ _),
      (Edge.isEquivalence_ofEq_iff _ _).2 he⟩

end over

namespace MultilinearDiagram

variable {ι : Type w'} {K : ι → SSet.{u}} {L : Type u} [SmallCategory L]
  (M : MultilinearDiagram L) {S' : L ⥤ SSet.{u}}
  {A' : ∀ l, Fin (M.index.obj l).len → SSet.{u}} (p' : ∀ l i, S'.obj l ⟶ A' l i)

/-- The diagram `S'` with projections `p'`, for the index functor of `M`. -/
abbrev replace : MultilinearDiagram L where
  index := M.index
  functor := S'
  factor := A'
  proj := p'

/-- The diagram `S'` with the projections `p'` is equivalent to `M` by a natural equivalence `θ` and
equivalences `a` of the factors. -/
structure IsReplacement [∀ l, Quasicategory (M.functor.obj l)] [∀ l i, Quasicategory (M.factor l i)]
    [∀ l, Quasicategory (S'.obj l)] [∀ l i, Quasicategory (A' l i)]
    (θ : S' ⟶ M.functor) (a : ∀ l i, A' l i ⟶ M.factor l i) : Prop where
  isCategoricalEquivalence_app (l) : IsCategoricalEquivalence (X := ⟨S'.obj l, inferInstance⟩)
    (Y := ⟨M.functor.obj l, inferInstance⟩) (ObjectProperty.homMk (θ.app l))
  isCategoricalEquivalence_factor (l i) : IsCategoricalEquivalence (X := ⟨A' l i, inferInstance⟩)
    (Y := ⟨M.factor l i, inferInstance⟩) (ObjectProperty.homMk (a l i))
  equivalentFunctors (l i) : EquivalentFunctors (p' l i ≫ a l i) (θ.app l ≫ M.proj l i)

attribute [local instance] uliftCategory

namespace IsReplacement

variable {M p'} [∀ l, Quasicategory (M.functor.obj l)] [hA : ∀ l i, Quasicategory (M.factor l i)]
  [∀ l, Quasicategory (S'.obj l)] [∀ l i, Quasicategory (A' l i)]
  {θ : S' ⟶ M.functor} {a : ∀ l i, A' l i ⟶ M.factor l i} (h : M.IsReplacement p' θ a)

omit [∀ l, Quasicategory (M.functor.obj l)] [∀ l i, Quasicategory (M.factor l i)]
  [∀ l, Quasicategory (S'.obj l)] in
lemma quasicategory_factor (l) (i) : Quasicategory ((M.replace p').factor l i) :=
  ‹∀ l i, Quasicategory (A' l i)› l i

include h

theorem isMultilinear (hM : M.IsMultilinear K) : (M.replace p').IsMultilinear K := by
  intro l l' β j
  obtain ⟨b, hb, hb'⟩ := (h.isCategoricalEquivalence_factor l' j).exists_inverse
  obtain ⟨g, hg, hg'⟩ := IsMultilinearOver.precomp_of_equivalentFunctors
    (_hs := fun i ↦ hA l i.val)
    (q' := (M.replace p').fiberProjections (M.index.map β) j) (θ := θ.app l)
    (a := fun i ↦ a l i.val)
    (fun i ↦ (h.isCategoricalEquivalence_factor l i.val).preservesColimitsOfShapes K)
    (fun i ↦ h.equivalentFunctors l i.val) (hM β j)
  have h₁ : IsMultilinearOver K ((M.replace p').fiberProjections (M.index.map β) j)
      ((θ.app l ≫ M.functor.map β ≫ M.proj l' j) ≫ b.hom) :=
    ⟨g ≫ b.hom, ColimitSketch.IsContinuous.comp hg (hb.preservesColimitsOfShapes K),
      (show EquivalentFunctors _ _ from hg').comp_right b.hom⟩
  refine h₁.of_equivalentFunctors ?_
  change EquivalentFunctors (S'.map β ≫ p' l' j) _
  have h₂ : θ.app l ≫ M.functor.map β ≫ M.proj l' j = S'.map β ≫ θ.app l' ≫ M.proj l' j := by
    rw [← Category.assoc, ← θ.naturality, Category.assoc]
  refine .trans ?_ (.of_eq (congrArg (· ≫ b.hom) h₂).symm)
  exact ((((h.equivalentFunctors l' j).symm.comp_right b.hom).trans
    (hb'.comp_left (p' l' j))).comp_left (S'.map β)).symm

section hom

variable (K) {P : SSet.{u} → Prop} [IsColimitClass K P]

/-- Restriction along the natural equivalence, on the components of the copresheaves. -/
def componentPre (l : L) (Y : MultilinearOperators K P) (α : M.index.obj l ⟶ Y.idx)
    (j : Fin Y.idx.len) :
    (component K M P l Y α j : SSet) ⟶ component K (M.replace p') P l Y α j :=
  have : (Y.fam j).Quasicategory := IsColimitClass.quasicategory K (Y.prop j)
  multilinearOverPre (_hs := fun i ↦ hA l i.val) (D := Y.fam j)
    (q := M.fiberProjections α j) (q' := (M.replace p').fiberProjections α j) (θ.app l)
    (fun i ↦ (h.isCategoricalEquivalence_factor l i.val).preservesColimitsOfShapes K)
    fun i ↦ h.equivalentFunctors l i.val

lemma componentPre_app_val (l : L) (Y : MultilinearOperators K P) (α : M.index.obj l ⟶ Y.idx)
    (j : Fin Y.idx.len) {k : SimplexCategoryᵒᵖ} (x : (component K M P l Y α j : SSet).obj k) :
    ((h.componentPre K l Y α j).app k x).val = ((pre (θ.app l)).app (Y.fam j)).app k x.val :=
  (rfl)

/-- Restriction along the natural equivalence, on the copresheaves of multilinear functors. -/
def copresheafMap (l : L) :
    SimplicialCopresheaf.Hom (copresheaf K M P l) (copresheaf K (M.replace p') P l) where
  app Y := sigmaObj.map fun α ↦ piObj.map fun j ↦ h.componentPre K l Y α j
  naturality Y Z := by
    ext k x
    refine values_ext (K := K) (M := M.replace p') rfl fun j ↦ ?_
    exact pre_app_familyComp_app (B := fun i : FinPointed.Hom.Over x.2.1 j ↦ Y.fam i.val)
      (C := Z.fam j) (θ.app l) (fun i ↦ (x.1.2 i.val).val) (x.2.2 j).val

lemma isWeakHomotopyEquivalence_copresheafMap (l : L) (Y : MultilinearOperators K P) :
    IsWeakHomotopyEquivalence ((h.copresheafMap K (P := P) l).app Y) := by
  have (j : Fin Y.idx.len) : (Y.fam j).Quasicategory := IsColimitClass.quasicategory K (Y.prop j)
  have h₁ (α : M.index.obj l ⟶ Y.idx) (j) :
      IsWeakHomotopyEquivalence (h.componentPre K l Y α j) :=
    isWeakHomotopyEquivalence_multilinearOver_pre
      (K := K) (D := Y.fam j) (_hs := fun i ↦ hA l i.val)
      (q := M.fiberProjections α j) (q' := (M.replace p').fiberProjections α j)
      (fun i ↦ h.isCategoricalEquivalence_factor l i.val) (h.isCategoricalEquivalence_app l)
      (fun i ↦ h.equivalentFunctors l i.val)
      fun i ↦ (h.isCategoricalEquivalence_factor l i.val).preservesColimitsOfShapes K
  have h₂ (α : M.index.obj l ⟶ Y.idx) := piObj.isWeakHomotopyEquivalence_map fun j ↦
    h.componentPre K l Y α j
  exact sigmaObj.isWeakHomotopyEquivalence_map (S := M.index.obj l ⟶ Y.idx) fun α ↦
    piObj.map fun j ↦ h.componentPre K l Y α j

lemma restrict_copresheafMap (hM : M.IsMultilinear K) {l l' : L} (β : l ⟶ l')
    (Y : MultilinearOperators K P) :
    hM.restrict β Y ≫ (h.copresheafMap K l).app Y =
      (h.copresheafMap K l').app Y ≫ (h.isMultilinear hM).restrict β Y := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine values_ext (K := K) (M := M.replace p') (n := l) (Y := Y) (α := M.index.map β ≫ x.1)
    (β := M.index.map β ≫ x.1) (f := fun j ↦ (h.componentPre K l Y (M.index.map β ≫ x.1) j).app k
      (((hM.restrict β Y).app k x).2 j)) (g := fun j ↦ (((h.isMultilinear hM).restrict β Y).app k
        (((h.copresheafMap K l').app Y).app k x)).2 j) rfl fun j ↦ ?_
  have h₁ : (pre (M.functor.map β)).app (Y.fam j) ≫ (pre (θ.app l)).app (Y.fam j) =
      (pre (θ.app l')).app (Y.fam j) ≫ (pre (S'.map β)).app (Y.fam j) := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, θ.naturality]
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ k) (x.2 j).val
  exact (h.componentPre_app_val K l Y _ j _).trans (h₂.trans (congrArg
    (((pre (S'.map β)).app (Y.fam j)).app k) (h.componentPre_app_val K l' Y x.1 j (x.2 j)).symm))

variable {K}

/-- If the values of `M` are the products of the factors then this holds for the second diagram. -/
lemma isCategoricalEquivalence_lift (l : L) (hS : IsCategoricalEquivalence
    (X := ⟨M.functor.obj l, inferInstance⟩) (Y := ⟨piObj (M.factor l), inferInstance⟩)
      (ObjectProperty.homMk (piObj.lift (M.proj l)))) :
    IsCategoricalEquivalence (X := ⟨S'.obj l, inferInstance⟩)
      (Y := ⟨piObj (A' l), inferInstance⟩) (ObjectProperty.homMk (piObj.lift (p' l))) := by
  have h₁ := isCategoricalEquivalence_piObjMap (h.isCategoricalEquivalence_factor l)
  refine .of_comp_right h₁ ?_
  obtain ⟨e, he⟩ := EquivalentFunctors.iff_exists_edge.1
    (EquivalentFunctors.piObjLift (h.equivalentFunctors l)).symm
  exact .of_isEquivalence ((h.isCategoricalEquivalence_app l).comp hS) e he

/-- **Invariance of the associated functor.** A functor which is associated with `M` is associated
with every replacement of `M`. -/
theorem isAssociated {hM : M.IsMultilinear K} {hP : ∀ l i, P (M.factor l i)}
    (hP' : ∀ l i, P (A' l i)) (h₀ : ∀ l i, ∃ a, (M.factor l i).IsInitialVertex a)
    (h₀' : ∀ l i, ∃ a, (A' l i).IsInitialVertex a)
    (hS : ∀ l, IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M.factor l), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift (M.proj l))))
    {I : Type (u + 1)} [SmallCategory I] {E : I ⥤ ULift.{u + 1} L}
    {s : nerve I ⟶ SimplicialNerve (MultilinearOperators K P)} (hs : hM.IsAssociated hP E s) :
    (h.isMultilinear hM).IsAssociated (P := P) hP' E s := by
  refine CopresheafDiagram.Cograph.Corepresents.of_hom hs
    { app := fun l ↦ h.copresheafMap K l.down
      naturality := fun β Y ↦ h.restrict_copresheafMap K hM β Y }
    hM.kanComplex_diagram (h.isMultilinear hM).kanComplex_diagram
    (fun l Y ↦ hM.isWeakHomotopyEquivalence_corepMap hP l.down
      (fun i ↦ (h₀ l.down i).choose_spec) (hS l.down) Y)
    (fun l Y ↦ (h.isMultilinear hM).isWeakHomotopyEquivalence_corepMap hP' l.down
      (fun i ↦ (h₀' l.down i).choose_spec) (h.isCategoricalEquivalence_lift l.down (hS l.down)) Y)
    fun l Y ↦ h.isWeakHomotopyEquivalence_copresheafMap K l.down Y

end hom

end IsReplacement


end MultilinearDiagram

end SSet

end
