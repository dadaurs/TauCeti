/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Operators
public import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory

/-!
# Restriction of multilinear functors to full subcategories

Let `K` and `K'` be families of shapes, and `P` and `P'` classes of simplicial sets. Suppose that
every object `X` of `P` has a distinguished full subcategory in `P'`, that a functor
`∏ i, A i ⟶ B` which preserves colimits of the shapes `K` in each variable, and which takes objects
of the distinguished subcategories to such objects, restricts to a functor which preserves colimits
of the shapes `K'` in each variable, and that this restriction has a contractible space of inverses.
We show that the simplicial category of the objects of `P` and the multilinear functors which
preserve the distinguished subcategories is equivalent, over finite pointed sets, to a full
subcategory of `MultilinearOperators K' P'`.

The example is the subcategory of `κ`-compact objects of a presentable quasicategory: the symmetric
monoidal quasicategory of `κ`-presentable quasicategories, and functors which preserve small
colimits and `κ`-compact objects, is equivalent to that of small quasicategories with `κ`-small
colimits.

## Main definitions

* `SSet.OperatorRestriction K P K' P'`: the distinguished full subcategories.
* `SSet.OperatorRestriction.preserving`: the morphisms which preserve them.
* `SSet.OperatorRestriction.restriction`: the restriction as a simplicial functor.

## Main results

* `SSet.OperatorRestriction.rlp_restriction_map`: the restriction is a trivial fibration on mapping
  spaces.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' w'' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

namespace SSet

variable {ι : Type w'} {ι' : Type w''}

/-- A choice of a full subcategory in the class `P'` of every object of the class `P`, such that
restriction to these subcategories is an equivalence between multilinear functors which preserve
them and multilinear functors on them. -/
structure OperatorRestriction (K : ι → SSet.{u}) (P : SSet.{u} → Prop) (K' : ι' → SSet.{u})
    (P' : SSet.{u} → Prop) where
  /-- The full subcategory. -/
  sub (X : SSet.{u}) : X.Subcomplex
  mem_iff {X : SSet.{u}} {n : SimplexCategoryᵒᵖ} (x : X.obj n) :
    x ∈ (sub X).obj n ↔ ∀ v : ⦋0⦌ ⟶ n.unop, X.map v.op x ∈ (sub X).obj (op ⦋0⦌)
  prop {X : SSet.{u}} (hX : P X) : P' (sub X)
  isContinuous {J : Type} [Finite J] {A : J → SSet.{u}} {B : SSet.{u}} (hA : ∀ j, P (A j))
    (hB : P B) {f : piObj A ⟶ B} (hf : (ColimitSketch.pi fun j ↦ .ofSSet K (A j)).IsContinuous f)
    {g : (piObj fun j ↦ (sub (A j) : SSet)) ⟶ sub B}
    (hg : g ≫ (sub B).ι = piObj.map (fun j ↦ (sub (A j)).ι) ≫ f) :
    (ColimitSketch.pi fun j ↦ .ofSSet K' (sub (A j))).IsContinuous g
  exists_lift {J : Type} [Finite J] {A : J → SSet.{u}} {B : SSet.{u}} (hA : ∀ j, P (A j))
    (hB : P B) {S T : SSet.{u}} (j : S ⟶ T) [Mono j] {t : S ⟶ (ihom (piObj A)).obj B}
    (ht : Subcomplex.range t ≤ multilinear K A B)
    {b : T ⟶ (ihom (piObj fun j ↦ (sub (A j) : SSet))).obj (sub B)}
    (hb : Subcomplex.range b ≤ multilinear K' (fun j ↦ (sub (A j) : SSet)) (sub B))
    (hw : t ≫ (pre (piObj.map fun j ↦ (sub (A j)).ι)).app B = j ≫ b ≫ (ihom _).map (sub B).ι) :
    ∃ q : T ⟶ (ihom (piObj A)).obj B, Subcomplex.range q ≤ multilinear K A B ∧ j ≫ q = t ∧
      q ≫ (pre (piObj.map fun j ↦ (sub (A j)).ι)).app B = b ≫ (ihom _).map (sub B).ι

namespace OperatorRestriction

variable {K : ι → SSet.{u}} {P : SSet.{u} → Prop} {K' : ι' → SSet.{u}} {P' : SSet.{u} → Prop}
  (R : OperatorRestriction K P K' P')

section Functors

variable {J : Type} {A : J → SSet.{u}} {B : SSet.{u}}

/-- The simplices of the function complex which take the distinguished subcategories to the
distinguished subcategory. -/
@[expose]
def Respects {n : SimplexCategoryᵒᵖ} (x : ((ihom (piObj A)).obj B).obj n) : Prop :=
  ∀ (c : SimplexCategoryᵒᵖ) (a : n ⟶ c) (y : (piObj fun j ↦ (R.sub (A j) : SSet)).obj c),
    (show Functor.HomObj _ _ _ from x).app c a (fun j ↦ (y j).val) ∈ (R.sub B).obj c

variable {R}

lemma Respects.map {n m : SimplexCategoryᵒᵖ} {x : ((ihom (piObj A)).obj B).obj n}
    (hx : R.Respects x) (f : n ⟶ m) : R.Respects (((ihom (piObj A)).obj B).map f x) :=
  fun c a y ↦ hx c (f ≫ a) y

lemma respects_iff_forall_vertex {n : SimplexCategoryᵒᵖ} (x : ((ihom (piObj A)).obj B).obj n) :
    R.Respects x ↔ ∀ v : ⦋0⦌ ⟶ n.unop, R.Respects (((ihom (piObj A)).obj B).map v.op x) := by
  refine ⟨fun h v ↦ h.map _, fun h c a y ↦ (R.mem_iff _).2 fun v ↦ ?_⟩
  have h' := h (v ≫ a.unop) (op ⦋0⦌) (𝟙 _)
    ((piObj fun j ↦ (R.sub (A j) : SSet)).map v.op y)
  refine Set.mem_of_eq_of_mem ?_ h'
  refine (ConcreteCategory.congr_hom ((show Functor.HomObj _ _ _ from x).naturality v.op a)
    _).symm.trans ?_
  rfl

/-- Restriction of a simplex of the function complex. -/
@[expose]
def restrict {n : SimplexCategoryᵒᵖ} (x : ((ihom (piObj A)).obj B).obj n) (hx : R.Respects x) :
    ((ihom (piObj fun j ↦ (R.sub (A j) : SSet))).obj (R.sub B)).obj n :=
  show Functor.HomObj _ _ _ from
  { app c a := ↾fun y ↦ ⟨(show Functor.HomObj _ _ _ from x).app c a fun j ↦ (y j).val, hx c a y⟩
    naturality f a := by
      ext y
      refine Subtype.ext ?_
      exact ConcreteCategory.congr_hom ((show Functor.HomObj _ _ _ from x).naturality f a)
        (show (piObj A).obj _ from fun j ↦ (y j).val) }

lemma map_ι_restrict {n : SimplexCategoryᵒᵖ} (x : ((ihom (piObj A)).obj B).obj n)
    (hx : R.Respects x) : ((ihom _).map (R.sub B).ι).app n (restrict x hx) =
      ((pre (piObj.map fun j ↦ (R.sub (A j)).ι)).app B).app n x := by
  have h : (pre (piObj.map fun j ↦ (R.sub (A j)).ι)).app B =
      curry (piObj.map (fun j ↦ (R.sub (A j)).ι) ▷ _ ≫ (ihom.ev _).app B) := by
    rw [← uncurry_pre, curry_uncurry]
  rw [h]
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext y
  exact congrArg (fun p : n ⟶ c ↦ (show Functor.HomObj _ _ _ from x).app c p fun j ↦ (y j).val)
    (Category.comp_id a).symm

/-- A simplex whose restriction to the distinguished subcategories takes values in the
distinguished subcategory respects these subcategories. -/
lemma respects_of_map_ι_eq {n : SimplexCategoryᵒᵖ} {x : ((ihom (piObj A)).obj B).obj n}
    {z : ((ihom (piObj fun j ↦ (R.sub (A j) : SSet))).obj (R.sub B)).obj n}
    (h : ((ihom _).map (R.sub B).ι).app n z =
      ((pre (piObj.map fun j ↦ (R.sub (A j)).ι)).app B).app n x) : R.Respects x := by
  have h' : (pre (piObj.map fun j ↦ (R.sub (A j)).ι)).app B =
      curry (piObj.map (fun j ↦ (R.sub (A j)).ι) ▷ _ ≫ (ihom.ev _).app B) := by
    rw [← uncurry_pre, curry_uncurry]
  rw [h'] at h
  intro c a y
  refine Set.mem_of_eq_of_mem ?_ ((show Functor.HomObj _ _ _ from z).app c a y).property
  refine (congrArg (fun p : n ⟶ c ↦ (show Functor.HomObj _ _ _ from x).app c p
    fun j ↦ (y j).val) (Category.comp_id a).symm).trans ?_
  exact (congrArg (fun w ↦ (show Functor.HomObj (piObj fun j ↦ (R.sub (A j) : SSet)) B
    (coyoneda.rightOp.obj n).unop from w).app c a y) h).symm

lemma restrict_eq_of_map_ι_eq {n : SimplexCategoryᵒᵖ} {x : ((ihom (piObj A)).obj B).obj n}
    {z : ((ihom (piObj fun j ↦ (R.sub (A j) : SSet))).obj (R.sub B)).obj n}
    (h : ((ihom _).map (R.sub B).ι).app n z =
      ((pre (piObj.map fun j ↦ (R.sub (A j)).ι)).app B).app n x) (hx : R.Respects x) :
    restrict x hx = z := by
  have h' := (map_ι_restrict x hx).trans h.symm
  refine Functor.functorHom_ext fun c a ↦ ?_
  ext y
  exact Subtype.ext (congrArg (fun w ↦ (show Functor.HomObj (piObj fun j ↦ (R.sub (A j) : SSet)) B
    (coyoneda.rightOp.obj n).unop from w).app c a y) h')

end Functors

section Quasicategories

variable {J : Type} {A : J → SSet.{u}} {B : SSet.{u}}

lemma sub_eq (X : SSet.{u}) :
    R.sub X = X.fullEnhancedSubcategory fun x ↦ x ∈ (R.sub X).obj (op ⦋0⦌) := by
  refine Subfunctor.ext (funext fun n ↦ Set.ext fun x ↦ ?_)
  exact (R.mem_iff x).trans (mem_fullEnhancedSubcategory_obj_iff _ _).symm

instance (X : SSet.{u}) : IsFullyFaithful (R.sub X).ι := by
  rw [R.sub_eq X]
  infer_instance

variable {R}

/-- The restriction of a multilinear functor is multilinear. -/
lemma restrict_mem [Finite J] [IsColimitClass K P] [IsColimitClass K' P'] (hA : ∀ j, P (A j))
    (hB : P B) {n : SimplexCategoryᵒᵖ} {x : ((ihom (piObj A)).obj B).obj n} (hx : R.Respects x)
    (h : x ∈ (multilinear K A B).obj n) :
    restrict x hx ∈ (multilinear K' (fun j ↦ (R.sub (A j) : SSet)) (R.sub B)).obj n := by
  have : B.Quasicategory := IsColimitClass.quasicategory K hB
  have : (R.sub B : SSet).Quasicategory := IsColimitClass.quasicategory K' (R.prop hB)
  refine ⟨(mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ ?_, (mem_core_iff _).2 fun f ↦ ?_⟩
  · refine R.isContinuous hA hB ((mem_fullEnhancedSubcategory_obj_iff _ _).1 h.1 v) ?_
    refine (ihomObj₀Equiv_ihom_map_app _ _ _).symm.trans ?_
    refine (congrArg _ (map_ι_restrict _ (hx.map v.op))).trans ?_
    obtain ⟨g, hg⟩ := (ihomObj₀Equiv _ _).symm.surjective
      (((ihom (piObj A)).obj B).map v.op x)
    rw [← hg, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
    exact congrArg (_ ≫ ·) (Equiv.apply_symm_apply (ihomObj₀Equiv (piObj A) B) g).symm
  · refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun y ↦ ?_
    refine (Edge.isEquivalence_map_iff_of_isFullyFaithful (R.sub B).ι _).1 ?_
    have h' := (((mem_core_iff _).1 h.2 f).map
      ((pre (piObj.map fun j ↦ (R.sub (A j)).ι)).app B)).map (evalAt y B)
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h'
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, Edge.map_edge]
    refine (congrArg ((evalAt y B).app _) (map_ι_restrict _ (hx.map f.op)).symm).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (ihom_map_evalAt _ _) _) _

end Quasicategories

/-! ### The simplicial functor -/

/-- The multilinear functors which preserve the distinguished subcategories. -/
@[expose]
def preserving : MorphismProperty (MultilinearOperators K P) :=
  fun _ _ f ↦ ∀ l, R.Respects (f.2 l).val

lemma preserving_iff {X Y : MultilinearOperators K P} (f : X ⟶ Y) :
    R.preserving f ↔ ∀ l, R.Respects (f.2 l).val :=
  Iff.rfl

lemma respects_compSimplex {X Y Z : MultilinearOperators K P} {n : SimplexCategoryᵒᵖ}
    {f : (MultilinearOperators.mapping X Y).obj n} {g : (MultilinearOperators.mapping Y Z).obj n}
    (hf : ∀ l, R.Respects (f.2 l).val) (hg : ∀ l, R.Respects (g.2 l).val) (l : Fin Z.idx.len) :
    R.Respects ((MultilinearOperators.compSimplex f g).2 l).val :=
  fun c a y ↦ hg l c a fun j ↦ ⟨_, hf j.val c a fun i ↦
    y (MultilinearOperators.overIncl f.1 g.1 l j i)⟩

instance : R.preserving.IsMultiplicative where
  id_mem _ l _ _ y := (y ⟨l, rfl⟩).property
  comp_mem _ _ hf hg := R.respects_compSimplex hf hg

lemma mem_mappingSubcomplex_iff (X Y : WideSubcategory R.preserving) {n : SimplexCategoryᵒᵖ}
    (x : (sHom X.obj Y.obj).obj n) : x ∈ (WideSubcategory.mappingSubcomplex X Y).obj n ↔
      ∀ l, R.Respects (x.2 l).val := by
  refine (mem_fullEnhancedSubcategory_obj_iff _ _).trans ⟨fun h l ↦ ?_, fun h v ↦ ?_⟩
  · refine (respects_iff_forall_vertex _).2 fun v ↦ ?_
    have h' := h v
    rw [MultilinearOperators.homEquiv'_symm_apply] at h'
    exact h' l
  · rw [MultilinearOperators.homEquiv'_symm_apply]
    exact fun l ↦ (h l).map v.op

variable [IsColimitClass K P] [IsColimitClass K' P']

/-- The sequence of the distinguished subcategories. -/
@[expose, simps]
def subSequence (X : MultilinearOperators K P) : MultilinearOperators K' P' where
  idx := X.idx
  fam i := R.sub (X.fam i)
  prop i := R.prop (X.prop i)

/-- Restriction to the distinguished subcategories on simplices of the mapping simplicial sets. -/
@[expose]
def restrictSimplex {X Y : MultilinearOperators K P} {n : SimplexCategoryᵒᵖ}
    (x : (MultilinearOperators.mapping X Y).obj n) (hx : ∀ l, R.Respects (x.2 l).val) :
    (MultilinearOperators.mapping (R.subSequence X) (R.subSequence Y)).obj n :=
  ⟨x.1, fun l ↦ ⟨restrict (J := FinPointed.Hom.Over x.1 l) (A := fun i ↦ X.fam i.val)
    (B := Y.fam l) (x.2 l).val (hx l), restrict_mem (K := K) (K' := K') (P := P) (P' := P')
      (J := FinPointed.Hom.Over x.1 l) (A := fun i ↦ X.fam i.val) (B := Y.fam l)
      (fun i ↦ X.prop i.val) (Y.prop l) (hx l) (x.2 l).property⟩⟩

/-- Restriction to the distinguished subcategories on mapping simplicial sets. -/
@[expose]
def restrictMap (X Y : WideSubcategory R.preserving) :
    (WideSubcategory.mappingSubcomplex X Y : SSet) ⟶
      MultilinearOperators.mapping (R.subSequence X.obj) (R.subSequence Y.obj) where
  app _ := ↾fun x ↦ R.restrictSimplex x.val ((R.mem_mappingSubcomplex_iff X Y x.val).1 x.property)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x ↦
    MultilinearOperators.mapping_ext (X := R.subSequence X.obj) (Y := R.subSequence Y.obj)
      (α := x.val.1) fun _ ↦ rfl

/-- **Restriction to the distinguished subcategories** as a simplicial functor. -/
@[expose]
def restriction : EnrichedFunctor SSet.{u} (WideSubcategory R.preserving)
    (MultilinearOperators K' P') where
  obj X := R.subSequence X.obj
  map X Y := R.restrictMap X Y
  map_id X := by
    refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ ?_)
    exact MultilinearOperators.mapping_ext (X := R.subSequence X.obj) (Y := R.subSequence X.obj)
      (α := 𝟙 _) fun _ ↦ rfl
  map_comp X Y Z := by
    refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact MultilinearOperators.mapping_ext (X := R.subSequence X.obj) (Y := R.subSequence Z.obj)
      (α := x.1.val.1 ≫ x.2.val.1) fun _ ↦ rfl

open modelCategoryQuillen sigmaObj in
/-- **The restriction is a trivial fibration on mapping spaces.** -/
theorem rlp_restrictMap (V W : WideSubcategory R.preserving) :
    (MorphismProperty.monomorphisms SSet).rlp (R.restrictMap V W) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  let α : V.obj.idx ⟶ W.obj.idx := (yonedaEquiv b).1
  have hα (m) (x : (Δ[n] : SSet.{u}).obj m) : (b.app m x).1 = α := by
    obtain ⟨σ, hσ⟩ := yonedaEquiv.symm.surjective b
    simp only [α, ← hσ, Equiv.apply_symm_apply]
    rfl
  have hw (m) (x : (∂Δ[n] : SSet.{u}).obj m) :
      R.restrictSimplex (t.app m x).val ((R.mem_mappingSubcomplex_iff V W _).1
        (t.app m x).property) = b.app m (∂Δ[n].ι.app m x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w m) x
  obtain ⟨b', hb'⟩ := exists_comp_ι_eq b α hα
  obtain ⟨t', ht'⟩ := exists_comp_ι_eq (t ≫ (WideSubcategory.mappingSubcomplex V W).ι) α
    fun m x ↦ (congrArg Sigma.fst (hw m x)).trans (hα m _)
  have hb'' (m x) : b.app m x = ⟨α, b'.app m x⟩ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hb' m) x).symm
  have ht'' (m x) : (t.app m x).val = ⟨α, t'.app m x⟩ :=
    congrArg (fun q ↦ q.app m x) ht'.symm
  have hr (m x) : ∀ l, R.Respects (t'.app m x l).val := by
    have := (R.mem_mappingSubcomplex_iff V W _).1 (t.app m x).property
    rw [ht''] at this
    exact this
  have hw' (m x l) : restrict (t'.app m x l).val (hr m x l) =
      (b'.app m (∂Δ[n].ι.app m x) l).val := by
    have h : R.restrictSimplex (X := V.obj) (Y := W.obj) ⟨α, t'.app m x⟩ (hr m x) =
        ⟨α, b'.app m (∂Δ[n].ι.app m x)⟩ := by
      refine Eq.trans ?_ ((hw m x).trans (hb'' m _))
      congr 1
      exact (ht'' m x).symm
    exact congrArg Subtype.val (congrFun (eq_of_heq (Sigma.mk.inj h).2) l)
  have (l : Fin W.obj.idx.len) := R.exists_lift (J := FinPointed.Hom.Over α l)
    (A := fun i ↦ V.obj.fam i.val) (B := W.obj.fam l) (fun i ↦ V.obj.prop i.val) (W.obj.prop l)
    ∂Δ[n].ι (t := t' ≫ piObj.proj _ l ≫ Subcomplex.ι _) (b := b' ≫ piObj.proj _ l ≫ Subcomplex.ι _)
    (by rintro _ _ ⟨x, rfl⟩; exact (t'.app _ x l).property)
    (by rintro _ _ ⟨x, rfl⟩; exact (b'.app _ x l).property)
    (NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      ((map_ι_restrict _ (hr m x l)).symm.trans
        (congrArg (((ihom _).map (R.sub (W.obj.fam l)).ι).app m) (hw' m x l)))))
  choose q hq hq₁ hq₂ using this
  have hq₂' (m x l) := (ConcreteCategory.congr_hom (NatTrans.congr_app (hq₂ l) m) x).symm
  let s : Δ[n] ⟶ MultilinearOperators.mapping V.obj W.obj :=
    piObj.lift (fun l ↦ Subcomplex.lift (q l) (hq l)) ≫
      sigmaObj.ι (fun α ↦ piObj (MultilinearOperators.component V.obj W.obj α)) α
  have hs : Subcomplex.range s ≤ WideSubcategory.mappingSubcomplex V W := by
    rintro m _ ⟨x, rfl⟩
    exact (R.mem_mappingSubcomplex_iff V W _).2 fun l ↦ respects_of_map_ι_eq (hq₂' m x l)
  refine ⟨⟨Subcomplex.lift s hs, ?_, ?_⟩⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, ← ht']
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact MultilinearOperators.mapping_ext fun l ↦ congrArg (fun q ↦ q.app m x) (hq₁ l)
  · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine Eq.trans ?_ (hb'' m x).symm
    exact MultilinearOperators.mapping_ext (X := R.subSequence V.obj) (Y := R.subSequence W.obj)
      fun l ↦ restrict_eq_of_map_ι_eq (hq₂' m x l) _

/-- The projection to finite pointed sets of the restriction. -/
lemma simplicialNerveMap_restriction_projection :
    simplicialNerveMap R.restriction ≫ projection (MultilinearOperators.toFinPointed K' P') =
      simplicialNerveMap (WideSubcategory.simplicialInclusion R.preserving) ≫
        projection (MultilinearOperators.toFinPointed K P) := by
  ext n G
  change (projection _).app n ((simplicialNerveMap _).app n G) =
    (projection _).app n ((simplicialNerveMap _).app n G)
  rw [simplicialNerveMap_app, simplicialNerveMap_app]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  rfl

end OperatorRestriction

end SSet

end
