/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.ValueFunctor
public import TauCeti.CategoryTheory.Category.Pointed.UnitAction
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalBase
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfInitial

/-!
# Multiplication by the unit module is the action

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `C`, and let `M` be an
`A`-module. The equivalence `A ⊗_A M ≃ M` in `Mod_A(C)` induces a map `A ⊗ M ⟶ A ⊗_A M ≃ M` in `C`.
We show that it is the action of `A` on `M`.

The tensor product of `A` and `M` is given by an object `z` of `Mod_A(C)^⊗` over `⟨2⟩` with
components `A` and `M`, and the equivalence is given by a map `z ⟶ M` over the fold map whose
restriction to `M` is the identity.

## Main definitions

* `SSet.modulesOver.UnitPair M`: the object `(A, M)` of `Mod_A(C)^⊗`, with its projections, its
  multiplication and the inclusion of `M`.

## Main results

* `SSet.modulesOver.UnitPair.homMk_comp_mul_eq`: the multiplication is the action.
* `SSet.modulesOver.homMk_comp_action_comp_edge_eq`: a natural transformation of underlying
  objects, which is the identity of `A`, commutes with the actions.
* `SSet.modulesOver.UnderlyingTransformation.homMk_edge_eq_of_freePair`: such a transformation is
  determined on free modules by its values on the generators.

## References

* J. Lurie, *Higher Algebra*, Section 3.4.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory

/-- The Segal condition for two inert maps. -/
lemma IsSegal.isSegalCone_bool {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
    [CoCartesianFibration q] (hq : IsSegal q) {c m m' : FinPointed.{u}} {f : c ⟶ m} {f' : c ⟶ m'}
    (hf : f.IsInert) (hf' : f'.IsInert)
    (h : ∀ i : Fin c.len, (f.toFun i.succ ≠ 0 ↔ f'.toFun i.succ = 0)) {y z z' : X _⦋0⦌}
    (hy : q.app _ y = c.vertex) {r : Edge y z} {r' : Edge y z'} (hr : r.IsCoCartesian q)
    (hr' : r'.IsCoCartesian q) (hrf : (r.map q).edge = (nerve.edgeMk f).edge)
    (hrf' : (r'.map q).edge = (nerve.edgeMk f').edge) :
    IsSegalCone (toBase q) (Bool.rec (homMk r) (homMk r') :
      ∀ j, HomotopyCategory.mk y ⟶ Bool.rec (.mk z) (.mk z') j) := by
  have H := hq.isSegalCone_homMk (J := ULift.{u} Bool) (m := fun j ↦ Bool.rec m m' j.down)
    (fun j ↦ (Bool.rec f f' j.down : c ⟶ Bool.rec m m' j.down))
    (fun j ↦ match j with
      | ⟨false⟩ => hf
      | ⟨true⟩ => hf')
    (fun i ↦ by
      by_cases hi : f.toFun i.succ = 0
      · refine ⟨⟨true⟩, fun h' ↦ (h i).2 h' hi, ?_⟩
        rintro ⟨_ | _⟩ hj
        · exact absurd hi hj
        · rfl
      · refine ⟨⟨false⟩, hi, ?_⟩
        rintro ⟨_ | _⟩ hj
        · rfl
        · exact absurd ((h i).1 hi) hj) hy
    (z := fun j ↦ Bool.rec z z' j.down)
    (fun j ↦ (Bool.rec r r' j.down : Edge y (Bool.rec z z' j.down)))
    (fun j ↦ match j with
      | ⟨false⟩ => hr
      | ⟨true⟩ => hr')
    (fun j ↦ match j with
      | ⟨false⟩ => hrf
      | ⟨true⟩ => hrf')
  have hrL (j : Bool) : (toBase q).IsHomLift (Bool.rec f f' j : c ⟶ Bool.rec m m' j)
      (Bool.rec (homMk r) (homMk r') j :
        HomotopyCategory.mk y ⟶ Bool.rec (.mk z) (.mk z') j) := match j with
    | false => isHomLift_homMk_iff.2 hrf
    | true => isHomLift_homMk_iff.2 hrf'
  have hrL' (j : ULift.{u} Bool) : (toBase q).IsHomLift
      (Bool.rec f f' j.down : c ⟶ Bool.rec m m' j.down)
      (homMk (Bool.rec r r' j.down : Edge y (Bool.rec z z' j.down))) := match j with
    | ⟨false⟩ => isHomLift_homMk_iff.2 hrf
    | ⟨true⟩ => isHomLift_homMk_iff.2 hrf'
  have hy' : (toBase q).obj (.mk y) = c := congrArg nerveEquiv hy
  refine .of_isHomLift (fun j ↦ (Bool.rec f f' j : c ⟶ Bool.rec m m' j)) hy' fun x k g hg ↦ ?_
  let g' (j : ULift.{u} Bool) : x ⟶ HomotopyCategory.mk (Bool.rec z z' j.down) := match j with
    | ⟨false⟩ => g false
    | ⟨true⟩ => g true
  have hgL (j : ULift.{u} Bool) : (toBase q).IsHomLift
      (k ≫ (Bool.rec f f' j.down : c ⟶ Bool.rec m m' j.down)) (g' j) := match j with
    | ⟨false⟩ => hg false
    | ⟨true⟩ => hg true
  obtain ⟨l, hl, hl'⟩ := H.exists_isHomLift
    (fun j ↦ (Bool.rec f f' j.down : c ⟶ Bool.rec m m' j.down)) k rfl hy' g'
  refine ⟨l, ⟨hl, fun j ↦ match j with
    | false => hl' ⟨false⟩
    | true => hl' ⟨true⟩⟩, fun l' h' ↦ ?_⟩
  have := h'.1
  exact H.hom_ext_of_isHomLift k fun j ↦ match j with
    | ⟨false⟩ => (h'.2 false).trans (hl' ⟨false⟩).symm
    | ⟨true⟩ => (h'.2 true).trans (hl' ⟨true⟩).symm

/-- Edges with the same underlying simplex agree in the homotopy category, up to the equalities of
their endpoints. -/
lemma HomotopyCategory.homMk_comp_eqToHom {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (h : e.edge = e'.edge) (hx : HomotopyCategory.mk x = .mk x')
    (hy : HomotopyCategory.mk y = .mk y') :
    homMk e ≫ eqToHom hy = eqToHom hx ≫ homMk e' := by
  obtain rfl : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  obtain rfl := Edge.ext h
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

private lemma comp_lift {𝒳 S : Type*} [Category* 𝒳] [Category* S] {Q : 𝒳 ⥤ S} {a b c : 𝒳}
    {r s t : S} {f : r ⟶ s} {g : s ⟶ t} {φ : a ⟶ b} {ψ : b ⟶ c} (_ : Q.IsHomLift f φ)
    (_ : Q.IsHomLift g ψ) : Q.IsHomLift (f ≫ g) (φ ≫ ψ) :=
  IsHomLift.comp Q f g φ ψ

private lemma isHomLift_eqToHom {𝒳 S : Type*} [Category* 𝒳] [Category* S] (Q : 𝒳 ⥤ S) {a b : 𝒳}
    (h : a = b) {s : S} (hs : Q.obj a = s) : Q.IsHomLift (𝟙 s) (eqToHom h) := by
  subst h
  exact IsHomLift.id hs

namespace modulesOver

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {A : (commAlgebras q : SSet) _⦋0⦌}

/-- **The product of the unit module and a module.** The object `(A, M)` of `Mod_A(C)^⊗` over `⟨2⟩`,
with its projections to `A` and `M`, the inclusion of `M` given by the unit, and a map to `M` over
the fold map whose restriction to `M` is the identity. -/
structure UnitPair (M : (modulesOver A) _⦋0⦌) where
  /-- The pair. -/
  pair : (modulesOver A) _⦋0⦌
  /-- The projection to the unit module. -/
  fst : Edge pair ((self A).app _ (FinPointed.mk 1).vertex)
  /-- The projection to the module. -/
  snd : Edge pair M
  /-- The multiplication. -/
  mul : Edge pair M
  /-- The inclusion of the module. -/
  incl : Edge M pair
  /-- The map from the module to the unit over `⟨0⟩`. -/
  zero : Edge M ((self A).app _ (FinPointed.mk 0).vertex)
  π_pair : (π A).app _ pair = (FinPointed.mk 2).vertex
  isCoCartesian_fst : fst.IsCoCartesian (π A)
  isCoCartesian_snd : snd.IsCoCartesian (π A)
  map_fst : (fst.map (π A)).edge = (nerve.edgeMk (projTwo 0)).edge
  map_snd : (snd.map (π A)).edge = (nerve.edgeMk (projTwo 1)).edge
  map_mul : (mul.map (π A)).edge = (nerve.edgeMk foldTwo).edge
  map_incl : (incl.map (π A)).edge = (nerve.edgeMk inclTwo).edge
  incl_fst : homMk incl ≫ homMk fst = homMk zero ≫ homMk ((nerve.edgeMk ofPoint).map (self A))
  incl_snd : homMk incl ≫ homMk snd = 𝟙 _
  incl_mul : homMk incl ≫ homMk mul = 𝟙 _

namespace UnitPair

private lemma app_π_self (n : FinPointed.{u}) : (π A).app _ ((self A).app _ n.vertex) = n.vertex :=
  congrArg (fun f ↦ f.app (op ⦋0⦌) n.vertex) (self_π A)

private lemma value_null_apply {n : FinPointed.{u}} {M : (modulesOver A) _⦋0⦌} {m : FinPointed.{u}}
    (hM : (π A).app _ M = m.vertex) : (value A (null n)).app _ M =
      (algebraSection A).app _ (smashForget.obj (null n, m)).vertex := by
  refine (congrArg (fun f ↦ f.app (op ⦋0⦌) M) (value_null A n)).trans ?_
  exact (congrArg (fun k ↦ (value A (null n)).app (op ⦋0⦌) ((self A).app _ k)) hM).trans
    (value_self A _ _)

private lemma map_value_null_edge {M M' : (modulesOver A) _⦋0⦌} (s : Edge M M')
    {m m' : FinPointed.{u}} {g : m ⟶ m'} (hs : (s.map (π A)).edge = (nerve.edgeMk g).edge)
    (n : FinPointed.{u}) : (s.map (value A (null n))).edge =
      ((nerve.edgeMk (smashMap (𝟙 (null n)) g)).map (algebraSection A)).edge := by
  refine (congrArg (fun f ↦ f.app (op ⦋1⦌) s.edge) (value_null A n)).trans ?_
  exact (congrArg (fun k ↦ (value A (null n)).app (op ⦋1⦌) ((self A).app _ k)) hs).trans
    (map_value_self_edge A _ g)

variable [SymmetricMonoidal q] {M : (modulesOver A) _⦋0⦌}

omit [SymmetricMonoidal q] in
private lemma isCoCartesian_mapShape (M : (modulesOver A) _⦋0⦌) {k k' : MarkedFinPointed.{u}}
    {f : k ⟶ k'} (hf : f.hom.IsInert) : (mapShape A M f).IsCoCartesian q :=
  (ihomFamily.preservesMarked_iff.1 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
    ((toModuleFamily A).app _ M).property) (nerve.edgeMk f) hf).of_edge_eq
      (ihomFamily.mapEdge_edge _ _).symm

private lemma isInert_toAlg : (toAlg.{u}).hom.IsInert := by
  refine (FinPointed.Hom.isInert_iff _).2 ?_
  unfold ExistsUnique
  decide

private lemma isInert_toModule : (toModule.{u}).hom.IsInert := by
  refine (FinPointed.Hom.isInert_iff _).2 ?_
  unfold ExistsUnique
  decide

private lemma isInert_smash {k k' : MarkedFinPointed.{u}} {n n' : FinPointed.{u}} {f : k ⟶ k'}
    {g : n ⟶ n'} (hf : f.hom.IsInert) (hg : g.IsInert) : (smashMap f g).IsInert :=
  FinPointed.Hom.IsInert.smash_map (x := (k.carrier, n)) (y := (k'.carrier, n')) (f := (f.hom, g))
    hf hg

private lemma isInert_id (n : FinPointed.{u}) : (𝟙 n : n ⟶ n).IsInert :=
  (FinPointed.inert_iff _).1 (FinPointed.inert.id_mem n)

private lemma isSegalCone_mapShape {M : (modulesOver A) _⦋0⦌} {n : FinPointed.{u}}
    (hM : (π A).app _ M = n.vertex) (hn : ∀ i : Fin (smashForget.obj (actionShape.{u}, n)).len,
      ((smashMap toAlg.{u} (𝟙 n)).toFun i.succ ≠ 0 ↔
        (smashMap toModule.{u} (𝟙 n)).toFun i.succ = 0)) :
    IsSegalCone (toBase q)
      (Bool.rec ((valueFunctor A M).map toAlg) ((valueFunctor A M).map toModule) :
        ∀ j, (valueFunctor A M).obj actionShape ⟶ Bool.rec ((valueFunctor A M).obj algShape)
          ((valueFunctor A M).obj modShape) j) := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  refine IsSegal.isSegalCone_bool (SymmetricMonoidal.isSegal (p := q))
    (isInert_smash isInert_toAlg (isInert_id n)) (isInert_smash isInert_toModule (isInert_id n)) hn
    ?_ (isCoCartesian_mapShape M isInert_toAlg) (isCoCartesian_mapShape M isInert_toModule)
    (map_mapShape_edge hM _) (map_mapShape_edge hM _)
  exact ((mapShape A M toAlg).map q).src_eq.symm.trans
    ((congrArg ((nerve FinPointed.{u}).δ 1) (map_mapShape_edge hM toAlg)).trans
      (nerve.edgeMk _).src_eq)

/-- The value of the pair at the marked point is the pair of the values. -/
private lemma isSegalCone_value (hq : HasFiberwiseRealizations q) (z : UnitPair M) :
    IsSegalCone (toBase q)
      (Bool.rec ((valueMap A z.fst).app modShape) ((valueMap A z.snd).app modShape) :
        ∀ j, (valueFunctor A z.pair).obj modShape ⟶
          Bool.rec ((valueFunctor A ((self A).app _ (FinPointed.mk 1).vertex)).obj modShape)
            ((valueFunctor A M).obj modShape) j) := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hqS : IsSegal q := SymmetricMonoidal.isSegal
  have hc {N N' : (modulesOver A) _⦋0⦌} (s : Edge N N') (hs : s.IsCoCartesian (π A))
      {m m' : FinPointed.{u}} {g : m ⟶ m'} (hg : g.IsInert)
      (hsg : (s.map (π A)).edge = (nerve.edgeMk g).edge) :
      (s.map (value A modShape)).IsCoCartesian q :=
    isCoCartesian_map_evalAt A hq hs ((congrArg
      (fun e : ComposableArrows FinPointed.{u} 1 ↦ FinPointed.inert e.hom) hsg).mpr
        ((FinPointed.inert_iff _).2 hg)) _
  have h₁ := isHomLift_homMk_iff.1 (isHomLift_valueMap_app z.map_fst modShape)
  exact hqS.isSegalCone_bool (isInert_smash (isInert_id _) (isInert_projTwo 0))
    (isInert_smash (isInert_id _) (isInert_projTwo 1)) (by decide)
    ((z.fst.map (value A modShape)).map q |>.src_eq.symm.trans
      ((congrArg ((nerve FinPointed.{u}).δ 1) h₁).trans (nerve.edgeMk _).src_eq))
    (hc _ z.isCoCartesian_fst (isInert_projTwo 0) z.map_fst)
    (hc _ z.isCoCartesian_snd (isInert_projTwo 1) z.map_snd) h₁
    (isHomLift_homMk_iff.1 (isHomLift_valueMap_app z.map_snd modShape))

/-- **Multiplication by the unit module is the action.** Let `y ⟶ (A, M)` be a map to the underlying
object of the pair of the unit module and `M`, and let `y ⟶ (A, M)` be a map to the value of `M` at
the pairs of elements of the algebra and the module with the same components. Then the composites
with the multiplication and with the action are equal. -/
theorem homMk_comp_mul_eq (hq : HasFiberwiseRealizations q)
    (hM : (π A).app _ M = (FinPointed.mk 1).vertex) (z : UnitPair M) {y : X _⦋0⦌}
    (j : Edge y ((value A modShape).app _ z.pair)) (J : Edge y ((value A actionShape).app _ M))
    (hj : (j.map q).edge = (nerve.edgeMk actionToPair.{u}).edge)
    (hJ : (J.map q).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 2))).edge)
    (t : Edge ((value A algShape).app _ M)
      ((value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex)))
    (ht : t.edge = ((nerve.edgeMk algToMod.{u}).map (algebraSection A)).edge)
    (h₁ : homMk j ≫ homMk (z.fst.map (value A modShape)) =
      homMk J ≫ homMk (mapShape A M toAlg) ≫ homMk t)
    (h₂ : homMk j ≫ homMk (z.snd.map (value A modShape)) =
      homMk J ≫ homMk (mapShape A M toModule)) :
    homMk j ≫ homMk (z.mul.map (value A modShape)) = homMk J ≫ homMk (mapShape A M action) := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hqS : IsSegal q := SymmetricMonoidal.isSegal
  have : X.Quasicategory := quasicategory_of_innerFibration q
  let S := (self A).app (op ⦋0⦌) (FinPointed.mk 1).vertex
  have hS : (π A).app _ S = (FinPointed.mk 1).vertex := app_π_self _
  let a := nerveHoFunctor (algebraSection A)
  have haL {m n : FinPointed.{u}} (f : m ⟶ n) : (toBase q).IsHomLift f (a.map f) :=
    isHomLift_nerveHoFunctor_map (F := 𝟭 _) ((algebraSection_comp A).trans rfl) f
  have haO (n : FinPointed.{u}) : (toBase q).obj (a.obj n) = n :=
    have := haL (𝟙 n)
    IsHomLift.domain_eq (toBase q) (𝟙 n) (a.map (𝟙 n))
  have eS (k : MarkedFinPointed.{u}) :
      a.obj (smashForget.obj (k, .mk 1)) = (valueFunctor A S).obj k :=
    congrArg HomotopyCategory.mk (value_self A k _).symm
  have eM (n : FinPointed.{u}) :
      a.obj (smashForget.obj (null n, .mk 1)) = (valueFunctor A M).obj (null n) :=
    congrArg HomotopyCategory.mk (value_null_apply hM).symm
  have ez : a.obj (smashForget.obj (algShape, .mk 2)) = (valueFunctor A z.pair).obj algShape :=
    congrArg HomotopyCategory.mk (value_null_apply z.π_pair).symm
  have hjL : (toBase q).IsHomLift actionToPair (homMk j) := isHomLift_homMk_iff.2 hj
  have hJL : (toBase q).IsHomLift (𝟙 (smashForget.obj (actionShape.{u}, FinPointed.mk 1)))
    (homMk J) := isHomLift_homMk_iff.2 hJ
  -- The inclusion of `M` followed by the projection to the unit module.
  have hd : ∃ d : (valueFunctor A M).obj modShape ⟶ a.obj (smashForget.obj (modShape, .mk 0)),
      (valueMap A z.incl).app _ ≫ (valueMap A z.fst).app _ =
        d ≫ a.map (smashMap (𝟙 _) ofPoint) ≫ (eqToIso (eS modShape)).hom := by
    refine ⟨homMk (z.zero.map (value A modShape)) ≫
      eqToHom (congrArg HomotopyCategory.mk (value_self A modShape _)), ?_⟩
    let F := mapHomotopyCategory (value A modShape)
    refine ((F.map_comp _ _).symm.trans ((congrArg F.map z.incl_fst).trans
      (F.map_comp _ _))).trans (.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (homMk (z.zero.map (value A modShape)) ≫ ·) ?_
    refine .trans ?_ (congrArg (eqToHom _ ≫ ·) (homMk_comp_eqToHom
      (map_value_self_edge A modShape ofPoint).symm
        (congrArg HomotopyCategory.mk (value_self A modShape _).symm) (eS modShape)).symm)
    exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm
  have hzL := z.isSegalCone_value hq
  -- Maps to the objects over `⟨0⟩` are unique.
  have hO {n : FinPointed.{u}} (hn : n.len = 0) {x : X.HomotopyCategory} (f g : x ⟶ a.obj n) :
      f = g := by
    obtain ⟨n⟩ := n
    obtain rfl : n = 0 := hn
    have h := hqS.isSegalCone_homMk (J := PEmpty.{u + 1}) (c := .mk 0) (m := fun j ↦ j.elim)
      (fun j ↦ j.elim) (fun j ↦ j.elim) (fun i ↦ i.elim0)
      (y := (algebraSection A).app _ (FinPointed.mk 0).vertex)
      (congrArg (fun f ↦ f.app (op ⦋0⦌) (FinPointed.mk 0).vertex) (algebraSection_comp A))
      (z := fun j ↦ j.elim) (fun j ↦ j.elim)
      (fun j ↦ j.elim) (fun j ↦ j.elim)
    refine h.hom_ext ?_ fun j ↦ j.elim
    refine (cancel_mono (eqToHom (haO (.mk 0)))).1 ?_
    exact FinPointed.hom_ext fun i ↦ Subsingleton.elim (α := Fin 1) _ _
  exact mul_eq_action (Q := toBase q) (ΦM := valueFunctor A M) (ΦS := valueFunctor A S)
    (Φz := valueFunctor A z.pair) (a := a) (r₁ := valueMap A z.fst) (r₂ := valueMap A z.snd)
    (μ := valueMap A z.mul) (i := valueMap A z.incl)
    (isHomLift_valueFunctor_map hM) (isHomLift_valueFunctor_map hS)
    (isHomLift_valueFunctor_map z.π_pair) haL
    (isHomLift_valueMap_app z.map_fst) (isHomLift_valueMap_app z.map_snd)
    (isHomLift_valueMap_app z.map_mul) (isHomLift_valueMap_app z.map_incl)
    ((valueMap_comp_valueMap A (z.incl_snd.trans (homMk_id _).symm)).trans (valueMap_id A M))
    ((valueMap_comp_valueMap A (z.incl_mul.trans (homMk_id _).symm)).trans (valueMap_id A M))
    (fun k ↦ eqToIso (eS k)) (fun k ↦ isHomLift_eqToHom _ (eS k) (haO _))
    (fun {k k'} f ↦ homMk_comp_eqToHom (mapShape_self_edge A _ f).symm (eS k) (eS k'))
    (fun n ↦ eqToIso (eM n)) (fun n ↦ isHomLift_eqToHom _ (eM n) (haO _))
    (fun {n n'} f ↦ homMk_comp_eqToHom ((mapShape_self_edge A _ f).symm.trans
      (mapShape_null_edge A (hS.trans hM.symm) f)) (eM n) (eM n'))
    (eqToHom ez) (isHomLift_eqToHom _ ez (haO _))
    (homMk_comp_eqToHom (map_value_null_edge z.fst z.map_fst _).symm ez (eS algShape)).symm
    (homMk_comp_eqToHom (map_value_null_edge z.snd z.map_snd _).symm ez (eM _)).symm
    (homMk_comp_eqToHom (map_value_null_edge z.mul z.map_mul _).symm ez (eM _)).symm
    hd hzL (isSegalCone_mapShape hS (by decide)) (isSegalCone_mapShape hM (by decide))
    (isSegalCone_mapShape z.π_pair (by decide)) hO (homMk j) hjL (homMk J) hJL
    (h₁.trans (congrArg (homMk J ≫ homMk (mapShape A M toAlg) ≫ ·) ((Iso.eq_inv_comp _).2
      (homMk_comp_eqToHom ht.symm (eM _) (eS _)).symm))) h₂

/-- The product of the unit module and a module exists. -/
theorem nonempty (hq : HasFiberwiseRealizations q)
    (hM : (π A).app _ M = (FinPointed.mk 1).vertex) : Nonempty (UnitPair M) := by
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hi' : InnerFibration (π A) := hπ.toInnerFibration
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  have hS := (symmetricMonoidal A hq).isSegal
  -- The map from `M` to the unit over `⟨0⟩`.
  obtain ⟨w, o, ho, hoe, hw⟩ := nerve.exists_isCoCartesian_lift_edgeMk (q := π A) hM toPoint
  obtain ⟨u, hu, -⟩ := (hS.isSegalAlong_of_isInert (J := PEmpty.{u + 1}) (c := .mk 0)
    (m := fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim) fun i ↦ i.elim0).exists_homMk_comp_eq
      hw (app_π_self (A := A) (.mk 0)) (y' := fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim)
      (fun a ↦ a.elim) (fun a ↦ a.elim) (fun a ↦ a.elim)
  have hue := hS.isEquivalence_of_map_eq_id u hu
  obtain ⟨zero, ⟨c₀⟩⟩ := Edge.exists_compStruct o u
  have hzero := ho.of_compStruct (hue.isCoCartesian (π A)) c₀
  let s := (nerve.edgeMk ofPoint).map (self A)
  have hs := isCoCartesian_map_self_ofPoint A hq
  obtain ⟨k, ⟨c₁⟩⟩ := Edge.exists_compStruct zero s
  have hk := hzero.of_compStruct hs c₁
  have huL : (toBase (π A)).IsHomLift (𝟙 (FinPointed.mk.{u} 0)) (homMk u) :=
    isHomLift_homMk_iff.2 (hu.trans (nerve.σ_zero_nerveEquiv_symm _))
  have hoL : (toBase (π A)).IsHomLift toPoint (homMk o) := isHomLift_homMk_iff.2 hoe
  have hsL : (toBase (π A)).IsHomLift ofPoint (homMk s) := isHomLift_homMk_iff.2
    (ConcreteCategory.congr_hom (NatTrans.congr_app (self_π A) (op ⦋1⦌)) _)
  have hkL : (toBase (π A)).IsHomLift (inclTwo.{u} ≫ projTwo 0) (homMk k) := by
    have h : inclTwo.{u} ≫ projTwo 0 = (toPoint ≫ 𝟙 _) ≫ ofPoint := FinPointed.hom_ext (by decide)
    rw [h, ← homMk_comp_homMk c₁, ← homMk_comp_homMk c₀]
    infer_instance
  -- The pair, and the maps out of it.
  obtain ⟨z, i, hi, hie, hz⟩ := nerve.exists_isCoCartesian_lift_edgeMk (q := π A) hM inclTwo
  have hic : (toBase (π A)).IsStronglyCocartesian inclTwo (homMk i) :=
    hi.isStronglyCocartesian_homMk hie
  have hid : (toBase (π A)).IsHomLift (𝟙 (FinPointed.mk.{u} 1)) (𝟙 (HomotopyCategory.mk M)) :=
    IsHomLift.id (congrArg nerveEquiv hM)
  have hfac {N : (modulesOver A) _⦋0⦌} {n : FinPointed.{u}} (g : FinPointed.mk 2 ⟶ n)
      (f : HomotopyCategory.mk M ⟶ .mk N) (hf : (toBase (π A)).IsHomLift (inclTwo ≫ g) f) :
      ∃ r : Edge z N, (r.map (π A)).edge = (nerve.edgeMk g).edge ∧ homMk i ≫ homMk r = f := by
    obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property (toBase (π A))
      inclTwo (homMk i) g _ rfl f
    obtain ⟨r, rfl⟩ := homMk_surjective χ
    exact ⟨r, isHomLift_homMk_iff.1 h₁, h₂⟩
  obtain ⟨r₀, hr₀, hr₀i⟩ := hfac (projTwo 0) (homMk k) hkL
  obtain ⟨r₁, hr₁, hr₁i⟩ := hfac (projTwo 1) (𝟙 _) (by
    have h : inclTwo.{u} ≫ projTwo 1 = 𝟙 _ := FinPointed.hom_ext (by decide)
    rwa [h])
  obtain ⟨m, hm, hmi⟩ := hfac foldTwo (𝟙 _) (by
    have h : inclTwo.{u} ≫ foldTwo = 𝟙 _ := FinPointed.hom_ext (by decide)
    rwa [h])
  obtain ⟨d₀⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hr₀i
  obtain ⟨d₁⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (hr₁i.trans (homMk_id _).symm)
  exact ⟨{
    pair := z
    fst := r₀
    snd := r₁
    mul := m
    incl := i
    zero := zero
    π_pair := hz
    isCoCartesian_fst := hi.right_of_compStruct hk d₀
    isCoCartesian_snd := hi.right_of_compStruct
      ((Edge.isEquivalence_id M).isCoCartesian (π A)) d₁
    map_fst := hr₀
    map_snd := hr₁
    map_mul := hm
    map_incl := hie
    incl_fst := hr₀i.trans (homMk_comp_homMk c₁).symm
    incl_snd := hr₁i
    incl_mul := hmi }⟩

omit [SymmetricMonoidal q] in
/-- A symmetric monoidal endofunctor of `Mod_A(C)` which preserves the unit, with its structure of a
commutative algebra, preserves the product of the unit module and a module. -/
noncomputable def map (z : UnitPair M) (G : CoCartesianFunctor (π A) (π A))
    (hG : self A ≫ G.hom = self A) : UnitPair (G.hom.app _ M) :=
  have hs (n : FinPointed.{u}) :
      G.hom.app _ ((self A).app _ n.vertex) = (self A).app _ n.vertex :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) n.vertex) hG
  have hπ {N N' : (modulesOver A) _⦋0⦌} (e : Edge N N') :
      ((e.map G.hom).map (π A)).edge = (e.map (π A)).edge :=
    congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) G.hom_comp
  have hf := Edge.ofEq_edge (z.fst.map G.hom) rfl (hs (.mk 1))
  have hz := Edge.ofEq_edge (z.zero.map G.hom) rfl (hs (.mk 0))
  let F := mapHomotopyCategory G.hom
  { pair := G.hom.app _ z.pair
    fst := (z.fst.map G.hom).ofEq rfl (hs (.mk 1))
    snd := z.snd.map G.hom
    mul := z.mul.map G.hom
    incl := z.incl.map G.hom
    zero := (z.zero.map G.hom).ofEq rfl (hs (.mk 0))
    π_pair := (congrArg (fun f ↦ f.app (op ⦋0⦌) z.pair) G.hom_comp).trans z.π_pair
    isCoCartesian_fst := (G.isCoCartesian_map _ z.isCoCartesian_fst).of_edge_eq hf.symm
    isCoCartesian_snd := G.isCoCartesian_map _ z.isCoCartesian_snd
    map_fst := (congrArg ((π A).app _) hf).trans ((hπ _).trans z.map_fst)
    map_snd := (hπ _).trans z.map_snd
    map_mul := (hπ _).trans z.map_mul
    map_incl := (hπ _).trans z.map_incl
    incl_fst := homMk_square_of_edge_eq ((F.map_comp _ _).symm.trans
      ((congrArg F.map z.incl_fst).trans (F.map_comp _ _))) rfl hf.symm hz.symm
        (congrArg (fun f ↦ f.app (op ⦋1⦌) (nerve.edgeMk ofPoint).edge) hG)
    incl_snd := (F.map_comp _ _).symm.trans ((congrArg F.map z.incl_snd).trans (F.map_id _))
    incl_mul := (F.map_comp _ _).symm.trans ((congrArg F.map z.incl_mul).trans (F.map_id _)) }

/-- Multiplication by the unit module is the action, for the image of a module under a symmetric
monoidal endofunctor. -/
private lemma homMk_comp_map_mul_eq (hq : HasFiberwiseRealizations q)
    (z : UnitPair M) (G : CoCartesianFunctor (π A) (π A))
    (hG : self A ≫ G.hom = self A)
    (hM : (π A).app _ (G.hom.app _ M) = (FinPointed.mk 1).vertex) {y : X _⦋0⦌}
    (j : Edge y ((value A modShape).app _ (G.hom.app _ z.pair)))
    (J : Edge y ((value A actionShape).app _ (G.hom.app _ M)))
    (hj : (j.map q).edge = (nerve.edgeMk actionToPair.{u}).edge)
    (hJ : (J.map q).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 2))).edge)
    (t : Edge ((value A algShape).app _ (G.hom.app _ M))
      ((value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex)))
    (ht : t.edge = ((nerve.edgeMk algToMod.{u}).map (algebraSection A)).edge)
    (f : Edge ((value A modShape).app _ (G.hom.app _ z.pair))
      ((value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex)))
    (hf : f.edge = ((z.fst.map G.hom).map (value A modShape)).edge)
    (h₁ : homMk j ≫ homMk f = homMk J ≫ homMk (mapShape A _ toAlg) ≫ homMk t)
    (h₂ : homMk j ≫ homMk ((z.snd.map G.hom).map (value A modShape)) =
      homMk J ≫ homMk (mapShape A _ toModule)) :
    homMk j ≫ homMk ((z.mul.map G.hom).map (value A modShape)) =
      homMk J ≫ homMk (mapShape A _ action) := by
  have hf' : f = (z.map G hG).fst.map (value A modShape) := Edge.ext (hf.trans (congrArg
    ((value A modShape).app (op ⦋1⦌)) (Edge.ofEq_edge (z.fst.map G.hom) rfl
      (congrArg (fun f ↦ f.app (op ⦋0⦌) (FinPointed.mk 1).vertex) hG)).symm))
  exact homMk_comp_mul_eq hq hM (z.map G hG) j J hj hJ t ht (hf' ▸ h₁) h₂

omit [SymmetricMonoidal q] in
/-- The projection of the value of `M` at the pairs of elements of the algebra and the module to the
algebra, as an element of the unit module. -/
private lemma exists_algToMod (hM : (π A).app _ M = (FinPointed.mk 1).vertex) :
    ∃ t : Edge ((value A algShape).app _ M)
        ((value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex)),
      t.edge = ((nerve.edgeMk algToMod.{u}).map (algebraSection A)).edge :=
  ⟨((nerve.edgeMk algToMod.{u}).map (algebraSection A)).ofEq (value_null_apply hM).symm
    (value_self A _ _).symm, Edge.ofEq_edge _ _ _⟩

end UnitPair

/-- A natural transformation from the underlying object of `M` to the underlying object of `G M`,
for `M` in `Mod_A(C)^⊗`, over the finite pointed sets, up to homotopy, which is the identity of `A`.
-/
structure UnderlyingTransformation (G : CoCartesianFunctor (π A) (π A)) where
  /-- The components. -/
  edge (N : (modulesOver A) _⦋0⦌) :
    Edge ((value A modShape).app _ N) ((value A modShape).app _ (G.hom.app _ N))
  naturality {N N' : (modulesOver A) _⦋0⦌} (e : Edge N N') :
    homMk (e.map (value A modShape)) ≫ homMk (edge N') =
      homMk (edge N) ≫ homMk ((e.map G.hom).map (value A modShape))
  map_edge {N : (modulesOver A) _⦋0⦌} {n : FinPointed.{u}} (hN : (π A).app _ N = n.vertex) :
    ((edge N).map q).edge = (nerve.edgeMk (𝟙 (smashForget.obj (modShape, n)))).edge
  edge_self (t : Edge
      ((value A modShape).app _ (G.hom.app _ ((self A).app _ (FinPointed.mk 1).vertex)))
      ((value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex)))
    (ht : t.edge = (Edge.id
      ((value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex))).edge) :
    homMk (edge ((self A).app _ (FinPointed.mk 1).vertex)) ≫ homMk t = 𝟙 _

variable [SymmetricMonoidal q] {M : (modulesOver A) _⦋0⦌}

/-- **Transformations of underlying objects are linear.** Let `G` be a symmetric monoidal
endofunctor of `Mod_A(C)` which preserves the unit module `A`, with its structure of a commutative
algebra. Let `κ` be a natural transformation from the underlying object of `M` to the underlying
object of `G M`, for `M` in `Mod_A(C)^⊗`, which is the identity of `A`. Then `κ` commutes with the
actions of `A`. -/
theorem homMk_comp_action_comp_edge_eq (hq : HasFiberwiseRealizations q)
    (G : CoCartesianFunctor (π A) (π A)) (hG : self A ≫ G.hom = self A)
    (κ : UnderlyingTransformation G)
    (hM : (π A).app _ M = (FinPointed.mk 1).vertex) {y : X _⦋0⦌}
    (J : Edge y ((value A actionShape).app _ M))
    (J' : Edge y ((value A actionShape).app _ (G.hom.app _ M)))
    (hJ : (J.map q).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 2))).edge)
    (hJ' : (J'.map q).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 2))).edge)
    {p : Edge ((value A algShape).app _ M) ((value A algShape).app _ (G.hom.app _ M))}
    (hp : p.edge = (Edge.id ((value A algShape).app _ M)).edge)
    (h₁ : homMk J ≫ homMk (mapShape A M toAlg) ≫ homMk p = homMk J' ≫ homMk (mapShape A _ toAlg))
    (h₂ : homMk J ≫ homMk (mapShape A M toModule) ≫ homMk (κ.edge M) =
      homMk J' ≫ homMk (mapShape A _ toModule)) :
    homMk J ≫ homMk (mapShape A M action) ≫ homMk (κ.edge M) =
      homMk J' ≫ homMk (mapShape A _ action) := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hG₀ (N : (modulesOver A) _⦋0⦌) : (π A).app _ (G.hom.app _ N) = (π A).app _ N :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) N) G.hom_comp
  have hM' := (hG₀ M).trans hM
  obtain ⟨z⟩ := UnitPair.nonempty hq hM
  obtain ⟨t, ht⟩ := UnitPair.exists_algToMod hM
  obtain ⟨t', ht'⟩ := UnitPair.exists_algToMod hM'
  have hJL : (toBase q).IsHomLift (𝟙 (smashForget.obj (actionShape.{u}, FinPointed.mk 1)))
    (homMk J) := isHomLift_homMk_iff.2 hJ
  have htL : (toBase q).IsHomLift algToMod.{u} (homMk t) := by
    refine isHomLift_homMk_iff.2 ((congrArg (q.app _) ht).trans ?_)
    exact congrArg (fun f ↦ f.app (op ⦋1⦌) (nerve.edgeMk algToMod).edge) (algebraSection_comp A)
  -- The map to the pair of the unit module and `M`.
  obtain ⟨j, hj, hj₁, hj₂⟩ : ∃ j : Edge y ((value A modShape).app _ z.pair),
      (j.map q).edge = (nerve.edgeMk actionToPair.{u}).edge ∧
      homMk j ≫ homMk (z.fst.map (value A modShape)) =
        homMk J ≫ homMk (mapShape A M toAlg) ≫ homMk t ∧
      homMk j ≫ homMk (z.snd.map (value A modShape)) = homMk J ≫ homMk (mapShape A M toModule) := by
    have hL₀ := isHomLift_valueMap_app z.map_fst modShape
    have hL₁ := isHomLift_valueMap_app z.map_snd modShape
    have hT₀ : (toBase q).IsHomLift (smashMap toAlg.{u} (𝟙 (.mk 1))) (homMk (mapShape A M toAlg)) :=
      isHomLift_valueFunctor_map hM toAlg
    have hT₁ : (toBase q).IsHomLift (smashMap toModule.{u} (𝟙 (.mk 1)))
      (homMk (mapShape A M toModule)) := isHomLift_valueFunctor_map hM toModule
    obtain ⟨j, hj, hj₁, hj₂⟩ := (z.isSegalCone_value hq).exists_isHomLift_bool actionToPair _ _
      hL₀ hL₁ (IsHomLift.domain_eq (toBase q)
        (𝟙 (smashForget.obj (actionShape.{u}, FinPointed.mk 1))) (homMk J))
      (g := homMk J ≫ homMk (mapShape A M toAlg) ≫ homMk t)
      (g' := homMk J ≫ homMk (mapShape A M toModule)) (by
        have h : actionToPair.{u} ≫ smashMap (𝟙 _) (projTwo 0) =
          𝟙 _ ≫ smashMap toAlg (𝟙 _) ≫ algToMod := FinPointed.hom_ext (by decide)
        rw [h]
        have h₁ := IsHomLift.comp (toBase q) (smashMap toAlg.{u} (𝟙 (.mk 1))) algToMod
          (homMk (mapShape A M toAlg)) (homMk t)
        exact comp_lift hJL h₁) (by
        have h : actionToPair.{u} ≫ smashMap (𝟙 _) (projTwo 1) =
          𝟙 _ ≫ smashMap toModule (𝟙 _) := FinPointed.hom_ext (by decide)
        rw [h]
        exact comp_lift hJL hT₁)
    obtain ⟨j, rfl⟩ := homMk_surjective j
    exact ⟨j, isHomLift_homMk_iff.1 hj, hj₁, hj₂⟩
  -- The composite with the transformation.
  let S := (self A).app (op ⦋0⦌) (FinPointed.mk 1).vertex
  let V := value A modShape
  obtain ⟨j', hj'⟩ := homMk_surjective (homMk j ≫ homMk (κ.edge z.pair))
  have hGS : V.app _ (G.hom.app _ S) = V.app _ S :=
    congrArg (fun f ↦ (f ≫ V).app (op ⦋0⦌) (FinPointed.mk 1).vertex) hG
  let f := ((z.fst.map G.hom).map V).ofEq rfl hGS
  have hf : f.edge = ((z.fst.map G.hom).map V).edge := Edge.ofEq_edge _ rfl hGS
  have hfst : homMk (κ.edge z.pair) ≫ homMk f = homMk (z.fst.map V) := by
    let t₀ : Edge (V.app _ (G.hom.app _ S)) (V.app _ S) := (Edge.id (V.app _ S)).ofEq hGS.symm rfl
    have ht₀ : t₀.edge = (Edge.id (V.app _ S)).edge := Edge.ofEq_edge _ hGS.symm rfl
    have hft : homMk ((z.fst.map G.hom).map V) ≫ homMk t₀ = homMk f :=
      homMk_comp_homMk_eq_of_edge_eq (e := f) (f := .id _) (g := f) hf ht₀.symm rfl
        ((congrArg (homMk f ≫ ·) (homMk_id _)).trans (Category.comp_id _))
    rw [← hft, ← Category.assoc, ← κ.naturality z.fst, Category.assoc, κ.edge_self t₀ ht₀,
      Category.comp_id]
  have hpt : homMk p ≫ homMk t' = homMk t :=
    homMk_comp_homMk_eq_of_edge_eq (e := .id _) (f := t) (g := t) hp.symm (ht.trans ht'.symm) rfl
      ((congrArg (· ≫ homMk t) (homMk_id _)).trans (Category.id_comp _))
  have key := UnitPair.homMk_comp_map_mul_eq hq z G hG hM' j' J' ?_ hJ' t' ht' f hf ?_ ?_
  · refine .trans ?_ key
    rw [hj', Category.assoc]
    refine .trans ?_ (congrArg (homMk j ≫ ·) (κ.naturality z.mul))
    refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ homMk (κ.edge M))
      (UnitPair.homMk_comp_mul_eq hq hM z j J hj hJ t ht hj₁ hj₂).symm
  · have h : (toBase q).IsHomLift (actionToPair.{u} ≫ 𝟙 _) (homMk j') := by
      have h₁ := isHomLift_homMk_iff.2 hj
      have h₂ : (toBase q).IsHomLift (𝟙 (smashForget.obj (modShape.{u}, FinPointed.mk 2)))
          (homMk (κ.edge z.pair)) := by
        exact isHomLift_homMk_iff.2 (κ.map_edge z.π_pair)
      rw [hj']
      infer_instance
    rw [Category.comp_id] at h
    exact isHomLift_homMk_iff.1 h
  · rw [hj', Category.assoc, hfst, hj₁, ← hpt]
    simpa only [Category.assoc] using congrArg (· ≫ homMk t') h₁
  · rw [hj', Category.assoc]
    refine (congrArg (homMk j ≫ ·) (κ.naturality z.snd).symm).trans ?_
    rw [← h₂, ← Category.assoc, ← Category.assoc, ← hj₂]

attribute [local instance high] modulesOver.coCartesianFibration in
/-- **Transformations of underlying objects on free modules.** Let `G` and `κ` be as in
`SSet.modulesOver.homMk_comp_action_comp_edge_eq`, let `M` be a free module on `x`, and let
`e : M ⟶ G M` be a map of modules. If `κ` and `e` agree on `x`, then `κ` is the map of underlying
objects given by `e`. -/
theorem UnderlyingTransformation.homMk_edge_eq_of_freePair
    (hq : HasFiberwiseRealizations q)
    (G : CoCartesianFunctor (π A) (π A)) (hG : self A ≫ G.hom = self A)
    (κ : UnderlyingTransformation G)
    (hM : (π A).app _ M = (FinPointed.mk 1).vertex) (c : UnitalCleavage q) {x : (bare A) _⦋0⦌}
    {η : Edge x ((toBare A).app _ M)}
    {φ : Edge ((freeTensorAdjunction A c).left.app _ x) M}
    (hφ : IsIso (homMk φ)) (hφq : (φ.map (π A)).edge = (nerve.edgeMk (𝟙 (.mk 1))).edge)
    (D : FreePair c η φ) (e : Edge M (G.hom.app _ M))
    (heq : (e.map (π A)).edge = (nerve.edgeMk (𝟙 (.mk 1))).edge)
    (he : homMk D.val ≫ homMk (κ.edge M) = homMk D.val ≫ homMk (e.map (value A modShape))) :
    homMk (κ.edge M) = homMk (e.map (value A modShape)) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  let V := value A modShape
  let v := value A actionShape
  obtain ⟨J', hJ'⟩ := homMk_surjective (homMk D.toPairs ≫ homMk (e.map v))
  have hnat {k : MarkedFinPointed.{u}} (f : actionShape ⟶ k) :
      homMk (e.map v) ≫ homMk (mapShape A _ f) =
        homMk (mapShape A M f) ≫ homMk (e.map (value A k)) :=
    ((valueMap A e).naturality f).symm
  have hp : (e.map (value A algShape)).edge = (Edge.id ((value A algShape).app _ M)).edge := by
    have h₁ : (e.map (π A)).edge = ((Edge.id M).map (π A)).edge := by
      rw [heq, Edge.map_id, Edge.id_edge, hM]
      exact (nerve.σ_zero_nerveEquiv_symm _).symm
    refine (congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) (value_null A (.mk 1))).trans ?_
    refine (congrArg (fun k ↦ (self A ≫ value A algShape).app (op ⦋1⦌) k) h₁).trans ?_
    refine (congrArg (fun f ↦ f.app (op ⦋1⦌) (Edge.id M).edge) (value_null A (.mk 1))).symm.trans ?_
    exact congrArg Edge.edge (Edge.map_id M (value A algShape))
  have hJq : (J'.map q).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 2))).edge := by
    have h₁ : (toBase q).IsHomLift (𝟙 (smashForget.obj (actionShape.{u}, FinPointed.mk 1)))
      (homMk D.toPairs) := isHomLift_homMk_iff.2 D.map_toPairs
    have h₂ := isHomLift_valueMap_app heq actionShape
    have h₃ : (toBase q).IsHomLift (𝟙 (smashForget.obj (actionShape.{u}, FinPointed.mk 1)))
        (homMk (e.map v)) := by
      have h₃ : smashMap (𝟙 actionShape.{u}) (𝟙 (.mk 1)) = 𝟙 _ := smashForget.map_id _
      exact h₃ ▸ h₂
    refine isHomLift_homMk_iff.1 ?_
    rw [hJ']
    exact (Category.comp_id (𝟙 (smashForget.obj (actionShape.{u}, FinPointed.mk 1)))) ▸
      comp_lift h₁ h₃
  have key := homMk_comp_action_comp_edge_eq hq G hG κ hM D.toPairs J'
    D.map_toPairs hJq
    hp (by rw [hJ', Category.assoc, hnat]) (by
      rw [hJ', Category.assoc, hnat, ← Category.assoc, ← Category.assoc, D.toPairs_comp_toModule,
        Category.assoc, Category.assoc, he])
  rw [hJ', Category.assoc, hnat, ← Category.assoc, ← Category.assoc, ← D.mul_comp, Category.assoc,
    Category.assoc] at key
  have : IsIso (homMk (φ.map V)) := inferInstanceAs (IsIso ((mapHomotopyCategory V).map (homMk φ)))
  refine (cancel_epi (homMk (φ.map V))).1 ?_
  have hms := D.isCoCartesian_mul.isStronglyCocartesian_homMk D.map_mul
  have hL {N N' : (modulesOver A) _⦋0⦌}
      {a : Edge (V.app _ M) (V.app _ N')} {b : Edge N M}
      (ha : (toBase q).IsHomLift (𝟙 (smashForget.obj (modShape.{u}, FinPointed.mk 1))) (homMk a))
      (hb : (b.map (π A)).edge = (nerve.edgeMk (𝟙 (.mk 1))).edge) :
      (toBase q).IsHomLift (𝟙 (FinPointed.mk.{u} 1)) (homMk (b.map V) ≫ homMk a) := by
    have h₁ := isHomLift_valueMap_app hb modShape
    have h₂ : smashMap (𝟙 modShape.{u}) (𝟙 (.mk 1)) = 𝟙 _ := smashForget.map_id _
    exact (Category.comp_id (𝟙 (smashForget.obj (modShape.{u}, FinPointed.mk 1)))) ▸
      comp_lift (h₂ ▸ h₁) ha
  have h₁ := hL (isHomLift_homMk_iff.2 (κ.map_edge hM)) hφq
  have h₂ := hL (a := e.map V) (by
    have h₁ := isHomLift_valueMap_app heq modShape
    have h₂ : smashMap (𝟙 modShape.{u}) (𝟙 (.mk 1)) = 𝟙 _ := smashForget.map_id _
    exact h₂ ▸ h₁) hφq
  exact Functor.IsStronglyCocartesian.ext (toBase q) foldTwo (homMk D.mul) (𝟙 _) key

end modulesOver

end SSet
