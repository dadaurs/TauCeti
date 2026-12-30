/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.InertialDiagram
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.InertComponents
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.StrictModel
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.Comparison

/-!
# Strict families of commutative monoids from functors to commutative algebras

Let `Φ` be a functor from the nerve of `T'` to the `∞`-category of commutative algebra objects in
the symmetric monoidal `∞`-category of multilinear functors, and let `E` be an equivalence from `T'`
to a small category `T`. We show that there is a strict functor `S` from `Fin_* × T` to
quasicategories which is a multilinear family of homotopy commutative monoids satisfying the Segal
condition, such that `Φ` is associated with `S`. This is the converse of the construction of
functors to commutative algebra objects from multilinear families, and thus a form of
unstraightening.

## Main results

* `SSet.IsMultilinearFamily.exists_family_isAssociated`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.4.4.
* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and §4.8.1.
-/

public section

universe w' w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve TauCeti
open scoped Prod

namespace SSet

open SimplicialCopresheaf MultilinearOperators HomotopyCategory QCat InfinityOperad

attribute [local instance] uliftCategory

section index

variable {T : Type u} [SmallCategory T] {T' : Type (u + 1)} [SmallCategory T']

/-- The inverse of `familyIndex E` given by an inverse `G` of `E`. -/
@[expose, simps obj]
def familyIndexInv (G : ULift.{u + 1} T ⥤ T') :
    ULift.{u + 1} (FinPointed.{u} × T) ⥤ FinPointed.{u + 1} × T' where
  obj x := (.mk x.down.1.len, G.obj (.up x.down.2))
  map {x y} f := (show FinPointed.mk.{u + 1} x.down.1.len ⟶ .mk y.down.1.len from
    .mk (ULift.downFunctor.map f).1.toFun (ULift.downFunctor.map f).1.map_zero) ×ₘ
      G.map (ULift.upFunctor.map (ULift.downFunctor.map f).2)
  map_id _ := Prod.ext rfl (G.map_id _)
  map_comp _ _ := Prod.ext rfl (G.map_comp (X := .up _) (Y := .up _) (Z := .up _) _ _)

/-- A category which is equivalent to `T'`, on products with finite pointed sets. -/
noncomputable def familyIndexEquivalence (e : T' ≌ ULift.{u + 1} T) :
    FinPointed.{u + 1} × T' ≌ ULift.{u + 1} (FinPointed.{u} × T) :=
  .mk (familyIndex e.functor) (familyIndexInv e.inverse)
    (NatIso.ofComponents (fun x ↦ Iso.prod (show x.1 ≅ .mk x.1.len from Iso.refl x.1)
        (e.unitIso.app x.2))
      fun f ↦ Prod.ext rfl (e.unitIso.hom.naturality f.2))
    (NatIso.ofComponents (fun x ↦ ULift.upFunctor.mapIso
        (X := (familyIndex e.functor).obj ((familyIndexInv e.inverse).obj x) |>.down) (Y := x.down)
          (Iso.prod (show FinPointed.mk.{u} x.down.1.len ≅ x.down.1 from Iso.refl x.down.1)
            (ULift.downFunctor.mapIso (e.counitIso.app (.up x.down.2)))))
      fun f ↦ Prod.ext rfl (e.counitIso.hom.naturality
        (ULift.upFunctor.map (ULift.downFunctor.map f).2)))

/-- Products with finite pointed sets preserve equivalences of index categories. -/
instance isEquivalence_familyIndex (E : T' ⥤ ULift.{u + 1} T) [E.IsEquivalence] :
    (familyIndex E).IsEquivalence :=
  (familyIndexEquivalence E.asEquivalence).isEquivalence_functor

end index

private instance : Small.{w} FinPointed.{u} :=
  small_of_injective (f := FinPointed.len) fun _ _ h ↦ congrArg FinPointed.mk h

private instance : LocallySmall.{w} FinPointed.{u} :=
  ⟨fun _ _ ↦ small_of_injective (f := FinPointed.Hom.toFun) fun _ _ h ↦
    FinPointed.hom_ext (congrFun h)⟩

private instance {A B : Type*} [Category* A] [Category* B] [LocallySmall.{w} A]
    [LocallySmall.{w} B] : LocallySmall.{w} (A × B) :=
  ⟨fun x y ↦ inferInstanceAs (Small.{w} ((x.1 ⟶ y.1) × (x.2 ⟶ y.2)))⟩

/-- Functors to finite pointed sets are equal if they have equal underlying values. -/
private lemma functor_ext_of_val {L : Type*} [Category* L] {A B : L ⥤ FinPointed.{u}}
    (h : ∀ l, (A.obj l).len = (B.obj l).len)
    (h' : ∀ {l l'} (f : l ⟶ l') (x : Fin ((A.obj l).len + 1)) (x' : Fin ((B.obj l).len + 1)),
      x.val = x'.val → ((A.map f).toFun x).val = ((B.map f).toFun x').val) : A = B := by
  obtain ⟨a, f, _, _⟩ := A
  obtain ⟨b, g, _, _⟩ := B
  obtain rfl : a = b := funext fun l ↦ congrArg FinPointed.mk (h l)
  obtain rfl : @f = @g := funext fun l ↦ funext fun l' ↦ funext fun φ ↦
    FinPointed.hom_ext fun x ↦ Fin.ext (h' φ x x rfl)
  rfl

private lemma isInert_map {L : Type*} [Category* L] {A B : L ⥤ FinPointed.{u}} (h : A = B)
    {l l' : L} {f : l ⟶ l'} (hf : (B.map f).IsInert) : (A.map f).IsInert :=
  h ▸ hf

variable {ι : Type w'} {K : ι → SSet.{u}} {P : SSet.{u} → Prop} [IsColimitClass K P]
  {T : Type u} [SmallCategory T] {T' : Type (u + 1)} [SmallCategory T']

omit [IsColimitClass K P] in
/-- Maps over inert maps and identities have coCartesian values. -/
private lemma isCoCartesian_of_isInert (Φ : nerve T' ⟶ commAlgebras (projection (toFinPointed K P)))
    {m n : FinPointed.{u + 1}} {β : m ⟶ n} (hβ : β.IsInert) (t : T')
    {X Y : MultilinearOperators K P} {g : X ⟶ Y}
    (hg : (commAlgebras.toDiagram Φ).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (β ×ₘ 𝟙 t : (m, t) ⟶ (n, t))) = (edgeMk g).edge) :
    (edgeMk g).IsCoCartesian (projection (toFinPointed K P)) := by
  have h := (mem_commAlgebras_obj₀_iff _).1 (Φ.app (op ⦋0⦌) (nerveEquiv.symm t)).property
    (nerve.edgeMk β) ((FinPointed.inert_iff β).2 hβ)
  rw [← commAlgebras.nerveMap_sectL_toDiagram] at h
  exact h.of_edge_eq ((commAlgebras.edgeMk_map_sectL t _ β).trans ((Edge.map_edge _ _).trans hg))

/-- **Unstraightening of functors to commutative algebras.** Every functor `Φ` from the nerve of a
category `T'`, which is equivalent to a small category `T`, to the commutative algebra objects in
the symmetric monoidal `∞`-category of multilinear functors is associated with a strict multilinear
family of homotopy commutative monoids indexed by `T` which satisfies the Segal condition. -/
theorem IsMultilinearFamily.exists_family_isAssociated [Small.{u} T'] [LocallySmall.{u} T']
    (hPe : ∀ {X Y : QCat.{u}} {f : X ⟶ Y}, IsCategoricalEquivalence f → P Y.obj → P X.obj)
    (h₀ : ∀ X, P X → ∃ a, X.IsInitialVertex a) (e : T' ≌ ULift.{u + 1} T)
    (Φ : nerve T' ⟶ commAlgebras (projection (toFinPointed K P))) :
    ∃ (S : FinPointed.{u} × T ⥤ SSet.{u}) (_ : ∀ l, Quasicategory (S.obj l))
      (hS : IsMultilinearFamily K S) (hP : ∀ t, P (S.obj (.mk 1, t))),
      (∀ t, IsSegalDiagram (monoidFamily.member S t)) ∧ hS.IsAssociated hP e.functor Φ := by
  let e' := familyIndexEquivalence e
  let adj : e'.inverse ⊣ e'.functor := e'.symm.toAdjunction
  let s := commAlgebras.toDiagram Φ
  have hs : s ≫ projection (toFinPointed K P) =
      nerveMap (CategoryTheory.Prod.fst FinPointed.{u + 1} T') :=
    commAlgebras.toDiagram_comp Φ
  have (A : SSet.{u}) (l) : Small.{u} (SimplicialCopresheaf.CoherentSections (tautological K P)
    e'.functor s A l) := SimplicialCopresheaf.CoherentSections.small A l
  let M := strictModel hs adj
  have hM : M.IsMultilinear K := isMultilinear_strictModel
  have hidx : M.index = CategoryTheory.Prod.fst _ _ := functor_ext_of_val
    (fun l ↦ len_diagramObj hs _) fun {l _} f x x' hx ↦ strictIndex_map_toFun_val hs
      (e'.inverse.map (ULift.upFunctor.map f)) (x' := (⟨x'.val, x'.isLt⟩ : Fin (l.1.len + 1))) hx
  have hi : M.IsInertial := by
    refine ⟨hidx, fun {m n} t β hβ j i ↦ ?_⟩
    obtain ⟨g, hg, hg', h⟩ := exists_equivalentFunctors_map_proj (hs := hs) (adj := adj)
      (β ×ₘ 𝟙 t : (m, t) ⟶ (n, t))
    have hgi : g.1.IsInert := by
      rw [hg']
      exact isInert_map hidx hβ
    let i' : FinPointed.Hom.Over g.1 j := ⟨i.val, (congrArg
      (fun φ : (diagramObj s _).idx ⟶ (diagramObj s _).idx ↦ φ.toFun i.val.succ) hg').trans
        i.property⟩
    have := subsingleton_over_of_isInert hgi j
    refine ⟨unaryPart g j i', isCategoricalEquivalence_unaryPart_of_isCoCartesian hgi ?_ j i',
      (h j).trans (.of_eq ?_)⟩
    · refine isCoCartesian_of_isInert Φ (β := FinPointed.Hom.mk β.toFun β.map_zero)
        ((FinPointed.Hom.isInert_iff _).2 ((FinPointed.Hom.isInert_iff β).1 hβ))
        (e.inverse.obj (.up t)) (.trans (congrArg (fun φ : e'.inverse.obj (.up (m, t)) ⟶
          e'.inverse.obj (.up (n, t)) ↦ s.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) ?_) hg)
      exact Prod.ext rfl (e.inverse.map_id _).symm
    · refine (congrArg (_ ≫ ·) (tautological_map_proj g j i')).trans ?_
      exact (Category.assoc _ _ _).symm
  have hS (l) : IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M.factor l), inferInstance⟩) (ObjectProperty.homMk (piObj.lift (M.proj l))) :=
    .of_rlp_monomorphisms (rlp_strictModel_proj hs adj l)
  have hP (t : T) : P (M.functor.obj (.mk 1, t)) := by
    obtain ⟨i, hi⟩ := hi.exists_isCategoricalEquivalence_proj hS t
    exact hPe hi ((diagramObj s _).prop i)
  exact ⟨M.functor, inferInstance, hi.isMultilinearFamily hS hM, hP, hi.isSegalDiagram hS,
    hi.isAssociated hS hP h₀ (isAssociated_strictModel h₀)⟩

end SSet

end
