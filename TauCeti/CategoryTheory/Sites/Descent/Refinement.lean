/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.DescentData
import Mathlib.CategoryTheory.CatCommSq
import TauCeti.CategoryTheory.Bicategory.Adjunction.Cat
import TauCeti.CategoryTheory.Bicategory.Adjunction.LocallyDiscrete

/-!
# Effective descent and refinements of families

Let `F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` be a pseudofunctor, and let `f i : X i ⟶ S` and
`f' j : X' j ⟶ S'` be two families of morphisms. A *refinement* of `f` by `f'` over a morphism
`p : S' ⟶ S` consists of a map `α` of the index sets and of morphisms `p' j : X' j ⟶ X (α j)` over
`p`. It induces Mathlib's functor `DescentData.pullFunctor F w` from the descent data relative to
`f` to those relative to `f'`. The functors `F.toDescentData f` and `F.toDescentData f'`, which send
an object to its canonical descent datum, intertwine it with the pullback along `p`, by Mathlib's
isomorphism `DescentData.toDescentDataCompPullFunctorIso F w`.

Suppose that `F` has effective descent relative to both families. Then pullback of descent data also
corresponds to pullback along `p` under the inverse equivalences: the object which descends the
restriction of `D` to `f'` is the pullback along `p` of the object which descends `D`. Moreover,
restriction of descent data to a refinement over the identity of `S` is an equivalence.

The comparison is functorial in refinements. For every pseudofunctor `F`, the isomorphism
`DescentData.toDescentDataCompPullFunctorIso` is compatible with the isomorphisms of Mathlib which
express that `DescentData.pullFunctor` depends only on `p`, up to isomorphism, and that it respects
identities and composition.

## Main results

All declarations are in the namespace `CategoryTheory.Pseudofunctor.DescentData`.

* `isEquivalence_pullFunctor_iff`: if `F` has effective descent relative to both families, then
  restriction of descent data is an equivalence if and only if pullback along `p` is one.
* `isEquivalence_pullFunctor`: this is the case if `p` is an isomorphism.
* `invToDescentDataCompMapIso`: the inverse descent equivalences commute with pullback, with the
  characterization `map_invToDescentDataCompMapIso_hom_app`.
* `pullFunctorIso_hom_app_comp_toDescentDataCompPullFunctorIso_hom_app`,
  `toDescentDataCompPullFunctorIso_id_hom_app` and `toDescentDataCompPullFunctorIso_comp_hom_app`:
  independence of the refinement, identities and composition.

## References

* The Stacks Project, Chapter 8, *Stacks*, Section 8.3, *Descent data in fibred categories*.
-/

public section

universe t t' t'' v' v u' u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory

/-- The comparison of the two ways to pull back along the diagram
```
S₀ ──a──> S₁ ──b──> S₂
│f        │e        │d
X₀ ──g──> X₁ ──h──> X₂
```
of commutative squares: exchanging one square after the other is the same as exchanging the outer
rectangle. The composites `ab`, `gh`, `fg`, `eh` and `t` are given up to equality. -/
private lemma map_compIso_inv_comp_compIso_hom_comp {B₀ : Type*} [Category* B₀]
    (P : LocallyDiscrete B₀ ⥤ᵖ Cat.{v', u'}) {S₀ S₁ S₂ X₀ X₁ X₂ : B₀} (a : S₀ ⟶ S₁) (b : S₁ ⟶ S₂)
    (ab : S₀ ⟶ S₂) (f : S₀ ⟶ X₀) (g : X₀ ⟶ X₁) (h : X₁ ⟶ X₂) (gh : X₀ ⟶ X₂) (e : S₁ ⟶ X₁)
    (d : S₂ ⟶ X₂) (fg : S₀ ⟶ X₁) (eh : S₁ ⟶ X₂) (t : S₀ ⟶ X₂) (hab : a ≫ b = ab)
    (hgh : g ≫ h = gh) (hfg : f ≫ g = fg) (hae : a ≫ e = fg) (heh : e ≫ h = eh) (hbd : b ≫ d = eh)
    (hft : f ≫ gh = t) (hdt : ab ≫ d = t) (M : P.obj (.mk S₀)) :
    (P.map h.toLoc).toFunctor.map ((P.compIso f g fg hfg M).inv ≫ (P.compIso a e fg hae M).hom) ≫
        ((P.compIso e h eh heh ((P.map a.toLoc).toFunctor.obj M)).inv ≫
          (P.compIso b d eh hbd ((P.map a.toLoc).toFunctor.obj M)).hom) ≫
        (P.map d.toLoc).toFunctor.map (P.compIso a b ab hab M).inv =
      (P.compIso g h gh hgh ((P.map f.toLoc).toFunctor.obj M)).inv ≫
        (P.compIso f gh t hft M).inv ≫ (P.compIso ab d t hdt M).hom := by
  have hfgt : fg ≫ h = t := by rw [← hfg, Category.assoc, hgh, hft]
  have haeh : a ≫ eh = t := by rw [← heh, reassoc_of% hae, hfgt]
  -- Associativity for the three paths `f, g, h`, `a, e, h` and `a, b, d` from `S₀` to `X₂`.
  have h₁ := P.map_compIso_inv_comp_compIso_inv f g h fg gh t hfg hgh hfgt hft M
  have h₂ := P.compIso_hom_comp_map_compIso_hom a e h fg eh t hae heh hfgt haeh M
  have h₃ := P.compIso_hom_comp_map_compIso_hom a b d ab eh t hab hbd hdt haeh M
  rw [← reassoc_of% h₁, Functor.map_comp, Category.assoc]
  congr 1
  rw [← cancel_epi (P.compIso fg h t hfgt M).hom, reassoc_of% h₂, Iso.hom_inv_id_assoc,
    Category.assoc, Iso.hom_inv_id_assoc, ← reassoc_of% h₃, ← Functor.map_comp, Iso.hom_inv_id,
    Functor.map_id, Category.comp_id]

namespace DescentData

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  {S' : C} {p : S' ⟶ S} {ι' : Type t'} {X' : ι' → C} {f' : ∀ j, X' j ⟶ S'}
  {α : ι' → ι} {p' : ∀ j, X' j ⟶ X (α j)} (w : ∀ j, p' j ≫ f (α j) = f' j ≫ p)

/-! ### Effective descent relative to two families -/

section IsEquivalence

variable [(F.toDescentData f).IsEquivalence] [(F.toDescentData f').IsEquivalence]

/-- Suppose that `F` has effective descent relative to the families `f` and `f'`. Restriction of
descent data from `f` to `f'` is an equivalence if and only if pullback along the morphism `p` of
the bases is an equivalence. -/
theorem isEquivalence_pullFunctor_iff :
    (pullFunctor F w).IsEquivalence ↔ (F.map p.op.toLoc).toFunctor.IsEquivalence := by
  have h := Functor.isEquivalence_iff_of_iso (toDescentDataCompPullFunctorIso F w)
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := h.1 inferInstance
    exact Functor.isEquivalence_of_comp_right _ (F.toDescentData f')
  · have := h.2 inferInstance
    exact Functor.isEquivalence_of_comp_left (F.toDescentData f) _

/-- **Restriction of descent data to a refinement is an equivalence.** Suppose that `F` has
effective descent relative to the families `f` and `f'`, and that `p` is an isomorphism, for
instance the identity. Then restriction of descent data from `f` to `f'` is an equivalence. -/
theorem isEquivalence_pullFunctor [IsIso p] : (pullFunctor F w).IsEquivalence :=
  (isEquivalence_pullFunctor_iff F w).2
    (F.mapEquivalence (asIso p).op.toLocEquivalence).toEquivalence.isEquivalence_functor

/-- **Effective descent commutes with pullback.** Suppose that `F` has effective descent relative to
the families `f` and `f'`. The pullback along `p` of the object which descends a descent datum `D`
relative to `f` is the object which descends the restriction of `D` to `f'`. -/
noncomputable def invToDescentDataCompMapIso :
    (F.toDescentData f).inv ⋙ (F.map p.op.toLoc).toFunctor ≅
      pullFunctor F w ⋙ (F.toDescentData f').inv :=
  (CatCommSq.hInv (F.toDescentData f).asEquivalence (F.map p.op.toLoc).toFunctor (pullFunctor F w)
    (F.toDescentData f').asEquivalence ⟨toDescentDataCompPullFunctorIso F w⟩).iso

/-- The isomorphism `invToDescentDataCompMapIso F w` is compatible with the identifications of `D`,
and of its restriction to `f'`, with the canonical descent data of the objects which descend them.
As `F.toDescentData f'` is faithful, this property characterizes it. -/
@[reassoc]
lemma map_invToDescentDataCompMapIso_hom_app (D : F.DescentData f) :
    (F.toDescentData f').map ((invToDescentDataCompMapIso F w).hom.app D) ≫
        (F.toDescentData f').asEquivalence.counitIso.hom.app ((pullFunctor F w).obj D) =
      (toDescentDataCompPullFunctorIso F w).inv.app ((F.toDescentData f).inv.obj D) ≫
        (pullFunctor F w).map ((F.toDescentData f).asEquivalence.counitIso.hom.app D) := by
  -- By naturality of the counit for `f'`, this follows from the triangle identity.
  have h₁ := (F.toDescentData f').asEquivalence.functor_unitIso_comp
    ((F.map p.op.toLoc).toFunctor.obj ((F.toDescentData f).asEquivalence.inverse.obj D))
  have h₂ := (F.toDescentData f').asEquivalence.counitIso.hom.naturality
    ((toDescentDataCompPullFunctorIso F w).inv.app
        ((F.toDescentData f).asEquivalence.inverse.obj D) ≫
      (pullFunctor F w).map ((F.toDescentData f).asEquivalence.counitIso.hom.app D))
  rw [invToDescentDataCompMapIso, CatCommSq.hInv_iso_hom_app]
  simp only [Functor.asEquivalence_functor, Functor.asEquivalence_inverse, Functor.comp_obj,
    Functor.id_obj, Functor.comp_map, Functor.map_comp, Category.assoc, Functor.id_map] at h₁ h₂ ⊢
  rw [h₂, reassoc_of% h₁]

end IsEquivalence

/-! ### Independence of the refinement, identities and composition -/

/-- The components of `toDescentDataCompPullFunctorIso` as composites of the comparisons
`(p' j)^* (f (α j))^* M ≅ (φ j)^* M ≅ (f' j)^* p^* M`, where `φ j` is the common composite. -/
lemma toDescentDataCompPullFunctorIso_hom_app_hom_eq (φ : ∀ j, X' j ⟶ S)
    (hφ : ∀ j, f' j ≫ p = φ j) (M : F.obj (.mk (op S))) (j : ι') :
    ((toDescentDataCompPullFunctorIso F w).hom.app M).hom j =
      (F.compIso (f (α j)).op (p' j).op (φ j).op (by rw [← op_comp, w, hφ]) M).inv ≫
        (F.compIso p.op (f' j).op (φ j).op (by rw [← op_comp, hφ]) M).hom := by
  rw [toDescentDataCompPullFunctorIso_hom_app_hom, F.isoMapOfCommSq_eq _ (φ j).op.toLoc
    (Quiver.Hom.op_toLoc_comp_op_toLoc (hφ j)), compIso_inv, compIso_hom]
  -- The components of a composite of isomorphisms of functors are composites by definition.
  rfl

/-- The comparison of restriction of descent data with pullback along `p` does not depend on the
refinement: it is compatible with the isomorphism `pullFunctorIso` between the restrictions along
two refinements over `p`. -/
@[reassoc]
lemma pullFunctorIso_hom_app_comp_toDescentDataCompPullFunctorIso_hom_app {β : ι' → ι}
    {p'' : ∀ j, X' j ⟶ X (β j)} (w' : ∀ j, p'' j ≫ f (β j) = f' j ≫ p)
    (M : F.obj (.mk (op S))) :
    (pullFunctorIso F w w').hom.app ((F.toDescentData f).obj M) ≫
        (toDescentDataCompPullFunctorIso F w').hom.app M =
      (toDescentDataCompPullFunctorIso F w).hom.app M := by
  ext j
  rw [comp_hom, toDescentDataCompPullFunctorIso_hom_app_hom_eq F w _ (fun _ ↦ rfl),
    toDescentDataCompPullFunctorIso_hom_app_hom_eq F w' _ (fun _ ↦ rfl),
    pullFunctorIso_hom_app_hom, hom_congr _ _ (f' j ≫ p) _ _ _ _ (w j), toDescentData_obj_hom]
  -- The components of the canonical descent datum of `M` are pullbacks of `M` by definition.
  exact (Category.assoc _ _ _).trans (congrArg _ (Iso.hom_inv_id_assoc _ _))

/-- For the identity refinement, the comparison of restriction of descent data with pullback along
`𝟙 S` is given by the isomorphisms `pullFunctorIdIso` and `(𝟙 S)^* M ≅ M`. -/
@[reassoc]
lemma toDescentDataCompPullFunctorIso_id_hom_app (M : F.obj (.mk (op S))) :
    (toDescentDataCompPullFunctorIso F (f := f) (p := 𝟙 S) (p' := fun _ ↦ 𝟙 _)
          (by simp)).hom.app M ≫ (F.toDescentData f).map (F.idIso M).hom =
      (pullFunctorIdIso F S).hom.app ((F.toDescentData f).obj M) := by
  ext j
  have h : ((F.compIso (f j).op (𝟙 (op (X j))) (f j).op (Category.comp_id _) M).inv ≫
      (F.compIso (𝟙 (op S)) (f j).op (f j).op (Category.id_comp _) M).hom) ≫
        (F.map (f j).op.toLoc).toFunctor.map (F.idIso M).hom =
      (F.idIso ((F.map (f j).op.toLoc).toFunctor.obj M)).hom := by
    rw [F.compIso_comp_id_inv, F.compIso_id_comp_hom, Category.assoc, ← Functor.map_comp,
      Iso.inv_hom_id, Functor.map_id, Category.comp_id]
  rw [comp_hom, toDescentDataCompPullFunctorIso_hom_app_hom_eq F _ f (by simp)]
  -- The two sides are the `j`-th components of the two morphisms of descent data by definition.
  exact h

/-- The comparison of restriction of descent data with pullback along a morphism is compatible with
composition of refinements: restricting along a refinement over `p` and then along one over `q` is
compared with pullback along `r = q ≫ p` by the isomorphisms `pullFunctorCompIso` and
`q^* p^* M ≅ r^* M`. -/
@[reassoc]
lemma toDescentDataCompPullFunctorIso_comp_hom_app {S'' : C} {q : S'' ⟶ S'} {ι'' : Type t''}
    {X'' : ι'' → C} {f'' : ∀ k, X'' k ⟶ S''} {β : ι'' → ι'} {q' : ∀ k, X'' k ⟶ X' (β k)}
    (w' : ∀ k, q' k ≫ f' (β k) = f'' k ≫ q) (r : S'' ⟶ S) {r' : ∀ k, X'' k ⟶ X (α (β k))}
    (hr : q ≫ p = r) (hr' : ∀ k, q' k ≫ p' (β k) = r' k) (M : F.obj (.mk (op S))) :
    (pullFunctor F w').map ((toDescentDataCompPullFunctorIso F w).hom.app M) ≫
        (toDescentDataCompPullFunctorIso F w').hom.app ((F.map p.op.toLoc).toFunctor.obj M) ≫
          (F.toDescentData f'').map (F.compIso p.op q.op r.op (by rw [← op_comp, hr]) M).inv =
      (pullFunctorCompIso F w w' r hr hr').hom.app ((F.toDescentData f).obj M) ≫
        (toDescentDataCompPullFunctorIso F (f := f) (f' := f'') (p := r) (α := α ∘ β) (p' := r')
          (fun k ↦ by
            dsimp only [Function.comp_apply]
            rw [← hr', Category.assoc, w, reassoc_of% w', hr])).hom.app M := by
  ext k
  simp only [comp_hom, pullFunctor_map_hom, toDescentData_map_hom]
  rw [toDescentDataCompPullFunctorIso_hom_app_hom_eq F w _ (fun _ ↦ rfl),
    toDescentDataCompPullFunctorIso_hom_app_hom_eq F w' _ (fun _ ↦ rfl),
    toDescentDataCompPullFunctorIso_hom_app_hom_eq F _ (fun k ↦ f'' k ≫ r) (fun _ ↦ rfl)]
  -- The `k`-th component of `pullFunctorCompIso` is a comparison `compIso` by definition.
  exact F.map_compIso_inv_comp_compIso_hom_comp p.op q.op r.op (f (α (β k))).op (p' (β k)).op
    (q' k).op (r' k).op (f' (β k)).op (f'' k).op _ _ _
    (by rw [← op_comp, hr]) (by rw [← op_comp, hr']) _ _ _ _ _ _ M

end DescentData

end CategoryTheory.Pseudofunctor
