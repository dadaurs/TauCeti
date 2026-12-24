/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.CategoryTheory.Sites.Descent.Pair
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.Algebra.Category.Ring.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Patching
import TauCeti.CategoryTheory.Sites.Descent.Square

/-!
# Effective descent of vector bundles along a union of two closed subschemes

Let

```
  A ──π₁──▶ A₁
  │         │
  π₂        q₁
  ▼         ▼
  A₂ ──q₂─▶ Q
```

be a pullback square of commutative rings with `q₁` and `q₂` surjective. Then `π₁` and `π₂` are
surjective, so that `Spec A₁` and `Spec A₂` are closed subschemes of `Spec A`, which cover it and
whose intersection is `Spec Q`. This file proves that the pseudofunctor `X ↦ Vect(X)` of finite
locally free modules has effective descent for the pair `{Spec A₁ ⟶ Spec A, Spec A₂ ⟶ Spec A}`
(`TauCeti.AlgebraicGeometry.Descent.vectPseudofunctor_isStackFor_pairArrows_specMap`). The two
closed immersions are in general not flat, so this is not a case of fpqc descent.

As closed immersions are monomorphisms, a descent datum for the pair amounts to finite locally free
modules `M₁` on `Spec A₁` and `M₂` on `Spec A₂` and an isomorphism between their pullbacks to
`Spec Q` (`CategoryTheory.Pseudofunctor.DescentData.ofPair`). The statement is therefore the
translation of Milnor's patching theorem in the form of
`AlgebraicGeometry.Scheme.Modules.existsUnique_pullback_map_eq_of_isPullback`, for morphisms, and
`AlgebraicGeometry.Scheme.Modules.exists_iso_pullback_specMap_of_isPullback`, for objects.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2.
* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131 (2003), 553–585.
-/

public section

open CategoryTheory Limits Opposite Pseudofunctor WalkingPair

universe u

namespace TauCeti.AlgebraicGeometry.Descent

open _root_.AlgebraicGeometry Pseudofunctor.DescentData

/-- The composition comparison of `vectPseudofunctor`, for a given composite `k = f ≫ g`, is that of
`qcohPseudofunctor` on underlying quasi-coherent modules. -/
private lemma vectPseudofunctor_mapComp'_hom_toNatTrans_app_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') (k : T ⟶ T'')
    (h : f ≫ g = k) (P : vectPseudofunctor.obj T) :
    ((vectPseudofunctor.mapComp' f g k h).hom.toNatTrans.app P).hom =
      (qcohPseudofunctor.mapComp' f g k h).hom.toNatTrans.app P.obj := by
  subst h
  simp only [mapComp'_eq_mapComp]
  exact vectPseudofunctor_mapComp_hom_toNatTrans_app_hom f g P

/-- The inverse composition comparison of `vectPseudofunctor`, for a given composite `k = f ≫ g`, is
that of `qcohPseudofunctor` on underlying quasi-coherent modules. -/
private lemma vectPseudofunctor_mapComp'_inv_toNatTrans_app_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') (k : T ⟶ T'')
    (h : f ≫ g = k) (P : vectPseudofunctor.obj T) :
    ((vectPseudofunctor.mapComp' f g k h).inv.toNatTrans.app P).hom =
      (qcohPseudofunctor.mapComp' f g k h).inv.toNatTrans.app P.obj := by
  subst h
  simp only [mapComp'_eq_mapComp]
  exact vectPseudofunctor_mapComp_inv_toNatTrans_app_hom f g P

/-- The transitions of the canonical descent datum of a finite locally free module are those of the
underlying quasi-coherent module. -/
private lemma vectPseudofunctor_toDescentData_obj_hom_hom {ι : Type*} {S Y : Scheme.{u}}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) {i j : ι} {a : Y ⟶ X i} {b : Y ⟶ X j} {q : Y ⟶ S}
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (P : vectPseudofunctor.obj (.mk (op S))) :
    (((vectPseudofunctor.toDescentData f).obj P).hom q a b ha hb).hom =
      ((qcohPseudofunctor.toDescentData f).obj P.obj).hom q a b ha hb :=
  ((congrArg InducedCategory.Hom.hom
    (DescentData.ofObj_hom (F := vectPseudofunctor) (f := f) P Y q i j a b ha hb)).trans
      ((InducedCategory.comp_hom _ _).trans (congrArg₂ (· ≫ ·)
        (vectPseudofunctor_mapComp'_inv_toNatTrans_app_hom ..)
        (vectPseudofunctor_mapComp'_hom_toNatTrans_app_hom ..)))).trans
    (DescentData.ofObj_hom (F := qcohPseudofunctor) (f := f) P.obj Y q i j a b ha hb).symm

/-- Morphisms of finite locally free modules from the components of the canonical descent datum of
`P` are compatible with its transition over a square precisely when the underlying morphisms of
modules are compatible with the canonical isomorphism of iterated pullbacks. -/
private lemma vectPseudofunctor_toDescentData_obj_hom_comp_iff {ι : Type*} {S Y : Scheme.{u}}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) {i j : ι} {a : Y ⟶ X i} {b : Y ⟶ X j}
    (sq : CommSq a b (f i) (f j)) (P : vectPseudofunctor.obj (.mk (op S)))
    {L : vectPseudofunctor.obj (.mk (op (X i)))} {M : vectPseudofunctor.obj (.mk (op (X j)))}
    (σ : ((vectPseudofunctor.toDescentData f).obj P).obj i ⟶ L)
    (τ : ((vectPseudofunctor.toDescentData f).obj P).obj j ⟶ M)
    (e : (vectPseudofunctor.map a.op.toLoc).toFunctor.obj L ⟶
      (vectPseudofunctor.map b.op.toLoc).toFunctor.obj M) :
    (vectPseudofunctor.map a.op.toLoc).toFunctor.map σ ≫ e =
      ((vectPseudofunctor.toDescentData f).obj P).hom (a ≫ f i) a b rfl sq.w.symm ≫
        (vectPseudofunctor.map b.op.toLoc).toFunctor.map τ ↔
    (Scheme.Modules.pullback a).map σ.hom.hom ≫ e.hom.hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app P.obj.obj ≫
        (Scheme.Modules.pullback b).map τ.hom.hom := by
  have h := congrArg (· ≫ (qcohPseudofunctor.map b.op.toLoc).toFunctor.map τ.hom)
    (vectPseudofunctor_toDescentData_obj_hom_hom f rfl sq.w.symm P)
  exact Iff.trans ⟨fun h' ↦ (congrArg InducedCategory.Hom.hom h').trans h,
      fun h' ↦ ObjectProperty.hom_ext _ (h'.trans h.symm)⟩
    (qcohPseudofunctor_toDescentData_obj_hom_comp_iff f sq P.obj σ.hom τ.hom e.hom)

/-! ### Pairs of monomorphisms

The schemes and morphisms are general in this section: the statements are applied to spectra, where
comparing iterated pullbacks up to definitional unfolding would be expensive. -/

section Pair

variable {S U V W : Scheme.{u}} {f : U ⟶ S} {g : V ⟶ S} {a : W ⟶ U} {b : W ⟶ V}

/-- If morphisms to finite locally free modules on `S` glue from `U` and `V` along `W`, then
morphisms between the canonical descent data of finite locally free modules for the pair `U ⟶ S`,
`V ⟶ S` are the morphisms between the modules. -/
private lemma bijective_vectPseudofunctor_toDescentData_pairArrows_map (sq : CommSq a b f g)
    (M N : vectPseudofunctor.obj (.mk (op S)))
    (h : ∀ (u₁ : (Scheme.Modules.pullback f).obj M.obj.obj ⟶
          (Scheme.Modules.pullback f).obj N.obj.obj)
        (u₂ : (Scheme.Modules.pullback g).obj M.obj.obj ⟶
          (Scheme.Modules.pullback g).obj N.obj.obj),
        (Scheme.Modules.pullback a).map u₁ ≫
            (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app N.obj.obj =
          (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app M.obj.obj ≫
            (Scheme.Modules.pullback b).map u₂ →
        ∃! u : M.obj.obj ⟶ N.obj.obj, (Scheme.Modules.pullback f).map u = u₁ ∧
          (Scheme.Modules.pullback g).map u = u₂) :
    Function.Bijective
      ((vectPseudofunctor.toDescentData (pairArrows f g)).map : (M ⟶ N) → _) := by
  have key (φ : (vectPseudofunctor.toDescentData (pairArrows f g)).obj M ⟶
      (vectPseudofunctor.toDescentData (pairArrows f g)).obj N) := by
    have hφ := (vectPseudofunctor_toDescentData_obj_hom_comp_iff (pairArrows f g) (i := left)
      (j := right) sq M (φ.hom left) (φ.hom right) _).1
        (φ.comm (a ≫ f) (i₁ := left) (i₂ := right) a b rfl sq.w.symm)
    have hN := (congrArg InducedCategory.Hom.hom (vectPseudofunctor_toDescentData_obj_hom_hom
      (pairArrows f g) (i := left) (j := right) rfl sq.w.symm N)).trans
        (qcohPseudofunctor_toDescentData_obj_hom (pairArrows f g) (i := left) (j := right) sq N.obj)
    exact h (φ.hom left).hom.hom (φ.hom right).hom.hom
      ((congrArg ((Scheme.Modules.pullback a).map (φ.hom left).hom.hom ≫ ·) hN).symm.trans hφ)
  refine ⟨fun u v huv ↦ ?_, fun φ ↦ ?_⟩
  · have hu := key ((vectPseudofunctor.toDescentData (pairArrows f g)).map u)
    refine ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (hu.unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩))
    · exact congr(($huv).hom left |>.hom.hom).symm
    · exact congr(($huv).hom right |>.hom.hom).symm
  · obtain ⟨u, ⟨h₁, h₂⟩, -⟩ := key φ
    refine ⟨ObjectProperty.homMk (ObjectProperty.homMk u), DescentData.hom_ext fun i ↦ ?_⟩
    cases i
    · exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ h₁)
    · exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ h₂)

/-- If finite locally free modules on `U` and `V` with an isomorphism along `W = U ×_S V` come
from finite locally free modules on `S`, then every descent datum for the pair of monomorphisms
`U ⟶ S`, `V ⟶ S` is effective. -/
private lemma essSurj_vectPseudofunctor_toDescentData_pairArrows [Mono f] [Mono g]
    (H : IsPullback a b f g)
    (h : ∀ (M : U.Modules) (N : V.Modules), Scheme.Modules.isFiniteLocallyFree U M →
      Scheme.Modules.isFiniteLocallyFree V N →
      ∀ φ : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback b).obj N,
      ∃ (P : S.Modules) (_ : Scheme.Modules.isFiniteLocallyFree S P)
        (e₁ : (Scheme.Modules.pullback f).obj P ≅ M) (e₂ : (Scheme.Modules.pullback g).obj P ≅ N),
        (Scheme.Modules.pullback a).map e₁.hom ≫ φ.hom =
          (Scheme.Modules.pullbackCompIsoOfCommSq H.toCommSq).hom.app P ≫
            (Scheme.Modules.pullback b).map e₂.hom) :
    (vectPseudofunctor.toDescentData (pairArrows f g)).EssSurj := ⟨fun D ↦ by
  let M : vectPseudofunctor.obj (.mk (op U)) := D.obj left
  let N : vectPseudofunctor.obj (.mk (op V)) := D.obj right
  let φ : (vectPseudofunctor.map a.op.toLoc).toFunctor.obj M ≅
      (vectPseudofunctor.map b.op.toLoc).toFunctor.obj N :=
    D.iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm
  let φ' : (Scheme.Modules.pullback a).obj M.obj.obj ≅
      (Scheme.Modules.pullback b).obj N.obj.obj :=
    { hom := φ.hom.hom.hom
      inv := φ.inv.hom.hom
      hom_inv_id := congr($(φ.hom_inv_id).hom.hom)
      inv_hom_id := congr($(φ.inv_hom_id).hom.hom) }
  obtain ⟨P, hP, e₁, e₂, he⟩ := h M.obj.obj N.obj.obj M.property N.property φ'
  let E : vectPseudofunctor.obj (.mk (op S)) :=
    ⟨⟨P, P.isQuasicoherent_of_isFiniteLocallyFree hP⟩, hP⟩
  let α : (vectPseudofunctor.map f.op.toLoc).toFunctor.obj E ≅ M :=
    ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e₁)
  let β : (vectPseudofunctor.map g.op.toLoc).toFunctor.obj E ≅ N :=
    ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e₂)
  -- As `f` is a monomorphism, the self-overlap of `U` is `U`, which is covered by its identity.
  exact essImage_toDescentData_of_square (J := ⊥) H (IsKernelPair.id_of_mono f)
    (GrothendieckTopology.bot_covering.2 (top_unique fun _ _ _ ↦ Or.inl rfl)) D E α β (a ≫ f)
    rfl H.w.symm (((vectPseudofunctor_toDescentData_obj_hom_comp_iff (pairArrows f g) (i := left)
      (j := right) H.toCommSq E α.hom β.hom φ.hom).2 he).trans (Category.assoc _ _ _))⟩

end Pair

/-! ### Unions of two closed subschemes of an affine scheme -/

/-- **Milnor patching as effective descent.** Let `A = A₁ ×_Q A₂` be a pullback square of
commutative rings in which `q₁ : A₁ ⟶ Q` and `q₂ : A₂ ⟶ Q` are surjective, so that `Spec A` is the
union of its closed subschemes `Spec A₁` and `Spec A₂`, with intersection `Spec Q`. The
pseudofunctor of finite locally free modules has effective descent for the pair
`{Spec A₁ ⟶ Spec A, Spec A₂ ⟶ Spec A}`. -/
theorem vectPseudofunctor_isStackFor_pairArrows_specMap {A A₁ A₂ Q : CommRingCat.{u}}
    {π₁ : A ⟶ A₁} {π₂ : A ⟶ A₂} {q₁ : A₁ ⟶ Q} {q₂ : A₂ ⟶ Q} (h : IsPullback π₁ π₂ q₁ q₂)
    (hq₁ : Function.Surjective q₁) (hq₂ : Function.Surjective q₂) :
    vectPseudofunctor.IsStackFor (.ofArrows _ (pairArrows (Spec.map π₁) (Spec.map π₂))) := by
  have H : IsPullback (Spec.map q₁) (Spec.map q₂) (Spec.map π₁) (Spec.map π₂) :=
    isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPullback_of_surjective h hq₁)
  have h' := h.map (CategoryTheory.forget CommRingCat)
  have hπ₁ : Function.Surjective π₁ := Set.range_eq_univ.1
    ((Types.range_fst_of_isPullback h').trans (hq₂.range_eq ▸ Set.preimage_univ))
  have hπ₂ : Function.Surjective π₂ := Set.range_eq_univ.1
    ((Types.range_snd_of_isPullback h').trans (hq₁.range_eq ▸ Set.preimage_univ))
  have : IsClosedImmersion (Spec.map π₁) := .spec_of_surjective _ hπ₁
  have : IsClosedImmersion (Spec.map π₂) := .spec_of_surjective _ hπ₂
  have := essSurj_vectPseudofunctor_toDescentData_pairArrows H fun M N hM hN φ ↦
    Scheme.Modules.exists_iso_pullback_specMap_of_isPullback h H.toCommSq (.inl hq₁) hM hN φ
  obtain ⟨hff⟩ := Functor.FullyFaithful.nonempty_iff_map_bijective _ |>.2 fun M N ↦
    bijective_vectPseudofunctor_toDescentData_pairArrows_map H.toCommSq M N fun u₁ u₂ hu ↦
      have := Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree M.obj.obj M.property
      Scheme.Modules.existsUnique_pullback_map_eq_of_isPullback H.toCommSq h N.property u₁ u₂ hu
  have := hff.full
  have := hff.faithful
  rw [isStackFor_ofArrows_iff]
  exact { }

end TauCeti.AlgebraicGeometry.Descent
