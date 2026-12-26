/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Gluing vector bundles on perfect schemes along v-covers

Let `f k : X k ⟶ S` be a finite v-surjective family of perfect quasi-compact quasi-separated schemes
over `𝔽_p`, and let `E k` be vector bundles on the schemes `X k`. If the pullbacks of `E k` and
`E l` are identified on every perfect quasi-compact quasi-separated scheme `T` which maps to `X k`
and `X l` over `S`, compatibly with pullback in `T` and with the cocycle condition, then the `E k`
come from a vector bundle on `S`
(`AlgebraicGeometry.IsVSurjective.exists_finiteLocallyFreeSheaf_pullback_iso`).

This is the effective descent of vector bundles on perfect schemes along v-covers
(`AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_vectPseudofunctor`), stated for
sheaves of modules. The gluing morphisms are asked for on perfect schemes `T` only. This is what is
available when they are constructed from data on perfect rings.

## Main result

* `AlgebraicGeometry.IsVSurjective.exists_finiteLocallyFreeSheaf_pullback_iso`: gluing of vector
  bundles along a finite v-surjective family of perfect schemes.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii), for Witt vectors of length one.
-/

public section

open CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat (pullHom)

universe u

namespace AlgebraicGeometry

/-- The morphism of sheaves of modules underlying the restriction of a morphism between pullbacks of
vector bundles is the restriction of the underlying morphism. -/
private theorem vectPseudofunctor_pullHom_hom_hom {X₁ X₂ Y Y' : Scheme.{u}}
    {M₁ : vectPseudofunctor.obj (.mk (op X₁))} {M₂ : vectPseudofunctor.obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (vectPseudofunctor.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      (vectPseudofunctor.map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (a : Y' ⟶ X₁) (b : Y' ⟶ X₂) (ha : g ≫ f₁ = a) (hb : g ≫ f₂ = b) :
    (pullHom φ g a b ha hb).hom.hom =
      modulesPullHom (M₁ := M₁.obj.obj) (M₂ := M₂.obj.obj) φ.hom.hom g a b ha hb := by
  have h : (pullHom φ g a b ha hb).hom = pullHom (F := qcohPseudofunctor) (M₁ := M₁.obj)
      (M₂ := M₂.obj) φ.hom g a b ha hb := by
    subst ha hb
    rfl
  exact ((congrArg InducedCategory.Hom.hom h).trans (qcohPseudofunctor_pullHom_hom ..)).trans
    (modulesPullHom_eq_pullHom (M₁ := M₁.obj.obj) (M₂ := M₂.obj.obj) φ.hom.hom g a b ha hb).symm

namespace IsVSurjective

/-- Vector bundles on the members of a family of schemes, as objects of the pseudofunctor of vector
bundles. -/
private noncomputable def vectObj {κ : Type*} {X : κ → Scheme.{u}}
    (E : ∀ k, FiniteLocallyFreeSheaf (X k)) (k : κ) : vectPseudofunctor.obj (.mk (op (X k))) :=
  (vectPseudofunctorEquiv (X k)).inverse.obj (E k)

/-- A perfect quasi-compact quasi-separated scheme, as an object of the category of these
schemes. -/
private abbrev perfectObj (p : ℕ) [Fact p.Prime] (T : Scheme.{u}) [CompactSpace T]
    [QuasiSeparatedSpace T] [T.IsPerfect p] : PerfectQCQSScheme.{u} p :=
  ⟨T, Scheme.isPerfectQCQS_iff.2 ⟨‹_›, ‹_›, ‹_›⟩⟩

section Gluing

variable {p : ℕ} [Fact p.Prime] {κ : Type*} {S : Scheme.{u}} {X : κ → Scheme.{u}}
  {f : ∀ k, X k ⟶ S} {E : ∀ k, FiniteLocallyFreeSheaf (X k)}
  (φ : ∀ ⦃T : Scheme.{u}⦄ [CompactSpace T] [QuasiSeparatedSpace T] [T.IsPerfect p] ⦃k l : κ⦄
    (a : T ⟶ X k) (b : T ⟶ X l), a ≫ f k = b ≫ f l →
      ((Scheme.Modules.pullback a).obj (E k).obj ⟶ (Scheme.Modules.pullback b).obj (E l).obj))
  (hφ : ∀ ⦃T T' : Scheme.{u}⦄ [CompactSpace T] [QuasiSeparatedSpace T] [T.IsPerfect p]
    [CompactSpace T'] [QuasiSeparatedSpace T'] [T'.IsPerfect p] ⦃k l : κ⦄ (a : T ⟶ X k)
    (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l) (g : T' ⟶ T) (a' : T' ⟶ X k) (b' : T' ⟶ X l)
    (ha : g ≫ a = a') (hb : g ≫ b = b') (h' : a' ≫ f k = b' ≫ f l),
      modulesPullHom (φ a b h) g a' b' ha hb = φ a' b' h')
  (hφ_self : ∀ ⦃T : Scheme.{u}⦄ [CompactSpace T] [QuasiSeparatedSpace T] [T.IsPerfect p] ⦃k : κ⦄
    (a : T ⟶ X k), φ a a rfl = 𝟙 _)
  (hφ_comp : ∀ ⦃T : Scheme.{u}⦄ [CompactSpace T] [QuasiSeparatedSpace T] [T.IsPerfect p]
    ⦃k l j : κ⦄ (a : T ⟶ X k) (b : T ⟶ X l) (c : T ⟶ X j) (h : a ≫ f k = b ≫ f l)
    (h' : b ≫ f l = c ≫ f j), φ a b h ≫ φ b c h' = φ a c (h.trans h'))

/-- A gluing morphism, as a morphism in the category of vector bundles. -/
private noncomputable def vectHom {T : Scheme.{u}} [CompactSpace T] [QuasiSeparatedSpace T]
    [T.IsPerfect p] {k l : κ} (a : T ⟶ X k) (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l) :
    (vectPseudofunctor.map a.op.toLoc).toFunctor.obj (vectObj E k) ⟶
      (vectPseudofunctor.map b.op.toLoc).toFunctor.obj (vectObj E l) :=
  ObjectProperty.homMk (ObjectProperty.homMk (φ a b h))

variable [QuasiSeparatedSpace S] [S.IsPerfect p] [∀ k, CompactSpace (X k)]
  [∀ k, QuasiSeparatedSpace (X k)] [∀ k, (X k).IsPerfect p]

/-- The descent datum given by the gluing morphisms, with perfect schemes as test objects. -/
private noncomputable def perfectDescentData [CompactSpace S] :
    ((Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp vectPseudofunctor.{u}).DescentData fun k ↦
      (ObjectProperty.homMk (f k) : perfectObj p (X k) ⟶ perfectObj p S) where
  obj := vectObj E
  hom _ _ _ _ a b ha hb := vectHom φ a.hom b.hom congr(($(ha.trans hb.symm)).hom)
  pullHom_hom _ _ g _ _ _ _ _ a b ha hb a' b' ha' hb' := by
    have h := congr(($(ha.trans hb.symm)).hom)
    refine (Pseudofunctor.LocallyDiscreteOpToCat.pullHom_toPseudofunctor_comp
      (F := vectPseudofunctor) (Scheme.isPerfectQCQS p).ι (vectHom φ a.hom b.hom h) g a' b' ha'
        hb').trans ?_
    exact ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      ((vectPseudofunctor_pullHom_hom_hom (vectHom φ a.hom b.hom h) _ _ _ _ _).trans
        (hφ a.hom b.hom h g.hom a'.hom b'.hom _ _ _)))
  hom_self _ _ _ a _ := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (hφ_self a.hom))
  hom_comp _ _ _ _ _ a b c _ _ _ := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (hφ_comp a.hom b.hom c.hom _ _))

include hφ hφ_self hφ_comp in
/-- The gluing theorem, in the category of vector bundles. -/
private theorem exists_vect [Finite κ] [CompactSpace S] (hf : IsVSurjective f) :
    ∃ (N : vectPseudofunctor.obj (.mk (op S)))
      (χ : ∀ k, ((vectPseudofunctor.toDescentData f).obj N).obj k ≅ vectObj E k),
      ∀ (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T] [T.IsPerfect p] (k l : κ)
        (a : T ⟶ X k) (b : T ⟶ X l) (sq : CommSq a b (f k) (f l)),
        (vectPseudofunctor.map a.op.toLoc).toFunctor.map (χ k).hom ≫ vectHom φ a b sq.w =
          ((vectPseudofunctor.toDescentData f).obj N).hom (a ≫ f k) a b rfl sq.w.symm ≫
            (vectPseudofunctor.map b.op.toLoc).toFunctor.map (χ l).hom := by
  have := hf.isEquivalence_toDescentData_vectPseudofunctor p
  let P := (Scheme.isPerfectQCQS.{u} p).ι
  let f' (k : κ) : perfectObj p (X k) ⟶ perfectObj p S := ObjectProperty.homMk (f k)
  have h₀ : (vectPseudofunctor.{u}.toDescentData fun k ↦ P.map (f' k)).IsEquivalence := this
  let G := vectPseudofunctor.{u}.toDescentData (fun k ↦ P.map (f' k)) ⋙
    Pseudofunctor.DescentData.precomp P vectPseudofunctor.{u} f'
  have : G.IsEquivalence := Functor.isEquivalence_trans _ _
  let e := G.objObjPreimageIso (perfectDescentData φ hφ hφ_self hφ_comp)
  exact ⟨G.objPreimage (perfectDescentData φ hφ hφ_self hφ_comp),
    fun k ↦ Pseudofunctor.DescentData.isoApp e k, fun T _ _ _ k l a b sq ↦
    Pseudofunctor.DescentData.isoApp_hom_comm e
      ((ObjectProperty.homMk a : perfectObj p T ⟶ perfectObj p (X k)) ≫ f' k)
      (ObjectProperty.homMk a) (ObjectProperty.homMk b) rfl (ObjectProperty.hom_ext _ sq.w.symm)⟩

include hφ hφ_self hφ_comp in
/-- **Gluing of vector bundles on perfect schemes along v-covers** (Bhatt–Scholze 2017,
Theorem 4.1 (ii), for Witt vectors of length one). Let `f k : X k ⟶ S` be a finite v-surjective
family of perfect quasi-compact quasi-separated schemes over `𝔽_p`, and let `E k` be a vector bundle
on `X k`. Let `φ a b : a^* E k ⟶ b^* E l` be morphisms, for all perfect quasi-compact
quasi-separated schemes `T` and all `a : T ⟶ X k` and `b : T ⟶ X l` which agree in `S`, which are
compatible with pullback and satisfy the cocycle condition. Then there are a vector bundle `N` on
`S` and isomorphisms `(f k)^* N ≅ E k` through which the `φ a b` are the canonical isomorphisms
`a^* (f k)^* N ≅ b^* (f l)^* N`. -/
theorem exists_finiteLocallyFreeSheaf_pullback_iso [Finite κ] (hf : IsVSurjective f) :
    ∃ (N : FiniteLocallyFreeSheaf S)
      (χ : ∀ k, (Scheme.Modules.pullback (f k)).obj N.obj ≅ (E k).obj),
      ∀ (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T] [T.IsPerfect p] (k l : κ)
        (a : T ⟶ X k) (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l),
        (Scheme.Modules.pullback a).map (χ k).hom ≫ φ a b h =
          (Scheme.Modules.pullbackCompIsoOfCommSq ⟨h⟩).hom.app N.obj ≫
            (Scheme.Modules.pullback b).map (χ l).hom := by
  have : CompactSpace S := ⟨by
    rw [← Set.iUnion_eq_univ_iff.2 hf.exists_mem_range]
    exact isCompact_iUnion fun i ↦ isCompact_range (f i).continuous⟩
  obtain ⟨N, χ, hχ⟩ := exists_vect φ hφ hφ_self hφ_comp hf
  exact ⟨(vectPseudofunctorEquiv S).functor.obj N,
    fun k ↦ ((vectPseudofunctorEquiv (X k)).functor ⋙ ObjectProperty.ι _).mapIso (χ k),
    fun T _ _ _ k l a b h ↦ (vectPseudofunctor_toDescentData_obj_hom_comp_iff f
      ⟨h⟩ N (χ k).hom (χ l).hom (vectHom φ a b h)).mp (hχ T k l a b ⟨h⟩)⟩

end Gluing

end IsVSurjective

end AlgebraicGeometry
