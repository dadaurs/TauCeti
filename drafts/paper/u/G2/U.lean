/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic
public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.RingTheory.Perfect.PointModule.Elementwise
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.TensorProduct.BaseChange.Kernel

/-!
# Universal quotients of modules on functors of perfect rings

Let `M` be a module on a functor `F` of perfect rings (`TauCeti.PointModule`) and `π : F' ⟶ F`. A
vector bundle `N` of rank `r` on `F'` with a surjection `q : π^* M ⟶ N` is the *universal quotient
of rank `r`* of `M` if `F'` is the functor of quotients of `M` of rank `r`: for every point `x` of
`F` over `A` and every submodule `P` of `M_x` with `M_x ⧸ P` projective of rank `r`, there is a
unique point `y` of `F'` over `x` such that `P` is the kernel of `q_y : M_x → N_y`
(`TauCeti.PointModule.IsUniversalQuotient`). For the module of points of a quasi-coherent sheaf on
a scheme, `F'` is represented by the relative Grassmannian. For the reduction modulo `p` of the
last lattice of a chain of lattices over Witt vectors, `F'` is the functor of chains which are
longer by one step.

If `M` is Cartesian, then `F'` and `N` are determined by `F` and `M`, up to isomorphisms over `F`
(`TauCeti.PointModule.IsUniversalQuotient.exists_iso`). The points of `F'` and those of a second
universal quotient correspond to each other through the kernels, and this is natural because the
kernel of a surjection of Cartesian modules at `F(f) x` is spanned by the image of its kernel at `x`
(`TauCeti.PointModule.IsCartesian.ker_appAt_eq_span_image`).

## Main declarations

* `TauCeti.PointModule.IsUniversalQuotient`: `q : π^* M ⟶ N` is the universal quotient of rank `r`.
* `TauCeti.PointModule.IsUniversalQuotient.exists_iso`: uniqueness of the universal quotient.
* `TauCeti.PointModule.IsCartesian.ker_appAt_eq_span_image`: kernels of surjections of Cartesian
  modules.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Proposition 8.6.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the functor of
  quotients of rank `r`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F F' G G' : PerfAlg.{u} p ⥤ Type u} {A B : PerfAlg.{u} p}

/-- Let `φ : M ⟶ Q` be a morphism of Cartesian modules which is surjective at `x`. The kernel of `φ`
at `y = F(f) x` is spanned by the image of the kernel of `φ` at `x`. -/
theorem IsCartesian.ker_appAt_eq_span_image {M Q : PointModule F} (hM : M.IsCartesian)
    (hQ : Q.IsCartesian) (φ : M ⟶ Q) (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y)
    (hφ : Function.Surjective (appAt φ x)) :
    LinearMap.ker (appAt φ y).hom =
      Submodule.span B.obj (M.restrict f h '' LinearMap.ker (appAt φ x).hom) := by
  -- `M_y` and `Q_y` are `A`-modules through `f`.
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  let := Module.compHom (Q.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := .of_compHom _ _ _
  have : IsScalarTower A.obj B.obj (Q.value y) := .of_compHom _ _ _
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  let l' : Q.value x →ₗ[A.obj] Q.value y := (Q.restrict f h).hom
  exact (hM.isBaseChange f h rfl (l := l) fun _ ↦ rfl).ker_eq_span_image_ker_of_surjective
    (hQ.isBaseChange f h rfl (l := l') fun _ ↦ rfl) (p := (appAt φ x).hom) hφ (appAt φ y).hom
    fun m ↦ appAt_restrict φ f h m

/-- The transition maps along identities are linear equivalences. -/
private theorem exists_linearEquiv_restrict_id (M : PointModule F) {x x' : F.obj A}
    (h : F.map (𝟙 A) x = x') :
    ∃ e : M.value x ≃ₗ[A.obj] M.value x', ∀ m, e m = M.restrict (𝟙 A) h m := by
  obtain rfl : x = x' := by simpa using h
  exact ⟨.refl _ _, fun m ↦ (M.restrict_id x h m).symm⟩

/-- Transition maps along identities compose to the identity. -/
private theorem restrict_id_restrict_id (M : PointModule F) {x x' : F.obj A}
    (h : F.map (𝟙 A) x = x') (h' : F.map (𝟙 A) x' = x) (m : M.value x) :
    (M.restrict (𝟙 A) h' (M.restrict (𝟙 A) h m) : M.value x) = m := by
  obtain rfl : x = x' := by simpa using h
  exact (M.restrict_id x h' _).trans (M.restrict_id x h m)

/-- Let `π : F' ⟶ F` be a map of functors and `M` a module on `F`. A morphism `q : π^* M ⟶ N` is the
*universal quotient of rank `r`* of `M` if `N` is a vector bundle of rank `r`, `q` is surjective on
values, and the points `y` of `F'` over a point `x` of `F` correspond through the kernels of
`q_y : M_x → N_y` to the submodules of `M_x` whose quotient is projective of rank `r`. The condition
`F(𝟙) x = π y` says that `y` lies over `x`, and `M.restrict (𝟙 A)` identifies `M_x` with
`M_{π y}`. -/
structure IsUniversalQuotient {M : PointModule F} {π : F' ⟶ F} {N : PointModule F'}
    (q : (pullback π).obj M ⟶ N) (r : ℕ) : Prop where
  /-- The quotient is a vector bundle of rank `r`. -/
  isVectorBundle : N.IsVectorBundle r
  /-- The projection onto the quotient is surjective on values. -/
  surjective {A : PerfAlg.{u} p} (y : F'.obj A) : Function.Surjective (appAt q y)
  /-- Every quotient of rank `r` of a value of `M` is the value of `q` at a unique point. -/
  existsUnique {A : PerfAlg.{u} p} (x : F.obj A) (P : Module.Grassmannian A.obj (M.value x) r) :
    ∃! y : F'.obj A, ∃ h : F.map (𝟙 A) x = π.app A y,
      ∀ m : M.value x, m ∈ P.toSubmodule ↔ appAt q y (M.restrict (𝟙 A) h m) = 0

/-! ### Comparison of kernels

Quotients `q₁` and `q₂` of the pullbacks of `M` along two maps `τ₁ : T₁ ⟶ F` and `τ₂ : T₂ ⟶ F` are
compared at points of `T₁` and `T₂` with the same image in `F`. -/

section KerLE

variable {M : PointModule F} {T₁ T₂ T₃ : PerfAlg.{u} p ⥤ Type u} {τ₁ : T₁ ⟶ F} {τ₂ : T₂ ⟶ F}
  {τ₃ : T₃ ⟶ F} {Q₁ : PointModule T₁} {Q₂ : PointModule T₂} {Q₃ : PointModule T₃}
  {q₁ : (pullback τ₁).obj M ⟶ Q₁} {q₂ : (pullback τ₂).obj M ⟶ Q₂}
  {q₃ : (pullback τ₃).obj M ⟶ Q₃}

variable (q₁ q₂) in
/-- The points `y₁` and `y₂` lie over the same point of `F`, and the kernel of `q₁` at `y₁` is
contained in the kernel of `q₂` at `y₂`. -/
private def KerLE (y₁ : T₁.obj A) (y₂ : T₂.obj A) : Prop :=
  ∃ h : F.map (𝟙 A) (τ₁.app A y₁) = τ₂.app A y₂,
    ∀ m : M.value (τ₁.app A y₁), appAt q₁ y₁ m = 0 → appAt q₂ y₂ (M.restrict (𝟙 A) h m) = 0

private theorem KerLE.refl (y : T₁.obj A) : KerLE q₁ q₁ y y :=
  ⟨by simp, fun m hm ↦ (congrArg _ (M.restrict_id _ _ m)).trans hm⟩

private theorem KerLE.trans {y₁ : T₁.obj A} {y₂ : T₂.obj A} {y₃ : T₃.obj A}
    (h : KerLE q₁ q₂ y₁ y₂) (h' : KerLE q₂ q₃ y₂ y₃) : KerLE q₁ q₃ y₁ y₃ := by
  obtain ⟨h, H⟩ := h
  obtain ⟨h', H'⟩ := h'
  have h₃ : F.map (𝟙 A) (τ₁.app A y₁) = τ₃.app A y₃ := h.trans (by simpa using h')
  exact ⟨h₃, fun m hm ↦ (congrArg (appAt q₃ y₃)
    (M.restrict_restrict_of_comp_eq (Category.id_comp _) h h' h₃ m).symm).trans (H' _ (H m hm))⟩

/-- Containment of kernels is stable under maps of perfect rings, since the first
kernel is spanned by the image of the kernel before base change. -/
private theorem KerLE.map (hM : M.IsCartesian) (hQ : Q₁.IsCartesian) {y₁ : T₁.obj A}
    {y₂ : T₂.obj A} (hq : Function.Surjective (appAt q₁ y₁)) (H : KerLE q₁ q₂ y₁ y₂) (f : A ⟶ B) :
    KerLE q₁ q₂ (T₁.map f y₁) (T₂.map f y₂) := by
  obtain ⟨h, H⟩ := H
  have h₁ : F.map f (τ₁.app A y₁) = τ₁.app B (T₁.map f y₁) := (τ₁.naturality_apply f y₁).symm
  have h₂ : F.map f (τ₂.app A y₂) = τ₂.app B (T₂.map f y₂) := (τ₂.naturality_apply f y₂).symm
  have h' : F.map (𝟙 B) (τ₁.app B (T₁.map f y₁)) = τ₂.app B (T₂.map f y₂) := by
    rw [← h₂, ← h, ← h₁]; simp
  obtain ⟨e, he⟩ := M.exists_linearEquiv_restrict_id h'
  let L : M.value (τ₁.app B (T₁.map f y₁)) →ₗ[B.obj] Q₂.value (T₂.map f y₂) :=
    (appAt q₂ (T₂.map f y₂)).hom ∘ₗ e.toLinearMap
  have hle : LinearMap.ker (appAt q₁ (T₁.map f y₁)).hom ≤ LinearMap.ker L := by
    refine ((hM.pullback τ₁).ker_appAt_eq_span_image hQ q₁ f rfl hq).le.trans
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨m, hm, rfl⟩
    have hr : e (((pullback τ₁).obj M).restrict f rfl m) =
        ((pullback τ₂).obj M).restrict f rfl (M.restrict (𝟙 A) h m) :=
      ((congrArg e (restrict_pullback τ₁ M f rfl m)).trans (he _)).trans
        ((M.restrict_restrict_eq_of_comp_eq (by simp) h₁ h' h h₂ m).trans
          (restrict_pullback τ₂ M f rfl _).symm)
    exact (congrArg (appAt q₂ (T₂.map f y₂)) hr).trans
      ((appAt_restrict q₂ f rfl (M.restrict (𝟙 A) h m)).trans
        ((congrArg (Q₂.restrict f rfl) (H m hm)).trans (map_zero (Q₂.restrict f rfl).hom)))
  exact ⟨h', fun m hm ↦ (congrArg (appAt q₂ (T₂.map f y₂)) (he m)).symm.trans (hle hm)⟩

end KerLE

namespace IsUniversalQuotient

variable {M : PointModule F} {π : F' ⟶ F} {N : PointModule F'} {q : (pullback π).obj M ⟶ N} {r : ℕ}

/-- For a quotient `t` of the pullback of `M` to `T` which is a vector bundle of rank `r`, every
point of `T` corresponds to a unique point of `F'` with the same quotient of the value of `M`. -/
private theorem existsUnique_kerLE (h : IsUniversalQuotient q r) {T : PerfAlg.{u} p ⥤ Type u}
    {τ : T ⟶ F} {Q : PointModule T} (hQ : Q.IsVectorBundle r) (t : (pullback τ).obj M ⟶ Q)
    (y : T.obj A) (ht : Function.Surjective (appAt t y)) :
    ∃! z : F'.obj A, KerLE t q y z ∧ KerLE q t z y := by
  have := hQ.finite y
  have := hQ.projective y
  let P : Module.Grassmannian A.obj (M.value (τ.app A y)) r :=
    .ofSurjective (P := Q.value y) (appAt t y).hom ht (hQ.rank y)
  have hP (m : M.value (τ.app A y)) : m ∈ P.toSubmodule ↔ appAt t y m = 0 :=
    SetLike.ext_iff.mp (Module.Grassmannian.toSubmodule_ofSurjective (appAt t y).hom ht _) m
  refine (existsUnique_congr fun z ↦ ?_).mp (h.existsUnique (τ.app A y) P)
  refine ⟨fun ⟨hz, H⟩ ↦ ?_, fun ⟨⟨hz, H⟩, hz', H'⟩ ↦ ⟨hz, fun m ↦ (hP m).trans ⟨H m, fun hm ↦ ?_⟩⟩⟩
  · have hz' : F.map (𝟙 A) (π.app A z) = τ.app A y := by rw [← hz]; simp
    refine ⟨⟨hz, fun m hm ↦ (H m).mp ((hP m).mpr hm)⟩, hz', fun m hm ↦ (hP _).mp ((H _).mpr ?_)⟩
    exact (congrArg (appAt q z) (M.restrict_id_restrict_id hz' hz m)).trans hm
  · exact (congrArg (appAt t y) (M.restrict_id_restrict_id hz hz' m)).symm.trans (H' _ hm)

/-- A universal quotient of `M` is one of `M'` if `M` and `M'` correspond to each other under an
isomorphism of functors. -/
private theorem of_iso (h : IsUniversalQuotient q r) (e : F ≅ G) {M' : PointModule G}
    (α : (pullback e.hom).obj M' ≅ M) :
    IsUniversalQuotient (M := M') (π := π ≫ e.hom) ((pullback π).map α.hom ≫ q) r where
  isVectorBundle := h.isVectorBundle
  surjective y := (h.surjective y).comp (bijective_appAt_hom α (π.app _ y)).surjective
  existsUnique {A} x P := by
    have he : Function.Bijective (e.hom.app A) :=
      (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
    obtain ⟨x, rfl⟩ := he.surjective x
    let a (x : F.obj A) : M'.value (e.hom.app A x) ≃ₗ[A.obj] M.value x :=
      .ofBijective (appAt α.hom x).hom (bijective_appAt_hom α x)
    let P' : Module.Grassmannian A.obj (M.value x) r := (a x).grassmannianCongr P
    have hP (m : M'.value (e.hom.app A x)) : a x m ∈ P'.toSubmodule ↔ m ∈ P.toSubmodule := by
      rw [LinearEquiv.toSubmodule_grassmannianCongr_apply]
      exact (a x).injective.mem_set_image
    have key {y : F'.obj A} (hy : F.map (𝟙 A) x = π.app A y)
        (hy' : G.map (𝟙 A) (e.hom.app A x) = (π ≫ e.hom).app A y) (m : M'.value (e.hom.app A x)) :
        appAt q y (M.restrict (𝟙 A) hy (a x m)) =
          appAt ((pullback π).map α.hom ≫ q) y (M'.restrict (𝟙 A) hy' m) :=
      congrArg (appAt q y) ((appAt_restrict α.hom (𝟙 A) hy m).symm.trans
        (congrArg (appAt α.hom (π.app A y)) (restrict_pullback e.hom M' (𝟙 A) hy m)))
    refine (existsUnique_congr fun y ↦ ?_).mp (h.existsUnique x P')
    refine ⟨fun ⟨hy, H⟩ ↦ ?_, fun ⟨hy', H⟩ ↦ ?_⟩
    · have hy' : G.map (𝟙 A) (e.hom.app A x) = (π ≫ e.hom).app A y :=
        (e.hom.naturality_apply (𝟙 A) x).symm.trans (congrArg _ hy)
      exact ⟨hy', fun m ↦ (hP m).symm.trans ((H _).trans (key hy hy' m ▸ Iff.rfl))⟩
    · have hy : F.map (𝟙 A) x = π.app A y :=
        he.injective ((e.hom.naturality_apply (𝟙 A) x).trans hy')
      refine ⟨hy, fun m ↦ ?_⟩
      obtain ⟨m, rfl⟩ := (a x).surjective m
      exact (hP m).trans ((H m).trans (key hy hy' m ▸ Iff.rfl))

/-- A quotient `t` of the pullback of `M` to `T` which is a vector bundle of rank `r` is classified
by a map `T ⟶ F'`. -/
private theorem exists_natTrans (h : IsUniversalQuotient q r) (hM : M.IsCartesian)
    {T : PerfAlg.{u} p ⥤ Type u} {τ : T ⟶ F} {Q : PointModule T} (hQ : Q.IsVectorBundle r)
    (t : (pullback τ).obj M ⟶ Q)
    (ht : ∀ ⦃A : PerfAlg.{u} p⦄ (y : T.obj A), Function.Surjective (appAt t y)) :
    ∃ φ : T ⟶ F', ∀ ⦃A : PerfAlg.{u} p⦄ (y : T.obj A),
      KerLE t q y (φ.app A y) ∧ KerLE q t (φ.app A y) y := by
  choose φ hφ using fun (A : PerfAlg.{u} p) (y : T.obj A) ↦
    (h.existsUnique_kerLE hQ t y (ht y)).exists
  refine ⟨{ app A := ↾φ A, naturality A B f := ?_ }, hφ⟩
  ext y
  exact (h.existsUnique_kerLE hQ t _ (ht _)).unique (hφ B (T.map f y))
    ⟨(hφ A y).1.map hM hQ.isCartesian (ht y) f,
      (hφ A y).2.map hM h.isVectorBundle.isCartesian (h.surjective _) f⟩

/-- Two quotients of the same value of `M` with the same kernel are isomorphic. -/
private theorem exists_linearEquiv {G' : PerfAlg.{u} p ⥤ Type u} {π' : G' ⟶ F} {N' : PointModule G'}
    {q' : (pullback π').obj M ⟶ N'} {y : F'.obj A} {z : G'.obj A}
    (hy : Function.Surjective (appAt q y)) (hz : Function.Surjective (appAt q' z))
    (h : KerLE q q' y z ∧ KerLE q' q z y) :
    ∃ (e : N.value y ≃ₗ[A.obj] N'.value z) (h : F.map (𝟙 A) (π.app A y) = π'.app A z),
      ∀ m : M.value (π.app A y), e (appAt q y m) = appAt q' z (M.restrict (𝟙 A) h m) := by
  obtain ⟨⟨h, H⟩, h', H'⟩ := h
  obtain ⟨a, ha⟩ := M.exists_linearEquiv_restrict_id h
  let f : M.value (π.app A y) →ₗ[A.obj] N.value y := (appAt q y).hom
  have hf : Function.Surjective f := hy
  let g : M.value (π.app A y) →ₗ[A.obj] N'.value z := (appAt q' z).hom ∘ₗ a.toLinearMap
  have hg : Function.Surjective g := hz.comp a.surjective
  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext m
    refine ⟨fun hm ↦ (congrArg (appAt q' z) (ha m)).trans (H m hm), fun hm ↦ ?_⟩
    exact (congrArg (appAt q y) (M.restrict_id_restrict_id h h' m)).symm.trans
      (H' _ ((congrArg (appAt q' z) (ha m)).symm.trans hm))
  let e : N.value y ≃ₗ[A.obj] N'.value z := (f.quotKerEquivOfSurjective hf).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ g.quotKerEquivOfSurjective hg
  have he (m : M.value (π.app A y)) : e (f m) = g m := by simp [e]
  exact ⟨e, h, fun m ↦ (he m).trans (congrArg (appAt q' z) (ha m))⟩

/-- Two universal quotients of the same module are isomorphic. -/
private theorem exists_iso_of_eq (hM : M.IsCartesian) (h : IsUniversalQuotient q r)
    {G' : PerfAlg.{u} p ⥤ Type u} {π' : G' ⟶ F} {N' : PointModule G'}
    {q' : (pullback π').obj M ⟶ N'} (h' : IsUniversalQuotient q' r) :
    ∃ e : F' ≅ G', e.hom ≫ π' = π ∧ Nonempty ((pullback e.hom).obj N' ≅ N) := by
  obtain ⟨φ, hφ⟩ := h'.exists_natTrans hM h.isVectorBundle q fun _ ↦ h.surjective
  obtain ⟨ψ, hψ⟩ := h.exists_natTrans hM h'.isVectorBundle q' fun _ ↦ h'.surjective
  refine ⟨⟨φ, ψ, ?_, ?_⟩, ?_, ?_⟩
  · ext A y
    exact (h.existsUnique_kerLE h.isVectorBundle q y (h.surjective y)).unique
      ⟨(hφ y).1.trans (hψ _).1, (hψ _).2.trans (hφ y).2⟩ ⟨.refl y, .refl y⟩
  · ext A y
    exact (h'.existsUnique_kerLE h'.isVectorBundle q' y (h'.surjective y)).unique
      ⟨(hψ y).1.trans (hφ _).1, (hφ _).2.trans (hψ y).2⟩ ⟨.refl y, .refl y⟩
  · ext A y
    exact (hφ y).1.choose.symm.trans (by simp)
  choose e he he' using fun (A : PerfAlg.{u} p) (y : F'.obj A) ↦
    exists_linearEquiv (h.surjective y) (h'.surjective (φ.app A y)) (hφ y)
  refine ⟨(isoMk e fun A B f y z hyz a ↦ ?_).symm⟩
  obtain ⟨m, rfl⟩ := h.surjective y a
  subst hyz
  have h₁ : F.map f (π.app A y) = π.app B (F'.map f y) := (π.naturality_apply f y).symm
  have h₂ : G'.map f (φ.app A y) = φ.app B (F'.map f y) := (φ.naturality_apply f y).symm
  have h₃ : F.map f (π'.app A (φ.app A y)) = π'.app B (φ.app B (F'.map f y)) := by
    rw [← h₂]; exact (π'.naturality_apply f _).symm
  -- Both sides are the image under `q'` of the restriction of `m`.
  have hl : e B (F'.map f y) (N.restrict f rfl (appAt q y m)) =
      appAt q' _ (M.restrict (𝟙 B) (he B (F'.map f y)) (M.restrict f h₁ m)) :=
    (congrArg (e B _) ((appAt_restrict q f rfl m).symm.trans
      (congrArg (appAt q _) (restrict_pullback π M f rfl m)))).trans (he' B _ _)
  have hr : ((pullback φ).obj N').restrict f rfl (e A y (appAt q y m)) =
      appAt q' _ (M.restrict f h₃ (M.restrict (𝟙 A) (he A y) m)) :=
    (congrArg _ (he' A y m)).trans ((restrict_pullback φ N' f rfl _).trans
      ((appAt_restrict q' f h₂ _).symm.trans
        (congrArg (appAt q' _) (restrict_pullback π' M f h₂ _))))
  exact hl.trans ((congrArg (appAt q' _)
    (M.restrict_restrict_eq_of_comp_eq (by simp) h₁ _ _ h₃ m)).trans hr.symm)

/-- **Uniqueness of the universal quotient.** Let `e : F ≅ G` be an isomorphism of functors and `M`,
`M'` modules on `F`, `G` which correspond to each other under `e`, with `M'` Cartesian. Let
`q : π^* M ⟶ N` and `q' : π'^* M' ⟶ N'` be the universal quotients of rank `r`, for `π : F' ⟶ F`
and `π' : G' ⟶ G`. Then there is an isomorphism `F' ≅ G'` over `e` under which `N` and `N'`
correspond to each other. -/
theorem exists_iso (h : IsUniversalQuotient q r) {G' : PerfAlg.{u} p ⥤ Type u} {π' : G' ⟶ G}
    {M' : PointModule G} {N' : PointModule G'} {q' : (pullback π').obj M' ⟶ N'}
    (h' : IsUniversalQuotient q' r) (hM' : M'.IsCartesian) (e : F ≅ G)
    (α : Nonempty ((pullback e.hom).obj M' ≅ M)) :
    ∃ e' : F' ≅ G', e'.hom ≫ π' = π ≫ e.hom ∧ Nonempty ((pullback e'.hom).obj N' ≅ N) :=
  α.elim fun α ↦ (h.of_iso e α).exists_iso_of_eq hM' h'

end IsUniversalQuotient

end TauCeti.PointModule
