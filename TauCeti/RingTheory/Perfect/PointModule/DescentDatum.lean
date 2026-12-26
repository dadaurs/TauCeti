/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.Perfect.PointModule.VCover
import TauCeti.RingTheory.RingHom.VCover.BaseChange

/-!
# Descent data on modules on functors of perfect rings

Let `η : F ⟶ G` be a map of functors from perfect rings in which `p = 0` to types, and let `M` be a
module on `F`. A *descent datum* on `M` relative to `η` (`TauCeti.PointModule.DescentDatum`)
consists of linear maps `M_y → M_{y'}` for all points `y` and `y'` of `F` with the same image in
`G`, which commute with the transition maps of `M` and satisfy the cocycle condition. A module on
`G` pulls back to a module on `F` with such a datum. Conversely, `M` with its descent datum comes
from a module on `G` if this holds locally: it is enough to know, for each point `x ∈ G(A)`, a
vector bundle on the functor represented by `A` and an identification of its pullback with `M` over
a finite v-cover of `A` on which `x` lifts to `F` (`TauCeti.PointModule.DescentDatum.LocalDescent`,
`TauCeti.PointModule.DescentDatum.exists_pullback_iso_of_localDescent`). The local solutions are
constructed from the v-descent of vector bundles on perfect schemes.

The maps of the descent datum and the transition maps of `M` together give transition maps
`M_y → M_z` along `f : A ⟶ B` whenever `G(f)` sends the image of `y` to the image of `z`
(`TauCeti.PointModule.DescentDatum.restrict`), and the axioms say that these are compatible with
composition. The value of the module on `G` at `x ∈ G(A)` is the module of families of elements
`n_y ∈ M_y`, for all maps `A ⟶ B` and all points `y ∈ F(B)` over the image of `x`, which are
compatible with these transition maps. Such families are visibly functorial in `x`. A local solution
over `A` identifies them with the value of a vector bundle on the functor represented by `A`,
because the elements of `M` and of this vector bundle satisfy v-descent. So the families form a
finite projective module, and the transition maps between them are base changes.

## Main declarations

* `TauCeti.PointModule.DescentDatum η M`: descent data on `M` relative to `η`.
* `TauCeti.PointModule.DescentDatum.restrict`: the transition maps of a module with descent datum.
* `TauCeti.PointModule.DescentDatum.LocalDescent`: solutions of the descent problem over a point
  of `G`.
* `TauCeti.PointModule.DescentDatum.exists_pullback_iso_of_localDescent`: if the descent problem has
  solutions over all points of `G`, then it has a solution.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (v-descent for vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory Opposite TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} {A B C : PerfAlg.{u} p}

/-! ### Descent data -/

/-- A *descent datum* on a module `M` on `F`, relative to a map of functors `η : F ⟶ G`: linear maps
`M_y → M_{y'}` for all points `y` and `y'` of `F` with the same image in `G`, which commute with the
transition maps of `M` and satisfy the cocycle condition. -/
@[ext]
structure DescentDatum (η : F ⟶ G) (M : PointModule F) where
  /-- The map `M_y → M_{y'}` for two points `y` and `y'` with the same image in `G`. -/
  hom {A : PerfAlg.{u} p} (y y' : F.obj A) (h : η.app A y = η.app A y') : M.value y ⟶ M.value y'
  /-- The maps commute with the transition maps of `M`. -/
  restrict_hom {A B : PerfAlg.{u} p} (f : A ⟶ B) (y y' : F.obj A) (h : η.app A y = η.app A y')
    (h' : η.app B (F.map f y) = η.app B (F.map f y')) (m : M.value y) :
    M.restrict f rfl (hom y y' h m) = hom (F.map f y) (F.map f y') h' (M.restrict f rfl m)
  /-- The map from `M_y` to itself is the identity. -/
  hom_self {A : PerfAlg.{u} p} (y : F.obj A) (m : M.value y) : hom y y rfl m = m
  /-- The cocycle condition. -/
  hom_hom {A : PerfAlg.{u} p} (y₁ y₂ y₃ : F.obj A) (h : η.app A y₁ = η.app A y₂)
    (h' : η.app A y₂ = η.app A y₃) (m : M.value y₁) :
    hom y₂ y₃ h' (hom y₁ y₂ h m) = hom y₁ y₃ (h.trans h') m

namespace DescentDatum

attribute [simp] hom_self hom_hom

variable {η : F ⟶ G} {M : PointModule F} (D : DescentDatum η M)

/-- The transition maps of a module with descent datum. For `f : A ⟶ B` and points `y ∈ F(A)` and
`z ∈ F(B)`, such that `G(f)` sends the image of `y` in `G` to the image of `z`, this is the map
`M_y → M_z`, semilinear over `f`, composed of the transition map `M_y → M_{F(f) y}` of `M` and the
map `M_{F(f) y} → M_z` of the descent datum. -/
noncomputable def restrict (f : A ⟶ B) {y : F.obj A} {z : F.obj B}
    (h : G.map f (η.app A y) = η.app B z) : M.value y →ₛₗ[f.hom.hom] M.value z where
  toFun m := D.hom (F.map f y) z ((η.naturality_apply f y).trans h) (M.restrict f rfl m)
  map_add' m m' := (congrArg _ (map_add (M.restrict f rfl).hom m m')).trans (map_add _ _ _)
  map_smul' a m := (congrArg _ (M.restrict_smul f rfl a m)).trans (map_smul (D.hom _ _ _).hom _ _)

/-- The transition maps of a descent datum can be computed at any point `v` with `F(f) y = v`. -/
theorem restrict_eq_hom_restrict (f : A ⟶ B) {y : F.obj A} {v z : F.obj B}
    (hv : F.map f y = v) (h : G.map f (η.app A y) = η.app B z) (h' : η.app B v = η.app B z)
    (m : M.value y) : D.restrict f h m = D.hom v z h' (M.restrict f hv m) := by
  subst hv
  rfl

/-- The maps of a descent datum commute with the transition maps of the module, for any names of the
points of `F(B)` involved. -/
theorem hom_restrict (f : A ⟶ B) {y y' : F.obj A} {z z' : F.obj B} (hz : F.map f y = z)
    (hz' : F.map f y' = z') (h : η.app A y = η.app A y') (h' : η.app B z = η.app B z')
    (m : M.value y) : D.hom z z' h' (M.restrict f hz m) = M.restrict f hz' (D.hom y y' h m) := by
  subst hz hz'
  exact (D.restrict_hom f y y' h h' m).symm

/-- Along maps of points of `F`, the transition maps of a descent datum are those of the module. -/
theorem restrict_eq_restrict (f : A ⟶ B) {y : F.obj A} {z : F.obj B} (h : F.map f y = z)
    (h' : G.map f (η.app A y) = η.app B z) (m : M.value y) :
    D.restrict f h' m = M.restrict f h m :=
  (D.restrict_eq_hom_restrict f h h' rfl m).trans (D.hom_self _ _)

/-- The transition maps of a descent datum along the identity are its maps `M_y ⟶ M_z`. -/
theorem restrict_id_eq_hom {y z : F.obj A} (h : η.app A y = η.app A z)
    (h' : G.map (𝟙 A) (η.app A y) = η.app A z) (m : M.value y) :
    D.restrict (𝟙 A) h' m = D.hom y z h m :=
  (D.restrict_eq_hom_restrict (𝟙 A) (by simp) h' h m).trans (congrArg _ (M.restrict_id y _ m))

/-- The transition maps of a descent datum are compatible with composition. -/
theorem restrict_restrict {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ C} (e : f ≫ g = f') {y : F.obj A}
    {z : F.obj B} {w : F.obj C} (h : G.map f (η.app A y) = η.app B z)
    (h' : G.map g (η.app B z) = η.app C w) (h'' : G.map f' (η.app A y) = η.app C w)
    (m : M.value y) : D.restrict g h' (D.restrict f h m) = D.restrict f' h'' m := by
  have h₁ : η.app C (F.map g (F.map f y)) = η.app C (F.map g z) := by
    rw [η.naturality_apply, η.naturality_apply, η.naturality_apply, h]
  have h₂ : η.app C (F.map g z) = η.app C w := (η.naturality_apply g z).trans h'
  refine (congrArg (D.hom _ _ h₂) (D.restrict_hom g _ z _ h₁ (M.restrict f rfl m))).trans ?_
  refine (D.hom_hom _ _ _ h₁ h₂ _).trans ?_
  refine Eq.trans ?_ (D.restrict_eq_hom_restrict f' (v := F.map g (F.map f y)) (by simp [← e]) h''
    (h₁.trans h₂) m).symm
  exact congrArg _ (M.restrict_restrict_of_comp_eq e rfl rfl _ m)

/-! ### Compatible families of elements

The value at `x ∈ G(A)` of the module on `G` that is to be constructed is the module of compatible
families of elements of `M`, at all points of `F` over the images of `x`. -/

/-- A point of `F` over the point `x ∈ G(A)`: a map `A ⟶ B` and a point of `F(B)` over the image of
`x` in `G(B)`. -/
private structure PointOver (η : F ⟶ G) (x : G.obj A) where
  /-- The ring over which the point is defined. -/
  ring : PerfAlg.{u} p
  /-- The map from `A`. -/
  map : A ⟶ ring
  /-- The point of `F`. -/
  point : F.obj ring
  /-- The point of `F` lies over the image of `x`. -/
  map_eq : G.map map x = η.app ring point

/-- A map between the rings of two points over `x` relates their images in `G`. -/
private theorem PointOver.map_app_eq {x : G.obj A} (i j : PointOver η x) (c : i.ring ⟶ j.ring)
    (h : i.map ≫ c = j.map) : G.map c (η.app _ i.point) = η.app _ j.point := by
  rw [← i.map_eq, ← j.map_eq, ← h, G.map_comp_apply]

/-- The families of elements of the values of `M` at all points over `x`, which are compatible with
the transition maps of the descent datum. -/
private noncomputable def families (x : G.obj A) : Submodule A.obj
    (∀ i : PointOver η x, (ModuleCat.restrictScalars i.map.hom.hom).obj (M.value i.point)) where
  carrier := {n | ∀ (i j : PointOver η x) (c : i.ring ⟶ j.ring) (h : i.map ≫ c = j.map),
    D.restrict c (i.map_app_eq j c h) (n i) = n j}
  add_mem' {n n'} hn hn' i j c h :=
    (map_add (D.restrict c (i.map_app_eq j c h)) _ _).trans
      (congrArg₂ (· + ·) (hn i j c h) (hn' i j c h))
  zero_mem' i j c h := map_zero (D.restrict c (i.map_app_eq j c h))
  smul_mem' a n hn i j c h := by
    refine (map_smulₛₗ (D.restrict c (i.map_app_eq j c h)) (i.map.hom.hom a) (n i)).trans ?_
    refine (congrArg (_ • ·) (hn i j c h)).trans ?_
    exact congrArg (· • (n j : M.value j.point)) congr($(h).hom.hom a)

/-- The member of a compatible family at a point over `x`, as an element of the value of `M`. -/
private noncomputable def value {x : G.obj A} (n : D.families x) (i : PointOver η x) :
    M.value i.point :=
  n.val i

/-- The members of a compatible family are compatible. -/
private theorem restrict_value {x : G.obj A} (n : D.families x) (i j : PointOver η x)
    (c : i.ring ⟶ j.ring) (h : i.map ≫ c = j.map) :
    D.restrict c (i.map_app_eq j c h) (D.value n i) = D.value n j :=
  n.property i j c h

/-- The compatible families are functorial in `x`: a point over the image `x'` of `x` is a point
over `x`. -/
private noncomputable def familiesMap (f : A ⟶ B) {x : G.obj A} {x' : G.obj B}
    (h : G.map f x = x') : D.families x →ₛₗ[f.hom.hom] D.families x' where
  toFun n := ⟨fun i ↦ D.value n ⟨i.ring, f ≫ i.map, i.point, by simpa [h] using i.map_eq⟩,
    fun i j c hc ↦ D.restrict_value n ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ c (by simp [hc])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The members of the image of a compatible family are members of this family. -/
private theorem value_familiesMap (f : A ⟶ B) {x : G.obj A} {x' : G.obj B} (h : G.map f x = x')
    (n : D.families x) (i : PointOver η x') : D.value (D.familiesMap f h n) i =
      D.value n ⟨i.ring, f ≫ i.map, i.point, by simpa [h] using i.map_eq⟩ :=
  rfl

/-- Compatible families with the same members are equal. -/
private theorem families_ext {x : G.obj A} {n n' : D.families x}
    (h : ∀ i : PointOver η x, D.value n i = D.value n' i) : n = n' :=
  Subtype.ext (funext h)

/-! ### Local solutions -/

/-- A solution of the descent problem over a point `x ∈ G(A)`. It consists of a finite family of
maps `A ⟶ B k` which is jointly a v-cover, of points `y k ∈ F(B k)` over the images of `x`, of a
vector bundle `N` on the functor represented by `A`, and of identifications of the pullback of `N`
to the functor represented by `B k` with the pullback of `M` along the point `y k`. These have to be
compatible with the descent datum of `M`. -/
structure LocalDescent (x : G.obj A) (r : ℕ) where
  /-- The index set of the family. -/
  ι : Type
  /-- The family is finite. -/
  [finite : Finite ι]
  /-- The rings `B k` of the family. -/
  ring : ι → PerfAlg.{u} p
  /-- The maps `A ⟶ B k` of the family. -/
  map (k : ι) : A ⟶ ring k
  /-- The family is jointly a v-cover. -/
  isVCover : (RingHom.pi fun k ↦ (map k).hom.hom).IsVCover
  /-- The points `y k ∈ F(B k)`. -/
  point (k : ι) : F.obj (ring k)
  /-- The points `y k` lie over the images of `x`. -/
  map_eq (k : ι) : G.map (map k) x = η.app _ (point k)
  /-- The module `N` on the functor represented by `A`. -/
  module : PointModule (coyoneda.obj (op A))
  /-- The module `N` is a vector bundle of rank `r`. -/
  isVectorBundle : module.IsVectorBundle r
  /-- The identification of the value of `N` at a composite `q : A ⟶ B k ⟶ C` with the value of `M`
  at the image of the point `y k` in `F(C)`. -/
  equiv (k : ι) {C : PerfAlg.{u} p} (b : ring k ⟶ C) (q : A ⟶ C) (h : map k ≫ b = q) :
    module.value (A := C) q ≃ₗ[C.obj] M.value (F.map b (point k))
  /-- The identifications are compatible with the transition maps of `N` and with those of the
  descent datum of `M`. -/
  equiv_restrict {k l : ι} {B C : PerfAlg.{u} p} {b : ring k ⟶ B} {b' : ring l ⟶ C} {q : A ⟶ B}
    {q' : A ⟶ C} (h : map k ≫ b = q) (h' : map l ≫ b' = q') (c : B ⟶ C) (hc : q ≫ c = q')
    (hG : G.map c (η.app B (F.map b (point k))) = η.app C (F.map b' (point l)))
    (m : module.value (A := B) q) :
    equiv l b' q' h' (module.restrict (x := q) (y := q') c hc m) =
      D.restrict c hG (equiv k b q h m)

/-- The base change of a finite v-covering family `A ⟶ R k` of perfect rings along `g : A ⟶ B`. -/
private theorem exists_isPushout_isVCover [Fact p.Prime] {ι : Type} [Finite ι]
    {R : ι → PerfAlg.{u} p} (f : ∀ k, A ⟶ R k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) (g : A ⟶ B) :
    ∃ (S : ι → PerfAlg.{u} p) (d : ∀ k, B ⟶ S k) (c : ∀ k, R k ⟶ S k),
      (RingHom.pi fun k ↦ (d k).hom.hom).IsVCover ∧ ∀ k, IsPushout (f k) g (c k) (d k) := by
  let := g.hom.hom.toAlgebra
  let (k : ι) : Algebra A.obj (R k).obj := (f k).hom.hom.toAlgebra
  exact ⟨fun k ↦ ⟨.of (B.obj ⊗[A.obj] (R k).obj),
      A.property.tensorProduct B.property (R k).property⟩,
    fun k ↦ ObjectProperty.homMk (CommRingCat.ofHom (algebraMap B.obj (B.obj ⊗[A.obj] (R k).obj))),
    fun k ↦ ObjectProperty.homMk (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (R k).obj →ₐ[A.obj] B.obj ⊗[A.obj] _).toRingHom),
    RingHom.IsVCover.pi_algebraMap_tensorProduct hf, fun k ↦ .flip (.of_map_of_faithful
      (ObjectProperty.ι _) (CommRingCat.isPushout_tensorProduct A.obj B.obj (R k).obj))⟩

/-- **Descent of elements.** Let `d k : B ⟶ S k` be a finite family which is jointly a v-cover, let
`y ∈ F(B)`, and let `z k ∈ F(S k)` be points with the same image in `G` as `y`. Elements of the
values `M_{z k}` come from a unique element of `M_y` through the transition maps of the descent
datum, if any two of them agree at some point of `F` over every ring which receives `S k` and `S l`
over `B`. -/
private theorem existsUnique_restrict_eq [Fact p.Prime] (hM : M.IsCartesian) {y : F.obj B}
    [Module.Flat B.obj (M.value y)] {κ : Type} [Finite κ] {S : κ → PerfAlg.{u} p}
    (d : ∀ k, B ⟶ S k) (hd : (RingHom.pi fun k ↦ (d k).hom.hom).IsVCover) {z : ∀ k, F.obj (S k)}
    (hz : ∀ k, G.map (d k) (η.app B y) = η.app _ (z k)) (s : ∀ k, M.value (z k))
    (hs : ∀ (k l : κ) (C : PerfAlg.{u} p) (g₁ : S k ⟶ C) (g₂ : S l ⟶ C), d k ≫ g₁ = d l ≫ g₂ →
      ∃ (w : F.obj C) (h₁ : G.map g₁ (η.app _ (z k)) = η.app C w)
        (h₂ : G.map g₂ (η.app _ (z l)) = η.app C w),
          D.restrict g₁ h₁ (s k) = D.restrict g₂ h₂ (s l)) :
    ∃! m : M.value y, ∀ k, D.restrict (d k) (hz k) m = s k := by
  -- Move the elements `s k` to the images of the point `y`.
  have hy (k : κ) : η.app _ (F.map (d k) y) = η.app _ (z k) := (η.naturality_apply _ _).trans (hz k)
  refine (existsUnique_congr fun m ↦ forall_congr' fun k ↦ ?_).mp
    (hM.existsUnique_restrict_eq y d hd (fun k ↦ D.hom _ _ (hy k).symm (s k))
      fun k l C g₁ g₂ h ↦ ?_)
  · rw [D.restrict_eq_hom_restrict (d k) rfl (hz k) (hy k) m]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (congrArg _ h).trans ((D.hom_hom _ _ _ _ _ _).trans (D.hom_self _ _))
    · exact ((congrArg _ h).symm.trans ((D.hom_hom _ _ _ _ _ _).trans (D.hom_self _ _))).symm
  · obtain ⟨w, h₁, h₂, e⟩ := hs k l C g₁ g₂ h
    have hw : η.app C w = η.app C (F.map (d k ≫ g₁) y) := by
      rw [← h₁, ← hz, η.naturality_apply, G.map_comp_apply]
    have H (l : κ) (g : S l ⟶ C) (hg : F.map g (F.map (d l) y) = F.map (d k ≫ g₁) y)
        (h : G.map g (η.app _ (z l)) = η.app C w) :
        M.restrict g hg (D.hom _ _ (hy l).symm (s l)) =
          D.hom w (F.map (d k ≫ g₁) y) hw (D.restrict g h (s l)) := by
      have hv : η.app C (F.map g (z l)) = η.app C w := (η.naturality_apply _ _).trans h
      refine (D.hom_restrict g rfl hg (hy l).symm (hv.trans hw) (s l)).symm.trans ?_
      exact (D.hom_hom _ _ _ hv hw _).symm.trans
        (congrArg _ (D.restrict_eq_hom_restrict g rfl h hv (s l)).symm)
    exact (H k g₁ (by simp) h₁).trans ((congrArg _ e).trans (H l g₂ (by simp [h]) h₂).symm)

namespace LocalDescent

attribute [instance] LocalDescent.finite

variable {D} {x : G.obj A} {r : ℕ} (L : D.LocalDescent x r)

/-- The points `y k` of a local solution give points over the images `x'` of `x`. -/
private theorem map_eq_of_comp_eq (f : A ⟶ B) {x' : G.obj B} (hx : G.map f x = x') {k : L.ι}
    {b : L.ring k ⟶ C} {g : B ⟶ C} (h : L.map k ≫ b = f ≫ g) :
    G.map g x' = η.app C (F.map b (L.point k)) := by
  rw [η.naturality_apply, ← L.map_eq, ← G.map_comp_apply, h, ← hx, G.map_comp_apply]

/-- The images of an element of the vector bundle of a local solution, in the values of `M` at the
images of the points `y k`, are compatible with the transition maps of the descent datum. -/
private theorem restrict_equiv_restrict {f : A ⟶ B} (m : L.module.value (A := B) f) {k l : L.ι}
    {C C' : PerfAlg.{u} p} {b : L.ring k ⟶ C} {b' : L.ring l ⟶ C'} {a : B ⟶ C} {a' : B ⟶ C'}
    (h : L.map k ≫ b = f ≫ a) (h' : L.map l ≫ b' = f ≫ a') (c : C ⟶ C') (hc : a ≫ c = a')
    (hG : G.map c (η.app C (F.map b (L.point k))) = η.app C' (F.map b' (L.point l))) :
    D.restrict c hG (L.equiv k b (f ≫ a) h (L.module.restrict (x := f) (y := f ≫ a) a rfl m)) =
      L.equiv l b' (f ≫ a') h' (L.module.restrict (x := f) (y := f ≫ a') a' rfl m) := by
  refine (L.equiv_restrict h h' c (by simp [hc]) hG _).symm.trans (congrArg _ ?_)
  exact L.module.restrict_restrict_of_comp_eq hc (x := f) (y := f ≫ a) (z := f ≫ a') rfl _ rfl m

/-- An element `m` of the vector bundle of a local solution at `f : A ⟶ B` corresponds to a
compatible family over the image `x'` of `x`, if they have the same values at the images of the
points `y k`. -/
private def Corresponds (f : A ⟶ B) {x' : G.obj B} (hx : G.map f x = x')
    (m : L.module.value (A := B) f) (n : D.families x') : Prop :=
  ∀ (k : L.ι) (C : PerfAlg.{u} p) (b : L.ring k ⟶ C) (g : B ⟶ C) (h : L.map k ≫ b = f ≫ g),
    L.equiv k b (f ≫ g) h (L.module.restrict (x := f) (y := f ≫ g) g rfl m) =
      D.value n ⟨C, g, F.map b (L.point k), L.map_eq_of_comp_eq f hx h⟩

variable {L} in
/-- A point over `x'` has the same images in `G` as the points `y k`. -/
private theorem map_app_point (f : A ⟶ B) {x' : G.obj B} (hx : G.map f x = x') (i : PointOver η x')
    {k : L.ι} {b : L.ring k ⟶ C} {g : i.ring ⟶ C} {a : B ⟶ C} (hg : i.map ≫ g = a)
    (h : L.map k ≫ b = f ≫ a) : G.map g (η.app _ i.point) = η.app C (F.map b (L.point k)) := by
  rw [← i.map_eq, ← L.map_eq_of_comp_eq f hx h, ← hg, G.map_comp_apply]

/-- An element `z` of `M` at a point over `x'` is the value of the element `m` of the vector bundle
of a local solution, if they agree at the images of the points `y k`. -/
private def IsValue (f : A ⟶ B) {x' : G.obj B} (hx : G.map f x = x')
    (m : L.module.value (A := B) f) (i : PointOver η x') (z : M.value i.point) : Prop :=
  ∀ (k : L.ι) (C : PerfAlg.{u} p) (b : L.ring k ⟶ C) (g : i.ring ⟶ C) (a : B ⟶ C)
    (hg : i.map ≫ g = a) (h : L.map k ≫ b = f ≫ a),
    D.restrict g (map_app_point f hx i hg h) z =
      L.equiv k b (f ≫ a) h (L.module.restrict (x := f) (y := f ≫ a) a rfl m)

variable [Fact p.Prime] {L}

/-- A compatible family corresponds to a unique element of the vector bundle of a local solution, by
descent of the elements of this vector bundle. -/
private theorem existsUnique_corresponds_left (f : A ⟶ B) {x' : G.obj B} (hx : G.map f x = x')
    (n : D.families x') : ∃! m, L.Corresponds f hx m n := by
  obtain ⟨S, d, c, hd, hS⟩ := exists_isPushout_isVCover L.map L.isVCover f
  let s (k : L.ι) : PointOver η x' :=
    ⟨S k, d k, F.map (c k) (L.point k), L.map_eq_of_comp_eq f hx (hS k).w⟩
  have := L.isVectorBundle.projective (A := B) f
  refine (existsUnique_congr fun m ↦ ⟨fun hm k C b g h ↦ ?_, fun hm k ↦ ?_⟩).mp
    (L.isVectorBundle.isCartesian.existsUnique_restrict_eq (A := B) f d hd
      (fun k ↦ (L.equiv k (c k) (f ≫ d k) (hS k).w).symm (D.value n (s k))) fun k l C g₁ g₂ h ↦ ?_)
  · -- The point over `C` factors through the member `S k` of the family.
    have ht := (hS k).inr_desc b g h
    let t : PointOver η x' := ⟨C, g, F.map b (L.point k), L.map_eq_of_comp_eq f hx h⟩
    refine (L.restrict_equiv_restrict m (hS k).w h _ ht ((s k).map_app_eq t _ ht)).symm.trans ?_
    exact (congrArg _ ((LinearEquiv.eq_symm_apply _).mp (hm k))).trans
      (D.restrict_value n (s k) t _ ht)
  · exact (LinearEquiv.eq_symm_apply _).mpr (hm k (S k) (c k) (d k) (hS k).w)
  · have h₁ : L.map k ≫ c k ≫ g₁ = f ≫ d k ≫ g₁ := by rw [(hS k).w_assoc]
    refine (L.equiv k (c k ≫ g₁) (f ≫ d k ≫ g₁) h₁).injective ?_
    let t : PointOver η x' :=
      ⟨C, d k ≫ g₁, F.map (c k ≫ g₁) (L.point k), L.map_eq_of_comp_eq f hx h₁⟩
    refine (L.equiv_restrict (hS k).w h₁ g₁ (by simp) ((s k).map_app_eq t g₁ rfl) _).trans
      (Eq.trans ?_ (L.equiv_restrict (hS l).w h₁ g₂ (by simp [h])
        ((s l).map_app_eq t g₂ h.symm) _).symm)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (D.restrict_value n (s k) t g₁ rfl).trans (D.restrict_value n (s l) t g₂ h.symm).symm

/-- An element of the vector bundle of a local solution has a unique value at every point over
`x'`, by descent of the elements of `M`. -/
private theorem existsUnique_isValue (hM : M.IsVectorBundle r) (f : A ⟶ B) {x' : G.obj B}
    (hx : G.map f x = x') (m : L.module.value (A := B) f) (i : PointOver η x') :
    ∃! z, L.IsValue f hx m i z := by
  obtain ⟨S, d, c, hd, hS⟩ := exists_isPushout_isVCover L.map L.isVCover (f ≫ i.map)
  have := hM.projective i.point
  have h₀ (k : L.ι) : L.map k ≫ c k = f ≫ i.map ≫ d k := by simp [(hS k).w]
  refine (existsUnique_congr fun z ↦ ⟨fun hz k C b g a hg h ↦ ?_, fun hz k ↦ ?_⟩).mp
    (D.existsUnique_restrict_eq hM.isCartesian d hd (fun k ↦ map_app_point f hx i rfl (h₀ k))
      (fun k ↦ L.equiv k (c k) (f ≫ i.map ≫ d k) (h₀ k)
        (L.module.restrict (x := f) (i.map ≫ d k) rfl m)) fun k l C g₁ g₂ h ↦ ?_)
  · -- The ring `C` receives the member `S k` of the family.
    subst hg
    have hw : L.map k ≫ b = (f ≫ i.map) ≫ g := by simpa using h
    have ht := (hS k).inr_desc b g hw
    have h₁ : G.map ((hS k).desc b g hw) (η.app _ (F.map (c k) (L.point k))) =
        η.app C (F.map b (L.point k)) := by
      rw [η.naturality_apply, η.naturality_apply, ← G.map_comp_apply, (hS k).inl_desc b g hw]
    refine (D.restrict_restrict ht (map_app_point f hx i rfl (h₀ k)) h₁ _ z).symm.trans ?_
    exact (congrArg _ (hz k)).trans (L.restrict_equiv_restrict m _ h _ (by simp [ht]) h₁)
  · exact hz k (S k) (c k) (d k) _ rfl (h₀ k)
  · have h₁ : L.map k ≫ c k ≫ g₁ = f ≫ i.map ≫ d k ≫ g₁ := by rw [reassoc_of% h₀ k]
    have H (l : L.ι) (g : S l ⟶ C) (h : d l ≫ g = d k ≫ g₁) :
        G.map g (η.app _ (F.map (c l) (L.point l))) = η.app C (F.map (c k ≫ g₁) (L.point k)) := by
      rw [← map_app_point f hx i rfl h₁, ← map_app_point f hx i rfl (h₀ l), ← h, G.map_comp_apply]
    exact ⟨_, H k g₁ rfl, H l g₂ h.symm, (L.restrict_equiv_restrict m _ h₁ g₁ (by simp) _).trans
      (L.restrict_equiv_restrict m _ h₁ g₂ (by simp [h]) _).symm⟩

/-- An element of the vector bundle of a local solution corresponds to a unique compatible family,
the family of its values. -/
private theorem existsUnique_corresponds_right (hM : M.IsVectorBundle r) (f : A ⟶ B)
    {x' : G.obj B} (hx : G.map f x = x') (m : L.module.value (A := B) f) :
    ∃! n, L.Corresponds f hx m n := by
  choose v hv hv' using existsUnique_isValue hM f hx m
  refine ⟨⟨v, fun i j c hc ↦ hv' _ _ fun k C b g a hg h ↦ ?_⟩, fun k C b g h ↦ ?_,
    fun n hn ↦ families_ext _ fun i ↦ hv' i _ fun k C b g a hg h ↦ ?_⟩
  · have e : i.map ≫ c ≫ g = a := by rw [reassoc_of% hc, hg]
    exact (D.restrict_restrict rfl _ _ (map_app_point f hx i e h) _).trans
      (hv i k C b (c ≫ g) a e h)
  · let i : PointOver η x' := ⟨C, g, F.map b (L.point k), L.map_eq_of_comp_eq f hx h⟩
    refine (hv i k C b (𝟙 C) g (Category.comp_id g) h).symm.trans ?_
    exact (D.restrict_id_eq_hom rfl _ (v i)).trans (D.hom_self _ _)
  · exact (D.restrict_value n i ⟨C, a, _, L.map_eq_of_comp_eq f hx h⟩ g hg).trans
      (hn k C b a h).symm

variable (L) in
/-- The module of compatible families over an image `x'` of `x` is the value of the vector bundle of
a local solution over `x`. -/
private theorem exists_linearEquiv (hM : M.IsVectorBundle r) (f : A ⟶ B) {x' : G.obj B}
    (hx : G.map f x = x') :
    ∃ e : D.families x' ≃ₗ[B.obj] L.module.value (A := B) f, ∀ n, L.Corresponds f hx (e n) n := by
  choose l hl hl' using L.existsUnique_corresponds_left f hx
  refine ⟨.ofBijective { toFun := l, map_add' := fun n n' ↦ ?_, map_smul' := fun a n ↦ ?_ }
    ⟨fun n n' h ↦ ?_, fun m ↦ ?_⟩, hl⟩
  · refine (hl' _ _ fun k C b g h ↦ ?_).symm
    refine (congrArg _ (map_add (L.module.restrict (x := f) g rfl).hom _ _)).trans
      ((map_add _ _ _).trans ?_)
    exact congrArg₂ (· + ·) (hl n k C b g h) (hl n' k C b g h)
  · refine (hl' _ _ fun k C b g h ↦ ?_).symm
    refine (congrArg _ (L.module.restrict_smul (x := f) g rfl a (l n))).trans
      ((map_smul _ _ _).trans ?_)
    exact congrArg (g.hom.hom a • ·) (hl n k C b g h)
  · have h' : l n = l n' := h
    exact (existsUnique_corresponds_right hM f hx (l n)).unique (hl n) (h' ▸ hl n')
  · obtain ⟨n, hn, -⟩ := existsUnique_corresponds_right hM f hx m
    exact ⟨n, (hl' n m hn).symm⟩

variable (L) in
/-- The identification of `exists_linearEquiv`. -/
private noncomputable def familiesEquiv (hM : M.IsVectorBundle r) (f : A ⟶ B) {x' : G.obj B}
    (hx : G.map f x = x') : D.families x' ≃ₗ[B.obj] L.module.value (A := B) f :=
  (L.exists_linearEquiv hM f hx).choose

/-- A compatible family corresponds to its image under `familiesEquiv`. -/
private theorem corresponds_familiesEquiv (hM : M.IsVectorBundle r) (f : A ⟶ B) {x' : G.obj B}
    (hx : G.map f x = x') (n : D.families x') :
    L.Corresponds f hx (L.familiesEquiv hM f hx n) n :=
  (L.exists_linearEquiv hM f hx).choose_spec n

/-- The identification `familiesEquiv` commutes with the transition maps. -/
private theorem familiesEquiv_familiesMap (hM : M.IsVectorBundle r) {f : A ⟶ B} {g : B ⟶ C}
    {f' : A ⟶ C} (e : f ≫ g = f') {x' : G.obj B} {x'' : G.obj C} (hx : G.map f x = x')
    (hx' : G.map g x' = x'') (hx'' : G.map f' x = x'') (n : D.families x') :
    L.familiesEquiv hM f' hx'' (D.familiesMap g hx' n) =
      L.module.restrict (x := f) (y := f') g e (L.familiesEquiv hM f hx n) := by
  subst e
  refine (existsUnique_corresponds_left (f ≫ g) hx'' _).unique (corresponds_familiesEquiv hM _ _ _)
    fun k C b a h ↦ ?_
  refine (congrArg _ ?_).trans
    (corresponds_familiesEquiv hM f hx n k C b (g ≫ a) (by simpa using h))
  exact L.module.restrict_restrict_of_comp_eq rfl (x := f) (y := f ≫ g) (z := (f ≫ g) ≫ a) rfl rfl
    _ _

end LocalDescent

/-! ### Gluing of local solutions -/

/-- The map of compatible families along the identity is the identity. -/
private theorem familiesMap_id {x : G.obj A} (h : G.map (𝟙 A) x = x) (n : D.families x) :
    D.familiesMap (𝟙 A) h n = n :=
  families_ext _ fun i ↦ by
    rw [value_familiesMap]
    congr 1

/-- The maps of compatible families are compatible with composition. -/
private theorem familiesMap_familiesMap {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ C} (e : f ≫ g = f')
    {x : G.obj A} {x' : G.obj B} {x'' : G.obj C}
    (h : G.map f x = x') (h' : G.map g x' = x'') (h'' : G.map f' x = x'') (n : D.families x) :
    D.familiesMap g h' (D.familiesMap f h n) = D.familiesMap f' h'' n := by
  subst e
  refine families_ext _ fun i ↦ ?_
  rw [value_familiesMap, value_familiesMap, value_familiesMap]
  congr 1

section Glue

variable [Fact p.Prime] {D} {r : ℕ} (hM : M.IsVectorBundle r)
  (L : ∀ (A : PerfAlg.{u} p) (x : G.obj A), D.LocalDescent x r)

/-- The compatible families over `x` are the value, at the identity of `A`, of the vector bundle of
the local solution over `x`. -/
private noncomputable def gluedEquiv (x : G.obj A) :
    D.families x ≃ₗ[A.obj] (L A x).module.value (A := A) (𝟙 A) :=
  (L A x).familiesEquiv hM (𝟙 A) (by simp)

/-- The maps of compatible families, as maps between the values of the vector bundles of the local
solutions. -/
private noncomputable def gluedMap (f : A ⟶ B) {x : G.obj A} {x' : G.obj B} (h : G.map f x = x') :
    (L A x).module.value (A := A) (𝟙 A) →ₛₗ[f.hom.hom] (L B x').module.value (A := B) (𝟙 B) :=
  (gluedEquiv hM L x').toLinearMap.comp
    ((D.familiesMap f h).comp (gluedEquiv hM L x).symm.toLinearMap)

/-- The map `gluedMap` is given by the map of compatible families. -/
private theorem gluedMap_gluedEquiv (f : A ⟶ B) {x : G.obj A} {x' : G.obj B} (h : G.map f x = x')
    (n : D.families x) :
    gluedMap hM L f h (gluedEquiv hM L x n) = gluedEquiv hM L x' (D.familiesMap f h n) :=
  congrArg (fun n ↦ gluedEquiv hM L x' (D.familiesMap f h n)) (LinearEquiv.symm_apply_apply _ n)

/-- The module on `G` glued from local solutions. Its value at `x` is that of the vector bundle of
the local solution over `x`, that is, the module of compatible families over `x`. -/
private noncomputable def glued : PointModule G where
  obj X := (L _ X.unop.unop.val).module.value (A := X.unop.unop.obj) (𝟙 X.unop.unop.obj)
  map {X Y} g := ModuleCat.semilinearMapAddEquiv _ _ _
    (gluedMap hM L g.unop.unop.hom g.unop.unop.map_val)
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    obtain ⟨n, rfl⟩ := (gluedEquiv hM L _).surjective m
    exact (gluedMap_gluedEquiv hM L _ _ n).trans (congrArg _ (D.familiesMap_id _ n))
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    obtain ⟨n, rfl⟩ := (gluedEquiv hM L _).surjective m
    refine (gluedMap_gluedEquiv hM L _ _ n).trans ?_
    refine Eq.trans ?_ (congrArg (gluedMap hM L _ _) (gluedMap_gluedEquiv hM L _ _ n)).symm
    refine Eq.trans ?_ (gluedMap_gluedEquiv hM L _ _ _).symm
    exact congrArg _ (D.familiesMap_familiesMap rfl _ _ _ n).symm

/-- The transition maps of the glued module are the maps of compatible families. -/
private theorem restrict_glued (f : A ⟶ B) {x : G.obj A} {x' : G.obj B} (h : G.map f x = x')
    (n : D.families x) : (glued hM L).restrict f h (gluedEquiv hM L x n) =
      gluedEquiv hM L x' (D.familiesMap f h n) := by
  rw [PointModule.restrict_eq_map]
  exact gluedMap_gluedEquiv hM L f h n

/-- The glued module is a vector bundle. -/
private theorem isVectorBundle_glued : (glued hM L).IsVectorBundle r where
  isCartesian := isCartesian_iff.mpr fun A B f x x' h ↦ by
    let N : PointModule (coyoneda.obj (op A)) := (L A x).module
    have hf : (coyoneda.obj (op A)).map f (𝟙 A) = f := Category.id_comp f
    let e : N.value (A := B) f ≃ₗ[B.obj] (glued hM L).value x' :=
      ((L A x).familiesEquiv hM f h).symm.trans (gluedEquiv hM L x')
    let adj := ModuleCat.extendRestrictScalarsAdj f.hom.hom
    have key : (glued hM L).restrict f h = N.restrict (x := 𝟙 A) (y := f) f hf ≫
        (ModuleCat.restrictScalars f.hom.hom).map e.toModuleIso.hom := by
      refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
      obtain ⟨n, rfl⟩ := (gluedEquiv hM L _).surjective m
      refine (restrict_glued hM L f h n).trans (congrArg (gluedEquiv hM L x') ?_)
      refine (LinearEquiv.eq_symm_apply _).mpr ?_
      exact LocalDescent.familiesEquiv_familiesMap hM (Category.id_comp f) _ h h n
    have := isCartesian_iff.mp (L A x).isVectorBundle.isCartesian f (𝟙 A) f hf
    have H : IsIso ((adj.homEquiv _ _).symm (N.restrict (x := 𝟙 A) (y := f) f hf ≫
        (ModuleCat.restrictScalars f.hom.hom).map e.toModuleIso.hom)) := by
      rw [Adjunction.homEquiv_naturality_right_symm]
      infer_instance
    exact key ▸ H
  finite x := (L _ x).isVectorBundle.finite (𝟙 _)
  projective x := (L _ x).isVectorBundle.projective (𝟙 _)
  rank x := (L _ x).isVectorBundle.rank (𝟙 _)

omit [Fact p.Prime] in
variable (D) in
/-- A compatible family over the image of a point `y` of `F` is determined by its member at `y`,
which is arbitrary. -/
private theorem bijective_value (y : F.obj A) (h : G.map (𝟙 A) (η.app A y) = η.app A y) :
    Function.Bijective fun n : D.families (η.app A y) ↦ D.value n ⟨A, 𝟙 A, y, h⟩ := by
  refine ⟨fun n n' h' ↦ families_ext _ fun i ↦ ?_, fun m ↦ ?_⟩
  · rw [← D.restrict_value n ⟨A, 𝟙 A, y, h⟩ i i.map (Category.id_comp _),
      ← D.restrict_value n' ⟨A, 𝟙 A, y, h⟩ i i.map (Category.id_comp _)]
    exact congrArg _ h'
  · refine ⟨⟨fun i ↦ D.restrict i.map i.map_eq m, fun i j c hc ↦
      D.restrict_restrict hc _ _ _ m⟩, ?_⟩
    exact (D.restrict_id_eq_hom rfl h m).trans (D.hom_self _ _)

/-- The value of the glued module at the image of `y` is `M_y`: a compatible family is sent to its
member at `y`. -/
private noncomputable def gluedValueEquiv (y : F.obj A) :
    (glued hM L).value (η.app A y) ≃ₗ[A.obj] M.value y :=
  (gluedEquiv hM L (η.app A y)).symm.trans <| .ofBijective
    { toFun n := D.value n ⟨A, 𝟙 A, y, by simp⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } (D.bijective_value y (by simp))

/-- The identification `gluedValueEquiv` in terms of compatible families. -/
private theorem gluedValueEquiv_gluedEquiv (y : F.obj A) (n : D.families (η.app A y)) :
    gluedValueEquiv hM L y (gluedEquiv hM L (η.app A y) n) =
      D.value n ⟨A, 𝟙 A, y, by simp⟩ :=
  congrArg (fun n ↦ D.value n ⟨A, 𝟙 A, y, by simp⟩) (LinearEquiv.symm_apply_apply _ n)

/-- The identification `gluedValueEquiv` carries the transition maps of the glued module to those of
the descent datum. -/
private theorem gluedValueEquiv_restrict (f : A ⟶ B) {y : F.obj A} {z : F.obj B}
    (h : G.map f (η.app A y) = η.app B z) (m : (glued hM L).value (η.app A y)) :
    gluedValueEquiv hM L z ((glued hM L).restrict f h m) =
      D.restrict f h (gluedValueEquiv hM L y m) := by
  obtain ⟨n, rfl⟩ := (gluedEquiv hM L _).surjective m
  rw [gluedValueEquiv_gluedEquiv]
  refine (congrArg _ (restrict_glued hM L f h n)).trans
    ((gluedValueEquiv_gluedEquiv hM L z _).trans ?_)
  rw [value_familiesMap]
  exact (D.restrict_value n ⟨A, 𝟙 A, y, by simp⟩ ⟨B, f ≫ 𝟙 B, z, by simpa using h⟩ f
    (by simp)).symm

/-- The pullback of the glued module to `F` is `M`. -/
private noncomputable def gluedIso : (PointModule.pullback η).obj (glued hM L) ≅ M :=
  isoMk (fun _ y ↦ gluedValueEquiv hM L y) fun _ _ f _ z h m ↦
    (congrArg (gluedValueEquiv hM L z) (restrict_pullback η _ f h m)).trans
      ((gluedValueEquiv_restrict hM L f _ m).trans (D.restrict_eq_restrict f h _ _))

/-- The components of `gluedIso`. -/
private theorem appAt_gluedIso_hom (y : F.obj A) (m : (glued hM L).value (η.app A y)) :
    appAt (gluedIso hM L).hom y m = gluedValueEquiv hM L y m := by
  rw [gluedIso]
  exact appAt_isoMk_hom (M := (PointModule.pullback η).obj (glued hM L)) _ _ y m

end Glue

/-- **Local solutions of a descent problem glue.** Let `D` be a descent datum, relative to a map of
functors `η : F ⟶ G`, on a vector bundle `M` of rank `r` on `F`. If the descent problem has a
solution over every point of `G`, then there is a vector bundle `N` of rank `r` on `G` whose
pullback to `F` is isomorphic to `M`, such that the transition maps of `M` given by `D` are those of
`N`. -/
theorem exists_pullback_iso_of_localDescent [Fact p.Prime] {r : ℕ} (hM : M.IsVectorBundle r)
    (H : ∀ (A : PerfAlg.{u} p) (x : G.obj A), Nonempty (D.LocalDescent x r)) :
    ∃ (N : PointModule G) (_ : N.IsVectorBundle r) (θ : (PointModule.pullback η).obj N ≅ M),
      ∀ {A B : PerfAlg.{u} p} (f : A ⟶ B) (y : F.obj A) (z : F.obj B)
        (h : G.map f (η.app A y) = η.app B z) (m : N.value (η.app A y)),
        appAt θ.hom z (N.restrict f h m) = D.restrict f h (appAt θ.hom y m) := by
  let L (A : PerfAlg.{u} p) (x : G.obj A) := (H A x).some
  refine ⟨glued hM L, isVectorBundle_glued hM L, gluedIso hM L, fun f y z h m ↦ ?_⟩
  exact (appAt_gluedIso_hom hM L z _).trans ((gluedValueEquiv_restrict hM L f h m).trans
    (congrArg _ (appAt_gluedIso_hom hM L y m).symm))

end DescentDatum

end TauCeti.PointModule
