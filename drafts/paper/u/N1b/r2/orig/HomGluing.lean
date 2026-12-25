/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.VCover
import TauCeti.RingTheory.RingHom.VCover.Pi
import TauCeti.RingTheory.RingHom.VCover.ValuativeLift
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Gluing morphisms of Cartesian modules

Let `F` be a functor from perfect rings in which `p = 0` to types, and let `x i ∈ F(A i)` be a
family of points such that every point of `F` is v-locally a pullback of one of them
(`TauCeti.PointModule.IsVCovering`). Let `N` and `M` be Cartesian modules on `F`, for instance
vector bundles, such that the values of `M` are flat. Then a morphism `N ⟶ M` is the same as a
family of linear maps `θ i : N_{x i} → M_{x i}` whose base changes agree wherever the pullbacks of
two of the points `x i` coincide. Because perfect rings are reduced, this has to be checked over
perfect fields only (`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isVCovering`). For the
functor of points of a perfect scheme, the affine opens are such a family of points.

For the proof, say that `m ∈ M_y` is the image of `n ∈ N_y` if this holds over all perfect fields,
for the base changes of the maps `θ i`. Images are unique, because perfect fields detect the
elements of `M_y`, and they exist v-locally, hence everywhere by descent of elements. They are
linear and compatible with the transition maps because of their uniqueness.

As in `TauCeti.PointModule.restrict`, the image of an element of `N_x` under a transition map
`N_x → N_y` belongs to a restriction of scalars of `N_y`. The `show` terms below read it as an
element of the `B`-module `N_y`.

## Main declarations

* `TauCeti.PointModule.IsCartesian.existsUnique_linearMap`: the universal property of the transition
  maps of a Cartesian module.
* `TauCeti.PointModule.IsVCovering`: families of points of `F` which cover `F` for the v-topology.
* `TauCeti.PointModule.IsCartesian.hom_ext_of_isVCovering`,
  `TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isVCovering`: morphisms of Cartesian modules
  are determined on such a family, and can be glued.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (v-descent for vector bundles on perfect schemes).
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {N M : PointModule F} {A B C : PerfAlg.{u} p}

/-- The transition map along a composite `f' = f ≫ g` is the composite of the transition maps. -/
private theorem restrict_restrict_of_comp_eq (M : PointModule F) {f : A ⟶ B} {g : B ⟶ C}
    {f' : A ⟶ C} (e : f ≫ g = f') {x : F.obj A} {y : F.obj B} {z : F.obj C} (h : F.map f x = y)
    (h' : F.map g y = z) (h'' : F.map f' x = z) (a : M.value x) :
    (M.restrict g h' (M.restrict f h a) : M.value z) = M.restrict f' h'' a := by
  subst e
  exact M.restrict_restrict f g h h' a

/-- The transition map along `f` as a map to `M_y` which is semilinear over `f`. -/
private noncomputable def restrictSemilinear (M : PointModule F) (f : A ⟶ B) {x : F.obj A}
    {y : F.obj B} (h : F.map f x = y) : M.value x →ₛₗ[f.hom.hom] M.value y where
  toFun a := M.restrict f h a
  map_add' := map_add (M.restrict f h).hom
  map_smul' := M.restrict_smul f h

/-- **The universal property of the transition maps of a Cartesian module.** A map `l` from `N_x`
to a `B`-module which is semilinear along `f : A ⟶ B` extends uniquely to a linear map on
`N_{F(f) x}`. -/
theorem IsCartesian.existsUnique_linearMap (hN : N.IsCartesian) (f : A ⟶ B) {x : F.obj A}
    {y : F.obj B} (h : F.map f x = y) {P : Type*} [AddCommGroup P] [Module B.obj P]
    (l : N.value x →ₛₗ[f.hom.hom] P) :
    ∃! φ : N.value y →ₗ[B.obj] P, ∀ n, φ (N.restrict f h n) = l n := by
  let := f.hom.hom.toAlgebra
  let := Module.compHom (N.value y) f.hom.hom
  let := Module.compHom P f.hom.hom
  have : IsScalarTower A.obj B.obj (N.value y) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A.obj B.obj P := .of_algebraMap_smul fun _ _ ↦ rfl
  let j : N.value x →ₗ[A.obj] N.value y := (N.restrict f h).hom
  let l' : N.value x →ₗ[A.obj] P := { l with map_smul' := l.map_smulₛₗ }
  have hj : IsBaseChange B.obj j := hN.isBaseChange f h rfl fun _ ↦ rfl
  exact ⟨hj.lift l', hj.lift_eq l', fun φ hφ ↦ hj.algHom_ext _ _ fun n ↦
    (hφ n).trans (hj.lift_eq l' n).symm⟩

/-- The values of a Cartesian module are spanned by the images of the transition maps. -/
private theorem IsCartesian.span_range_restrict (hN : N.IsCartesian) (f : A ⟶ B) {x : F.obj A}
    {y : F.obj B} (h : F.map f x = y) :
    Submodule.span B.obj (Set.range fun n ↦ (show N.value y from N.restrict f h n)) = ⊤ := by
  let := f.hom.hom.toAlgebra
  let := Module.compHom (N.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (N.value y) := .of_algebraMap_smul fun _ _ ↦ rfl
  let j : N.value x →ₗ[A.obj] N.value y := (N.restrict f h).hom
  exact (hN.isBaseChange f h rfl (l := j) fun _ ↦ rfl).span_range_eq_top

/-- A linear map `θ : N_x → M_x` extends along `f : A ⟶ B` to a unique linear map between the
values at `F(f) x`, if `N` is Cartesian. -/
theorem IsCartesian.existsUnique_linearMap_restrict (hN : N.IsCartesian) (f : A ⟶ B) {x : F.obj A}
    {y : F.obj B} (h : F.map f x = y) (θ : N.value x →ₗ[A.obj] M.value x) :
    ∃! φ : N.value y →ₗ[B.obj] M.value y,
      ∀ n, φ (N.restrict f h n) = M.restrict f h (θ n) :=
  hN.existsUnique_linearMap f h ((M.restrictSemilinear f h).comp θ)

/-! ### Images of elements under the glued morphism -/

section Glue

variable {ι : Type*} {A : ι → PerfAlg.{u} p} {x : ∀ i, F.obj (A i)}
  {θ : ∀ i, N.value (x i) →ₗ[(A i).obj] M.value (x i)}

variable (θ) in
/-- The element `m` of `M_y` is the image of `n ∈ N_y` under the maps given by base change from the
`θ i`, at all points of `y` over perfect fields. -/
private def IsImage {B : PerfAlg.{u} p} {y : F.obj B} (n : N.value y) (m : M.value y) : Prop :=
  ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (g : B ⟶ K) (z : F.obj K) (hz : F.map g y = z) (i : ι)
    (a : A i ⟶ K) (ha : F.map a (x i) = z) (φ : N.value z →ₗ[K.obj] M.value z),
    (∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ i v)) →
      φ (N.restrict g hz n) = M.restrict g hz m

/-- Images are compatible with addition. -/
private theorem IsImage.add {y : F.obj B} {n n' : N.value y} {m m' : M.value y}
    (h : IsImage θ n m) (h' : IsImage θ n' m') : IsImage θ (n + n') (m + m') := by
  intro K hK g z hz i a ha φ hφ
  refine (congrArg φ (map_add (N.restrict g hz).hom n n')).trans ((map_add φ _ _).trans ?_)
  exact (congrArg₂ (· + ·) (h K hK g z hz i a ha φ hφ) (h' K hK g z hz i a ha φ hφ)).trans
    (map_add (M.restrict g hz).hom m m').symm

/-- The image of zero is zero. -/
private theorem isImage_zero {y : F.obj B} : IsImage θ (0 : N.value y) 0 := by
  intro K _ g z hz i a ha φ _
  exact (congrArg φ (map_zero (N.restrict g hz).hom)).trans ((map_zero φ).trans
    (map_zero (M.restrict g hz).hom).symm)

/-- Images are compatible with scalar multiplication. -/
private theorem IsImage.smul {y : F.obj B} {n : N.value y} {m : M.value y}
    (h : IsImage θ n m) (r : B.obj) : IsImage θ (r • n) (r • m) := by
  intro K hK g z hz i a ha φ hφ
  refine (congrArg φ (N.restrict_smul g hz r n)).trans ((map_smul φ _ _).trans ?_)
  exact (congrArg (_ • ·) (h K hK g z hz i a ha φ hφ)).trans (M.restrict_smul g hz r m).symm

/-- Images are compatible with the transition maps. -/
private theorem IsImage.restrict {y : F.obj B} {n : N.value y} {m : M.value y}
    (h : IsImage θ n m) (f : B ⟶ C) {w : F.obj C} (hw : F.map f y = w) :
    IsImage θ (show N.value w from N.restrict f hw n) (M.restrict f hw m) := by
  intro K hK g z hz i a ha φ hφ
  refine (congrArg φ (N.restrict_restrict f g hw hz n)).trans ?_
  exact (h K hK (f ≫ g) z _ i a ha φ hφ).trans (M.restrict_restrict f g hw hz m).symm

/-- Images exist at the points which are pullbacks of an `x i`. -/
private theorem exists_isImage_of_map_eq (hN : N.IsCartesian)
    (hθ : ∀ i v, IsImage θ v (θ i v)) {y : F.obj B} {i : ι} (a : A i ⟶ B)
    (ha : F.map a (x i) = y) (n : N.value y) : ∃ m, IsImage θ n m := by
  obtain ⟨φ, hφ, -⟩ := hN.existsUnique_linearMap_restrict a ha (θ i)
  refine ⟨φ n, ?_⟩
  have hn : n ∈ Submodule.span B.obj (Set.range fun v ↦ (show N.value y from N.restrict a ha v)) :=
    hN.span_range_restrict a ha ▸ Submodule.mem_top
  induction hn using Submodule.span_induction with
  | mem n h =>
    obtain ⟨v, rfl⟩ := h
    exact (congrArg (IsImage θ _) (hφ v)).mpr ((hθ i v).restrict a ha)
  | zero => simpa using isImage_zero
  | add n n' _ _ h h' => simpa using h.add h'
  | smul r n _ h => simpa using h.smul r

/-- A morphism of modules which restricts to the `θ i` sends elements to their images. -/
private theorem isImage_appAt (hN : N.IsCartesian) (φ : N ⟶ M)
    (hφ : ∀ i v, appAt φ (x i) v = θ i v) {y : F.obj B} (n : N.value y) :
    IsImage θ n (appAt φ y n) := by
  intro K _ g z hz i a ha φ' hφ'
  obtain rfl : φ' = (appAt φ z).hom :=
    (hN.existsUnique_linearMap_restrict a ha (θ i)).unique hφ' fun v ↦
      (appAt_restrict φ a ha v).trans (congrArg _ (hφ i v))
  exact appAt_restrict φ g hz n

/-! ### v-covering families -/

/-- The points `x i ∈ F(A i)` cover `F` for the v-topology: every point `y ∈ F(B)` is v-locally a
pullback of one of them, that is, there is a finite family of maps `f k : B ⟶ C k` which is jointly
a v-cover, such that `F(f k) y` is the image of some `x i` under a map `A i ⟶ C k`. -/
def IsVCovering {ι : Type*} {A : ι → PerfAlg.{u} p} (x : ∀ i, F.obj (A i)) : Prop :=
  ∀ ⦃B : PerfAlg.{u} p⦄ (y : F.obj B), ∃ (κ : Type) (_ : Finite κ) (C : κ → PerfAlg.{u} p)
    (f : ∀ k, B ⟶ C k), (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
      ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y

/-- Unfolds `TauCeti.PointModule.IsVCovering`. -/
theorem isVCovering_iff : IsVCovering x ↔
    ∀ ⦃B : PerfAlg.{u} p⦄ (y : F.obj B), ∃ (κ : Type) (_ : Finite κ) (C : κ → PerfAlg.{u} p)
      (f : ∀ k, B ⟶ C k), (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
        ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y :=
  Iff.rfl

variable [Fact p.Prime]
  [hflat : ∀ (A : PerfAlg.{u} p) (x : F.obj A), Module.Flat A.obj (M.value x)]

/-- Two elements of `M_z`, for `z ∈ F(K)`, agree if they agree over the perfect fields which receive
`K` and a member of a v-covering family `f k : B ⟶ C k`, for a given map `g : B ⟶ K`. -/
private theorem IsCartesian.eq_of_forall_isField_of_isVCover (hM : M.IsCartesian)
    {K : PerfAlg.{u} p} {z : F.obj K} (g : B ⟶ K) {κ : Type} [Finite κ] {C : κ → PerfAlg.{u} p}
    (f : ∀ k, B ⟶ C k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) {m m' : M.value z}
    (H : ∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (s : K ⟶ L) (w : F.obj L) (hw : F.map s z = w)
      (k : κ) (c : C k ⟶ L), g ≫ s = f k ≫ c → M.restrict s hw m = M.restrict s hw m') :
    m = m' := by
  let := g.hom.hom.toAlgebra
  let (k : κ) : Algebra B.obj (C k).obj := (f k).hom.hom.toAlgebra
  -- The rings `K ⊗[B] C k` form a v-covering family of `K`.
  let D (k : κ) : PerfAlg.{u} p := ⟨.of (K.obj ⊗[B.obj] (C k).obj),
    B.property.tensorProduct K.property (C k).property⟩
  let d (k : κ) : K ⟶ D k := ObjectProperty.homMk (CommRingCat.ofHom
    (algebraMap K.obj (K.obj ⊗[B.obj] (C k).obj)))
  have hd : (RingHom.pi fun k ↦ (d k).hom.hom).IsVCover := by
    refine (RingHom.isVCover_iff_forall_hasValuativeLift _).mpr fun V _ _ _ φ ↦ ?_
    obtain ⟨k, hk⟩ := RingHom.hasValuativeLift_pi_iff.mp
      ((RingHom.isVCover_iff_forall_hasValuativeLift _).mp hf V (φ.comp g.hom.hom))
    exact RingHom.hasValuativeLift_pi_iff.mpr ⟨k, hk.tensorProduct⟩
  refine (hM.existsUnique_restrict_eq z d hd (fun k ↦ M.restrict (d k) rfl m') ?_).unique
    (fun k ↦ ?_) fun k ↦ rfl
  · intro k l E g₁ g₂ h
    exact (M.restrict_restrict_of_comp_eq rfl rfl _ (by simp) m').trans
      (M.restrict_restrict_of_comp_eq h.symm rfl _ (by simp) m').symm
  · let c' (k : κ) : C k ⟶ D k := ObjectProperty.homMk (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (C k).obj →ₐ[B.obj] K.obj ⊗[B.obj] _).toRingHom)
    have hc' : g ≫ d k = f k ≫ c' k := by
      ext b
      exact ((Algebra.TensorProduct.includeRight : (C k).obj →ₐ[B.obj]
        K.obj ⊗[B.obj] (C k).obj).commutes b).symm
    refine hM.eq_of_forall_isField (x := F.map (d k) z) fun L hL c ↦ ?_
    exact (M.restrict_restrict (d k) c rfl rfl m).trans
      ((H L hL (d k ≫ c) _ (by simp) k (c' k ≫ c) (by rw [reassoc_of% hc'])).trans
        (M.restrict_restrict (d k) c rfl rfl m').symm)

variable (hx : IsVCovering x)

include hx in
/-- Images are unique. -/
private theorem IsImage.eq (hN : N.IsCartesian) (hM : M.IsCartesian) {y : F.obj B} {n : N.value y}
    {m m' : M.value y} (h : IsImage θ n m) (h' : IsImage θ n m') : m = m' := by
  obtain ⟨κ, _, C, f, hf, hC⟩ := hx y
  refine hM.eq_of_forall_isField_of_isVCover (𝟙 B) f hf fun L hL s w hw k c e ↦ ?_
  obtain ⟨i, a, ha⟩ := hC k
  have ha' : F.map (a ≫ c) (x i) = w := by
    rw [← hw, ← Category.id_comp s, e, F.map_comp_apply, F.map_comp_apply, ha]
  obtain ⟨φ, hφ, -⟩ := hN.existsUnique_linearMap_restrict (a ≫ c) ha' (θ i)
  exact (h L hL s w hw i _ ha' φ hφ).symm.trans (h' L hL s w hw i _ ha' φ hφ)

omit hx in
/-- Being the image is a v-local property. -/
private theorem IsImage.of_restrict (hN : N.IsCartesian) (hM : M.IsCartesian) {y : F.obj B}
    {n : N.value y} {m : M.value y} {κ : Type} [Finite κ] {C : κ → PerfAlg.{u} p} (f : ∀ k, B ⟶ C k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (h : ∀ k, IsImage (y := F.map (f k) y) θ (N.restrict (f k) rfl n) (M.restrict (f k) rfl m)) :
    IsImage θ n m := by
  intro K _ g z hz i a ha φ hφ
  refine hM.eq_of_forall_isField_of_isVCover g f hf fun L hL s w hw k c e ↦ ?_
  have haw : F.map (a ≫ s) (x i) = w := by rw [F.map_comp_apply, ha, hw]
  obtain ⟨ψ, hψ, -⟩ := hN.existsUnique_linearMap_restrict (a ≫ s) haw (θ i)
  -- `ψ` is the base change of `φ` along `s`.
  have hψφ (v : N.value z) : ψ (N.restrict s hw v) = M.restrict s hw (φ v) := by
    have H : ψ.comp (N.restrictSemilinear s hw) = (M.restrictSemilinear s hw).comp φ :=
      LinearMap.ext_on (hN.span_range_restrict a ha) <| by
        rintro _ ⟨v, rfl⟩
        exact ((congrArg ψ (N.restrict_restrict a s ha hw v)).trans (hψ v)).trans
          ((M.restrict_restrict a s ha hw _).symm.trans (congrArg (M.restrict s hw) (hφ v).symm))
    exact congr($H v)
  refine (hψφ _).symm.trans ?_
  have hcw : F.map c (F.map (f k) y) = w := by
    rw [← F.map_comp_apply, ← e, F.map_comp_apply, hz, hw]
  have hn {P : PointModule F} (v : P.value y) :
      (P.restrict s hw (P.restrict g hz v) : P.value w) =
        P.restrict c hcw (P.restrict (f k) rfl v) :=
    (P.restrict_restrict_of_comp_eq rfl hz hw (by simp [hz, hw]) v).trans
      (P.restrict_restrict_of_comp_eq e.symm rfl hcw (by simp [hz, hw]) v).symm
  rw [hn, hn]
  exact h k L hL c w _ i (a ≫ s) haw ψ hψ

include hx in
/-- If each `θ i` sends elements to their images, then images exist at all points. -/
private theorem exists_isImage (hN : N.IsCartesian) (hM : M.IsCartesian)
    (hθ : ∀ i v, IsImage θ v (θ i v)) {y : F.obj B} (n : N.value y) : ∃ m, IsImage θ n m := by
  obtain ⟨κ, _, C, f, hf, hC⟩ := hx y
  have H (k : κ) : ∃ m, IsImage (y := F.map (f k) y) θ (N.restrict (f k) rfl n) m := by
    obtain ⟨i, a, ha⟩ := hC k
    exact exists_isImage_of_map_eq hN hθ a ha _
  choose s hs using H
  -- The images over the members of the covering are compatible, because images are unique.
  obtain ⟨m, hm, -⟩ := hM.existsUnique_restrict_eq y f hf s fun k l E g₁ g₂ h ↦ by
    have h₁ := (hs k).restrict g₁ (w := F.map (f k ≫ g₁) y) (by simp)
    have h₂ := (hs l).restrict g₂ (w := F.map (f k ≫ g₁) y) (by simp [h])
    rw [N.restrict_restrict_of_comp_eq rfl rfl _ rfl] at h₁
    rw [N.restrict_restrict_of_comp_eq h.symm rfl _ rfl] at h₂
    exact h₁.eq hx hN hM h₂
  exact ⟨m, .of_restrict hN hM f hf fun k ↦ hm k ▸ hs k⟩

include hx in
/-- Morphisms of Cartesian modules with flat target agree if they agree at the members of a
v-covering family of points. -/
theorem IsCartesian.hom_ext_of_isVCovering (hN : N.IsCartesian) (hM : M.IsCartesian)
    {φ ψ : N ⟶ M} (h : ∀ i v, appAt φ (x i) v = appAt ψ (x i) v) : φ = ψ :=
  hom_ext fun _ _ n ↦ (isImage_appAt (θ := fun i ↦ (appAt ψ (x i)).hom) hN φ h n).eq hx hN hM
    (isImage_appAt hN ψ (fun _ _ ↦ rfl) n)

include hx in
/-- **Morphisms of Cartesian modules glue along v-covering families of points.** Let `N` and `M` be
Cartesian modules on `F`, such that the values of `M` are flat, and let `x i` be a v-covering family
of points of `F`. Linear maps `θ i : N_{x i} → M_{x i}` are the components of a unique morphism
`N ⟶ M`, if their base changes agree over every perfect field over which the pullbacks of two of the
points coincide. The condition says that a linear map over the field which extends `θ i` also
extends `θ j`; there is a unique extension of `θ i`
(`TauCeti.PointModule.IsCartesian.existsUnique_linearMap_restrict`). -/
theorem IsCartesian.existsUnique_hom_of_isVCovering (hN : N.IsCartesian) (hM : M.IsCartesian)
    (θ : ∀ i, N.value (x i) →ₗ[(A i).obj] M.value (x i))
    (hθ : ∀ (i j : ι) (K : PerfAlg.{u} p) (_ : IsField K.obj) (a : A i ⟶ K) (b : A j ⟶ K)
      (z : F.obj K) (ha : F.map a (x i) = z) (hb : F.map b (x j) = z)
      (φ : N.value z →ₗ[K.obj] M.value z),
      (∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ i v)) →
        ∀ v, φ (N.restrict b hb v) = M.restrict b hb (θ j v)) :
    ∃! φ : N ⟶ M, ∀ i v, appAt φ (x i) v = θ i v := by
  have hθ' (i : ι) (v : N.value (x i)) : IsImage θ v (θ i v) :=
    fun K hK g z hz j a ha φ hφ ↦ hθ j i K hK a g z ha hz φ hφ v
  choose l hl using fun (B : PerfAlg.{u} p) (y : F.obj B) (n : N.value y) ↦
    exists_isImage hx hN hM hθ' n
  refine existsUnique_of_exists_of_unique
    ⟨homMk (fun B y ↦ { toFun := l B y, map_add' := ?_, map_smul' := ?_ }) ?_, ?_⟩
    fun φ ψ hφ hψ ↦ hN.hom_ext_of_isVCovering hx hM fun i v ↦ (hφ i v).trans (hψ i v).symm
  · exact fun n n' ↦ (hl B y (n + n')).eq hx hN hM ((hl B y n).add (hl B y n'))
  · exact fun r n ↦ (hl B y (r • n)).eq hx hN hM ((hl B y n).smul r)
  · exact fun B C f y w h n ↦ (hl C w _).eq hx hN hM ((hl B y n).restrict f h)
  · exact fun i v ↦ (appAt_homMk _ _ _ _).trans ((hl _ _ v).eq hx hN hM (hθ' i v))

end Glue

end TauCeti.PointModule
