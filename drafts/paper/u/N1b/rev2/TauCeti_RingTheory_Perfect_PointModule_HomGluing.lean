/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic
public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.VCover
import TauCeti.RingTheory.RingHom.VCover.Pi
import TauCeti.RingTheory.RingHom.VCover.ValuativeLift
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Gluing morphisms of Cartesian modules

Let `F` be a functor from perfect rings in which `p = 0` to types, let `N` be a Cartesian module on
`F`, for instance a vector bundle, and let `M` be a module on `F`. Let `x i ∈ F(A i)` be points
which cover `F`, in the sense that every point of `F` is a pullback of one of them on a family along
which elements of `M` descend (`TauCeti.PointModule.IsDescentFamily`). Then a morphism `N ⟶ M` is
the same as a family of linear maps `θ i : N_{x i} → M_{x i}` whose base changes agree wherever the
pullbacks of two of the points `x i` coincide
(`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isDescentFamily`).

If `M` is Cartesian with flat values, then elements of `M` descend along finite v-covering families,
so this applies to points `x i` which cover `F` for the v-topology
(`TauCeti.PointModule.IsVCovering`). Because perfect rings are reduced, the condition on the `θ i`
has to be checked over perfect fields only in this case
(`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isVCovering`).

For the proof, say that `m ∈ M_y` is the image of `n ∈ N_y` if this holds for the base changes of
the maps `θ i`, at all points under `y` which are pullbacks of an `x i`. Images are unique, because
the elements of `M_y` are determined on a descent family, and they exist on such a family, hence
everywhere by descent of elements. They are linear and compatible with the transition maps because
of their uniqueness.

As in `TauCeti.PointModule.restrict`, the image of an element of `N_x` under a transition map
`N_x → N_y` belongs to a restriction of scalars of `N_y`. The `show` terms below read it as an
element of the `B`-module `N_y`.

## Main declarations

* `TauCeti.PointModule.IsCartesian.existsUnique_linearMap`: the universal property of the transition
  maps of a Cartesian module.
* `TauCeti.PointModule.IsDescentFamily`: families of maps of perfect rings along which the elements
  of a module descend.
* `TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isDescentFamily`: morphisms from a Cartesian
  module are glued along descent families.
* `TauCeti.PointModule.IsVCovering`: families of points of `F` which cover `F` for the v-topology.
* `TauCeti.PointModule.IsCartesian.hom_ext_of_isVCovering`,
  `TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isVCovering`: morphisms of Cartesian modules
  with flat target are determined on a v-covering family of points, and can be glued.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (v-descent for vector bundles on perfect schemes).
-/

public section

open CategoryTheory TensorProduct

universe w u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {N M : PointModule F} {A B C : PerfAlg.{u} p}

/-- The transition map along a composite `f' = f ≫ g` is the composite of the transition maps. -/
theorem restrict_restrict_of_comp_eq (M : PointModule F) {f : A ⟶ B} {g : B ⟶ C}
    {f' : A ⟶ C} (e : f ≫ g = f') {x : F.obj A} {y : F.obj B} {z : F.obj C} (h : F.map f x = y)
    (h' : F.map g y = z) (h'' : F.map f' x = z) (a : M.value x) :
    (M.restrict g h' (M.restrict f h a) : M.value z) = M.restrict f' h'' a := by
  subst e
  exact M.restrict_restrict f g h h' a

/-- The composites of the transition maps along the two sides of a commutative square agree. -/
theorem restrict_restrict_eq_of_comp_eq (M : PointModule F) {B' : PerfAlg.{u} p} {f : A ⟶ B}
    {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C} (e : f ≫ g = f' ≫ g') {x : F.obj A} {y : F.obj B}
    {y' : F.obj B'} {z : F.obj C} (h : F.map f x = y) (h' : F.map g y = z) (h₁ : F.map f' x = y')
    (h₂ : F.map g' y' = z) (a : M.value x) :
    (M.restrict g h' (M.restrict f h a) : M.value z) = M.restrict g' h₂ (M.restrict f' h₁ a) :=
  (M.restrict_restrict_of_comp_eq e h h' (by simp [h₁, h₂]) a).trans
    (M.restrict_restrict f' g' h₁ h₂ a).symm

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

/-- If a linear map `φ : N_y → M_y` extends `θ : N_x → M_x` along `f : A ⟶ B`, then its extension
along `g : B ⟶ C` extends `θ` along `f ≫ g`. -/
theorem IsCartesian.exists_linearMap_restrict_comp (hN : N.IsCartesian) {f : A ⟶ B} (g : B ⟶ C)
    {x : F.obj A} {y : F.obj B} {z : F.obj C} (h : F.map f x = y) (h' : F.map g y = z)
    (h'' : F.map (f ≫ g) x = z) {θ : N.value x →ₗ[A.obj] M.value x}
    {φ : N.value y →ₗ[B.obj] M.value y}
    (hφ : ∀ n, φ (N.restrict f h n) = M.restrict f h (θ n)) :
    ∃ ψ : N.value z →ₗ[C.obj] M.value z,
      (∀ n, ψ (N.restrict g h' n) = M.restrict g h' (φ n)) ∧
        ∀ n, ψ (N.restrict (f ≫ g) h'' n) = M.restrict (f ≫ g) h'' (θ n) := by
  obtain ⟨ψ, hψ, -⟩ := hN.existsUnique_linearMap_restrict g h' φ
  exact ⟨ψ, hψ, fun n ↦ (congrArg ψ (N.restrict_restrict f g h h' n)).symm.trans <|
    (hψ _).trans <| (congrArg (M.restrict g h') (hφ n)).trans (M.restrict_restrict f g h h' _)⟩

/-! ### Families of maps along which elements descend -/

/-- The family of maps `f k : B ⟶ C k` is a *descent family* for `M` at `y ∈ F(B)`, if elements of
the values of `M` at the points `F(f k) y`, which agree over every perfect ring that receives two of
the `C k` over `B`, come from an element of `M_y`, and if elements of `M` are determined locally for
this family, also after base change along any `g : B ⟶ K`. An example is a finite v-covering family,
if the values of `M` are flat
(`TauCeti.PointModule.IsCartesian.isDescentFamily_of_isVCover`). -/
structure IsDescentFamily (M : PointModule F) (y : F.obj B) {κ : Type*} {C : κ → PerfAlg.{u} p}
    (f : ∀ k, B ⟶ C k) : Prop where
  /-- Compatible elements of the values at the points `z k` come from an element of `M_y`. -/
  exists_restrict_eq {z : ∀ k, F.obj (C k)} (hz : ∀ k, F.map (f k) y = z k)
    (s : ∀ k, M.value (z k))
    (hs : ∀ k l (E : PerfAlg.{u} p) (g₁ : C k ⟶ E) (g₂ : C l ⟶ E) (w : F.obj E)
      (h₁ : F.map g₁ (z k) = w) (h₂ : F.map g₂ (z l) = w), f k ≫ g₁ = f l ≫ g₂ →
        M.restrict g₁ h₁ (s k) = M.restrict g₂ h₂ (s l)) :
    ∃ m : M.value y, ∀ k, M.restrict (f k) (hz k) m = s k
  /-- Elements of `M_z`, for a point `z ∈ F(K)` under `y`, agree if they agree over the perfect
  rings which receive `K` and a member of the family. -/
  eq_of_restrict_eq {K : PerfAlg.{u} p} (g : B ⟶ K) {z : F.obj K} (hz : F.map g y = z)
    {m m' : M.value z}
    (h : ∀ k (L : PerfAlg.{u} p) (s : K ⟶ L) (c : C k ⟶ L) (w : F.obj L) (hw : F.map s z = w),
      g ≫ s = f k ≫ c → M.restrict s hw m = M.restrict s hw m') : m = m'

/-! ### Images of elements under the glued morphism -/

section Glue

variable {ι : Type*} {A : ι → PerfAlg.{u} p} {x : ∀ i, F.obj (A i)}
  {θ : ∀ i, N.value (x i) →ₗ[(A i).obj] M.value (x i)}

variable (θ) in
/-- The element `m` of `M_y` is the image of `n ∈ N_y` under the maps given by base change from the
`θ i`, at all points under `y` which are pullbacks of an `x i`. -/
private def IsImage {B : PerfAlg.{u} p} {y : F.obj B} (n : N.value y) (m : M.value y) : Prop :=
  ∀ (K : PerfAlg.{u} p) (g : B ⟶ K) (z : F.obj K) (hz : F.map g y = z) (i : ι)
    (a : A i ⟶ K) (ha : F.map a (x i) = z) (φ : N.value z →ₗ[K.obj] M.value z),
    (∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ i v)) →
      φ (N.restrict g hz n) = M.restrict g hz m

/-- Images are compatible with addition. -/
private theorem IsImage.add {y : F.obj B} {n n' : N.value y} {m m' : M.value y}
    (h : IsImage θ n m) (h' : IsImage θ n' m') : IsImage θ (n + n') (m + m') := by
  intro K g z hz i a ha φ hφ
  refine (congrArg φ (map_add (N.restrict g hz).hom n n')).trans ((map_add φ _ _).trans ?_)
  exact (congrArg₂ (· + ·) (h K g z hz i a ha φ hφ) (h' K g z hz i a ha φ hφ)).trans
    (map_add (M.restrict g hz).hom m m').symm

/-- The image of zero is zero. -/
private theorem isImage_zero {y : F.obj B} : IsImage θ (0 : N.value y) 0 := by
  intro K g z hz i a ha φ _
  exact (congrArg φ (map_zero (N.restrict g hz).hom)).trans ((map_zero φ).trans
    (map_zero (M.restrict g hz).hom).symm)

/-- Images are compatible with scalar multiplication. -/
private theorem IsImage.smul {y : F.obj B} {n : N.value y} {m : M.value y}
    (h : IsImage θ n m) (r : B.obj) : IsImage θ (r • n) (r • m) := by
  intro K g z hz i a ha φ hφ
  refine (congrArg φ (N.restrict_smul g hz r n)).trans ((map_smul φ _ _).trans ?_)
  exact (congrArg (_ • ·) (h K g z hz i a ha φ hφ)).trans (M.restrict_smul g hz r m).symm

/-- Images are compatible with the transition maps. -/
private theorem IsImage.restrict {y : F.obj B} {n : N.value y} {m : M.value y}
    (h : IsImage θ n m) (f : B ⟶ C) {w : F.obj C} (hw : F.map f y = w) :
    IsImage θ (show N.value w from N.restrict f hw n) (M.restrict f hw m) := by
  intro K g z hz i a ha φ hφ
  refine (congrArg φ (N.restrict_restrict f g hw hz n)).trans ?_
  exact (h K (f ≫ g) z _ i a ha φ hφ).trans (M.restrict_restrict f g hw hz m).symm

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
  intro K g z hz i a ha φ' hφ'
  obtain rfl : φ' = (appAt φ z).hom :=
    (hN.existsUnique_linearMap_restrict a ha (θ i)).unique hφ' fun v ↦
      (appAt_restrict φ a ha v).trans (congrArg _ (hφ i v))
  exact appAt_restrict φ g hz n

section DescentFamily

variable {κ : Type*} {C : κ → PerfAlg.{u} p} {y : F.obj B} {f : ∀ k, B ⟶ C k}
  (hf : M.IsDescentFamily y f) (hx : ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y)

include hf hx in
/-- Images are unique at `y`, if `y` has a descent family consisting of pullbacks of the points
`x i`. -/
private theorem IsImage.eq (hN : N.IsCartesian) {n : N.value y}
    {m m' : M.value y} (h : IsImage θ n m) (h' : IsImage θ n m') : m = m' := by
  refine hf.eq_of_restrict_eq (𝟙 B) (by simp) fun k L s c w hw e ↦ ?_
  obtain ⟨i, a, ha⟩ := hx k
  have ha' : F.map (a ≫ c) (x i) = w := by
    rw [← hw, ← Category.id_comp s, e, F.map_comp_apply, F.map_comp_apply, ha]
  obtain ⟨φ, hφ, -⟩ := hN.existsUnique_linearMap_restrict (a ≫ c) ha' (θ i)
  exact (h L s w hw i _ ha' φ hφ).symm.trans (h' L s w hw i _ ha' φ hφ)

include hf in
/-- Being the image can be checked on a descent family. -/
private theorem IsImage.of_restrict (hN : N.IsCartesian) {n : N.value y} {m : M.value y}
    (h : ∀ k, IsImage (y := F.map (f k) y) θ (N.restrict (f k) rfl n) (M.restrict (f k) rfl m)) :
    IsImage θ n m := by
  intro K g z hz i a ha φ hφ
  refine hf.eq_of_restrict_eq g hz fun k L s c w hw e ↦ ?_
  have haw : F.map (a ≫ s) (x i) = w := by rw [F.map_comp_apply, ha, hw]
  obtain ⟨ψ, hψ, hψ'⟩ := hN.exists_linearMap_restrict_comp s ha hw haw hφ
  refine (hψ _).symm.trans ?_
  have hcw : F.map c (F.map (f k) y) = w := by
    rw [← F.map_comp_apply, ← e, F.map_comp_apply, hz, hw]
  rw [N.restrict_restrict_eq_of_comp_eq e hz hw rfl hcw,
    M.restrict_restrict_eq_of_comp_eq e hz hw rfl hcw]
  exact h k L c w _ i (a ≫ s) haw ψ hψ'

include hf hx in
/-- Images exist at `y`, if each `θ i` sends elements to their images, images are unique, and `y`
has a descent family consisting of pullbacks of the points `x i`. -/
private theorem exists_isImage (hN : N.IsCartesian) (hθ : ∀ i v, IsImage θ v (θ i v))
    (heq : ∀ {B : PerfAlg.{u} p} {y : F.obj B} {n : N.value y} {m m' : M.value y},
      IsImage θ n m → IsImage θ n m' → m = m') (n : N.value y) : ∃ m, IsImage θ n m := by
  have H (k : κ) : ∃ m, IsImage (y := F.map (f k) y) θ (N.restrict (f k) rfl n) m := by
    obtain ⟨i, a, ha⟩ := hx k
    exact exists_isImage_of_map_eq hN hθ a ha _
  choose s hs using H
  -- The images over the members of the family are compatible, because images are unique.
  obtain ⟨m, hm⟩ := hf.exists_restrict_eq (fun _ ↦ rfl) s fun k l E g₁ g₂ w h₁ h₂ e ↦ by
    have hl := (hs l).restrict g₂ h₂
    rw [← N.restrict_restrict_eq_of_comp_eq e rfl h₁] at hl
    exact heq ((hs k).restrict g₁ h₁) hl
  exact ⟨m, .of_restrict hf hN fun k ↦ hm k ▸ hs k⟩

end DescentFamily

/-- **Morphisms from Cartesian modules glue along descent families.** Let `N` be a Cartesian module
on `F`, let `M` be a module on `F`, and let `x i` be points of `F` such that every point has a
descent family for `M` consisting of pullbacks of the points `x i`. Linear maps
`θ i : N_{x i} → M_{x i}` are the components of a unique morphism `N ⟶ M`, if their base changes
agree wherever the pullbacks of two of the points coincide. The condition says that a linear map
which extends `θ i` also extends `θ j`; there is a unique extension of `θ i`
(`TauCeti.PointModule.IsCartesian.existsUnique_linearMap_restrict`). -/
theorem IsCartesian.existsUnique_hom_of_isDescentFamily (hN : N.IsCartesian)
    (hx : ∀ ⦃B : PerfAlg.{u} p⦄ (y : F.obj B), ∃ (κ : Type w) (C : κ → PerfAlg.{u} p)
      (f : ∀ k, B ⟶ C k), M.IsDescentFamily y f ∧
        ∀ k, ∃ i, ∃ a : A i ⟶ C k, F.map a (x i) = F.map (f k) y)
    (θ : ∀ i, N.value (x i) →ₗ[(A i).obj] M.value (x i))
    (hθ : ∀ (i j : ι) (K : PerfAlg.{u} p) (a : A i ⟶ K) (b : A j ⟶ K)
      (z : F.obj K) (ha : F.map a (x i) = z) (hb : F.map b (x j) = z)
      (φ : N.value z →ₗ[K.obj] M.value z),
      (∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ i v)) →
        ∀ v, φ (N.restrict b hb v) = M.restrict b hb (θ j v)) :
    ∃! φ : N ⟶ M, ∀ i v, appAt φ (x i) v = θ i v := by
  have hθ' (i : ι) (v : N.value (x i)) : IsImage θ v (θ i v) :=
    fun K g z hz j a ha φ hφ ↦ hθ j i K a g z ha hz φ hφ v
  have heq {B : PerfAlg.{u} p} {y : F.obj B} {n : N.value y} {m m' : M.value y}
      (h : IsImage θ n m) (h' : IsImage θ n m') : m = m' := by
    obtain ⟨κ, C, f, hf, hC⟩ := hx y
    exact h.eq hf hC hN h'
  have hex {B : PerfAlg.{u} p} (y : F.obj B) (n : N.value y) : ∃ m, IsImage θ n m := by
    obtain ⟨κ, C, f, hf, hC⟩ := hx y
    exact exists_isImage hf hC hN hθ' heq n
  choose l hl using fun (B : PerfAlg.{u} p) (y : F.obj B) ↦ hex y
  refine existsUnique_of_exists_of_unique
    ⟨homMk (fun B y ↦ { toFun := l B y, map_add' := ?_, map_smul' := ?_ }) ?_, ?_⟩
    fun φ ψ hφ hψ ↦ hom_ext fun _ _ n ↦ heq (isImage_appAt hN φ hφ n) (isImage_appAt hN ψ hψ n)
  · exact fun n n' ↦ heq (hl B y (n + n')) ((hl B y n).add (hl B y n'))
  · exact fun r n ↦ heq (hl B y (r • n)) ((hl B y n).smul r)
  · exact fun B C f y w h n ↦ heq (hl C w _) ((hl B y n).restrict f h)
  · exact fun i v ↦ (appAt_homMk _ _ _ _).trans (heq (hl _ _ v) (hθ' i v))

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

/-- A finite family of maps of perfect rings which is jointly a v-cover is a descent family for
every Cartesian module with flat values. -/
theorem IsCartesian.isDescentFamily_of_isVCover (hM : M.IsCartesian) (y : F.obj B) {κ : Type}
    [Finite κ] {C : κ → PerfAlg.{u} p} (f : ∀ k, B ⟶ C k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) : M.IsDescentFamily y f where
  exists_restrict_eq {z} hz s hs := by
    obtain rfl : z = fun k ↦ F.map (f k) y := funext fun k ↦ (hz k).symm
    exact (hM.existsUnique_restrict_eq y f hf s fun k l E g₁ g₂ h ↦
      hs k l E g₁ g₂ _ _ _ h).exists
  eq_of_restrict_eq {K} g z _ m m' H := by
    let := g.hom.hom.toAlgebra
    let (k : κ) : Algebra B.obj (C k).obj := (f k).hom.hom.toAlgebra
    -- The rings `K ⊗[B] C k` form a v-covering family of `K`.
    let D (k : κ) : PerfAlg.{u} p := ⟨.of (K.obj ⊗[B.obj] (C k).obj),
      B.property.tensorProduct K.property (C k).property⟩
    let d (k : κ) : K ⟶ D k := ObjectProperty.homMk (CommRingCat.ofHom
      (algebraMap K.obj (K.obj ⊗[B.obj] (C k).obj)))
    let c (k : κ) : C k ⟶ D k := ObjectProperty.homMk (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (C k).obj →ₐ[B.obj] K.obj ⊗[B.obj] _).toRingHom)
    have hc (k : κ) : g ≫ d k = f k ≫ c k := by
      ext b
      exact ((Algebra.TensorProduct.includeRight : (C k).obj →ₐ[B.obj]
        K.obj ⊗[B.obj] (C k).obj).commutes b).symm
    have hd : (RingHom.pi fun k ↦ (d k).hom.hom).IsVCover := by
      refine (RingHom.isVCover_iff_forall_hasValuativeLift _).mpr fun V _ _ _ φ ↦ ?_
      obtain ⟨k, hk⟩ := RingHom.hasValuativeLift_pi_iff.mp
        ((RingHom.isVCover_iff_forall_hasValuativeLift _).mp hf V (φ.comp g.hom.hom))
      exact RingHom.hasValuativeLift_pi_iff.mpr ⟨k, hk.tensorProduct⟩
    exact (hM.existsUnique_restrict_eq z d hd (fun k ↦ M.restrict (d k) rfl m')
      fun k l E g₁ g₂ h ↦ M.restrict_restrict_eq_of_comp_eq h _ _ _ _ m').unique
        (fun k ↦ H k (D k) (d k) (c k) _ rfl (hc k)) fun k ↦ rfl

/-- **Morphisms of Cartesian modules glue along v-covering families of points.** Let `N` and `M` be
Cartesian modules on `F`, such that the values of `M` are flat, and let `x i` be a v-covering family
of points of `F`. Linear maps `θ i : N_{x i} → M_{x i}` are the components of a unique morphism
`N ⟶ M`, if their base changes agree over every perfect field over which the pullbacks of two of the
points coincide. -/
theorem IsCartesian.existsUnique_hom_of_isVCovering (hN : N.IsCartesian) (hx : IsVCovering x)
    (hM : M.IsCartesian)
    (θ : ∀ i, N.value (x i) →ₗ[(A i).obj] M.value (x i))
    (hθ : ∀ (i j : ι) (K : PerfAlg.{u} p) (_ : IsField K.obj) (a : A i ⟶ K) (b : A j ⟶ K)
      (z : F.obj K) (ha : F.map a (x i) = z) (hb : F.map b (x j) = z)
      (φ : N.value z →ₗ[K.obj] M.value z),
      (∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ i v)) →
        ∀ v, φ (N.restrict b hb v) = M.restrict b hb (θ j v)) :
    ∃! φ : N ⟶ M, ∀ i v, appAt φ (x i) v = θ i v := by
  refine hN.existsUnique_hom_of_isDescentFamily (fun B y ↦ ?_) θ
    fun i j K a b z ha hb φ hφ v ↦ hM.eq_of_forall_isField fun L hL s ↦ ?_
  · obtain ⟨κ, _, C, f, hf, hC⟩ := hx y
    exact ⟨κ, C, f, hM.isDescentFamily_of_isVCover y f hf, hC⟩
  -- Perfect fields detect the elements of `M_z`, so the condition over `K` follows from the fields.
  have haw : F.map (a ≫ s) (x i) = F.map s z := by rw [F.map_comp_apply, ha]
  have hbw : F.map (b ≫ s) (x j) = F.map s z := by rw [F.map_comp_apply, hb]
  obtain ⟨ψ, hψ, hψ'⟩ := hN.exists_linearMap_restrict_comp s ha rfl haw hφ
  refine (hψ _).symm.trans ?_
  exact (congrArg ψ (N.restrict_restrict b s hb rfl v)).trans
    ((hθ i j L hL (a ≫ s) (b ≫ s) _ haw hbw ψ hψ' v).trans (M.restrict_restrict b s hb rfl _).symm)

/-- Morphisms of Cartesian modules with flat target agree if they agree at the members of a
v-covering family of points. -/
theorem IsCartesian.hom_ext_of_isVCovering (hN : N.IsCartesian) (hx : IsVCovering x)
    (hM : M.IsCartesian) {φ ψ : N ⟶ M} (h : ∀ i v, appAt φ (x i) v = appAt ψ (x i) v) : φ = ψ :=
  (hN.existsUnique_hom_of_isVCovering hx hM (fun i ↦ (appAt ψ (x i)).hom)
    fun i _ K _ a b z ha hb _ hχ v ↦
      isImage_appAt hN ψ (fun _ _ ↦ rfl) v K b z hb i a ha _ hχ).unique h fun _ _ ↦ rfl

end Glue

end TauCeti.PointModule
#lint
