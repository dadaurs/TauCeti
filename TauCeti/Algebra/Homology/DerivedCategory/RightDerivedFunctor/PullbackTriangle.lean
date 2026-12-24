/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import TauCeti.Algebra.Homology.DerivedCategory.ShortExactHomology
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Triangulated.Triangle.Connecting

/-!
# The triangle of a derived functor on a pullback square

Let `F : C ⥤ D` be a left exact additive functor between abelian categories, let
`0 ⟶ K ⟶ M --g--> N ⟶ 0` be a short exact sequence in `C` with `RⁿF(K) = 0` for all `n > 0`, and
let
```
P  --φ--> F(M)
|           |
r         F(g)
v           v
R  --s--> F(N)
```
be a pullback square in `D`. Then there is a unique connecting morphism `δ` for which
`P[0] ⟶ RF(M[0]) ⊞ R[0] ⟶ RF(N[0]) --δ--> P[0]⟦1⟧` is a distinguished triangle in the derived
category of `D` (`CategoryTheory.Functor.existsUnique_pullbackTriangle_distinguished`). The first
morphism has components `φ` and `r`, the second is the difference of `RF(g)` and `s`, all followed
where necessary by the comparison `F(X)[0] ⟶ RF(X[0])`. The connecting morphism is natural in the
data (`CategoryTheory.Functor.pullbackTriangle_connecting_naturality`).

Indeed the square formed by `P[0]`, `RF(M[0])`, `R[0]` and `RF(N[0])` gives a pullback square on
every cohomology object: on `H⁰` it is the given square, and on `Hⁿ` for `n ≠ 0` the objects `P`
and `R` contribute zero, while `Hⁿ(RF(M[0])) ⟶ Hⁿ(RF(N[0]))` is an isomorphism by the vanishing for
`K`.

Such triangles express excision for the cohomology of sheaves. Let `f` be a morphism of spaces or
schemes, `F` the direct image along `f`, `M` a sheaf on the source and `N` its restriction to the
inverse image of a closed subset `Z` of the target, extended by zero. If `P` is glued from `f_* M`
and a sheaf `R` supported on `Z`, and the higher direct images of the kernel of `M ⟶ N` vanish,
then the cohomology of `P` is computed by that of `M`, `R` and `N`. The excision sequence of an
abstract blowup square, Lemma 4.6 of the article of Bhatt and Scholze, has this form.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 329–423, Lemma 4.6.
-/

public section

open CategoryTheory Limits DerivedCategory Pretriangulated

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [TauCeti.HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- For a left exact functor `F`, the comparison `F(X)[0] ⟶ RF(X[0])` induces an isomorphism on
`H⁰`. -/
instance isIso_homologyFunctor_map_rightDerivedFunctorSingleUnit_app [HasInjectiveResolutions C]
    [PreservesFiniteLimits F] (X : C) :
    IsIso ((homologyFunctor D 0).map ((F.rightDerivedFunctorSingleUnit 0).app X)) := by
  have h : IsIso (F.toRightDerivedZero.app X) := inferInstance
  rwa [F.toRightDerivedZero_app_eq_homologyFunctor_map_rightDerivedFunctorSingleUnit,
    isIso_comp_left_iff, isIso_comp_right_iff] at h

variable {M N : C} {P R : D}

/-- The morphism `P[0] ⟶ RF(M[0]) ⊞ R[0]` with components `P ⟶ F(M) ⟶ RF(M[0])` and
`P ⟶ R`. -/
noncomputable abbrev pullbackTriangleMor₁ (φ : P ⟶ F.obj M) (r : P ⟶ R) :
    (singleFunctor D 0).obj P ⟶
      F.rightDerivedFunctor.obj ((singleFunctor C 0).obj M) ⊞ (singleFunctor D 0).obj R :=
  biprod.lift ((singleFunctor D 0).map φ ≫ (F.rightDerivedFunctorSingleUnit 0).app M)
    ((singleFunctor D 0).map r)

/-- The morphism `RF(M[0]) ⊞ R[0] ⟶ RF(N[0])` given by `RF(g)` on the first summand and by the
opposite of `R ⟶ F(N) ⟶ RF(N[0])` on the second. -/
noncomputable abbrev pullbackTriangleMor₂ (g : M ⟶ N) (s : R ⟶ F.obj N) :
    F.rightDerivedFunctor.obj ((singleFunctor C 0).obj M) ⊞ (singleFunctor D 0).obj R ⟶
      F.rightDerivedFunctor.obj ((singleFunctor C 0).obj N) :=
  biprod.desc (F.rightDerivedFunctor.map ((singleFunctor C 0).map g))
    (-((singleFunctor D 0).map s ≫ (F.rightDerivedFunctorSingleUnit 0).app N))

/-- The comparison `F(X)[n] ⟶ RF(X[n])` is natural in `X`. -/
@[reassoc]
lemma rightDerivedFunctorSingleUnit_naturality (n : ℤ) (g : M ⟶ N) :
    (singleFunctor D n).map (F.map g) ≫ (F.rightDerivedFunctorSingleUnit n).app N =
      (F.rightDerivedFunctorSingleUnit n).app M ≫
        F.rightDerivedFunctor.map ((singleFunctor C n).map g) :=
  (F.rightDerivedFunctorSingleUnit n).naturality g

variable {F} in
/-- A commutative square with sides `φ`, `r`, `F(g)` and `s` gives a commutative square with
vertices `P[0]`, `RF(M[0])`, `R[0]` and `RF(N[0])`. -/
private lemma commSq_rightDerivedFunctor {g : M ⟶ N} {φ : P ⟶ F.obj M} {r : P ⟶ R}
    {s : R ⟶ F.obj N} (sq : CommSq φ r (F.map g) s) :
    CommSq ((singleFunctor D 0).map φ ≫ (F.rightDerivedFunctorSingleUnit 0).app M)
      ((singleFunctor D 0).map r) (F.rightDerivedFunctor.map ((singleFunctor C 0).map g))
      ((singleFunctor D 0).map s ≫ (F.rightDerivedFunctorSingleUnit 0).app N) where
  w := by
    rw [Category.assoc, ← rightDerivedFunctorSingleUnit_naturality, ← Functor.map_comp_assoc,
      sq.w, Functor.map_comp_assoc]

variable [HasInjectiveResolutions C]

/-- For a left exact functor `F`, the functor `H⁰` sends the square with vertices `P[0]`,
`RF(M[0])`, `R[0]` and `RF(N[0])` to a pullback square, since the original square is one. -/
private lemma isPullback_homology_zero [PreservesFiniteLimits F]
    {g : M ⟶ N} {φ : P ⟶ F.obj M} {r : P ⟶ R} {s : R ⟶ F.obj N}
    (sq : IsPullback φ r (F.map g) s) :
    IsPullback
      ((homologyFunctor D 0).map
        ((singleFunctor D 0).map φ ≫ (F.rightDerivedFunctorSingleUnit 0).app M))
      ((homologyFunctor D 0).map ((singleFunctor D 0).map r))
      ((homologyFunctor D 0).map (F.rightDerivedFunctor.map ((singleFunctor C 0).map g)))
      ((homologyFunctor D 0).map
        ((singleFunctor D 0).map s ≫ (F.rightDerivedFunctorSingleUnit 0).app N)) := by
  let e := (singleFunctorCompHomologyFunctorIso D 0).symm
  let c (X : C) := e.app (F.obj X) ≪≫
    asIso ((homologyFunctor D 0).map ((F.rightDerivedFunctorSingleUnit 0).app X))
  have he {X Y : D} (f : X ⟶ Y) : f ≫ e.hom.app Y =
      e.hom.app X ≫ (homologyFunctor D 0).map ((singleFunctor D 0).map f) := e.hom.naturality f
  refine sq.of_iso (e.app P) (c M) (e.app R) (c N) ?_ (he r) ?_ ?_
  · simp [c, reassoc_of% he φ]
  · simp only [c, Iso.trans_hom, Iso.app_hom, asIso_hom, Category.assoc, reassoc_of% he (F.map g)]
    rw [← Functor.map_comp, rightDerivedFunctorSingleUnit_naturality, Functor.map_comp]
  · simp [c, reassoc_of% he s]

/-- If `RⁿF(X) = 0` for all `n > 0`, then the cohomology of `RF(X[0])` is concentrated in
degree `0`. -/
private lemma isZero_homology_rightDerivedFunctor {X : C}
    (hF : ∀ q : ℕ, IsZero ((F.rightDerived (q + 1)).obj X)) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((homologyFunctor D n).obj
      (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X))) := by
  have := F.isGE_rightDerivedFunctor_obj_singleFunctor_obj X
  rcases lt_or_gt_of_ne hn with h | h
  · exact isZero_of_isGE _ 0 n h
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = (q + 1 : ℕ) := ⟨(n - 1).toNat, by lia⟩
    exact (hF q).of_iso ((F.rightDerivedFunctorHomologyIso (q + 1)).app X)

section

variable {S : ShortComplex C} (hS : S.ShortExact)
  (hF : ∀ q : ℕ, IsZero ((F.rightDerived (q + 1)).obj S.X₁))

include hS hF

/-- If the higher derived functors of `F` vanish on `X₁`, then `RF(X₂) ⟶ RF(X₃)` is an epimorphism
on cohomology. -/
private lemma epi_homology_map_rightDerivedFunctor_map (n : ℤ) :
    Epi ((homologyFunctor D n).map
      (F.rightDerivedFunctor.map ((singleFunctor C 0).map S.g))) := by
  by_cases hn : n + 1 = 0
  · have := F.isGE_rightDerivedFunctor_obj_singleFunctor_obj S.X₃
    exact (isZero_of_isGE _ 0 n (by lia)).epi _
  · exact (HomologySequence.epi_homologyMap_mor₂_iff _
      (F.rightDerivedFunctor.map_distinguished _ hS.singleTriangle_distinguished) n (n + 1)).2
      ((F.isZero_homology_rightDerivedFunctor hF hn).eq_of_tgt _ _)

/-- If the higher derived functors of `F` vanish on `X₁`, then `RF(X₂) ⟶ RF(X₃)` is an isomorphism
on cohomology in nonzero degrees. -/
private lemma isIso_homology_map_rightDerivedFunctor_map {n : ℤ} (hn : n ≠ 0) :
    IsIso ((homologyFunctor D n).map
      (F.rightDerivedFunctor.map ((singleFunctor C 0).map S.g))) := by
  have := F.epi_homology_map_rightDerivedFunctor_map hS hF n
  have : Mono ((homologyFunctor D n).map
      (F.rightDerivedFunctor.map ((singleFunctor C 0).map S.g))) :=
    (HomologySequence.mono_homologyMap_mor₂_iff _
      (F.rightDerivedFunctor.map_distinguished _ hS.singleTriangle_distinguished) n).2
      ((F.isZero_homology_rightDerivedFunctor hF hn).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

end

/-- **The triangle of a derived functor on a pullback square.** Let `F` be left exact and let
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence with `RⁿF(X₁) = 0` for all `n > 0`. If `P` is the
pullback of `F(X₂) ⟶ F(X₃)` along `s : R ⟶ F(X₃)`, then there is a unique connecting morphism for
which `P[0] ⟶ RF(X₂[0]) ⊞ R[0] ⟶ RF(X₃[0]) ⟶ P[0]⟦1⟧` is a distinguished triangle. -/
theorem existsUnique_pullbackTriangle_distinguished [PreservesFiniteLimits F] {S : ShortComplex C}
    (hS : S.ShortExact) {φ : P ⟶ F.obj S.X₂} {r : P ⟶ R} {s : R ⟶ F.obj S.X₃}
    (sq : IsPullback φ r (F.map S.g) s)
    (hF : ∀ q : ℕ, IsZero ((F.rightDerived (q + 1)).obj S.X₁)) :
    ∃! δ : F.rightDerivedFunctor.obj ((singleFunctor C 0).obj S.X₃) ⟶
        ((singleFunctor D 0).obj P)⟦(1 : ℤ)⟧,
      Triangle.mk (F.pullbackTriangleMor₁ φ r) (F.pullbackTriangleMor₂ S.g s) δ ∈
        distTriang (DerivedCategory D) := by
  have := F.isGE_rightDerivedFunctor_obj_singleFunctor_obj S.X₃
  have sq' := commSq_rightDerivedFunctor sq.toCommSq
  refine existsUnique_distinguished_of_isPullback_homology sq' (fun i ↦ ?_)
    (F.epi_homology_map_rightDerivedFunctor_map hS hF) 0
  rcases eq_or_ne i 0 with rfl | hi
  · exact F.isPullback_homology_zero sq
  · have := F.isIso_homology_map_rightDerivedFunctor_map hS hF hi
    have := (isZero_homologyFunctor_obj_singleFunctor_obj P hi).isIso
      (isZero_homologyFunctor_obj_singleFunctor_obj R hi)
      ((homologyFunctor D i).map ((singleFunctor D 0).map r))
    exact .of_vert_isIso ((homologyFunctor D i).map_commSq sq')

/-- The connecting morphism of the triangle `P[0] ⟶ RF(M[0]) ⊞ R[0] ⟶ RF(N[0]) ⟶ P[0]⟦1⟧` is
natural in the square formed by `P`, `F(M)`, `R` and `F(N)`. -/
theorem pullbackTriangle_connecting_naturality {M' N' : C} {P' R' : D} {g : M ⟶ N} {g' : M' ⟶ N'}
    {φ : P ⟶ F.obj M} {r : P ⟶ R} {s : R ⟶ F.obj N}
    {φ' : P' ⟶ F.obj M'} {r' : P' ⟶ R'} {s' : R' ⟶ F.obj N'}
    {δ : F.rightDerivedFunctor.obj ((singleFunctor C 0).obj N) ⟶
      ((singleFunctor D 0).obj P)⟦(1 : ℤ)⟧}
    {δ' : F.rightDerivedFunctor.obj ((singleFunctor C 0).obj N') ⟶
      ((singleFunctor D 0).obj P')⟦(1 : ℤ)⟧}
    (h : Triangle.mk (F.pullbackTriangleMor₁ φ r) (F.pullbackTriangleMor₂ g s) δ ∈
      distTriang (DerivedCategory D))
    (h' : Triangle.mk (F.pullbackTriangleMor₁ φ' r') (F.pullbackTriangleMor₂ g' s') δ' ∈
      distTriang (DerivedCategory D))
    {a : P ⟶ P'} {m : M ⟶ M'} {n : N ⟶ N'} {c : R ⟶ R'}
    (hφ : φ ≫ F.map m = a ≫ φ') (hr : r ≫ c = a ≫ r') (hg : g ≫ n = m ≫ g')
    (hs : s ≫ F.map n = c ≫ s') :
    δ ≫ ((singleFunctor D 0).map a)⟦(1 : ℤ)⟧' =
      F.rightDerivedFunctor.map ((singleFunctor C 0).map n) ≫ δ' := by
  have := F.isGE_rightDerivedFunctor_obj_singleFunctor_obj N'
  have : (((singleFunctor D 0).obj P)⟦(1 : ℤ)⟧).IsLE (-1) :=
    TStructure.t.isLE_shift _ 0 1 (-1)
  refine Triangle.comm₃_of_comm₁_of_comm₂ h h'
    (fun (k : ((singleFunctor D 0).obj P)⟦(1 : ℤ)⟧ ⟶
      F.rightDerivedFunctor.obj ((singleFunctor C 0).obj N')) ↦ TStructure.t.zero k (-1) 0)
    (b := biprod.map (F.rightDerivedFunctor.map ((singleFunctor C 0).map m))
      ((singleFunctor D 0).map c)) ?_ ?_
  · apply biprod.hom_ext
    · simp only [Triangle.mk_mor₁, pullbackTriangleMor₁, Category.assoc, biprod.map_fst,
        biprod.lift_fst_assoc, biprod.lift_fst, ← rightDerivedFunctorSingleUnit_naturality]
      rw [← Functor.map_comp_assoc, hφ, Functor.map_comp_assoc]
    · simp only [Triangle.mk_mor₁, pullbackTriangleMor₁, Category.assoc, biprod.map_snd,
        biprod.lift_snd_assoc, biprod.lift_snd, ← Functor.map_comp, hr]
  · apply biprod.hom_ext'
    · simp only [Triangle.mk_mor₂, biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc,
        ← Functor.map_comp, hg]
    · simp only [Triangle.mk_mor₂, biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc,
        Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc,
        ← rightDerivedFunctorSingleUnit_naturality]
      rw [← Functor.map_comp_assoc, hs, Functor.map_comp_assoc]

end CategoryTheory.Functor
