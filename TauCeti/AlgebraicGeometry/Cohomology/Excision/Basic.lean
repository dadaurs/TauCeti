/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Unit
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Excisive squares of schemes

Let `e ≫ f = q ≫ i` be a commutative square of schemes

```text
E --e--> X
|q       |f
Z --i--> Y
```

and `P` a sheaf of modules on `Y`. Pulling back sections gives a commutative square of sheaves of
modules on `Y`

```text
P ------------> f_* f^* P
|                   |
i_* i^* P ----> f_* e_* e^* f^* P
```

whose maps out of `P` are the units `AlgebraicGeometry.Scheme.Modules.res` of the
pullback-pushforward adjunctions, and whose lower map `AlgebraicGeometry.Scheme.Modules.resSquare`
is pullback along `q` followed by the identification `q^* i^* P ≅ e^* f^* P`. The square is
*excisive* for `P` (`AlgebraicGeometry.Scheme.Modules.IsExcisive`) if the square of sheaves is
cartesian and the kernel of `f^* P ⟶ e_* e^* f^* P` has no higher direct images on `Y`. When `e` and
`i` are closed immersions, so that restriction to `E` and to `Z` is surjective
(`AlgebraicGeometry.Scheme.Modules.epi_pullbackPushforwardAdjunction_unit_app`), these conditions
produce the long exact sequence relating the cohomology of `P`, `f^* P`, `i^* P` and `e^* f^* P`,
which is constructed in `TauCeti.AlgebraicGeometry.Cohomology.Excision.LongExactSequence`.

The motivating example is the perfection of an abstract blowup square in characteristic `p`, with
`P` a vector bundle, for which the fibre sequence is [BS17, Lemma 4.6 (i)].

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.squareIso`: the isomorphism `q^* i^* P ≅ e^* f^* P`;
* `AlgebraicGeometry.Scheme.Modules.resSquare`: the restriction `i_* i^* P ⟶ f_* e_* e^* f^* P`,
  computed on sections by `AlgebraicGeometry.Scheme.Modules.resSquare_app_apply` and natural in `P`
  (`AlgebraicGeometry.Scheme.Modules.resSquare_naturality`);
* `AlgebraicGeometry.Scheme.Modules.res_comp_map_res`: the square of restrictions commutes;
* `AlgebraicGeometry.Scheme.Modules.IsExcisive`: excisive squares.

## References

* [BS17] B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Lemma 4.6.
-/

public section

open CategoryTheory Limits
open TauCeti.AlgebraicGeometry (preimage_preimage_eq_of_comp_eq)

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

/-- For a commutative square `e ≫ f = q ≫ i` of schemes, the isomorphism `q^* i^* P ≅ e^* f^* P`
(`Scheme.Modules.pullbackCompIsoOfCommSq`), with its source and target written as iterated
pullbacks of `P` instead of as values of composite functors. -/
abbrev squareIso (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    (pullback q).obj ((pullback i).obj P) ≅ (pullback e).obj ((pullback f).obj P) :=
  (pullbackCompIsoOfCommSq ⟨w.symm⟩).app P

/-- The isomorphism `q^* i^* P ≅ e^* f^* P` is natural in the sheaf of modules. -/
@[reassoc]
lemma squareIso_naturality (w : e ≫ f = q ≫ i) {P P' : Y.Modules} (a : P ⟶ P') :
    (pullback q).map ((pullback i).map a) ≫ (squareIso w P').hom =
      (squareIso w P).hom ≫ (pullback e).map ((pullback f).map a) :=
  (pullbackCompIsoOfCommSq ⟨w.symm⟩).hom.naturality a

/-- For a commutative square `e ≫ f = q ≫ i` of schemes, the restriction
`i_* i^* P ⟶ f_* e_* e^* f^* P`: pullback along `q`, followed by `q^* i^* P ≅ e^* f^* P`. -/
def resSquare (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    (pushforward i).obj ((pullback i).obj P) ⟶
      (pushforward f).obj ((pushforward e).obj ((pullback e).obj ((pullback f).obj P))) :=
  (pushforward i).map (res q ((pullback i).obj P) ≫
      (pushforward q).map (squareIso w P).hom) ≫
    (pushforwardComp q i).hom.app _ ≫ (pushforwardCongr w.symm).hom.app _ ≫
      (pushforwardComp e f).inv.app _

/-- The definition of `resSquare` through the identifications `i_* q_* = (q ≫ i)_* = f_* e_*`. -/
lemma resSquare_def (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    resSquare w P =
      (pushforward i).map (res q ((pullback i).obj P) ≫
          (pushforward q).map (squareIso w P).hom) ≫
        (pushforwardComp q i).hom.app _ ≫ (pushforwardCongr w.symm).hom.app _ ≫
          (pushforwardComp e f).inv.app _ :=
  (rfl)

/-- On sections, `resSquare` is pullback along `q` followed by `q^* i^* P ≅ e^* f^* P`. -/
lemma resSquare_app_apply (w : e ≫ f = q ≫ i) (P : Y.Modules) (V : Y.Opens)
    (s : Γ((pullback i).obj P, i ⁻¹ᵁ V)) :
    (resSquare w P).app V s =
      (squareIso w P).hom.app (e ⁻¹ᵁ f ⁻¹ᵁ V)
        (q.pullbackSectionsLE _ (i ⁻¹ᵁ V) (e ⁻¹ᵁ f ⁻¹ᵁ V)
          (preimage_preimage_eq_of_comp_eq w V).ge s) := by
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  refine Eq.trans ?_ (Scheme.Modules.Hom.naturality_apply (squareIso w P).hom _ _).symm
  simp only [resSquare, Hom.comp_app, pushforwardComp_hom_app_app, pushforwardComp_inv_app_app,
    pushforwardCongr_hom_app_app, Scheme.Hom.pullbackSections_apply]
  -- Both sides now apply the same restriction to the same section; the left one is typed by the
  -- sections of the iterated pushforward over `V`.
  rfl

/-- `resSquare` is natural in the sheaf of modules. -/
@[reassoc]
lemma resSquare_naturality (w : e ≫ f = q ≫ i) {P P' : Y.Modules} (a : P ⟶ P') :
    (pushforward i).map ((pullback i).map a) ≫ resSquare w P' = resSquare w P ≫
      (pushforward f).map ((pushforward e).map ((pullback e).map ((pullback f).map a))) := by
  refine hom_ext _ _ fun V ↦ ?_
  ext s
  have h₁ := resSquare_app_apply w P' V (((pullback i).map a).app (i ⁻¹ᵁ V) s)
  have h₂ := resSquare_app_apply w P V s
  have h₃ := q.pullbackSectionsLE_naturality _ _ _ (preimage_preimage_eq_of_comp_eq w V).ge
    ((pullback i).map a) s
  have h₄ := congrArg (fun φ ↦ φ.app (e ⁻¹ᵁ f ⁻¹ᵁ V) (q.pullbackSectionsLE _ (i ⁻¹ᵁ V) _
    (preimage_preimage_eq_of_comp_eq w V).ge s)) (squareIso_naturality w a)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at h₄ ⊢
  exact h₁.trans (((congrArg _ h₃).symm.trans h₄).trans (congrArg _ h₂.symm))

/-- **The square of restrictions commutes**: restricting `P` to `X` and then to `E` is restricting
it to `Z` and then to `E`. -/
@[reassoc]
theorem res_comp_map_res (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    res f P ≫ (pushforward f).map (res e ((pullback f).obj P)) = res i P ≫ resSquare w P := by
  refine hom_ext _ _ fun V ↦ ?_
  ext s
  have h := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE ⟨w.symm⟩ P V _ le_rfl _ le_rfl
    (e ⁻¹ᵁ f ⁻¹ᵁ V) (preimage_preimage_eq_of_comp_eq w V).ge le_rfl s
  simp only [Scheme.Hom.pullbackSectionsLE_self] at h
  simp only [Hom.comp_app, ConcreteCategory.comp_apply, res_app_apply]
  refine Eq.trans ?_ (h.symm.trans (resSquare_app_apply w P V (i.pullbackSections P V s)).symm)
  exact res_app_apply e _ (f ⁻¹ᵁ V) _

/-- A commutative square `e ≫ f = q ≫ i` of schemes is **excisive** for a sheaf of modules `P` on
`Y` if the square of the restrictions of `P` to `X`, `Z` and `E` is cartesian, and the kernel of the
restriction of `f^* P` to `E` has no higher direct images on `Y`. The definition is meant for closed
immersions `e` and `i`, for which the restrictions to `E` and to `Z` are surjective. -/
structure IsExcisive (w : e ≫ f = q ≫ i) (P : Y.Modules) : Prop where
  /-- The square of restrictions of `P` is cartesian. -/
  isPullback : IsPullback (res f P) (res i P)
    ((pushforward f).map (res e ((pullback f).obj P))) (resSquare w P)
  /-- The kernel of `f^* P ⟶ e_* e^* f^* P` has no higher direct images along `f`. -/
  isZero_higherDirectImage : ∀ n : ℕ,
    IsZero ((f.higherDirectImage (n + 1)).obj (kernel (res e ((pullback f).obj P))))

end AlgebraicGeometry.Scheme.Modules
