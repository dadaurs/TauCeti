/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Abelian.CommSq
import TauCeti.CategoryTheory.Abelian.CommSq.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Basic

/-!
# Distinguished triangles from short exact sequences in cohomology

Let `X₁ ⟶ X₂ ⟶ X₃` be composable morphisms with zero composite in the derived category of an
abelian category, that is, a short complex. If the sequence
`0 ⟶ Hⁿ(X₁) ⟶ Hⁿ(X₂) ⟶ Hⁿ(X₃) ⟶ 0` is short exact for every `n`, then the two morphisms are the
first two morphisms of a distinguished triangle
(`DerivedCategory.exists_distinguished_of_shortExact_homology`). The connecting morphism
`X₃ ⟶ X₁⟦1⟧` is not unique in general. It is unique when `X₁` is `≤ n` and `X₃` is `≥ n` for some
`n` (`DerivedCategory.existsUnique_distinguished_of_shortExact_homology`), for instance when `X₁`
is an object placed in degree `0` and `X₃` has no cohomology in negative degrees.

For the Mayer–Vietoris sequence `X ⟶ Y ⊞ Z ⟶ W` of a commutative square, the hypothesis holds when
every `Hⁱ` turns the square into a pullback square and `Y ⟶ W` into an epimorphism
(`DerivedCategory.existsUnique_distinguished_of_isPullback_homology`).
-/

public section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {S : ShortComplex (DerivedCategory C)}

/-- A short complex `X₁ ⟶ X₂ ⟶ X₃` in the derived category, for which all the sequences
`0 ⟶ Hⁿ(X₁) ⟶ Hⁿ(X₂) ⟶ Hⁿ(X₃) ⟶ 0` are short exact, extends to a distinguished triangle. -/
theorem exists_distinguished_of_shortExact_homology
    (hS : ∀ n : ℤ, (S.map (homologyFunctor C n)).ShortExact) :
    ∃ δ : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧, Triangle.mk S.f S.g δ ∈ distTriang (DerivedCategory C) := by
  obtain ⟨Z, p, δ, hT⟩ := distinguished_cocone_triangle S.f
  -- `S.g` factors through the cone `Z` of `S.f`, and it suffices that `Z ⟶ S.X₃` is invertible
  obtain ⟨φ, hφ⟩ : ∃ φ : Z ⟶ S.X₃, S.g = p ≫ φ := Triangle.yoneda_exact₂ _ hT S.g S.zero
  suffices IsIso φ from ⟨inv φ ≫ δ, by
    simpa [hφ] using distinguished_mk_of_iso hT (Iso.refl _) (Iso.refl _) (asIso φ)⟩
  rw [isIso_iff]
  intro n
  have hf (m : ℤ) : Mono ((homologyFunctor C m).map S.f) := (hS m).mono_f
  have hp : Epi ((homologyFunctor C n).map p) :=
    (HomologySequence.epi_homologyMap_mor₂_iff _ hT n (n + 1)).2
      ((HomologySequence.mono_homologyMap_mor₁_iff _ hT n (n + 1)).1 (hf _))
  -- `Hⁿ(Z)` and `Hⁿ(S.X₃)` are both the cokernel of `Hⁿ(S.f)`
  have := (hS n).epi_g
  have : Epi ((homologyFunctor C n).map (Triangle.mk S.f p δ).mor₂) := hp
  have hZ := (HomologySequence.exact₂ _ hT n).gIsCokernel
  have hX₃ := (hS n).exact.gIsCokernel
  let e := hZ.coconePointUniqueUpToIso hX₃
  have he : (homologyFunctor C n).map p ≫ e.hom = (homologyFunctor C n).map S.g :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hZ hX₃ WalkingParallelPair.one
  have : (homologyFunctor C n).map φ = e.hom := by
    rw [hφ, Functor.map_comp] at he
    exact ((cancel_epi _).1 he).symm
  rw [this]
  infer_instance

/-- A short complex `X₁ ⟶ X₂ ⟶ X₃` in the derived category, with `X₁ ≤ n` and `X₃ ≥ n`, for which
all the sequences `0 ⟶ Hⁱ(X₁) ⟶ Hⁱ(X₂) ⟶ Hⁱ(X₃) ⟶ 0` are short exact, extends to a distinguished
triangle for a unique connecting morphism. -/
theorem existsUnique_distinguished_of_shortExact_homology
    (hS : ∀ i : ℤ, (S.map (homologyFunctor C i)).ShortExact)
    (n : ℤ) [S.X₁.IsLE n] [S.X₃.IsGE n] :
    ∃! δ : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧, Triangle.mk S.f S.g δ ∈ distTriang (DerivedCategory C) :=
  existsUnique_of_exists_of_unique (exists_distinguished_of_shortExact_homology hS)
    fun _ _ h h' ↦ TStructure.t.mor₃_eq_of_distTriang n h h'

/-- **Mayer–Vietoris triangles from pullback squares in cohomology.** Let
```
X --t--> Y
|        |
l        r
v        v
Z --b--> W
```
be a commutative square in the derived category with `X ≤ n` and `W ≥ n`. If for every `i` the
square of the `Hⁱ` is a pullback square and `Hⁱ(r)` is an epimorphism, then there is a unique
connecting morphism `W ⟶ X⟦1⟧` for which `X ⟶ Y ⊞ Z ⟶ W ⟶ X⟦1⟧`, with first two morphisms
`(t, l)` and `(r, -b)`, is a distinguished triangle. -/
theorem existsUnique_distinguished_of_isPullback_homology {X Y Z W : DerivedCategory C}
    {t : X ⟶ Y} {l : X ⟶ Z} {r : Y ⟶ W} {b : Z ⟶ W} (sq : CommSq t l r b)
    (h : ∀ i : ℤ, IsPullback ((homologyFunctor C i).map t) ((homologyFunctor C i).map l)
      ((homologyFunctor C i).map r) ((homologyFunctor C i).map b))
    (hr : ∀ i : ℤ, Epi ((homologyFunctor C i).map r)) (n : ℤ) [X.IsLE n] [W.IsGE n] :
    ∃! δ : W ⟶ X⟦(1 : ℤ)⟧,
      Triangle.mk (biprod.lift t l) (biprod.desc r (-b)) δ ∈ distTriang (DerivedCategory C) := by
  have : sq.shortComplex'.X₁.IsLE n := ‹X.IsLE n›
  have : sq.shortComplex'.X₃.IsGE n := ‹W.IsGE n›
  refine existsUnique_distinguished_of_shortExact_homology (S := sq.shortComplex') (fun i ↦ ?_) n
  -- the functor `Hⁱ` commutes with the biproduct of the short complex attached to a square
  let e : sq.shortComplex'.map (homologyFunctor C i) ≅ (h i).shortComplex' :=
    ((homologyFunctor C i).mapShortComplex.mapIso sq.shortComplexIsoShortComplex').symm ≪≫
      sq.shortComplexMapIso ≪≫ (h i).shortComplexIsoShortComplex'
  exact ShortComplex.shortExact_of_iso e.symm
    { exact := (h i).exact_shortComplex'
      mono_f := (h i).mono_shortComplex'_f
      epi_g := epi_of_epi_fac (biprod.inl_desc _ _) }

end DerivedCategory
