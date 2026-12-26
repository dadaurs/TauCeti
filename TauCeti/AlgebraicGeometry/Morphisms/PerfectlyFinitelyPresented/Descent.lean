/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.PerfectlyFinitelyPresented.Stability
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Limit
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.UniversalProperty

/-!
# Descent of perfectly finitely presented schemes to a stage of a limit

Let `D` be a cofiltered system of perfect quasi-compact quasi-separated schemes over `𝔽_p` with
affine transition maps, with limit `c.pt`; the limit in schemes is perfect. Then the category of
perfect schemes perfectly finitely presented over the limit is the colimit of the corresponding
categories over the members of `D` (Bhatt–Scholze 2017, Proposition 3.12). We prove this in terms of
objects and morphisms:

* every perfect scheme perfectly finitely presented over the limit is the base change of one over a
  member of `D`: a finitely presented model over the limit descends to a member, and the base change
  of the perfection of the descended model is the perfection of the model;
* morphisms between base changes to the limit come from a later stage, uniquely up to passing to a
  still later stage, since perfectly finitely presented morphisms commute with cofiltered limits of
  perfect schemes.

## Main results

* `AlgebraicGeometry.PerfectlyFinitelyPresented.exists_isPullback`: descent of objects.
* `AlgebraicGeometry.PerfectlyFinitelyPresented.exists_pullbackMap_comp_eq`,
  `AlgebraicGeometry.PerfectlyFinitelyPresented.exists_pullbackSnd_comp_eq`: descent of morphisms.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Proposition 3.12.
* The Stacks Project, [Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM), descent of finitely
  presented schemes.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.PerfectlyFinitelyPresented

variable {p : ℕ} [Fact p.Prime] {I : Type u} [Category.{u} I] [IsCofiltered I]
  {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
  [hD : ∀ i, Scheme.IsPerfect (D.obj i) p] {c : Cone D} (hc : IsLimit c)

/-- The base change to the later stages of a scheme over `D i`, as a system of schemes over `D i`.
-/
private noncomputable def pullbackOverToBase (D : I ⥤ Scheme.{u}) {i : I} {Z : Scheme.{u}}
    (g : Z ⟶ D.obj i) : D.pullbackOver g ⟶ (Functor.const (Over i)).obj (D.obj i) where
  app k := pullback.fst (D.map k.hom) g ≫ D.map k.hom
  naturality k l h := by simp [← Functor.map_comp]

include hc

/-- **Perfectly finitely presented schemes over a limit come from a stage.** Let `c` be the limit of
a cofiltered system `D` of perfect quasi-compact quasi-separated schemes with affine transition
maps. Every perfect scheme `X` perfectly finitely presented over `c.pt` is the base change of a
perfect scheme perfectly finitely presented over a member of `D`. Bhatt–Scholze 2017, Proposition
3.12, essential surjectivity. -/
theorem exists_isPullback {X : Scheme.{u}} [X.IsPerfect p] (f : X ⟶ c.pt)
    [PerfectlyFinitelyPresented p f] :
    ∃ (i : I) (Z : Scheme.{u}) (g : Z ⟶ D.obj i) (a : X ⟶ Z), Z.IsPerfect p ∧
      PerfectlyFinitelyPresented p g ∧ IsPullback a f g (c.π.app i) := by
  have := IsCofiltered.nonempty (C := I)
  let i₀ : I := Classical.arbitrary I
  have : c.pt.IsPerfect p := Scheme.isPerfect_of_isLimit hc hD
  have := isAffineHom_π_app D c hc i₀
  have : CompactSpace c.pt := QuasiCompact.compactSpace_of_compactSpace (c.π.app i₀)
  have : QuasiSeparatedSpace c.pt := quasiSeparatedSpace_of_quasiSeparated (c.π.app i₀)
  obtain ⟨X₀, f₀, π, -, _, _, _, _, rfl⟩ := exists_model (p := p) f
  obtain ⟨i, -, W, w, _, _, _, a₀, h⟩ := hc.exists_isPullback_of_finitePresentation i₀ f₀
  have hW : (p : Γ(W, ⊤)) = 0 :=
    Scheme.natCast_eq_zero_of_hom w Scheme.IsPerfect.natCast_eq_zero
  -- The base change of `W^perf` is perfect and lies over `X₀` by a universal homeomorphism.
  let g : W.perfection p hW ⟶ D.obj i := W.fromPerfection p hW ≫ w
  have hg : LocallyPerfectlyFinitelyPresented p g :=
    .of_model Scheme.IsPerfect.natCast_eq_zero _ _
  have h' : IsPullback (pullback.fst (W.fromPerfection p hW) a₀)
      (pullback.snd (W.fromPerfection p hW) a₀ ≫ f₀) g (c.π.app i) :=
    ((IsPullback.of_hasPullback _ _).flip.paste_horiz h.flip).flip
  have : (pullback (W.fromPerfection p hW) a₀).IsPerfect p := .of_etale h'.isoPullback.hom
  obtain ⟨e, he⟩ := Scheme.IsPerfect.exists_iso_hom_comp_eq p π
    (pullback.snd (W.fromPerfection p hW) a₀)
  refine ⟨i, _, g, e.hom ≫ pullback.fst _ _, inferInstance, { toQuasiCompact := inferInstance },
    h'.of_iso e.symm (.refl _) (.refl _) (.refl _) (by simp) ?_ (by simp) (by simp)⟩
  rw [← he]
  simp

variable {i : I} {Z Z' : Scheme.{u}} [Z.IsPerfect p]
  (g : Z ⟶ D.obj i) [QuasiCompact g] (g' : Z' ⟶ D.obj i)
  [LocallyPerfectlyFinitelyPresented p g']

include hD

/-- **Morphisms over a limit come from a stage.** Let `Z` and `Z'` be schemes over the member `D i`,
with `Z` perfect, quasi-compact and quasi-separated and `Z'` locally perfectly finitely presented
over `D i`. Every morphism `φ` over `D i` from the base change of `Z` to the limit to
`Z'`, equivalently every morphism over the limit between the base changes of `Z` and `Z'`, is
induced by a morphism `ψ` on the base change of `Z` to a later stage. Bhatt–Scholze 2017,
Proposition 3.12, fullness. -/
theorem exists_pullbackMap_comp_eq [QuasiSeparated g] (φ : pullback (c.π.app i) g ⟶ Z')
    (hφ : φ ≫ g' = pullback.fst _ _ ≫ c.π.app i) :
    ∃ (j : I) (h : j ⟶ i) (ψ : pullback (D.map h) g ⟶ Z'),
      ψ ≫ g' = pullback.fst _ _ ≫ D.map h ∧
        pullback.map _ _ _ _ (c.π.app j) (𝟙 Z) (𝟙 _) (by simp) (by simp) ≫ ψ = φ := by
  have (k : Over i) : Scheme.IsPerfect ((D.pullbackOver g).obj k) p :=
    inferInstanceAs (Scheme.IsPerfect (pullback (D.map k.hom) g) p)
  obtain ⟨k, ψ, h₁, h₂⟩ := LocallyPerfectlyFinitelyPresented.exists_π_app_comp_eq (p := p)
    (hc.pullbackOver g) (pullbackOverToBase D g) (f := g') (a := φ)
    (fun k ↦ by simp [pullbackOverToBase, hφ])
    (Scheme.natCast_eq_zero_of_hom g' Scheme.IsPerfect.natCast_eq_zero)
  exact ⟨k.left, k.hom, ψ, h₂, h₁⟩

omit [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- **Morphisms over a stage that agree on the limit agree at a later stage.** Let `Z` and `Z'` be
schemes over the member `D i`, with `Z` perfect and quasi-compact and `Z'` locally perfectly
finitely presented over `D i`. Two morphisms `Z ⟶ Z'` over `D i` that agree after base change to the
limit agree after base change to a later stage. Bhatt–Scholze 2017, Proposition 3.12, faithfulness.
-/
theorem exists_pullbackSnd_comp_eq (φ φ' : Z ⟶ Z') (hφ : φ ≫ g' = g) (hφ' : φ' ≫ g' = g)
    (h : pullback.snd (c.π.app i) g ≫ φ = pullback.snd (c.π.app i) g ≫ φ') :
    ∃ (j : I) (h : j ⟶ i), pullback.snd (D.map h) g ≫ φ = pullback.snd (D.map h) g ≫ φ' := by
  have (k : Over i) : Scheme.IsPerfect ((D.pullbackOver g).obj k) p :=
    inferInstanceAs (Scheme.IsPerfect (pullback (D.map k.hom) g) p)
  obtain ⟨k, h, e⟩ := LocallyPerfectlyFinitelyPresented.exists_map_comp_eq (p := p)
    (hc.pullbackOver g) (Scheme.natCast_eq_zero_of_hom g' Scheme.IsPerfect.natCast_eq_zero)
    (pullbackOverToBase D g) g' (i := .mk (𝟙 i)) (pullback.snd _ _ ≫ φ) (pullback.snd _ _ ≫ φ')
    (by rw [Category.assoc, hφ]; exact pullback.condition.symm)
    (by rw [Category.assoc, hφ']; exact pullback.condition.symm) (by simpa using h)
  exact ⟨k.left, k.hom, by simpa using e⟩

end AlgebraicGeometry.PerfectlyFinitelyPresented
