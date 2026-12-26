/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.PerfectlyFinitelyPresented.Model
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.AffineHom
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.AffineSections
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.UniversalProperty

/-!
# Characterizations of perfectly finitely presented morphisms

For a morphism `f : X ⟶ Y` of quasi-compact quasi-separated schemes with `X` perfect the following
conditions are equivalent (Bhatt–Scholze 2017, Proposition 3.11, for `Y` perfect as well):

1. `X` is covered by affine opens `Spec A` mapping into affine opens `Spec B` of `Y` such that `A`
   is the perfection of a finitely presented `B`-algebra; this is the definition of
   `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented`;
2. the same holds for all affine opens `Spec A` of `X` mapping into an affine open `Spec B` of `Y`;
3. for every cofiltered system `D` of perfect quasi-compact quasi-separated `Y`-schemes with affine
   transition maps, `colim Hom_Y (D i, X) ⟶ Hom_Y (lim D i, X)` is a bijection.

The equivalence of the first two conditions needs no quasi-compactness. For the second condition,
the morphism `Spec A ⟶ Spec B` has a finitely presented model, whose perfection `Spec A` is affine;
hence the model is affine.

## Main results

* `AlgebraicGeometry.locallyPerfectlyFinitelyPresented_iff_forall_appLE`: equivalence of the first
  two conditions.
* `AlgebraicGeometry.locallyPerfectlyFinitelyPresented_iff_forall_preservesColimit`: equivalence of
  the first and the third condition.
* `AlgebraicGeometry.locallyPerfectlyFinitelyPresented_SpecMap_iff`: the case of a ring map.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Proposition 3.11.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime] {X Y : Scheme.{u}} (f : X ⟶ Y)

namespace LocallyPerfectlyFinitelyPresented

/-- **A locally perfectly finitely presented morphism from a perfect scheme is perfectly finitely
presented on all affine opens.** Bhatt–Scholze 2017, Proposition 3.11, (i) implies (ii). -/
theorem perfectlyFinitePresentation_appLE [X.IsPerfect p] [LocallyPerfectlyFinitelyPresented p f]
    {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) :
    (f.appLE U V e).hom.PerfectlyFinitePresentation p := by
  have : IsAffine U := hU
  have : IsAffine V := hV
  -- The restriction `V ⟶ U` of `f` has a finitely presented model `X₀`, which is affine.
  have := resLE (p := p) Scheme.IsPerfect.natCast_eq_zero f e
  obtain ⟨X₀, f₀, π, hX₀, _, _, _, _, h⟩ := exists_model_of_qcqs (p := p) (f.resLE U V e)
  have := Scheme.IsPerfect.isIso_homPerfectionEquiv_symm π hX₀
  have : IsAffine X₀ := (X₀.isAffine_perfection_iff p hX₀).1
    (.of_isIso (inv ((X₀.homPerfectionEquiv p hX₀ _).symm π)))
  have : IsPRadical (π.app ⊤).hom p :=
    (isAffineOpen_top X₀).isPRadical_app π Scheme.IsPerfect.natCast_eq_zero
  let φ : Γ(V, π ⁻¹ᵁ ⊤) ⟶ Γ(X, V) := V.topIso.hom
  have : IsPRadical φ.hom p := .of_bijective V.topIso.commRingCatIsoToRingEquiv.bijective
  have hU' : ⊤ ≤ (f₀ ≫ U.ι) ⁻¹ᵁ U := by simp
  have hV' : ⊤ ≤ (V.ι ≫ f) ⁻¹ᵁ U := fun x _ ↦ e x.property
  have hι : (V.ι ≫ f).appLE U ⊤ hV' ≫ V.topIso.hom = f.appLE U V e := by
    have h₁ : V.ι.appLE V ⊤ (by simp) ≫ V.topIso.hom = 𝟙 _ := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
      exact (X.presheaf.map_comp _ _).symm.trans (X.presheaf.map_id _)
    rw [← Scheme.Hom.appLE_comp_appLE V.ι f U V ⊤ e (by simp), Category.assoc, h₁, Category.comp_id]
  have key : f.appLE U V e = ((f₀ ≫ U.ι).appLE U ⊤ hU' ≫ π.app ⊤) ≫ φ := by
    rw [← π.appLE_eq_app, Scheme.Hom.appLE_comp_appLE]
    simp only [reassoc_of% h, Scheme.Hom.resLE_comp_ι]
    exact hι.symm
  exact key ▸ (RingHom.PerfectlyFinitePresentation.of_isPRadical
    ((f₀ ≫ U.ι).finitePresentation_appLE hU (isAffineOpen_top X₀) hU')
      (π.app ⊤).hom).comp_isPRadical φ.hom

/-- A morphism `f : X ⟶ Y` with `X` perfect is locally perfectly finitely presented if and only if
for all affine opens `Spec A` of `X` mapping into an affine open `Spec B` of `Y` the ring map
`B → A` is perfectly finitely presented. Bhatt–Scholze 2017, Proposition 3.11, equivalence of (i)
and (ii). -/
theorem _root_.AlgebraicGeometry.locallyPerfectlyFinitelyPresented_iff_forall_appLE
    [X.IsPerfect p] : LocallyPerfectlyFinitelyPresented p f ↔
      ∀ (U : Y.affineOpens) (V : X.affineOpens) (e : V.val ≤ f ⁻¹ᵁ U.val),
        (f.appLE U V e).hom.PerfectlyFinitePresentation p := by
  refine ⟨fun _ U V e ↦ perfectlyFinitePresentation_appLE f U.property V.property e,
    fun h ↦ ⟨fun x ↦ ?_⟩⟩
  obtain ⟨U, V, hU, hV, hxV, hVU⟩ := f.exists_isAffineOpen_le_preimage x
  exact ⟨⟨U, hU⟩, ⟨V, hV⟩, hxV, hVU, h _ _ _⟩

/-- For a perfect ring `B` over `𝔽_p`, the morphism `Spec B ⟶ Spec A` given by a ring map `A ⟶ B` is
locally perfectly finitely presented if and only if the ring map is perfectly finitely presented. -/
theorem _root_.AlgebraicGeometry.locallyPerfectlyFinitelyPresented_SpecMap_iff
    {A B : CommRingCat.{u}} [PerfectRing B p] (hB : (p : B) = 0) (φ : A ⟶ B) :
    LocallyPerfectlyFinitelyPresented p (Spec.map φ) ↔ φ.hom.PerfectlyFinitePresentation p := by
  have : (Spec B).IsPerfect p := (Scheme.isPerfect_Spec_iff B).2 ⟨hB, ‹_›⟩
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · have h := perfectlyFinitePresentation_appLE (p := p) (Spec.map φ) (isAffineOpen_top (Spec A))
      (isAffineOpen_top (Spec B)) le_top
    have hφ : φ = ((Scheme.ΓSpecIso A).inv ≫ (Spec.map φ).appLE ⊤ ⊤ le_top) ≫
        (Scheme.ΓSpecIso B).hom := by
      have h : (Spec.map φ).appLE ⊤ ⊤ le_top = (Spec.map φ).appTop := (Spec.map φ).appLE_eq_app
      rw [h, Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    have : IsPRadical (Scheme.ΓSpecIso B).hom.hom p :=
      .of_bijective (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.bijective
    exact hφ ▸ (h.comp_finitePresentation (.of_bijective
      (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.bijective)).comp_isPRadical _
  · obtain ⟨A₀, _, g₀, ψ, hg₀, _, h⟩ :=
      RingHom.perfectlyFinitePresentation_iff_exists_isPRadical.1 h
    have : IsPRadical (CommRingCat.ofHom ψ).hom p := ‹_›
    have := IsUniversalHomeomorphism.SpecMap_of_isPRadical (CommRingCat.ofHom ψ) p hB
    have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom g₀)) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 hg₀
    rw [show φ = CommRingCat.ofHom g₀ ≫ CommRingCat.ofHom ψ from CommRingCat.hom_ext h.symm,
      Spec.map_comp]
    exact of_model Scheme.IsPerfect.natCast_eq_zero _ _

/-- **Perfectly finitely presented morphisms commute with cofiltered limits of perfect schemes.** If
`f : X ⟶ Y` is locally perfectly finitely presented with `X` over `𝔽_p`, then `Hom_Y (-, X)` carries
the limit of a cofiltered system of perfect quasi-compact quasi-separated `Y`-schemes with affine
transition maps to a colimit. This is the analogue of Mathlib's
`AlgebraicGeometry.Scheme.preservesColimit_yoneda`. -/
theorem preservesColimit_yoneda (hX : (p : Γ(X, ⊤)) = 0) {I : Type u} [Category.{u} I]
    [IsCofiltered I] (D : I ⥤ Over Y) [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h).left]
    [∀ i, CompactSpace (D.obj i).left] [∀ i, QuasiSeparatedSpace (D.obj i).left]
    [∀ i, Scheme.IsPerfect (D.obj i).left p] [LocallyPerfectlyFinitelyPresented p f] :
    PreservesColimit D.op (yoneda.obj (Over.mk f)) where
  preserves {c hc} := by
    let D' := D ⋙ Over.forget Y
    have (i : I) : CompactSpace (D'.obj i) := inferInstanceAs (CompactSpace (D.obj i).left)
    have (i : I) : QuasiSeparatedSpace (D'.obj i) :=
      inferInstanceAs (QuasiSeparatedSpace (D.obj i).left)
    have (i : I) : Scheme.IsPerfect (D'.obj i) p :=
      inferInstanceAs (Scheme.IsPerfect (D.obj i).left p)
    have {i j : I} (h : i ⟶ j) : IsAffineHom (D'.map h) :=
      inferInstanceAs (IsAffineHom (D.map h).left)
    let t : D' ⟶ (Functor.const I).obj Y := .mk (fun i ↦ (D.obj i).hom)
    have hc' := isLimitOfPreserves (Over.forget Y) hc.unop
    rw [Limits.Types.isColimit_iff_coconeTypesIsColimit]
    refine ⟨⟨?_, fun g ↦ ?_⟩⟩
    · rw [Functor.CoconeTypes.descColimitType_injective_iff_of_isFiltered']
      intro k g₁ g₂ hg
      obtain ⟨j, h, e⟩ := exists_map_comp_eq hc' hX t f g₁.left g₂.left (Over.w g₁)
        (Over.w g₂) congr($(hg).left)
      exact ⟨.op j, h.op, Over.OverMorphism.ext e⟩
    · obtain ⟨j, u, h, h'⟩ := exists_π_app_comp_eq hc' t (f := f) (a := g.left)
        (fun i ↦ by simpa [t] using Over.w g) hX
      exact ⟨Functor.ιColimitType _ (.op j) (Over.homMk u h'), Over.OverMorphism.ext h⟩

/-- **Characterization of perfectly finitely presented morphisms by limits.** A morphism `f : X ⟶ Y`
of quasi-compact quasi-separated schemes with `X` perfect is locally perfectly finitely presented if
and only if `colim Hom_Y (D i, X) ⟶ Hom_Y (lim D i, X)` is a bijection for every cofiltered system
`D` of perfect quasi-compact quasi-separated `Y`-schemes with affine transition maps. Bhatt–Scholze
2017, Proposition 3.11, equivalence of (i) and (iii). -/
theorem _root_.AlgebraicGeometry.locallyPerfectlyFinitelyPresented_iff_forall_preservesColimit
    [X.IsPerfect p] [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace Y] :
    LocallyPerfectlyFinitelyPresented p f ↔
      ∀ (I : Type u) [Category.{u} I] [IsCofiltered I] (D : I ⥤ Over Y)
        [∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h).left] [∀ i, CompactSpace (D.obj i).left]
        [∀ i, QuasiSeparatedSpace (D.obj i).left] [∀ i, Scheme.IsPerfect (D.obj i).left p],
        PreservesColimit D.op (yoneda.obj (Over.mk f)) := by
  refine ⟨fun _ I _ _ D _ _ _ _ ↦
      preservesColimit_yoneda (p := p) f Scheme.IsPerfect.natCast_eq_zero D,
    fun H ↦ of_forall_exists_π_app_comp_eq fun I _ _ D _ _ _ _ c hc t a ha ↦ ?_⟩
  have := IsCofiltered.nonempty (C := I)
  let D' : I ⥤ Over Y := Over.lift D t
  have {i j : I} (h : i ⟶ j) : IsAffineHom (D'.map h).left :=
    inferInstanceAs (IsAffineHom (D.map h))
  have (i : I) : CompactSpace (D'.obj i).left := inferInstanceAs (CompactSpace (D.obj i))
  have (i : I) : QuasiSeparatedSpace (D'.obj i).left :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj i))
  have (i : I) : Scheme.IsPerfect (D'.obj i).left p :=
    inferInstanceAs (Scheme.IsPerfect (D.obj i) p)
  have := H I D'
  let c' : Cone D' := Over.liftCone D t c (a ≫ f) fun i ↦ (ha i).symm
  have hc' : IsLimit c' := Over.isLimitLiftCone D t c (a ≫ f) (fun i ↦ (ha i).symm) hc
  obtain ⟨⟨i⟩, g, hg⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (yoneda.obj (Over.mk f)) hc'.op) (Over.homMk a : c'.pt ⟶ Over.mk f)
  exact ⟨i, g.left, congr($(hg).left), Over.w g⟩

end LocallyPerfectlyFinitelyPresented

end AlgebraicGeometry
