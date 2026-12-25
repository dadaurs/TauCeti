/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points
public import TauCeti.RingTheory.Perfect.PointModule.HomGluing

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.AffineOpens

/-!
# Modules on the functor of points of a perfect scheme and its affine opens

Let `Y` be a perfect scheme. The affine opens `V` of `Y` give points `Spec Γ(Y, V) ⟶ Y` of `Y` on
perfect rings, and every point `Spec A ⟶ Y` factors through one of them locally on `Spec A`. So
Cartesian modules on the functor of points of `Y` are controlled by their values at these points.
For a Cartesian module `M`, these values are the sections of a quasi-coherent sheaf on `Y` over the
affine opens (`TauCeti.PointModule.IsCartesian.exists_isQuasicoherent_linearEquiv`), because `M` is
compatible with base change to basic opens. A morphism between Cartesian modules is given by linear
maps between the values at the affine opens which are compatible with restriction to smaller affine
opens (`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_affineOpens`). No finiteness or flatness
of the modules is needed.

The second statement is proved by descent of elements. For a point `y : Spec B ⟶ Y`, the
quasi-coherent sheaf on `Spec B` given by the pullback of `M` along `y` shows that elements of `M`
glue along covers of `Spec B` by affine opens
(`TauCeti.PointModule.IsCartesian.isDescentFamily_of_iSup_eq_top`), so
`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isDescentFamily` applies.

## Main declarations

* `TauCeti.perfectSectionsMap`: the restriction maps between the rings of sections of a perfect
  scheme, as maps of perfect rings.
* `TauCeti.PointModule.IsCartesian.exists_isQuasicoherent_linearEquiv`: the quasi-coherent sheaf
  whose sections over the affine opens are the values of a Cartesian module.
* `TauCeti.PointModule.IsCartesian.isDescentFamily_of_iSup_eq_top`: elements of Cartesian modules
  descend along affine open covers.
* `TauCeti.PointModule.IsCartesian.existsUnique_hom_of_affineOpens`,
  `TauCeti.PointModule.IsCartesian.hom_ext_of_affineOpens`: morphisms of Cartesian modules are glued
  from their components at the affine opens, and determined by them.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p] {A B : PerfAlg.{u} p}

/-! ### The points given by the affine opens -/

/-- The restriction of sections of a perfect scheme from an open to a smaller one, as a map of
perfect rings. -/
noncomputable abbrev perfectSectionsMap (p : ℕ) [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p]
    {U V : Y.Opens} (h : V ≤ U) : perfectSections p Y U ⟶ perfectSections p Y V :=
  ObjectProperty.homMk (Y.presheaf.map (homOfLE h).op)

/-- For affine opens `W ≤ V`, the point `Spec Γ(Y, W) ⟶ Y` is the pullback of the point
`Spec Γ(Y, V) ⟶ Y` along the restriction of sections. -/
theorem map_perfectSectionsMap_fromSpec {V W : Y.affineOpens} (h : W ≤ V) :
    (perfectPoints p Y).map (perfectSectionsMap p h) V.property.fromSpec = W.property.fromSpec :=
  V.property.map_fromSpec W.property (homOfLE h).op

/-- For a point `y : Spec B ⟶ Y`, and an affine open `W` of `Spec B` which `y` maps into an affine
open `V` of `Y`, the restriction of `y` to `W` is a pullback of the point `Spec Γ(Y, V) ⟶ Y`. -/
private theorem exists_map_fromSpec_eq (y : Spec B.obj ⟶ Y) {W : (Spec B.obj).affineOpens}
    {V : Y.affineOpens} (h : W.val ≤ y ⁻¹ᵁ V.val) {f : B ⟶ perfectSections p (Spec B.obj) W}
    (hf : Spec.map f.hom = W.property.fromSpec) :
    ∃ a : perfectSections p Y V ⟶ perfectSections p (Spec B.obj) W,
      (perfectPoints p Y).map a V.property.fromSpec = (perfectPoints p Y).map f y := by
  obtain ⟨a, ha⟩ := V.property.exists_specMap_comp_fromSpec_eq
    (A := perfectSections p (Spec B.obj) W) (W.property.fromSpec ≫ y) (by
      rw [Scheme.Hom.comp_preimage, ← W.property.fromSpec_preimage_self]
      exact W.property.fromSpec.preimage_mono h)
  exact ⟨a, ha.trans congr($hf.symm ≫ y)⟩

/-! ### Values at the affine opens -/

/-- The points `Spec Γ(Y, V) ⟶ Y` of a perfect scheme given by its affine opens, as a functor to the
category of points. -/
private noncomputable def affineOpensPoints (p : ℕ) [Fact p.Prime] (Y : Scheme.{u})
    [Y.IsPerfect p] : Y.affineOpens ⥤ (perfectPoints p Y).Elementsᵒᵖ where
  obj V := op ((perfectPoints p Y).elementsMk (perfectSections p Y V) V.property.fromSpec)
  map {W V} h := (Functor.Elements.homMk
    (x := (perfectPoints p Y).elementsMk (perfectSections p Y V) V.property.fromSpec)
    (y := (perfectPoints p Y).elementsMk (perfectSections p Y W) W.property.fromSpec)
    (perfectSectionsMap p h.le) (map_perfectSectionsMap_fromSpec h.le)).op
  map_id V := congrArg Quiver.Hom.op <| Functor.Elements.hom_ext <| by
    ext1
    exact Y.presheaf.map_id _
  map_comp f g := congrArg Quiver.Hom.op <| Functor.Elements.hom_ext <| by
    ext1
    exact Y.presheaf.map_comp (Y.affineOpensInclusion.map g).op
      (Y.affineOpensInclusion.map f).op

/-- The values of a module on the functor of points of a perfect scheme at the affine opens, as a
presheaf of modules on the affine opens. -/
private noncomputable def affineValues (M : PointModule (perfectPoints p Y)) :
    PresheafOfModulesOfCommRing.{u} (Y.affineOpensInclusion.op ⋙ Y.presheaf) :=
  (PresheafOfModules.pushforward (F := affineOpensPoints p Y)
    (R := pointRing (perfectPoints p Y) ⋙ forget₂ CommRingCat RingCat)
    { app _ := 𝟙 _
      naturality _ _ _ := rfl }).obj M

/-- The restriction maps of the presheaf of values at the affine opens are the transition maps. -/
private theorem affineValues_map (M : PointModule (perfectPoints p Y)) {V W : Y.affineOpens}
    (h : W ≤ V) (m : M.value (A := perfectSections p Y V) V.property.fromSpec) :
    (affineValues M).map (homOfLE h).op m =
      M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) m :=
  congr($(M.restrict_eq_map _ _) m).symm

/-- For a Cartesian module, the restriction maps to basic opens are localizations. -/
private theorem isLocalizedModule_affineValues {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) (V : Y.affineOpens) (f : Γ(Y, V)) :
    IsLocalizedModule (.powers f) ((affineValues M).map (homOfLE (Y.basicOpen_le f) :
        (⟨Y.basicOpen f, V.property.basicOpen f⟩ : Y.affineOpens) ⟶ V).op).hom := by
  have := V.property.isLocalization_basicOpen f
  let D : Y.affineOpens := ⟨Y.basicOpen f, V.property.basicOpen f⟩
  have hD : D ≤ V := Y.basicOpen_le f
  let := Module.compHom (M.value (A := perfectSections p Y D) D.property.fromSpec)
    (algebraMap Γ(Y, V) Γ(Y, D))
  have : IsScalarTower Γ(Y, V) Γ(Y, D) (M.value (A := perfectSections p Y D) D.property.fromSpec) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let l : M.value (A := perfectSections p Y V) V.property.fromSpec →ₗ[Γ(Y, V)]
      M.value (A := perfectSections p Y D) D.property.fromSpec :=
    ((affineValues M).map (homOfLE hD).op).hom
  exact (isLocalizedModule_iff_isBaseChange (.powers f) Γ(Y, D) l).mpr <|
    hM.isBaseChange (perfectSectionsMap p hD) (map_perfectSectionsMap_fromSpec hD) rfl
      fun m ↦ affineValues_map M hD m

namespace PointModule

omit [Fact p.Prime] in
/-- The transition maps along isomorphisms are bijective. -/
private theorem bijective_restrict_iso_hom {F : PerfAlg.{u} p ⥤ Type u} (M : PointModule F)
    (e : A ≅ B) {x : F.obj A} {y : F.obj B} (h : F.map e.hom x = y) :
    Function.Bijective (M.restrict e.hom h) := by
  have h' : F.map e.inv y = x := by
    rw [← h, ← Functor.map_comp_apply, e.hom_inv_id, Functor.map_id_apply]
  exact Function.bijective_iff_has_inverse.mpr ⟨M.restrict e.inv h',
    fun m ↦ (M.restrict_restrict_of_comp_eq e.hom_inv_id h h' (by simp) m).trans
      (M.restrict_id x _ m),
    fun m ↦ (M.restrict_restrict_of_comp_eq e.inv_hom_id h' h (by simp) m).trans
      (M.restrict_id y _ m)⟩

namespace IsCartesian

/-- **The quasi-coherent sheaf of a Cartesian module.** For a Cartesian module `M` on the functor of
points of a perfect scheme `Y`, there is a quasi-coherent sheaf on `Y` whose sections over the
affine opens `V` are the values of `M` at the points `Spec Γ(Y, V) ⟶ Y`. -/
theorem exists_isQuasicoherent_linearEquiv {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) : ∃ E : Y.Modules, E.IsQuasicoherent ∧
      ∃ e : ∀ V : Y.affineOpens, Γ(E, V) ≃ₗ[Γ(Y, V)]
          M.value (A := perfectSections p Y V) V.property.fromSpec,
        ∀ (V W : Y.affineOpens) (h : W ≤ V) (s : Γ(E, V)), e W (E.presheaf.map (homOfLE h).op s) =
          M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) (e V s) := by
  obtain ⟨E, hE, ⟨e⟩⟩ := Scheme.Modules.exists_isQuasicoherent_restrictAffineOpens_iso _
    (isLocalizedModule_affineValues hM)
  exact ⟨E, hE, fun V ↦ ((PresheafOfModules.evaluation _ (op V)).mapIso e).toLinearEquiv,
    fun V W h s ↦ (PresheafOfModules.naturality_apply e.hom (homOfLE h).op s).trans
      (affineValues_map M h _)⟩

/-- For a morphism `y : X ⟶ Y` from a perfect scheme and affine opens `W ≤ V` of `X`, the point
`Spec Γ(X, W) ⟶ Y` is the pullback of the point `Spec Γ(X, V) ⟶ Y`. -/
private theorem map_perfectSectionsMap_fromSpec_comp {X Y : Scheme.{u}} [X.IsPerfect p]
    {V W : X.affineOpens} (h : W ≤ V) (y : X ⟶ Y) :
    (perfectPoints p Y).map (perfectSectionsMap p h) (V.property.fromSpec ≫ y) =
      W.property.fromSpec ≫ y :=
  (Category.assoc _ _ _).symm.trans congr($(map_perfectSectionsMap_fromSpec (p := p) h) ≫ y)

/-- Elements of the values of a Cartesian module glue over affine opens: for a morphism `y : X ⟶ Y`
from a perfect scheme, elements over affine opens `W k` of `X` covering `V`, which agree on the
affine opens contained in two of them, come from a unique element over `V`. -/
private theorem existsUnique_restrict_perfectSectionsMap_eq {X Y : Scheme.{u}} [X.IsPerfect p]
    {M : PointModule (perfectPoints p Y)} (hM : M.IsCartesian) (y : X ⟶ Y) {V : X.affineOpens}
    {κ : Type u} {W : κ → X.affineOpens} (hWV : ∀ k, W k ≤ V) (hV : V.val ≤ ⨆ k, (W k).val)
    (s : ∀ k, M.value (A := perfectSections p X (W k)) ((W k).property.fromSpec ≫ y))
    (hs : ∀ k l (D : X.affineOpens) (h : D ≤ W k) (h' : D ≤ W l),
      M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec_comp h y) (s k) =
        M.restrict (perfectSectionsMap p h') (map_perfectSectionsMap_fromSpec_comp h' y) (s l)) :
    ∃! m : M.value (A := perfectSections p X V) (V.property.fromSpec ≫ y), ∀ k,
      M.restrict (perfectSectionsMap p (hWV k)) (map_perfectSectionsMap_fromSpec_comp (hWV k) y) m =
        s k := by
  -- The elements are sections of a sheaf on `X`.
  obtain ⟨E, -, e, he⟩ := (hM.pullback (perfectPointsMap p y)).exists_isQuasicoherent_linearEquiv
  have he' {V W : X.affineOpens} (h : W ≤ V) (t : Γ(E, V)) :
      e W (E.presheaf.map (homOfLE h).op t) =
        M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec_comp h y) (e V t) :=
    (he V W h t).trans (restrict_pullback _ M _ _ _)
  refine ((e V).bijective.existsUnique_iff.trans (existsUnique_congr fun t ↦
    forall_congr' fun k ↦ ?_)).mpr <| TopCat.Sheaf.existsUnique_gluing' ⟨E.presheaf, E.isSheaf⟩
      (fun k ↦ (W k).val) V (fun k ↦ homOfLE (hWV k)) hV (fun k ↦ (e (W k)).symm (s k))
      fun k l ↦ Scheme.Modules.sections_ext_of_isAffineOpen fun D hD hDW ↦ ?_
  · exact (iff_of_eq (congrArg (· = s k) (he' (hWV k) t).symm)).trans
      (e (W k)).eq_symm_apply.symm
  · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    refine (e ⟨D, hD⟩).injective (((he' (W := ⟨D, hD⟩) (hDW.trans inf_le_left) _).trans ?_).trans
      (he' (W := ⟨D, hD⟩) (hDW.trans inf_le_right) _).symm)
    exact (congrArg (M.restrict _ _) ((e (W k)).apply_symm_apply (s k))).trans
      ((hs k l ⟨D, hD⟩ _ _).trans
        (congrArg (M.restrict _ _) ((e (W l)).apply_symm_apply (s l))).symm)

omit [Y.IsPerfect p] in
/-- Elements of the values of a Cartesian module glue along an affine open cover of `Spec B`. -/
private theorem existsUnique_restrict_eq_of_iSup_eq_top {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) {y : Spec B.obj ⟶ Y} {κ : Type u} {W : κ → (Spec B.obj).affineOpens}
    (hW : ⨆ k, (W k).val = ⊤) {f : ∀ k, B ⟶ perfectSections p (Spec B.obj) (W k)}
    (hf : ∀ k, Spec.map (f k).hom = (W k).property.fromSpec)
    {z : ∀ k, (perfectPoints p Y).obj (perfectSections p (Spec B.obj) (W k))}
    (hz : ∀ k, (perfectPoints p Y).map (f k) y = z k) (s : ∀ k, M.value (z k))
    (hs : ∀ k l (E : PerfAlg.{u} p) (g₁ : perfectSections p (Spec B.obj) (W k) ⟶ E)
      (g₂ : perfectSections p (Spec B.obj) (W l) ⟶ E) (w : (perfectPoints p Y).obj E)
      (h₁ : (perfectPoints p Y).map g₁ (z k) = w) (h₂ : (perfectPoints p Y).map g₂ (z l) = w),
      f k ≫ g₁ = f l ≫ g₂ → M.restrict g₁ h₁ (s k) = M.restrict g₂ h₂ (s l)) :
    ∃! m : M.value y, ∀ k, M.restrict (f k) (hz k) m = s k := by
  let T : (Spec B.obj).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hWT (k : κ) : W k ≤ T := le_top (α := (Spec B.obj).Opens)
  obtain rfl : z = fun k ↦ (W k).property.fromSpec ≫ y :=
    funext fun k ↦ (hz k).symm.trans congr($(hf k) ≫ y)
  have hfD {k} {D : (Spec B.obj).affineOpens} (h : D ≤ W k) :
      Spec.map (f k ≫ perfectSectionsMap p h).hom = D.property.fromSpec :=
    (Spec.map_comp _ _).trans <|
      congr(_ ≫ $(hf k)).trans (map_perfectSectionsMap_fromSpec (p := p) h)
  -- `B` is identified with the sections over the largest open.
  let t : B ≅ perfectSections p (Spec B.obj) T :=
    ObjectProperty.isoMk _ (Scheme.ΓSpecIso B.obj).symm
  have ht : Spec.map t.hom.hom = T.property.fromSpec :=
    (IsAffineOpen.fromSpec_top.trans (Scheme.isoSpec_Spec_inv _)).symm
  have htW (k : κ) : t.hom ≫ perfectSectionsMap p (hWT k) = f k := by
    ext1
    refine Spec.map_injective ((Spec.map_comp _ _).trans ?_)
    exact (congr(_ ≫ $ht).trans (map_perfectSectionsMap_fromSpec (p := p) _)).trans (hf k).symm
  have H := hM.existsUnique_restrict_perfectSectionsMap_eq y (V := T) hWT hW.ge s
    fun k l D h h' ↦ hs k l _ _ _ _ _ _ <| ObjectProperty.hom_ext _ <|
      Spec.map_injective ((hfD h).trans (hfD h').symm)
  refine (existsUnique_congr fun m ↦ forall_congr' fun k ↦
    iff_of_eq (congrArg (· = s k) ?_)).mp ((M.bijective_restrict_iso_hom t
      (y := T.property.fromSpec ≫ y) congr($ht ≫ y)).existsUnique_iff.mp H)
  exact M.restrict_restrict_of_comp_eq (htW k) _ _ _ m

omit [Y.IsPerfect p] in
/-- **Elements of Cartesian modules descend along affine open covers.** For a point
`y : Spec B ⟶ Y`, the restriction maps from `B` to the sections over the members of a cover of
`Spec B` by affine opens are a descent family for every Cartesian module on the functor of points
of `Y`. -/
theorem isDescentFamily_of_iSup_eq_top {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) (y : Spec B.obj ⟶ Y) {κ : Type u} {W : κ → (Spec B.obj).affineOpens}
    (hW : ⨆ k, (W k).val = ⊤) {f : ∀ k, B ⟶ perfectSections p (Spec B.obj) (W k)}
    (hf : ∀ k, Spec.map (f k).hom = (W k).property.fromSpec) : M.IsDescentFamily y f where
  exists_restrict_eq hz s hs := (hM.existsUnique_restrict_eq_of_iSup_eq_top hW hf hz s hs).exists
  eq_of_restrict_eq {K} g z _ m m' h := by
    -- The preimages of the affine opens `W k` are an affine open cover of `Spec K`.
    let U (k : κ) : (Spec K.obj).affineOpens :=
      ⟨Spec.map g.hom ⁻¹ᵁ (W k).val, (W k).property.preimage _⟩
    have hU : ⨆ k, (U k).val = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, hW, Scheme.Hom.preimage_top]
    choose d hd using fun k ↦ (U k).property.exists_specMap_eq_fromSpec
    choose c hc using fun k ↦ exists_map_fromSpec_eq (Spec.map g.hom) (W := U k) le_rfl (hd k)
    have e (k : κ) : g ≫ d k = f k ≫ c k := by
      ext1
      refine Spec.map_injective ((Spec.map_comp _ _).trans ?_)
      exact ((hc k).symm.trans congr(_ ≫ $((hf k).symm))).trans (Spec.map_comp _ _).symm
    exact (hM.existsUnique_restrict_eq_of_iSup_eq_top hU hd (fun _ ↦ rfl)
      (fun k ↦ M.restrict (d k) rfl m') fun k l E g₁ g₂ w h₁ h₂ H ↦
        M.restrict_restrict_eq_of_comp_eq H rfl h₁ rfl h₂ m').unique
          (fun k ↦ h k _ (d k) (c k) _ rfl (e k)) fun _ ↦ rfl

/-! ### Gluing morphisms -/

variable {N M : PointModule (perfectPoints p Y)}
  {θ : ∀ V : Y.affineOpens, N.value (A := perfectSections p Y V) V.property.fromSpec →ₗ[Γ(Y, V)]
    M.value (A := perfectSections p Y V) V.property.fromSpec}
  (hθ : ∀ (V W : Y.affineOpens) (h : W ≤ V) (n),
    θ W (N.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) n) =
      M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) (θ V n))

include hθ in
/-- For affine opens `W ≤ V` and a point `z` landing in `W`, a linear map between the values at `z`
extends `θ V` if and only if it extends `θ W`. -/
private theorem map_restrict_of_le (hN : N.IsCartesian) {V W : Y.affineOpens} (h : W ≤ V)
    (a : perfectSections p Y V ⟶ A) (b : perfectSections p Y W ⟶ A)
    {z : Spec A.obj ⟶ Y} (ha : (perfectPoints p Y).map a V.property.fromSpec = z)
    (hb : (perfectPoints p Y).map b W.property.fromSpec = z) (φ : N.value z →ₗ[A.obj] M.value z) :
    (∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ V v)) ↔
      ∀ v, φ (N.restrict b hb v) = M.restrict b hb (θ W v) := by
  have : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
  obtain rfl : a = perfectSectionsMap p h ≫ b := by
    ext1
    refine Spec.map_injective ((cancel_mono V.property.fromSpec).mp (ha.trans (hb.symm.trans ?_)))
    exact (congrArg (Spec.map b.hom ≫ ·) (map_perfectSectionsMap_fromSpec h).symm).trans
      ((perfectPoints p Y).map_comp_apply _ _ _).symm
  have H {φ : N.value z →ₗ[A.obj] M.value z}
      (hφ : ∀ v, φ (N.restrict b hb v) = M.restrict b hb (θ W v)) (v) :
      φ (N.restrict _ ha v) = M.restrict _ ha (θ V v) :=
    (congrArg φ (N.restrict_restrict _ b (map_perfectSectionsMap_fromSpec h) hb v)).symm.trans <|
      (hφ _).trans <| (congrArg (M.restrict b hb) (hθ V W h v)).trans
        (M.restrict_restrict _ b (map_perfectSectionsMap_fromSpec h) hb _)
  refine ⟨fun hφ ↦ ?_, H⟩
  obtain ⟨φ', hφ', -⟩ := hN.existsUnique_linearMap_restrict b hb (θ W)
  obtain rfl := (hN.existsUnique_linearMap_restrict _ ha (θ V)).unique hφ (H hφ')
  exact hφ'

/-- If a morphism `z : X ⟶ Y` lands in the opens `V` and `V'`, then the affine opens of `X` which
`z` maps into an affine open contained in both cover `X`. -/
private theorem iSup_affineOpens_le_preimage_inf_eq_top {X Y : Scheme.{u}} (z : X ⟶ Y)
    {V V' : Y.Opens} (hV : ⊤ ≤ z ⁻¹ᵁ V) (hV' : ⊤ ≤ z ⁻¹ᵁ V') :
    ⨆ U : {U : X.affineOpens //
      ∃ W : Y.affineOpens, W.val ≤ V ∧ W.val ≤ V' ∧ U.val ≤ z ⁻¹ᵁ W.val}, U.val.val = ⊤ := by
  refine top_le_iff.mp fun t _ ↦ ?_
  obtain ⟨W, hW, htW, hle⟩ :=
    exists_isAffineOpen_mem_and_subset (x := z t) (U := V ⊓ V') ⟨hV trivial, hV' trivial⟩
  obtain ⟨U, hU, htU, hUW⟩ := exists_isAffineOpen_mem_and_subset (x := t) (U := z ⁻¹ᵁ W) htW
  exact Opens.mem_iSup.mpr
    ⟨⟨⟨U, hU⟩, ⟨W, hW⟩, hle.trans inf_le_left, hle.trans inf_le_right, hUW⟩, htU⟩

/-- A morphism which factors through the chart of an affine open lands in this open. -/
private theorem top_le_preimage_of_comp_fromSpec_eq {X Y : Scheme.{u}} {V : Y.Opens}
    (hV : IsAffineOpen V) {g : X ⟶ Spec Γ(Y, V)} {z : X ⟶ Y} (h : g ≫ hV.fromSpec = z) :
    ⊤ ≤ z ⁻¹ᵁ V := by
  rw [← h, Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]
  exact le_rfl

include hθ in
/-- If a linear map between the values at `z` extends `θ V`, then it also extends `θ V'`, for every
affine open `V'` in which `z` lands. -/
private theorem map_restrict_of_affineOpens (hN : N.IsCartesian) (hM : M.IsCartesian)
    {V V' : Y.affineOpens} (a : perfectSections p Y V ⟶ A) (b : perfectSections p Y V' ⟶ A)
    {z : Spec A.obj ⟶ Y} (ha : (perfectPoints p Y).map a V.property.fromSpec = z)
    (hb : (perfectPoints p Y).map b V'.property.fromSpec = z)
    {φ : N.value z →ₗ[A.obj] M.value z}
    (hφ : ∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ V v)) (v) :
    φ (N.restrict b hb v) = M.restrict b hb (θ V' v) := by
  have hU := iSup_affineOpens_le_preimage_inf_eq_top z
    (top_le_preimage_of_comp_fromSpec_eq V.property ha)
    (top_le_preimage_of_comp_fromSpec_eq V'.property hb)
  choose d hd using fun U : {U : (Spec A.obj).affineOpens //
    ∃ W : Y.affineOpens, W.val ≤ V.val ∧ W.val ≤ V'.val ∧ U.val ≤ z ⁻¹ᵁ W.val} ↦
      U.val.property.exists_specMap_eq_fromSpec
  -- It suffices to compare over affine opens `U` of `Spec A` which `z` maps into an affine open `W`
  -- contained in `V` and `V'`.
  refine (hM.isDescentFamily_of_iSup_eq_top z hU hd).eq_of_restrict_eq (𝟙 A)
    ((perfectPoints p Y).map_id_apply _ z) fun ⟨U, W, hWV, hWV', hUW⟩ L s c w hw e ↦ ?_
  obtain ⟨q, hq⟩ := exists_map_fromSpec_eq z hUW (hd ⟨U, W, hWV, hWV', hUW⟩)
  have hqw : (perfectPoints p Y).map (q ≫ c) W.property.fromSpec = w := by
    rw [Functor.map_comp_apply, hq, ← Functor.map_comp_apply, ← e, Category.id_comp, hw]
  have haw : (perfectPoints p Y).map (a ≫ s) V.property.fromSpec = w := by
    rw [Functor.map_comp_apply, ha, hw]
  have hbw : (perfectPoints p Y).map (b ≫ s) V'.property.fromSpec = w := by
    rw [Functor.map_comp_apply, hb, hw]
  obtain ⟨ψ, hψ, hψ'⟩ := hN.exists_linearMap_restrict_comp s ha hw haw hφ
  have H := (map_restrict_of_le hθ hN hWV' (b ≫ s) (q ≫ c) hbw hqw ψ).mpr
    ((map_restrict_of_le hθ hN hWV (a ≫ s) (q ≫ c) haw hqw ψ).mp hψ') v
  exact (hψ _).symm.trans <| (congrArg ψ (N.restrict_restrict b s hb hw v)).trans <|
    H.trans (M.restrict_restrict b s hb hw _).symm

include hθ in
/-- **Morphisms of Cartesian modules on a perfect scheme are glued from the affine opens.** Let `N`
and `M` be Cartesian modules on the functor of points of a perfect scheme `Y`. A family of linear
maps `θ V` between the values at the affine opens `V`, which is compatible with restriction to
smaller affine opens, comes from a unique morphism `N ⟶ M`. -/
theorem existsUnique_hom_of_affineOpens (hN : N.IsCartesian) (hM : M.IsCartesian) :
    ∃! φ : N ⟶ M, ∀ (V : Y.affineOpens) (v),
      appAt (A := perfectSections p Y V) φ V.property.fromSpec v = θ V v := by
  refine hN.existsUnique_hom_of_isDescentFamily (fun B y ↦ ?_) θ
    fun V V' K a b z ha hb φ hφ ↦ map_restrict_of_affineOpens hθ hN hM a b ha hb hφ
  -- The affine opens of `Spec B` which `y` maps into an affine open of `Y` cover `Spec B`.
  choose f hf using fun W : {W : (Spec B.obj).affineOpens //
    ∃ V : Y.affineOpens, W.val ≤ y ⁻¹ᵁ V.val} ↦ W.val.property.exists_specMap_eq_fromSpec
  exact ⟨_, _, f, hM.isDescentFamily_of_iSup_eq_top y y.iSup_affineOpens_le_preimage_eq_top hf,
    fun ⟨W, V, hV⟩ ↦ ⟨V, exists_map_fromSpec_eq y hV (hf ⟨W, V, hV⟩)⟩⟩

/-- Morphisms of Cartesian modules on a perfect scheme agree if they agree at the affine opens. -/
theorem hom_ext_of_affineOpens (hN : N.IsCartesian) (hM : M.IsCartesian) {φ ψ : N ⟶ M}
    (h : ∀ (V : Y.affineOpens) (v), appAt (A := perfectSections p Y V) φ V.property.fromSpec v =
      appAt (A := perfectSections p Y V) ψ V.property.fromSpec v) : φ = ψ :=
  (existsUnique_hom_of_affineOpens
    (θ := fun V ↦ (appAt (A := perfectSections p Y V) ψ V.property.fromSpec).hom)
    (fun _ _ h ↦ appAt_restrict ψ _ (map_perfectSectionsMap_fromSpec h)) hN hM).unique h
      fun _ _ ↦ rfl

end IsCartesian

end PointModule

end TauCeti
#lint
