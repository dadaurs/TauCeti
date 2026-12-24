/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Limit
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.VectorBundle.LocalTrivialization
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.CategoryTheory.Sites.Descent.CofilteredLimit

/-!
# Finite locally free sheaves on a limit of schemes come from a finite stage

Let `D : I ⥤ Scheme` be a cofiltered diagram of quasi-compact quasi-separated schemes with
affine transition morphisms and limit cone `c`. Every finite locally free sheaf on the limit is
isomorphic to the pullback of a finite locally free sheaf on some stage
(`CategoryTheory.Limits.IsLimit.exists_pullback_obj_iso_of_finiteLocallyFree`). This is the
object part of Stacks, Lemma 32.10.2 (01ZR); the morphism part is in
`TauCeti.AlgebraicGeometry.VectorBundle.Limit`.

A finite locally free sheaf `E` on the limit is free on the preimages `W a` of the members of a
finite affine open cover `V` of some stage `i₀`
(`CategoryTheory.Limits.IsLimit.exists_isOpenCover_pullback_iso_free_of_finiteLocallyFree`),
because the preimages of affine opens of the stages form a basis of the limit. So the
restriction of `E` to `W a` is the pullback of a free sheaf on the preimage of `V a` in a stage,
and the gluing isomorphisms of `E` are morphisms between pullbacks of these free sheaves to the
preimages of the `V a ⊓ V b` in the limit. These preimages are the limits of the preimages in
the stages (Mathlib's `AlgebraicGeometry.opensDiagram` and `AlgebraicGeometry.opensCone`), which
are quasi-compact and quasi-separated, so the gluing isomorphisms come from one stage by the
morphism part of the lemma. At that stage they need not satisfy the identity and cocycle laws of
a descent datum, but they do after pullback to the limit; these laws are finitely many equalities
of morphisms of finite locally free sheaves on the preimages of the `V a` and of the
`V a ⊓ V b ⊓ V d`, so they hold at a later stage. There the transition morphisms glue to a finite
locally free sheaf, whose pullback to the limit has the same descent datum as `E` on the cover
`W`, hence is isomorphic to `E`.

The passage from the limit to a stage is a statement about the pseudofunctor of finite locally
free modules (`TauCeti.AlgebraicGeometry.Descent.vectPseudofunctor`) and the inverse systems of
preimages, proved for any pseudofunctor in
`CategoryTheory.Pseudofunctor.exists_toDescentData_obj_iso_of_cones`. Its hypotheses are the
morphism part of the lemma in terms of the pseudofunctor
(`CategoryTheory.Limits.IsLimit.exists_pullHom_eq_of_vectPseudofunctor` and
`CategoryTheory.Limits.IsLimit.exists_map_eq_of_vectPseudofunctor`) and Zariski descent of finite
locally free modules at the stages and at the limit.

## Main results

* `CategoryTheory.Limits.IsLimit.exists_map_eq_of_vectPseudofunctor` and
  `CategoryTheory.Limits.IsLimit.exists_pullHom_eq_of_vectPseudofunctor`: morphisms of finite
  locally free modules over the limit come from a stage, uniquely up to passing to a later
  stage, in terms of the pseudofunctor of finite locally free modules.
* `CategoryTheory.Limits.IsLimit.exists_isOpenCover_pullback_iso_free_of_finiteLocallyFree`: a
  finite locally free sheaf on the limit is free on the preimages of the members of a finite
  affine open cover of some stage.
* `CategoryTheory.Limits.IsLimit.exists_iso_map_obj_of_vectPseudofunctor` and
  `CategoryTheory.Limits.IsLimit.exists_pullback_obj_iso_of_finiteLocallyFree`: every finite
  locally free module on the limit is the pullback of a finite locally free module on some
  stage, in terms of the pseudofunctor and of sheaves.
* `CategoryTheory.Limits.IsLimit.exists_pullbackFreeHom_eq_of_finiteLocallyFree`: a morphism from
  a free sheaf to the pullback of a finite locally free sheaf to the limit comes from a stage.

## References

* The Stacks Project, Lemma 32.10.2 (01ZR).
* A. Grothendieck, *EGA IV₃*, Théorème 8.5.2.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

namespace CategoryTheory.Iso

/-- Conjugation by a composite of two natural isomorphisms. -/
private lemma trans_inv_app_comp_trans_hom_app {C D : Type*} [Category C] [Category D]
    {F G H : C ⥤ D} (e₁ : F ≅ G) (e₂ : G ≅ H) {X Y : C} (m : F.obj X ⟶ F.obj Y) :
    (e₁ ≪≫ e₂).inv.app X ≫ m ≫ (e₁ ≪≫ e₂).hom.app Y =
      e₂.inv.app X ≫ e₁.inv.app X ≫ m ≫ e₁.hom.app Y ≫ e₂.hom.app Y := by
  simp

end CategoryTheory.Iso

namespace TauCeti.AlgebraicGeometry.Descent

open Pseudofunctor.LocallyDiscreteOpToCat

/-- The pullback `pullHom φ g gf₁ gf₂` of a morphism of finite locally free modules is the
pullback of the underlying morphism of quasi-coherent modules. -/
private lemma vectPseudofunctor_pullHom_hom {X₁ X₂ Y Y' : Scheme.{u}}
    {M₁ : vectPseudofunctor.obj (.mk (op X₁))} {M₂ : vectPseudofunctor.obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (vectPseudofunctor.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      (vectPseudofunctor.map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (pullHom φ g gf₁ gf₂ hgf₁ hgf₂).hom =
      pullHom (F := qcohPseudofunctor) (M₁ := M₁.obj) (M₂ := M₂.obj) φ.hom g gf₁ gf₂ hgf₁
        hgf₂ := by
  subst hgf₁ hgf₂
  rfl

/-- Pulling back a morphism of finite locally free modules acts on the underlying module map
with the two pullback composition comparisons. -/
private lemma vectPseudofunctor_pullHom_hom_hom {A B V W : Scheme.{u}}
    {L : vectPseudofunctor.obj (.mk (op A))} {M : vectPseudofunctor.obj (.mk (op B))}
    {a : V ⟶ A} {b : V ⟶ B}
    (e : (vectPseudofunctor.map a.op.toLoc).toFunctor.obj L ⟶
      (vectPseudofunctor.map b.op.toLoc).toFunctor.obj M)
    (r : W ⟶ V) (ra : W ⟶ A) (rb : W ⟶ B) (ha : r ≫ a = ra) (hb : r ≫ b = rb) :
    (pullHom e r ra rb ha hb).hom.hom =
      (Scheme.Modules.pullbackCongr ha).inv.app L.obj.obj ≫
      (Scheme.Modules.pullbackComp r a).inv.app L.obj.obj ≫
      (Scheme.Modules.pullback r).map e.hom.hom ≫
      (Scheme.Modules.pullbackComp r b).hom.app M.obj.obj ≫
      (Scheme.Modules.pullbackCongr hb).hom.app M.obj.obj :=
  (congrArg InducedCategory.Hom.hom (vectPseudofunctor_pullHom_hom e r ra rb ha hb)).trans
    (qcohPseudofunctor_pullHom_hom_eq (L := L.obj) (M := M.obj) e.hom r ra rb ha hb)

end TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.Scheme

/-- An open `W` of a scheme which is the intersection of opens `U` and `V` is their fibre
product over the scheme. -/
private lemma isPullback_homOfLE_of_inf_le {X : Scheme.{u}} {W U V : X.Opens} (hU : W ≤ U)
    (hV : W ≤ V) (hW : U ⊓ V ≤ W) : IsPullback (X.homOfLE hU) (X.homOfLE hV) U.ι V.ι := by
  obtain rfl : W = U ⊓ V := le_antisymm (le_inf hU hV) hW
  exact isPullback_opens_inf U V

/-- Three morphisms to opens of a scheme which agree as morphisms to the scheme factor through
an open which is the intersection of the three. -/
private lemma exists_lift_of_inf_le {X Y : Scheme.{u}} {W U₁ U₂ U₃ : X.Opens} (h₁ : W ≤ U₁)
    (h₂ : W ≤ U₂) (h₃ : W ≤ U₃) (hW : U₁ ⊓ U₂ ⊓ U₃ ≤ W) (y₁ : Y ⟶ U₁) (y₂ : Y ⟶ U₂)
    (y₃ : Y ⟶ U₃) (h₁₂ : y₁ ≫ U₁.ι = y₂ ≫ U₂.ι) (h₂₃ : y₂ ≫ U₂.ι = y₃ ≫ U₃.ι) :
    ∃ φ : Y ⟶ W, φ ≫ X.homOfLE h₁ = y₁ ∧ φ ≫ X.homOfLE h₂ = y₂ ∧ φ ≫ X.homOfLE h₃ = y₃ := by
  obtain rfl : W = U₁ ⊓ U₂ ⊓ U₃ := le_antisymm (le_inf (le_inf h₁ h₂) h₃) hW
  obtain ⟨φ₁₂, e₁, e₂⟩ : ∃ φ₁₂ : Y ⟶ (U₁ ⊓ U₂ : X.Opens),
      φ₁₂ ≫ X.homOfLE inf_le_left = y₁ ∧ φ₁₂ ≫ X.homOfLE inf_le_right = y₂ :=
    ⟨(isPullback_opens_inf U₁ U₂).lift y₁ y₂ h₁₂, (isPullback_opens_inf U₁ U₂).lift_fst _ _ _,
      (isPullback_opens_inf U₁ U₂).lift_snd _ _ _⟩
  have h : φ₁₂ ≫ (U₁ ⊓ U₂).ι = y₃ ≫ U₃.ι := by
    rw [← h₂₃, ← e₂, Category.assoc, Scheme.homOfLE_ι]
  obtain ⟨φ, hφ, hφ₃⟩ : ∃ φ : Y ⟶ (U₁ ⊓ U₂ ⊓ U₃ : X.Opens),
      φ ≫ X.homOfLE inf_le_left = φ₁₂ ∧ φ ≫ X.homOfLE inf_le_right = y₃ :=
    ⟨(isPullback_opens_inf (U₁ ⊓ U₂) U₃).lift φ₁₂ y₃ h,
      (isPullback_opens_inf (U₁ ⊓ U₂) U₃).lift_fst _ _ _,
      (isPullback_opens_inf (U₁ ⊓ U₂) U₃).lift_snd _ _ _⟩
  refine ⟨φ, ?_, ?_, hφ₃⟩
  · rw [← e₁, ← hφ, Category.assoc, Scheme.homOfLE_homOfLE]
  · rw [← e₂, ← hφ, Category.assoc, Scheme.homOfLE_homOfLE]

end AlgebraicGeometry.Scheme

namespace CategoryTheory.Limits.IsLimit

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent Scheme.Modules Pseudofunctor
  Pseudofunctor.LocallyDiscreteOpToCat

local notation "PB" => Scheme.Modules.pullback

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)] {c : Cone D}

/-! ### Morphisms -/

omit [∀ i, CompactSpace (D.obj i)] in
/-- Two morphisms of finite locally free modules on a quasi-compact stage of a cofiltered limit of
schemes with affine transitions whose pullbacks to the limit agree have equal pullbacks to a later
stage, in terms of the pseudofunctor of finite locally free modules. -/
theorem exists_map_eq_of_vectPseudofunctor (hc : IsLimit c) {i : I} [CompactSpace (D.obj i)]
    {M N : vectPseudofunctor.obj (.mk (Opposite.op (D.obj i)))} {φ ψ : M ⟶ N}
    (h : (vectPseudofunctor.map (c.π.app i).op.toLoc).toFunctor.map φ =
      (vectPseudofunctor.map (c.π.app i).op.toLoc).toFunctor.map ψ) :
    ∃ (j : I) (f : j ⟶ i), (vectPseudofunctor.map (D.map f).op.toLoc).toFunctor.map φ =
      (vectPseudofunctor.map (D.map f).op.toLoc).toFunctor.map ψ := by
  obtain ⟨j, f, hf⟩ := hc.exists_pullback_map_eq_of_finiteLocallyFree_of_pullback_map_eq
    (E := ⟨M.obj.obj, M.property⟩) (F := ⟨N.obj.obj, N.property⟩) (a := φ.hom.hom)
    (b := ψ.hom.hom) (congrArg (fun χ ↦ χ.hom.hom) h)
  exact ⟨j, f, ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ hf)⟩

/-- Every morphism between the pullbacks to a cofiltered limit of quasi-compact
quasi-separated schemes with affine transitions of finite locally free modules on a stage is
the pullback of a morphism at a later stage, in terms of the pseudofunctor of finite locally
free modules. -/
theorem exists_pullHom_eq_of_vectPseudofunctor [∀ i, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) {i : I} (M N : vectPseudofunctor.obj (.mk (Opposite.op (D.obj i))))
    (α : (vectPseudofunctor.map (c.π.app i).op.toLoc).toFunctor.obj M ⟶
      (vectPseudofunctor.map (c.π.app i).op.toLoc).toFunctor.obj N) :
    ∃ (j : I) (f : j ⟶ i) (β : (vectPseudofunctor.map (D.map f).op.toLoc).toFunctor.obj M ⟶
        (vectPseudofunctor.map (D.map f).op.toLoc).toFunctor.obj N),
      pullHom β (c.π.app j) (c.π.app i) (c.π.app i) (c.w f) (c.w f) = α := by
  obtain ⟨j, f, b, hb⟩ := hc.exists_pullback_map_eq_of_finiteLocallyFree
    ⟨M.obj.obj, M.property⟩ ⟨N.obj.obj, N.property⟩ α.hom.hom
  refine ⟨j, f, ObjectProperty.homMk (ObjectProperty.homMk b),
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ?_)⟩
  refine (vectPseudofunctor_pullHom_hom_hom _ _ _ _ (c.w f) (c.w f)).trans ?_
  exact (Iso.trans_inv_app_comp_trans_hom_app _ _ _).symm.trans hb

/-! ### Preimages of opens in the stages -/

section OpensDiagram

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, CompactSpace (D.obj i)]

variable {i₀ : I}

/-- The inclusions of the preimages of an open `A` of a stage `i₀` in the later stages into the
preimages of a larger open `B`, as a morphism of diagrams. -/
private noncomputable def opensDiagramHomOfLE {A B : (D.obj i₀).Opens} (h : A ≤ B) :
    opensDiagram D i₀ A ⟶ opensDiagram D i₀ B where
  app j := (D.obj j.left).homOfLE (Scheme.Hom.preimage_mono _ h)
  naturality _ _ _ :=
    (Scheme.Hom.resLE_map _ _ _).trans (Scheme.Hom.map_resLE _ _ _).symm

variable (c) in
/-- The inclusion of the preimage in the limit of an open `A` of a stage `i₀`, as a morphism
from the point of the cone of preimages of `A`. -/
private noncomputable def opensConeι (A : (D.obj i₀).Opens) :
    (opensCone D c i₀ A).pt ⟶ (c.whisker (Over.forget i₀)).pt :=
  (c.π.app i₀ ⁻¹ᵁ A).ι

variable (c) in
/-- The inclusion of the preimage in the limit of an open `A` of a stage `i₀` into the preimage
of a larger open `B`, as a morphism of the points of the cones of preimages. -/
private noncomputable def opensConeHomOfLE {A B : (D.obj i₀).Opens} (h : A ≤ B) :
    (opensCone D c i₀ A).pt ⟶ (opensCone D c i₀ B).pt :=
  c.pt.homOfLE (Scheme.Hom.preimage_mono _ h)

private lemma opensCone_π_app_comp_opensDiagramι_app (A : (D.obj i₀).Opens) (j : Over i₀) :
    (opensCone D c i₀ A).π.app j ≫ (opensDiagramι D i₀ A).app j =
      opensConeι c A ≫ (c.whisker (Over.forget i₀)).π.app j :=
  Scheme.Hom.resLE_comp_ι _ _

private lemma opensDiagramHomOfLE_app_comp_ι {A B : (D.obj i₀).Opens} (h : A ≤ B)
    (j : Over i₀) :
    (opensDiagramHomOfLE h).app j ≫ (opensDiagramι D i₀ B).app j =
      (opensDiagramι D i₀ A).app j :=
  Scheme.homOfLE_ι _ (Scheme.Hom.preimage_mono (D.map j.hom) h)

private lemma opensConeHomOfLE_comp_ι {A B : (D.obj i₀).Opens} (h : A ≤ B) :
    opensConeHomOfLE c h ≫ opensConeι c B = opensConeι c A :=
  Scheme.homOfLE_ι _ (Scheme.Hom.preimage_mono (c.π.app i₀) h)

private lemma opensCone_π_app_comp_opensDiagramHomOfLE {A B : (D.obj i₀).Opens} (h : A ≤ B)
    (j : Over i₀) :
    (opensCone D c i₀ A).π.app j ≫ (opensDiagramHomOfLE h).app j =
      opensConeHomOfLE c h ≫ (opensCone D c i₀ B).π.app j :=
  (Scheme.Hom.resLE_map (c.π.app j.left) _ (Scheme.Hom.preimage_mono (D.map j.hom) h)).trans
    (Scheme.Hom.map_resLE (c.π.app j.left) _ (Scheme.Hom.preimage_mono (c.π.app i₀) h)).symm

private lemma isPullback_opensDiagramHomOfLE_app (A B : (D.obj i₀).Opens) (j : Over i₀) :
    IsPullback ((opensDiagramHomOfLE (inf_le_left : A ⊓ B ≤ A)).app j)
      ((opensDiagramHomOfLE (inf_le_right : A ⊓ B ≤ B)).app j) ((opensDiagramι D i₀ A).app j)
      ((opensDiagramι D i₀ B).app j) :=
  Scheme.isPullback_homOfLE_of_inf_le (Scheme.Hom.preimage_mono _ inf_le_left)
    (Scheme.Hom.preimage_mono _ inf_le_right) fun _ hx ↦ hx

private lemma isPullback_opensConeHomOfLE (A B : (D.obj i₀).Opens) :
    IsPullback (opensConeHomOfLE c (inf_le_left : A ⊓ B ≤ A))
      (opensConeHomOfLE c (inf_le_right : A ⊓ B ≤ B)) (opensConeι c A) (opensConeι c B) :=
  Scheme.isPullback_homOfLE_of_inf_le (Scheme.Hom.preimage_mono _ inf_le_left)
    (Scheme.Hom.preimage_mono _ inf_le_right) fun _ hx ↦ hx

/-- Three morphisms to the preimages of opens at a stage which agree as morphisms to the stage
factor through the preimage of the intersection. -/
private lemma exists_lift_opensDiagram (A₁ A₂ A₃ : (D.obj i₀).Opens) (j : Over i₀)
    ⦃Y : Scheme.{u}⦄ (y₁ : Y ⟶ (opensDiagram D i₀ A₁).obj j)
    (y₂ : Y ⟶ (opensDiagram D i₀ A₂).obj j) (y₃ : Y ⟶ (opensDiagram D i₀ A₃).obj j)
    (h₁₂ : y₁ ≫ (opensDiagramι D i₀ A₁).app j = y₂ ≫ (opensDiagramι D i₀ A₂).app j)
    (h₂₃ : y₂ ≫ (opensDiagramι D i₀ A₂).app j = y₃ ≫ (opensDiagramι D i₀ A₃).app j) :
    ∃ φ : Y ⟶ (opensDiagram D i₀ (A₁ ⊓ A₂ ⊓ A₃)).obj j,
      φ ≫ (opensDiagramHomOfLE (inf_le_left.trans inf_le_left : A₁ ⊓ A₂ ⊓ A₃ ≤ A₁)).app j = y₁ ∧
      φ ≫ (opensDiagramHomOfLE (inf_le_left.trans inf_le_right : A₁ ⊓ A₂ ⊓ A₃ ≤ A₂)).app j =
        y₂ ∧
      φ ≫ (opensDiagramHomOfLE (inf_le_right : A₁ ⊓ A₂ ⊓ A₃ ≤ A₃)).app j = y₃ :=
  Scheme.exists_lift_of_inf_le (W := D.map j.hom ⁻¹ᵁ (A₁ ⊓ A₂ ⊓ A₃))
    (Scheme.Hom.preimage_mono _ (inf_le_left.trans inf_le_left))
    (Scheme.Hom.preimage_mono _ (inf_le_left.trans inf_le_right))
    (Scheme.Hom.preimage_mono _ inf_le_right) (fun _ hx ↦ hx) y₁ y₂ y₃ h₁₂ h₂₃

end OpensDiagram

section Opens

variable {i₀ : I}

omit [∀ i, CompactSpace (D.obj i)] in
/-- Uniqueness of descent of morphisms, for the preimages of a quasi-compact open of a stage. -/
private lemma exists_map_eq_opensDiagram (hc : IsLimit c) {A : (D.obj i₀).Opens}
    (hA : IsCompact (A : Set (D.obj i₀))) (j : Over i₀)
    (M N : vectPseudofunctor.obj (.mk (Opposite.op ((opensDiagram D i₀ A).obj j))))
    (φ ψ : M ⟶ N)
    (h : (vectPseudofunctor.map ((opensCone D c i₀ A).π.app j).op.toLoc).toFunctor.map φ =
      (vectPseudofunctor.map ((opensCone D c i₀ A).π.app j).op.toLoc).toFunctor.map ψ) :
    ∃ (j' : Over i₀) (g : j' ⟶ j),
      (vectPseudofunctor.map ((opensDiagram D i₀ A).map g).op.toLoc).toFunctor.map φ =
        (vectPseudofunctor.map ((opensDiagram D i₀ A).map g).op.toLoc).toFunctor.map ψ := by
  have (j : Over i₀) : CompactSpace ((opensDiagram D i₀ A).obj j) :=
    isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ A.isOpen hA)
  exact (isLimitOpensCone D c hc i₀ A).exists_map_eq_of_vectPseudofunctor h

omit [∀ i, CompactSpace (D.obj i)] in
/-- Existence of descent of morphisms, for the preimages of a quasi-compact open of a stage. -/
private lemma exists_pullHom_eq_opensDiagram [∀ i, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) {A : (D.obj i₀).Opens} (hA : IsCompact (A : Set (D.obj i₀))) (j : Over i₀)
    (M N : vectPseudofunctor.obj (.mk (Opposite.op ((opensDiagram D i₀ A).obj j))))
    (α : (vectPseudofunctor.map ((opensCone D c i₀ A).π.app j).op.toLoc).toFunctor.obj M ⟶
      (vectPseudofunctor.map ((opensCone D c i₀ A).π.app j).op.toLoc).toFunctor.obj N) :
    ∃ (j' : Over i₀) (g : j' ⟶ j)
      (β : (vectPseudofunctor.map ((opensDiagram D i₀ A).map g).op.toLoc).toFunctor.obj M ⟶
        (vectPseudofunctor.map ((opensDiagram D i₀ A).map g).op.toLoc).toFunctor.obj N),
      pullHom β ((opensCone D c i₀ A).π.app j') ((opensCone D c i₀ A).π.app j)
        ((opensCone D c i₀ A).π.app j) ((opensCone D c i₀ A).w g)
        ((opensCone D c i₀ A).w g) = α := by
  have (j : Over i₀) : CompactSpace ((opensDiagram D i₀ A).obj j) :=
    isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ A.isOpen hA)
  have (j : Over i₀) : QuasiSeparatedSpace ((opensDiagram D i₀ A).obj j) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (D.map _ ⁻¹ᵁ A).isOpen).mp
      (.of_quasiSeparatedSpace _)
  exact (isLimitOpensCone D c hc i₀ A).exists_pullHom_eq_of_vectPseudofunctor M N α

end Opens

/-! ### Objects -/

/-- A finite locally free sheaf on a cofiltered limit of quasi-compact quasi-separated schemes
with affine transitions is free of finite rank on the preimages of the members of a finite
affine open cover of some stage. -/
theorem exists_isOpenCover_pullback_iso_free_of_finiteLocallyFree
    [∀ i, QuasiSeparatedSpace (D.obj i)] (hc : IsLimit c) (E : FiniteLocallyFreeSheaf c.pt) :
    ∃ (i : I) (s : Type u) (_ : Finite s) (V : s → (D.obj i).Opens), IsOpenCover V ∧
      (∀ a, IsAffineOpen (V a)) ∧ ∀ a, ∃ n : Type u, Finite n ∧
        Nonempty ((PB (c.π.app i ⁻¹ᵁ V a).ι).obj E.obj ≅ SheafOfModules.free n) := by
  let J := {U : c.pt.Opens // IsAffineOpen U ∧ ∃ n : Type u, Finite n ∧
    Nonempty ((PB U.ι).obj E.obj ≅ SheafOfModules.free n)}
  have hJ : IsOpenCover fun j : J ↦ j.val := by
    refine IsOpenCover.mk (top_unique fun x _ ↦ ?_)
    obtain ⟨U, hU, hxU, e⟩ := exists_isAffineOpen_mem_pullback_iso_free E.property x
    exact Opens.mem_iSup.mpr ⟨⟨U, hU, e⟩, hxU⟩
  obtain ⟨i, s, V, hV, hVU⟩ :=
    Scheme.exists_isOpenCover_and_isAffine D c hc (fun j : J ↦ j.val) hJ fun j ↦ j.property.1
  exact ⟨i, s, inferInstance, V, hV, fun a ↦ (hVU a).1, fun a ↦ (hVU a).2 ▸ a.val.property.2⟩

/-- The preimages of the members of an open cover under a morphism form an fpqc covering
family. -/
private lemma ofArrows_preimage_ι_mem_fpqcTopology {X Y : Scheme.{u}} {s : Type u}
    {V : s → X.Opens} (hV : IsOpenCover V) (g : Y ⟶ X) :
    Sieve.ofArrows _ (fun a ↦ (g ⁻¹ᵁ V a).ι) ∈ Scheme.fpqcTopology Y :=
  Scheme.ofArrows_opens_mem_fpqcTopology (fun a ↦ g ⁻¹ᵁ V a) (hV.comap g.base.hom).iSup_eq_top

omit [∀ i, CompactSpace (D.obj i)] in
/-- A descent datum of finite locally free modules for the preimages in the limit of a finite
affine open cover `V` of a stage `i₀`, each of whose objects comes from a stage over `i₀`, is
the descent datum of the pullback of a finite locally free module over a stage. -/
private lemma exists_toDescentData_obj_iso_of_opensDiagram [∀ i, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) {i₀ : I} {s : Type u} [Finite s] {V : s → (D.obj i₀).Opens}
    (hV : IsOpenCover V) (hVaff : ∀ a, IsAffineOpen (V a))
    (DE : vectPseudofunctor.DescentData fun a ↦ opensConeι c (V a)) (j₀ : Over i₀)
    (N : ∀ a, vectPseudofunctor.obj (.mk (Opposite.op ((opensDiagram D i₀ (V a)).obj j₀))))
    (e : ∀ a, DE.obj a ≅ (vectPseudofunctor.map
      ((opensCone D c i₀ (V a)).π.app j₀).op.toLoc).toFunctor.obj (N a)) :
    ∃ (k : Over i₀) (M : vectPseudofunctor.obj (.mk (Opposite.op (D.obj k.left)))),
      Nonempty ((vectPseudofunctor.toDescentData fun a ↦ opensConeι c (V a)).obj
        ((vectPseudofunctor.map (c.π.app k.left).op.toLoc).toFunctor.obj M) ≅ DE) := by
  -- Preimages of the members of `V` and of their intersections are quasi-compact.
  have hV₂ (a b : s) : IsCompact ((V a ⊓ V b : (D.obj i₀).Opens) : Set (D.obj i₀)) :=
    (hVaff a).isCompact.inter_of_isOpen (hVaff b).isCompact (V a).isOpen (V b).isOpen
  have hV₃ (a b d : s) : IsCompact ((V a ⊓ V b ⊓ V d : (D.obj i₀).Opens) : Set (D.obj i₀)) :=
    (hV₂ a b).inter_of_isOpen (hVaff d).isCompact (V a ⊓ V b).isOpen (V d).isOpen
  exact Pseudofunctor.exists_toDescentData_obj_iso_of_cones
    (F := vectPseudofunctor) (S := Over.forget i₀ ⋙ D) (cS := c.whisker (Over.forget i₀))
    (X := fun a ↦ opensDiagram D i₀ (V a)) (cX := fun a ↦ opensCone D c i₀ (V a))
    (fun a ↦ opensDiagramι D i₀ (V a)) (fun a ↦ opensConeι c (V a))
    (fun a j ↦ opensCone_π_app_comp_opensDiagramι_app (V a) j)
    (P := fun a b ↦ opensDiagram D i₀ (V a ⊓ V b))
    (cP := fun a b ↦ opensCone D c i₀ (V a ⊓ V b))
    (fun a b ↦ opensDiagramHomOfLE inf_le_left) (fun a b ↦ opensDiagramHomOfLE inf_le_right)
    (fun a b j ↦ isPullback_opensDiagramHomOfLE_app (V a) (V b) j)
    (fun a b ↦ opensConeHomOfLE c inf_le_left) (fun a b ↦ opensConeHomOfLE c inf_le_right)
    (fun a b ↦ isPullback_opensConeHomOfLE (V a) (V b))
    (fun a b j ↦ opensCone_π_app_comp_opensDiagramHomOfLE _ j)
    (fun a b j ↦ opensCone_π_app_comp_opensDiagramHomOfLE _ j)
    (Z := fun a b d ↦ opensDiagram D i₀ (V a ⊓ V b ⊓ V d))
    (cZ := fun a b d ↦ opensCone D c i₀ (V a ⊓ V b ⊓ V d))
    (fun a b d ↦ opensDiagramHomOfLE (inf_le_left.trans inf_le_left))
    (fun a b d ↦ opensDiagramHomOfLE (inf_le_left.trans inf_le_right))
    (fun a b d ↦ opensDiagramHomOfLE inf_le_right)
    (fun a b d j ↦ (opensDiagramHomOfLE_app_comp_ι _ j).trans
      (opensDiagramHomOfLE_app_comp_ι _ j).symm)
    (fun a b d j ↦ (opensDiagramHomOfLE_app_comp_ι _ j).trans
      (opensDiagramHomOfLE_app_comp_ι _ j).symm)
    (fun a b d j ↦ exists_lift_opensDiagram (V a) (V b) (V d) j)
    (fun a b d ↦ opensConeHomOfLE c (inf_le_left.trans inf_le_left))
    (fun a b d ↦ opensConeHomOfLE c (inf_le_left.trans inf_le_right))
    (fun a b d ↦ opensConeHomOfLE c inf_le_right)
    (fun a b d ↦ (opensConeHomOfLE_comp_ι _).trans (opensConeHomOfLE_comp_ι _).symm)
    (fun a b d ↦ (opensConeHomOfLE_comp_ι _).trans (opensConeHomOfLE_comp_ι _).symm)
    (fun a b d j ↦ opensCone_π_app_comp_opensDiagramHomOfLE _ j)
    (fun a b d j ↦ opensCone_π_app_comp_opensDiagramHomOfLE _ j)
    (fun a b d j ↦ opensCone_π_app_comp_opensDiagramHomOfLE _ j)
    (fun a b ↦ exists_pullHom_eq_opensDiagram hc (hV₂ a b))
    (fun a ↦ exists_map_eq_opensDiagram hc (hVaff a).isCompact)
    (fun a b d ↦ exists_map_eq_opensDiagram hc (hV₃ a b d))
    (fun j ↦ ⟨j, 𝟙 j, (vectPseudofunctor.isEquivalence_toDescentData
      (fun a ↦ (opensDiagramι D i₀ (V a)).app j)
      (ofArrows_preimage_ι_mem_fpqcTopology hV (D.map j.hom))).essSurj⟩) DE j₀ N e

/-- Every finite locally free module on the limit of a cofiltered diagram of quasi-compact
quasi-separated schemes with affine transition morphisms is isomorphic to the pullback of a
finite locally free module on some member of the diagram, in terms of the pseudofunctor of
finite locally free modules. -/
theorem exists_iso_map_obj_of_vectPseudofunctor [∀ i, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) (M : vectPseudofunctor.obj (.mk (Opposite.op c.pt))) :
    ∃ (i : I) (N : vectPseudofunctor.obj (.mk (Opposite.op (D.obj i)))),
      Nonempty (M ≅ (vectPseudofunctor.map (c.π.app i).op.toLoc).toFunctor.obj N) := by
  obtain ⟨i₀, s, _, V, hV, hVaff, htriv⟩ :=
    hc.exists_isOpenCover_pullback_iso_free_of_finiteLocallyFree ⟨M.obj.obj, M.property⟩
  choose n hn θ using htriv
  let fc (a : s) := opensConeι c (V a)
  have := vectPseudofunctor.isEquivalence_toDescentData fc
    (ofArrows_preimage_ι_mem_fpqcTopology hV (c.π.app i₀))
  -- On the preimage of `V a`, the module `M` is the pullback of a free module on the stage `i₀`.
  obtain ⟨k, N, ⟨iso⟩⟩ := hc.exists_toDescentData_obj_iso_of_opensDiagram hV hVaff
    ((vectPseudofunctor.toDescentData fc).obj M) (Over.mk (𝟙 i₀))
    (fun a ↦ (vectPseudofunctorEquiv _).inverse.obj (FiniteLocallyFreeSheaf.free _ (n a)))
    fun a ↦ ObjectProperty.isoMk _ (ObjectProperty.isoMk _ ((θ a).some ≪≫
      (SheafOfModules.pullbackObjFreeIso
        ((opensCone D c i₀ (V a)).π.app (Over.mk (𝟙 i₀))).toRingCatSheafHom (n a)).symm))
  exact ⟨k.left, N, ⟨((Functor.FullyFaithful.ofFullyFaithful
    (vectPseudofunctor.toDescentData fc)).preimageIso iso).symm⟩⟩

/-- **Finite locally free sheaves on a limit come from a finite stage.** Every finite locally
free sheaf on the limit of a cofiltered diagram of quasi-compact quasi-separated schemes with
affine transition morphisms is isomorphic to the pullback of a finite locally free sheaf on some
member of the diagram. -/
@[stacks 01ZR "(1), for finite locally free modules"]
theorem exists_pullback_obj_iso_of_finiteLocallyFree [∀ i, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) (E : FiniteLocallyFreeSheaf c.pt) :
    ∃ (i : I) (M : FiniteLocallyFreeSheaf (D.obj i)),
      Nonempty ((PB (c.π.app i)).obj M.obj ≅ E.obj) := by
  obtain ⟨i, N, ⟨e⟩⟩ :=
    hc.exists_iso_map_obj_of_vectPseudofunctor ((vectPseudofunctorEquiv c.pt).inverse.obj E)
  exact ⟨i, ⟨N.obj.obj, N.property⟩,
    ⟨(ObjectProperty.ι _).mapIso ((vectPseudofunctorEquiv _).functor.mapIso e.symm)⟩⟩

open FiniteLocallyFreeSheaf in
/-- A morphism from a free sheaf on a cofiltered limit of quasi-compact quasi-separated schemes
with affine transitions to the pullback of a finite locally free sheaf on a stage is the pullback
of a morphism out of the free sheaf on a later stage. -/
theorem exists_pullbackFreeHom_eq_of_finiteLocallyFree [∀ i, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) {i : I} (E : FiniteLocallyFreeSheaf (D.obj i)) {n : Type u} [Finite n]
    (a : (free c.pt n).obj ⟶ (PB (c.π.app i)).obj E.obj) :
    ∃ (j : I) (f : j ⟶ i) (β : (free (D.obj j) n).obj ⟶ (PB (D.map f)).obj E.obj),
      pullbackFreeHom (c.π.app j) β ≫
        (Scheme.Modules.pullbackComp (c.π.app j) (D.map f)).hom.app E.obj ≫
          (pullbackCongr (c.w f)).hom.app E.obj = a := by
  obtain ⟨j, f, b, hb⟩ := hc.exists_pullback_map_eq_of_finiteLocallyFree (free (D.obj i) n) E
    ((Scheme.Modules.pullbackObjFreeIso (c.π.app i) n).hom ≫ a)
  refine ⟨j, f, (Scheme.Modules.pullbackObjFreeIso (D.map f) n).inv ≫ b, ?_⟩
  have hb' : (PB (c.π.app j)).map b ≫
      (Scheme.Modules.pullbackComp (c.π.app j) (D.map f)).hom.app E.obj ≫
        (pullbackCongr (c.w f)).hom.app E.obj =
      (Scheme.Modules.pullbackComp (c.π.app j) (D.map f)).hom.app (free (D.obj i) n).obj ≫
        (pullbackCongr (c.w f)).hom.app (free (D.obj i) n).obj ≫
          (Scheme.Modules.pullbackObjFreeIso (c.π.app i) n).hom ≫ a := by
    rw [← hb]
    simp
  rw [pullbackFreeHom_def, Functor.map_comp, Category.assoc, Category.assoc, hb',
    pullbackObjFreeIso_inv_comp_assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Limits.IsLimit
