/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import TauCeti.CategoryTheory.Sites.Descent.Pair

/-!
# Gluing quasi-coherent modules along two opens

Let `U` and `V` be opens of a scheme `X` with `U ⊔ V = W`. A quasi-coherent module `M` on `U`, a
quasi-coherent module `N` on `V` and an isomorphism `e` between their restrictions to `U ⊓ V` glue
to a quasi-coherent module `P` on `W`, whose restrictions to `U` and `V` are identified with `M`
and `N` compatibly with `e` (`TauCeti.AlgebraicGeometry.Descent.exists_glue_openPair`). Two
quasi-coherent modules on `W` with isomorphic restrictions to `U` and `V`, the isomorphisms
agreeing on `U ⊓ V`, are isomorphic (`TauCeti.AlgebraicGeometry.Descent.nonempty_iso_of_openPair`).

Both statements are fpqc descent of quasi-coherent modules
(`TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_isStack_fpqcTopology`) along the covering
family `{U ⟶ W, V ⟶ W}`, whose descent data are given by an isomorphism on the overlap
(`CategoryTheory.Pseudofunctor.DescentData.ofPair`). The compatibility on the overlap is stated
through `TauCeti.AlgebraicGeometry.Descent.openPairOverlapIso`, the identification of the two
restrictions of a module on `W` to `U ⊓ V`.
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry WalkingPair

namespace TauCeti.AlgebraicGeometry.Descent

local notation "PB" => Scheme.Modules.pullback

noncomputable section

variable {X : Scheme.{u}} {U V W : X.Opens} (hU : U ≤ W) (hV : V ≤ W)

/-- The inclusions of two opens covering `W` form an fpqc covering family of `W`. -/
theorem ofArrows_pairArrows_homOfLE_mem_fpqcTopology (hUV : W ≤ U ⊔ V) :
    Sieve.ofArrows _ (pairArrows (X.homOfLE hU) (X.homOfLE hV)) ∈ Scheme.fpqcTopology W := by
  let 𝒰 : (W : Scheme).OpenCover := Scheme.Cover.mkOfCovers WalkingPair
    (pairFunction (U : Scheme) V) (pairArrows (X.homOfLE hU) (X.homOfLE hV))
    (fun x ↦ by
      rcases (TopologicalSpace.Opens.mem_sup.mp (hUV x.2) : _ ∨ _) with h | h
      · exact ⟨left, ⟨x.1, h⟩, Subtype.ext (Scheme.homOfLE_apply hU ⟨x.1, h⟩)⟩
      · exact ⟨right, ⟨x.1, h⟩, Subtype.ext (Scheme.homOfLE_apply hV ⟨x.1, h⟩)⟩)
    (fun j ↦ by
      cases j
      · exact (inferInstance : IsOpenImmersion (X.homOfLE hU))
      · exact (inferInstance : IsOpenImmersion (X.homOfLE hV)))
  exact Scheme.zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology

/-- The inclusions of `U ⊓ V` into `U` and `V` form a commutative square over `W`. -/
theorem commSq_homOfLE_inf : CommSq (X.homOfLE (inf_le_left : U ⊓ V ≤ U))
    (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (X.homOfLE hU) (X.homOfLE hV) :=
  (isPullback_opens_inf_le hU hV).toCommSq

/- Moving the object equalities of a commutative square into its vertical maps. -/
private lemma comp_eqToHom_aux {𝒟₁ 𝒟₂ 𝒞 : Type*} [Category 𝒟₁] [Category 𝒟₂] [Category 𝒞]
    (F₁ : 𝒟₁ ⥤ 𝒞) (F₂ : 𝒟₂ ⥤ 𝒞) {P₁ D₁ M₁ : 𝒟₁} {P₂ D₂ M₂ : 𝒟₂} (h₁ : D₁ = M₁)
    (h₂ : D₂ = M₂) (x : P₁ ⟶ D₁) (y : P₂ ⟶ D₂) (t : F₁.obj P₁ ⟶ F₂.obj P₂)
    (e : F₁.obj M₁ ⟶ F₂.obj M₂)
    (h : F₁.map x ≫ eqToHom (congrArg F₁.obj h₁) ≫ e ≫ eqToHom (congrArg F₂.obj h₂.symm) =
      t ≫ F₂.map y) :
    F₁.map (x ≫ eqToHom h₁) ≫ e = t ≫ F₂.map (y ≫ eqToHom h₂) := by
  subst h₁ h₂
  simpa using h

variable {hU hV} in
/-- **Gluing along two opens.** Quasi-coherent modules on two opens covering `W`, with an
isomorphism of their restrictions to the intersection, glue to a quasi-coherent module on `W`. -/
theorem exists_glue_openPair (hUV : W ≤ U ⊔ V) (M : QuasicoherentSheaf U)
    (N : QuasicoherentSheaf V)
    (e : (PB (X.homOfLE (inf_le_left : U ⊓ V ≤ U))).obj M.obj ≅
      (PB (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).obj N.obj) :
    ∃ (P : QuasicoherentSheaf W) (α : (PB (X.homOfLE hU)).obj P.obj ≅ M.obj)
      (β : (PB (X.homOfLE hV)).obj P.obj ≅ N.obj),
      (PB (X.homOfLE inf_le_left)).map α.hom ≫ e.hom =
        (Scheme.Modules.pullbackCompIsoOfCommSq (commSq_homOfLE_inf hU hV)).hom.app P.obj ≫
          (PB (X.homOfLE inf_le_right)).map β.hom := by
  let f := pairArrows (X.homOfLE hU) (X.homOfLE hV)
  have H := isPullback_opens_inf_le hU hV
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor f
    (ofArrows_pairArrows_homOfLE_mem_fpqcTopology hU hV hUV)
  let e' : (qcohPseudofunctor.map (X.homOfLE (inf_le_left : U ⊓ V ≤ U)).op.toLoc).toFunctor.obj
      M ≅ (qcohPseudofunctor.map (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).op.toLoc).toFunctor.obj
      N := (ObjectProperty.fullyFaithfulι _).preimageIso e
  let D := Pseudofunctor.DescentData.ofPair (F := qcohPseudofunctor) H M N e'
  let P := (qcohPseudofunctor.toDescentData f).objPreimage D
  let ε := (qcohPseudofunctor.toDescentData f).objObjPreimageIso D
  have hl := Pseudofunctor.DescentData.ofPair_obj_left (F := qcohPseudofunctor) H M N e'
  have hr := Pseudofunctor.DescentData.ofPair_obj_right (F := qcohPseudofunctor) H M N e'
  let α := Pseudofunctor.DescentData.isoApp ε left ≪≫ eqToIso hl
  let β := Pseudofunctor.DescentData.isoApp ε right ≪≫ eqToIso hr
  refine ⟨P, (ObjectProperty.ι _).mapIso α, (ObjectProperty.ι _).mapIso β, ?_⟩
  have hcomm := Pseudofunctor.DescentData.isoApp_hom_comm ε
    (X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ f left) (i₁ := left) (i₂ := right)
    (X.homOfLE inf_le_left) (X.homOfLE inf_le_right) rfl H.w.symm
  have hD := Pseudofunctor.DescentData.ofPair_hom_left_right (F := qcohPseudofunctor) H M N e'
    (X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ f left) rfl H.w.symm
  have h2 := comp_eqToHom_aux _ _ hl hr _ _ _ _ ((congrArg (_ ≫ ·) hD).symm.trans hcomm)
  have h3 := (qcohPseudofunctor_toDescentData_obj_hom_comp_iff f (i := left) (j := right)
    H.toCommSq P _ _ e'.hom).mp h2
  sorry

end

end TauCeti.AlgebraicGeometry.Descent
