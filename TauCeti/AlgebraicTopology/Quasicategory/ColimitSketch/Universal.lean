/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence

/-!
# Universal maps out of a sketch

Let `X` be a simplicial set with distinguished cocones, `B` a quasicategory, and `P` a class of
quasicategories. A continuous map `m : X ⟶ B` is *universal* for `P` if restriction along `m` is a
categorical equivalence from the quasicategory of colimit preserving functors `B ⟶ D` to the
quasicategory of continuous functors `X ⟶ D`, for all `D` in `P`. In contrast to local equivalences,
this property is invariant under equivalences of `B`.

## Main definitions

* `SSet.ColimitSketch.IsUniversal P m`.

## Main results

* `SSet.ColimitSketch.IsUniversal.exists_nonempty_iso`: continuous functors on `X` extend to `B`.
* `SSet.ColimitSketch.IsUniversal.nonempty_iso`: the extension is unique up to equivalence.
* `SSet.ColimitSketch.IsUniversal.exists_isCategoricalEquivalence`: the target of a universal map is
  unique up to equivalence.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet.ColimitSketch

open QCat

variable {ι : Type w'} {K : ι → SSet.{u}} {X : ColimitSketch K}

/-- Continuous maps can be composed with colimit preserving functors. -/
lemma IsContinuous.comp {B D : SSet.{u}} {m : X.carrier ⟶ B} (hm : X.IsContinuous m) {f : B ⟶ D}
    (hf : (ofSSet K B).IsContinuous f) : X.IsContinuous (m ≫ f) := fun i φ hφ ↦ by
  rw [← Category.assoc]
  exact hf i _ (hm i φ hφ)

/-- Restriction of continuous functors is functorial. -/
lemma restrictFunctors_comp {ι₁ ι₂ : Type*} {K₁ : ι₁ → SSet.{u}} {K₂ : ι₂ → SSet.{u}}
    {Y : ColimitSketch K₁} {Z : ColimitSketch K₂} {k : X.carrier ⟶ Y.carrier}
    {l : Y.carrier ⟶ Z.carrier} {D : SSet.{u}}
    (hk : ∀ f : Y.carrier ⟶ D, Y.IsContinuous f → X.IsContinuous (k ≫ f))
    (hl : ∀ f : Z.carrier ⟶ D, Z.IsContinuous f → Y.IsContinuous (l ≫ f))
    {m : X.carrier ⟶ Z.carrier} (h : k ≫ l = m)
    (hm : ∀ f : Z.carrier ⟶ D, Z.IsContinuous f → X.IsContinuous (m ≫ f)) :
    restrictFunctors l hl ≫ restrictFunctors k hk = restrictFunctors m hm := by
  subst h
  rw [← cancel_mono (X.functors D).ι, Category.assoc, restrictFunctors_ι, restrictFunctors_ι,
    ← Category.assoc, restrictFunctors_ι, Category.assoc, pre_map]
  rfl

/-- Consider a commutative square `k ≫ m = m' ≫ n` of maps between sketches. If restriction along
`k`, `m'` and `n` induces categorical equivalences on continuous functors to `D`, then so does
restriction along `m`. -/
theorem isCategoricalEquivalence_restrictFunctors_of_comm {ι₁ ι₂ ι₃ : Type*} {K₁ : ι₁ → SSet.{u}}
    {K₂ : ι₂ → SSet.{u}} {K₃ : ι₃ → SSet.{u}} {X' : ColimitSketch K₁} {Y : ColimitSketch K₂}
    {Y' : ColimitSketch K₃} {D : SSet.{u}} [D.Quasicategory] {k : X.carrier ⟶ X'.carrier}
    {m : X'.carrier ⟶ Y'.carrier} {m' : X.carrier ⟶ Y.carrier} {n : Y.carrier ⟶ Y'.carrier}
    (hk : ∀ f : X'.carrier ⟶ D, X'.IsContinuous f → X.IsContinuous (k ≫ f))
    (hm : ∀ f : Y'.carrier ⟶ D, Y'.IsContinuous f → X'.IsContinuous (m ≫ f))
    (hm' : ∀ f : Y.carrier ⟶ D, Y.IsContinuous f → X.IsContinuous (m' ≫ f))
    (hn : ∀ f : Y'.carrier ⟶ D, Y'.IsContinuous f → Y.IsContinuous (n ≫ f)) (h : k ≫ m = m' ≫ n)
    (h₁ : IsCategoricalEquivalence (X := ⟨X'.functors D, inferInstance⟩)
      (Y := ⟨X.functors D, inferInstance⟩) (ObjectProperty.homMk (restrictFunctors k hk)))
    (h₂ : IsCategoricalEquivalence (X := ⟨Y.functors D, inferInstance⟩)
      (Y := ⟨X.functors D, inferInstance⟩) (ObjectProperty.homMk (restrictFunctors m' hm')))
    (h₃ : IsCategoricalEquivalence (X := ⟨Y'.functors D, inferInstance⟩)
      (Y := ⟨Y.functors D, inferInstance⟩) (ObjectProperty.homMk (restrictFunctors n hn))) :
    IsCategoricalEquivalence (X := ⟨Y'.functors D, inferInstance⟩)
      (Y := ⟨X'.functors D, inferInstance⟩) (ObjectProperty.homMk (restrictFunctors m hm)) := by
  refine h₁.of_comp_right ((congrArg IsCategoricalEquivalence ?_).mp (h₃.comp h₂))
  refine ObjectProperty.hom_ext _ ?_
  change restrictFunctors n hn ≫ restrictFunctors m' hm' =
    restrictFunctors m hm ≫ restrictFunctors k hk
  rw [← cancel_mono (X.functors D).ι, Category.assoc, restrictFunctors_ι, Category.assoc,
    restrictFunctors_ι, ← Category.assoc, restrictFunctors_ι, ← Category.assoc, restrictFunctors_ι,
    Category.assoc, Category.assoc]
  refine congrArg ((Y'.functors D).ι ≫ ·) ?_
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h]

/-- A continuous map `m : X ⟶ B` from a sketch to a simplicial set is universal for a class `P` of
quasicategories if restriction along `m` is a categorical equivalence from the colimit preserving
functors `B ⟶ D` to the continuous functors `X ⟶ D`, for all `D` in `P`. -/
structure IsUniversal (P : ObjectProperty QCat.{u}) {B : SSet.{u}} (m : X.carrier ⟶ B) : Prop where
  isContinuous : X.IsContinuous m
  isCategoricalEquivalence (D : QCat.{u}) (hD : P D) : IsCategoricalEquivalence
    (X := ⟨(ofSSet K B).functors D.obj, inferInstance⟩) (Y := ⟨X.functors D.obj, inferInstance⟩)
    (ObjectProperty.homMk (restrictFunctors (Y := ofSSet K B) m fun _ ↦ isContinuous.comp))

/-- A local equivalence to a quasicategory with colimits is universal. -/
theorem IsLocalEquivalence.isUniversal {B : SSet.{u}} [B.Quasicategory]
    (hB : HasColimitsOfShapes K B) {m : X.carrier ⟶ B}
    (hm : IsLocalEquivalence (Y := ofSSet K B) m) {P : ObjectProperty QCat.{u}}
    (hP : ∀ D, P D → HasColimitsOfShapes K D.obj) : IsUniversal P m where
  isContinuous := hm.isContinuous_comp hB (f := 𝟙 _) fun _ _ hφ ↦ hφ
  isCategoricalEquivalence D hD := .of_rlp_monomorphisms (hm.rlp_restrict (hP D hD))

namespace IsUniversal

variable [hX : X.carrier.Quasicategory] {P : ObjectProperty QCat.{u}} {B : QCat.{u}}
  {m : (⟨X.carrier, hX⟩ : QCat) ⟶ B}

/-- **Extension.** A continuous functor on the sketch extends to a colimit preserving functor on the
target of a universal map, up to equivalence. -/
theorem exists_nonempty_iso (hm : IsUniversal (X := X) P m.hom) {D : QCat.{u}} (hD : P D)
    (h : (⟨X.carrier, hX⟩ : QCat) ⟶ D) (hh : X.IsContinuous h.hom) :
    ∃ f : B ⟶ D, PreservesColimitsOfShapes K f.hom ∧ Nonempty (m ≫ f ≅ h) := by
  obtain ⟨w, hw⟩ := exists_functors_vertex h.hom hh
  obtain ⟨v, e, he⟩ := (hm.isCategoricalEquivalence D hD).exists_isEquivalence w
  let f := ihomObj₀Equiv _ _ v.val
  have hv : v.val = (ihomObj₀Equiv _ _).symm f := (Equiv.symm_apply_apply _ _).symm
  obtain ⟨e', he'⟩ := (nonempty_iso_mk_functors_iff _ _).1
    (HomotopyCategory.nonempty_iso_mk_iff.2 ⟨e, he⟩)
  exact ⟨ObjectProperty.homMk f, isContinuous_functors v, nonempty_iso_of_isEquivalence
    (α := e'.ofEq (restrictFunctors_app_val (fun _ ↦ hm.isContinuous.comp) hv)
      hw) ((Edge.isEquivalence_ofEq_iff _ _).2 he')⟩

/-- **Uniqueness.** Colimit preserving functors on the target of a universal map are equivalent if
their restrictions are. -/
theorem nonempty_iso (hm : IsUniversal (X := X) P m.hom) {D : QCat.{u}} (hD : P D) {f g : B ⟶ D}
    (hf : PreservesColimitsOfShapes K f.hom) (hg : PreservesColimitsOfShapes K g.hom)
    (h : Nonempty (m ≫ f ≅ m ≫ g)) : Nonempty (f ≅ g) := by
  obtain ⟨v, hv⟩ := exists_functors_vertex (X := ofSSet K B.obj) f.hom hf
  obtain ⟨w, hw⟩ := exists_functors_vertex (X := ofSSet K B.obj) g.hom hg
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso h.some
  have : (mapHomotopyCategory (restrictFunctors (Y := ofSSet K B.obj) (D := D.obj) m.hom
      fun _ ↦ hm.isContinuous.comp)).IsEquivalence :=
    (hm.isCategoricalEquivalence D hD).isEquivalence_mapHomotopyCategory
  obtain ⟨i⟩ := (nonempty_iso_mk_functors_iff _ _).2
    ⟨α.ofEq (restrictFunctors_app_val (fun _ ↦ hm.isContinuous.comp) hv).symm
      (restrictFunctors_app_val (fun _ ↦ hm.isContinuous.comp) hw).symm,
        (Edge.isEquivalence_ofEq_iff _ _).2 hα⟩
  obtain ⟨e, he⟩ := (nonempty_iso_mk_functors_iff v w).1
    ⟨(mapHomotopyCategory (restrictFunctors (Y := ofSSet K B.obj) m.hom
      fun _ ↦ hm.isContinuous.comp)).preimageIso i⟩
  exact nonempty_iso_of_isEquivalence (α := e.ofEq hv hw) ((Edge.isEquivalence_ofEq_iff _ _).2 he)

/-- **Uniqueness of universal maps.** Two universal maps out of a sketch, whose targets lie in the
class of quasicategories, differ by a categorical equivalence. -/
theorem exists_isCategoricalEquivalence (hm : IsUniversal (X := X) P m.hom) (hB : P B)
    {B' : QCat.{u}} (hB' : P B') {m' : (⟨X.carrier, hX⟩ : QCat) ⟶ B'}
    (hm' : IsUniversal (X := X) P m'.hom) : ∃ f : B ⟶ B', IsCategoricalEquivalence f ∧
      PreservesColimitsOfShapes K f.hom ∧ Nonempty (m ≫ f ≅ m') := by
  obtain ⟨f, hf, ⟨a⟩⟩ := hm.exists_nonempty_iso hB' m' hm'.isContinuous
  obtain ⟨g, hg, ⟨b⟩⟩ := hm'.exists_nonempty_iso hB m hm.isContinuous
  have hid (T : QCat.{u}) : PreservesColimitsOfShapes K (𝟙 T : T ⟶ T).hom := fun _ _ hφ ↦ hφ
  have hη : Nonempty (𝟙 B ≅ f ≫ g) := hm.nonempty_iso hB (hid B) (hf.comp hg)
    ⟨Bicategory.rightUnitor m ≪≫ b.symm ≪≫ Bicategory.whiskerRightIso a.symm g ≪≫
      Bicategory.associator m f g⟩
  have hε : Nonempty (g ≫ f ≅ 𝟙 B') := hm'.nonempty_iso hB' (hg.comp hf) (hid B')
    ⟨(Bicategory.associator m' g f).symm ≪≫ Bicategory.whiskerRightIso b f ≪≫ a ≪≫
      (Bicategory.rightUnitor m').symm⟩
  exact ⟨f, (isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit hη.some hε.some, rfl⟩, hf, ⟨a⟩⟩

end IsUniversal

end SSet.ColimitSketch

end
