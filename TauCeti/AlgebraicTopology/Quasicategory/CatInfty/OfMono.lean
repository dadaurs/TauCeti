/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Subcategory
public import TauCeti.CategoryTheory.Enriched.OfMono
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.SimplicialNerve.TrivialFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

/-!
# Functors between subcategories of `Cat∞`

Let `P`, `P'` be classes of quasicategories and `W`, `W'` multiplicative classes of functors. We
give a criterion for constructing a functor between the corresponding subcategories of `Cat∞`.

The data are a quasicategory `Φ C` in `P'` for every `C` in `P`, with a monomorphism
`i C : Φ C ⟶ C`, and for all `C` and `D` a functor between the quasicategories of functors in `W`
from `C` to `D` and of functors in `W'` from `Φ C` to `Φ D` that is compatible with restriction
along `i`. These data determine a simplicial functor `SSet.CatInftyΔ.ofMono` between the simplicial
presentations. If the functors between functor quasicategories are trivial fibrations, then so
are the maps of mapping spaces.

The main example is the functor that sends an accessible quasicategory to its full subcategory of
compact objects.

## References

* J. Lurie, *Higher Topos Theory*, Section 5.5.7.
-/

public section

open CategoryTheory SimplicialCategory SimplicialNerve MonoidalClosed MonoidalCategory
  MorphismProperty Simplicial SSet.QCat Limits

universe u

namespace SSet

/-- Postcomposition in the simplicial category of simplicial sets is postcomposition in the
internal hom. -/
lemma eHomWhiskerLeft_eq (K : SSet.{u}) {A B : SSet.{u}} (g : A ⟶ B) :
    eHomWhiskerLeft SSet K g = (ihom K).map g := (rfl)

/-- Precomposition in the simplicial category of simplicial sets is precomposition in the
internal hom. -/
lemma eHomWhiskerRight_eq {A B : SSet.{u}} (f : A ⟶ B) (K : SSet.{u}) :
    eHomWhiskerRight SSet f K = (pre f).app K := by
  apply uncurry_injective
  refine Eq.trans ?_ (uncurry_pre f K).symm
  ext n ⟨a, φ⟩
  exact congrArg (fun g ↦ (φ.app n g) (f.app n a)) (Category.id_comp (𝟙 n))

/-- A map of quasicategories that is a trivial fibration induces a trivial fibration on cores. -/
theorem rlp_core_map {A B : SSet.{u}} [Quasicategory A] [Quasicategory B] {p : A ⟶ B}
    (hp : (monomorphisms SSet).rlp p) : (monomorphisms SSet).rlp (core.map p) := by
  intro Y Z i hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  have sq' : CommSq (t ≫ A.core.ι) i p (b ≫ B.core.ι) := ⟨by
    rw [Category.assoc, ← core.map_ι, sq.w_assoc]⟩
  have : sq'.HasLift := (hp i hi).sq_hasLift sq'
  have hc : B.core.preimage p = A.core := by
    rw [← reflectsIsomorphisms_mapHomotopyCategory_iff_preimage_core,
      reflectsIsomorphisms_mapHomotopyCategory_iff]
    intro x y e he
    exact ((IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨A, inferInstance⟩)
      (Y := ⟨B, inferInstance⟩) (p := ObjectProperty.homMk p) hp).isEquivalence_map_iff e).1 he
  have hl : Subcomplex.range sq'.lift ≤ A.core := by
    refine le_of_le_of_eq ((Subcomplex.image_le_iff _ _ _).1 ?_) hc
    rw [← Subcomplex.range_comp, sq'.fac_right]
    rintro _ _ ⟨x, rfl⟩
    exact (b.app _ x).property
  exact ⟨⟨⟨Subcomplex.lift sq'.lift hl,
    by rw [← cancel_mono A.core.ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left],
    by rw [← cancel_mono B.core.ι, Category.assoc, core.map_ι, Subcomplex.lift_ι_assoc,
      sq'.fac_right]⟩⟩⟩

namespace CatInftyΔ

/-- The simplicial functor from the simplicial presentation of `Cat∞` to the simplicial category of
simplicial sets. On mapping spaces it is the inclusion of the core of a functor quasicategory. -/
@[expose, simps]
noncomputable def forget : EnrichedFunctor SSet.{u} CatInftyΔ.{u} SSet.{u} where
  obj X := X.obj.toSSet
  map X Y := (sHom X.obj.toSSet Y.obj.toSSet).core.ι
  map_id X := CoreEnriched.eId_ι X.obj
  map_comp X Y Z := CoreEnriched.eComp_ι X.obj Y.obj Z.obj

instance (X Y : CatInftyΔ.{u}) : Mono (forget.map X Y) :=
  have (A : SSet.{u}) : Mono A.core.ι := inferInstance
  this _

section

variable (P : ObjectProperty QCat.{u}) (W : FunctorProperty.{u}) [W.IsMultiplicative]

/-- The simplicial functor from a restriction of the simplicial presentation of `Cat∞` to the
simplicial category of simplicial sets. -/
noncomputable abbrev toSSet : EnrichedFunctor SSet.{u} (subcategory P W) SSet.{u} :=
  (inclusion (fun X ↦ P (toQCat.obj X)) (W.inverseImage toQCat)).comp SSet forget

instance (X Y : subcategory P W) : Mono ((toSSet P W).map X Y) :=
  inferInstanceAs (Mono ((inclusion (fun X ↦ P (toQCat.obj X)) (W.inverseImage toQCat)).map X Y ≫
    forget.map _ _))

/-- The functor to simplicial sets is the inclusion of the core of the quasicategory of functors in
`W` into the quasicategory of all functors. -/
lemma sHomIso_hom_ι_ι {X Y : QCat.{u}} (hx : P X) (hy : P Y) :
    (sHomIso P W hx hy).hom ≫ (functorsOfProperty W X Y : SSet).core.ι ≫
      (functorsOfProperty W X Y).ι = (toSSet P W).map (objMk P W X hx) (objMk P W Y hy) :=
  sHomIso_hom_comp_ι_ι P W hx hy

end

section OfMono

private lemma comp_eq_of_iso {S S' A A' F F' B B' T : SSet.{u}} (e : S ≅ A) (e' : S' ≅ A')
    (m : A ⟶ A') (k : A ⟶ F) (k' : A' ⟶ F') (m' : F ⟶ F') (c : F ⟶ B) (c' : F' ⟶ B')
    (j : S ⟶ B) (j' : S' ⟶ B') (l : B' ⟶ T) {r : B ⟶ T} (h₁ : e.hom ≫ k ≫ c = j)
    (h₂ : e'.hom ≫ k' ≫ c' = j') (h₃ : m ≫ k' = k ≫ m') (h : m' ≫ c' ≫ l = c ≫ r) :
    (e.hom ≫ m ≫ e'.inv) ≫ j' ≫ l = j ≫ r := by
  subst h₁ h₂
  simp [reassoc_of% h₃, h]

private lemma rlp_of_iso {S S' A A' : SSet.{u}} (e : S ≅ A) (e' : S' ≅ A') {m : A ⟶ A'}
    (hm : (monomorphisms SSet).rlp m) : (monomorphisms SSet).rlp (e.hom ≫ m ≫ e'.inv) := by
  exact ((monomorphisms SSet).rlp.cancel_left_of_respectsIso _ _).2
    (((monomorphisms SSet).rlp.cancel_right_of_respectsIso _ _).2 hm)

variable {P P' : ObjectProperty QCat.{u}} {W W' : FunctorProperty.{u}} [W.IsMultiplicative]
  [W'.IsMultiplicative] (Φ : QCat.{u} → QCat.{u}) (hΦ : ∀ X, P X → P' (Φ X)) (i : ∀ X, Φ X ⟶ X)
  [∀ X, Mono (i X).hom]
  (r : ∀ X Y : QCat.{u}, P X → P Y →
    ((functorsOfProperty W X Y : SSet) ⟶ functorsOfProperty W' (Φ X) (Φ Y)))
  (hr : ∀ (X Y : QCat.{u}) (hX : P X) (hY : P Y),
    r X Y hX hY ≫ (functorsOfProperty W' (Φ X) (Φ Y)).ι ≫ (ihom _).map (i Y).hom =
      (functorsOfProperty W X Y).ι ≫ (pre (i X).hom).app _)

/-- The map of mapping spaces of `ofMono`: the restriction to cores of the given functor between
functor quasicategories. -/
@[expose]
noncomputable def ofMonoMap (X Y : subcategory P W) :
    sHom X Y ⟶ sHom (objMk P' W' (Φ (toQCat.obj X.obj.obj)) (hΦ _ X.property))
      (objMk P' W' (Φ (toQCat.obj Y.obj.obj)) (hΦ _ Y.property)) :=
  (sHomIso P W X.property Y.property).hom ≫ core.map (r _ _ X.property Y.property) ≫
    (sHomIso P' W' _ _).inv

omit [∀ X, Mono (i X).hom] in
include hr in
lemma ofMonoMap_comp (X Y : subcategory P W) :
    ofMonoMap Φ hΦ r X Y ≫ (toSSet P' W').map _ _ ≫
      eHomWhiskerLeft SSet _ (i (toQCat.obj Y.obj.obj)).hom =
        (toSSet P W).map X Y ≫ eHomWhiskerRight SSet (i (toQCat.obj X.obj.obj)).hom
          (toQCat.obj Y.obj.obj).obj := by
  have h (A B : QCat.{u}) (hA : P A) (hB : P B) :
      r A B hA hB ≫ (functorsOfProperty W' (Φ A) (Φ B)).ι ≫
        eHomWhiskerLeft SSet (Φ A).obj (i B).hom =
          (functorsOfProperty W A B).ι ≫ eHomWhiskerRight SSet (i A).hom B.obj :=
    (congrArg (_ ≫ _ ≫ ·) (eHomWhiskerLeft_eq _ _)).trans
      ((hr A B hA hB).trans (congrArg (_ ≫ ·) (eHomWhiskerRight_eq _ _)).symm)
  exact comp_eq_of_iso _ _ _ _ _ _ _ _ _ _ _
    (sHomIso_hom_ι_ι P W X.property Y.property)
    (sHomIso_hom_ι_ι P' W' (hΦ _ X.property) (hΦ _ Y.property)) (core.map_ι _) (h _ _ _ _)

/-- The simplicial functor between restrictions of the simplicial presentation of `Cat∞`
determined by a family of monomorphisms `i X : Φ X ⟶ X` and by functors `r` between functor
quasicategories that are compatible with restriction along `i`. -/
@[expose]
noncomputable def ofMono : EnrichedFunctor SSet.{u} (subcategory P W) (subcategory P' W') :=
  EnrichedFunctor.ofMono (toSSet P W) (toSSet P' W')
    (fun X ↦ objMk P' W' (Φ (toQCat.obj X.obj.obj)) (hΦ _ X.property))
    (fun X ↦ (i (toQCat.obj X.obj.obj)).hom)
    (fun K X ↦ by
      have := Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction K)
      exact inferInstanceAs (Mono ((ihom K).map (i (toQCat.obj X.obj.obj)).hom)))
    (ofMonoMap Φ hΦ r) (ofMonoMap_comp Φ hΦ i r hr)

@[simp]
lemma ofMono_obj (X : subcategory P W) : (ofMono Φ hΦ i r hr).obj X =
    objMk P' W' (Φ (toQCat.obj X.obj.obj)) (hΦ _ X.property) := (rfl)

/-- If the functors between functor quasicategories are trivial fibrations, then so are the maps of
mapping spaces. -/
theorem rlp_ofMono_map (h : ∀ (X Y : QCat.{u}) (hX : P X) (hY : P Y),
    (monomorphisms SSet).rlp (r X Y hX hY)) (X Y : subcategory P W) :
    (monomorphisms SSet).rlp ((ofMono Φ hΦ i r hr).map X Y) := by
  exact rlp_of_iso _ _ (rlp_core_map (h _ _ X.property Y.property))

/-- If the functors between functor quasicategories are trivial fibrations, then the induced functor
between subcategories of `Cat∞` is fully faithful. -/
theorem isFullyFaithful_simplicialNerveMap_ofMono (h : ∀ (X Y : QCat.{u}) (hX : P X) (hY : P Y),
    (monomorphisms SSet).rlp (r X Y hX hY)) :
    IsFullyFaithful (simplicialNerveMap (ofMono Φ hΦ i r hr)) :=
  isFullyFaithful_simplicialNerveMap _ (rlp_ofMono_map Φ hΦ i r hr h)

/-- If the functors between functor quasicategories are trivial fibrations, then the induced functor
between subcategories of `Cat∞` induces weak homotopy equivalences of mapping spaces. -/
theorem isWeakHomotopyEquivalence_rightMappingSpace_map_simplicialNerveMap_ofMono
    (h : ∀ (X Y : QCat.{u}) (hX : P X) (hY : P Y), (monomorphisms SSet).rlp (r X Y hX hY))
    (x y : nerve P W _⦋0⦌) : IsWeakHomotopyEquivalence
      (rightMappingSpace.map x y (simplicialNerveMap (ofMono Φ hΦ i r hr))) :=
  isWeakHomotopyEquivalence_rightMappingSpace_map_simplicialNerveMap _
    (rlp_ofMono_map Φ hΦ i r hr h) x y

end OfMono

end CatInftyΔ

end SSet
