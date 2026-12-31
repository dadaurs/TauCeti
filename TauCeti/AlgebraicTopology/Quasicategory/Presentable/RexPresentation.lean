/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Presentation
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Colimit

/-!
# Presentations of quasicategories with `κ`-small colimits

Let `κ` be an uncountable cardinal. Let `X j` be a family of essentially small quasicategories with
`κ`-small colimits and `a j : X j ⟶ A` maps to a small simplicial set that are jointly surjective on
vertices. We construct a quasicategory `B` with `κ`-small colimits and a map `k : A ⟶ B` that is
universal among the maps such that all the composites `a j ≫ k` preserve `κ`-small colimits. The
universal property is a lifting property for the mapping spaces of the simplicial category
presenting `SSet.RexCardinal κ`. For suitable `A` it says that `B` is the coproduct of the `X j`, or
a pushout.

## Main results

* `SSet.exists_rexPresentation`: the construction.
-/

public section

open CategoryTheory SimplicialCategory MonoidalClosed Simplicial

universe w u w'

namespace SSet

open CatInftyΔ QCat

variable {κ : Cardinal.{w}}

/-- For an uncountable cardinal `κ`, the universe lift of a small quasicategory with `κ`-small
colimits is an object of `RexCardinal κ`. -/
theorem isRexObject_uliftFunctor (hκ : Cardinal.aleph0 < κ) (B : SSet.{w})
    [Quasicategory (uliftFunctor.{u, w}.obj B)]
    [(uliftFunctor.{u, w}.obj B).HasCardinalSmallColimits κ] :
    IsRexObject.{w, max w u} κ ⟨uliftFunctor.{u, w}.obj B, inferInstance⟩ := by
  have : Quasicategory B := (quasicategory_uliftFunctor_obj_iff B).1 inferInstance
  have (n : ℕ) : Small.{w} ((uliftFunctor.{u, w}.obj B) _⦋n⦌) :=
    inferInstanceAs (Small.{w} (ULift.{u} (B _⦋n⦌)))
  have h : IsLocallySmall.{w} (uliftFunctor.{u, w}.obj B) := inferInstance
  have := IsLocallySmall.locallySmall_homotopyCategory (uliftFunctor.{u, w}.obj B)
  have : Small.{w} (uliftFunctor.{u, w}.obj B).HomotopyCategory :=
    small_of_surjective (f := HomotopyCategory.mk) fun X ↦ by
      induction X with | mk x => exact ⟨x, rfl⟩
  exact ⟨h, inferInstance, HasCardinalSmallColimits.isIdempotentComplete _ hκ, inferInstance⟩

section MappingSpaces

variable (κ)

/-- The simplicial category whose nerve is `RexCardinal κ`. -/
abbrev RexSimplicial : Type (u + 1) :=
  CatInftyΔ.subcategory (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ)

variable {κ}

/-- The object of `RexSimplicial κ` given by a quasicategory. -/
abbrev rexMk (X : QCat.{u}) (hX : IsRexObject.{w, u} κ X) : RexSimplicial.{w, u} κ :=
  objMk (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ) X hX

instance (X Y : RexSimplicial.{w, u} κ) : KanComplex (X ⟶[SSet] Y) :=
  SimplicialNerve.instKanComplexSHomRestricted (fun X ↦ IsRexObject.{w, u} κ (toQCat.obj X))
    ((preservesCardinalSmallColimits κ).inverseImage toQCat) X Y

variable {X Y Z : QCat.{u}} (hX : IsRexObject.{w, u} κ X) (hY : IsRexObject.{w, u} κ Y)
  (hZ : IsRexObject.{w, u} κ Z)

/-- The morphism of `RexSimplicial κ` given by a functor that preserves `κ`-small colimits. -/
@[expose]
noncomputable def rexHom (F : X ⟶ Y) (hF : PreservesCardinalSmallColimits F.hom κ) :
    rexMk X hX ⟶ rexMk Y hY :=
  CatInftyΔ.homMk _ (preservesCardinalSmallColimits κ) hX hY F hF

@[reassoc]
lemma rexHom_comp (F : X ⟶ Y) (hF : PreservesCardinalSmallColimits F.hom κ) (G : Y ⟶ Z)
    (hG : PreservesCardinalSmallColimits G.hom κ)
    (h : PreservesCardinalSmallColimits (F ≫ G).hom κ) :
    rexHom hX hY F hF ≫ rexHom hY hZ G hG = rexHom hX hZ (F ≫ G) h := by
  rfl

lemma edgeEquiv_symm_eq_edgeMk_rexHom (F : X ⟶ Y)
    (hF : PreservesCardinalSmallColimits F.hom κ) :
    (CatInftyΔ.edgeEquiv (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ) hX hY).symm
      ⟨F, hF⟩ = SimplicialNerve.edgeMk (rexHom hX hY F hF) :=
  (Equiv.symm_apply_eq _).2 (CatInftyΔ.edgeEquiv_edgeMk _ _ hX hY (rexHom hX hY F hF)).symm

/-- The edges of `RexCardinal κ` between vertices given by quasicategories are the functors that
preserve `κ`-small colimits. -/
lemma exists_edgeMk_rexHom_eq (e : Edge ((SimplicialNerve.vertexEquiv _).symm (rexMk X hX))
    ((SimplicialNerve.vertexEquiv _).symm (rexMk Y hY))) :
    ∃ F hF, SimplicialNerve.edgeMk (rexHom hX hY F hF) = e := by
  obtain ⟨f, rfl⟩ := SimplicialNerve.edgeMk_surjective e
  exact ⟨toQCat.map f.hom.hom, f.hom.property, rfl⟩

/-- The inclusion of a mapping space of `RexSimplicial κ` into the quasicategory of functors. -/
@[expose]
noncomputable def rexι : sHom (rexMk X hX) (rexMk Y hY) ⟶ (ihom X.obj).obj Y.obj :=
  (toSSet (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ)).map (rexMk X hX) (rexMk Y hY)

instance : Mono (rexι hX hY) := inferInstanceAs (Mono
  ((toSSet (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ)).map (rexMk X hX)
    (rexMk Y hY)))

lemma preservesCardinalSmallColimits_rexι (x : (sHom (rexMk X hX) (rexMk Y hY)) _⦋0⦌) :
    PreservesCardinalSmallColimits (ihomObj₀Equiv _ _ ((rexι hX hY).app _ x)) κ := by
  have h := property_toSSet_map_app (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ) hX hY
    x
  obtain ⟨F, hF⟩ := (homEquiv' X Y).surjective ((rexι hX hY).app _ x)
  have h' : preservesCardinalSmallColimits κ F := by
    rw [← (homEquiv' X Y).symm_apply_apply F, hF]
    exact h
  rw [← hF, homEquiv'_eq, Equiv.apply_symm_apply]
  exact h'

lemma isEquivalence_rexι (x : (sHom (rexMk X hX) (rexMk Y hY)) _⦋1⦌) :
    (Edge.mk' ((rexι hX hY).app _ x)).IsEquivalence :=
  isEquivalence_toSSet_map_app (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ) hX hY x

/-- A family of functors that preserve `κ`-small colimits, with edges sent to equivalences, is a
family in the mapping space of `RexSimplicial κ`. -/
lemma exists_comp_rexι_eq {T : SSet.{u}} (f : T ⟶ (ihom X.obj).obj Y.obj)
    (hf : ∀ x : T _⦋0⦌, PreservesCardinalSmallColimits (ihomObj₀Equiv _ _ (f.app _ x)) κ)
    (hf' : ∀ x : T _⦋1⦌, (Edge.mk' (f.app _ x)).IsEquivalence) :
    ∃ g : T ⟶ sHom (rexMk X hX) (rexMk Y hY), g ≫ rexι hX hY = f := by
  refine exists_comp_toSSet_map_eq (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ) hX hY
    f (fun x ↦ ?_) hf'
  obtain ⟨F, hF⟩ := (homEquiv' X Y).surjective (f.app _ x)
  have h := hf x
  rw [← hF, homEquiv'_eq, Equiv.apply_symm_apply] at h
  rw [← hF, Equiv.symm_apply_apply]
  exact h

@[reassoc]
lemma eHomWhiskerRight_rexHom_rexι (F : X ⟶ Y) (hF : PreservesCardinalSmallColimits F.hom κ) :
    eHomWhiskerRight SSet (rexHom hX hY F hF) (rexMk Z hZ) ≫ rexι hX hZ =
      rexι hY hZ ≫ (pre F.hom).app Z.obj :=
  eHomWhiskerRight_homMk_toSSet_map (IsRexObject.{w, u} κ) (preservesCardinalSmallColimits κ) hX hY
    F hF (rexMk Z hZ)

end MappingSpaces

section Extension

variable {ι : Type w'} {K : ι → SSet.{u}} (hK : IsCardinalShapeFamily κ K) {A : SSet.{u}}
  {B : QCat.{u}}
  {R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop} {k : A ⟶ B.obj} (hk : IsColimitPresentation K R k)
  (hB : IsRexObject.{w, u} κ B)

include hK hk

/-- **The universal property of presentations on mapping spaces.** Let `k : A ⟶ B` present an object
`B` of `RexCardinal κ` by generators and relations. Families of maps `A ⟶ Y` that send the relations
to colimit cocones and edges of the parameters to equivalences extend to families in the mapping
space from `B` to `Y`, relative to a given extension over a simplicial subset of the parameters. -/
theorem IsColimitPresentation.exists_comp_rexι_comp_pre_eq {Y : QCat.{u}}
    (hY : IsRexObject.{w, u} κ Y) {S T : SSet.{u}} (i : S ⟶ T) [Mono i]
    (s : T ⟶ (ihom A).obj Y.obj) (v : S ⟶ sHom (rexMk B hB) (rexMk Y hY))
    (h : i ≫ s = v ≫ rexι hB hY ≫ (pre k).app Y.obj)
    (hs : ∀ (x : T _⦋0⦌) (i) (φ : join (K i) Δ[0] ⟶ A), R i φ →
      IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ (s.app _ x)))
    (hs' : ∀ x : T _⦋1⦌, (Edge.mk' (s.app _ x)).IsEquivalence) :
    ∃ l : T ⟶ sHom (rexMk B hB) (rexMk Y hY),
      i ≫ l = v ∧ l ≫ rexι hB hY ≫ (pre k).app Y.obj = s := by
  have hYK := (hK.hasColimitsOfShapes_iff _).2 hY.hasCardinalSmallColimits
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := hk.exists_extension hYK i s (v ≫ rexι hB hY)
    (h.trans (Category.assoc _ _ _).symm) hs
    fun x ↦ hK.preservesColimitsOfShapes (preservesCardinalSmallColimits_rexι hB hY _)
  have := hB.hasCardinalSmallColimits
  obtain ⟨g, hg⟩ := exists_comp_rexι_eq hB hY l
    (fun x ↦ (hK.preservesColimitsOfShapes_iff _).1 (hl₃ x)) fun x ↦ by
    have hδ (n : Fin 2) : PreservesColimitsOfShapes K
        (ihomObj₀Equiv _ _ (((ihom _).obj Y.obj).δ n (l.app _ x))) := by
      rw [← δ_naturality_apply]
      exact hl₃ _
    refine (hk.isEquivalence_map_pre_iff hYK (hδ 1) (hδ 0) (Edge.mk' (l.app _ x))).1
      ((Edge.isEquivalence_iff_of_edge_eq ?_).1 (hs' x))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₂.symm _) x
  refine ⟨g, ?_, by rw [reassoc_of% hg, hl₂]⟩
  rw [← cancel_mono (rexι hB hY), Category.assoc, hg, hl₁]

/-- **The universal property of presentations, for generators in `RexCardinal κ`.** Let `k : A ⟶ B`
present an object `B` of `RexCardinal κ`, where the relations are colimit cocones in objects `X j`
of `RexCardinal κ` with maps `a j : X j ⟶ A` that are jointly surjective on vertices. Families of
maps `A ⟶ Y` whose restrictions along the `a j` lie in the mapping spaces of `RexCardinal κ` extend
to families in the mapping space from `B` to `Y`, relative to a given extension over a simplicial
subset of the parameters. -/
theorem IsColimitPresentation.exists_comp_eHomWhiskerRight_eq {J : Type*} {X : J → QCat.{u}}
    (hX : ∀ j, IsRexObject κ (X j)) (a : ∀ j, (X j).obj ⟶ A)
    (ha : ∀ x : A _⦋0⦌, ∃ j y, (a j).app _ y = x)
    (hR : ∀ i φ, R i φ → ∃ j ψ, IsColimitCocone ψ ∧ ψ ≫ a j = φ) (f : ∀ j, X j ⟶ B)
    (hf : ∀ j, PreservesCardinalSmallColimits (f j).hom κ) (hfa : ∀ j, (f j).hom = a j ≫ k)
    {Y : QCat.{u}} (hY : IsRexObject κ Y) {S T : SSet.{u}} (i : S ⟶ T) [Mono i]
    (u : ∀ j, T ⟶ sHom (rexMk (X j) (hX j)) (rexMk Y hY))
    (u' : T ⟶ (ihom A).obj Y.obj) (v : S ⟶ sHom (rexMk B hB) (rexMk Y hY))
    (hu : ∀ j, u j ≫ rexι (hX j) hY = u' ≫ (pre (a j)).app Y.obj)
    (huv : i ≫ u' = v ≫ rexι hB hY ≫ (pre k).app Y.obj) :
    ∃ l : T ⟶ sHom (rexMk B hB) (rexMk Y hY),
      i ≫ l = v ∧ ∀ j, l ≫ eHomWhiskerRight SSet (rexHom (hX j) hB (f j) (hf j)) _ = u j := by
  have hpre {C D : SSet.{u}} (h : C ⟶ D) (F : ((ihom D).obj Y.obj) _⦋0⦌) :
      ihomObj₀Equiv _ _ (((pre h).app Y.obj).app _ F) = h ≫ ihomObj₀Equiv _ _ F := by
    obtain ⟨g, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
    rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain ⟨l, hl₁, hl₂⟩ := hk.exists_comp_rexι_comp_pre_eq hK hB hY i u' v huv (by
      intro x n φ hφ
      obtain ⟨j, ψ, hψ, rfl⟩ := hR _ _ hφ
      rw [Category.assoc, ← hpre, ← NatTrans.comp_app_apply, ← hu j]
      exact hK.preservesColimitsOfShapes
        (preservesCardinalSmallColimits_rexι (hX j) hY _) n ψ hψ) fun x ↦ by
    -- Equivalences are detected on the vertices of `A`, which come from the `X j`.
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun z ↦ ?_
    obtain ⟨j, y, rfl⟩ := ha z
    have h : u j ≫ rexι (hX j) hY ≫ evalAt y Y.obj = u' ≫ evalAt ((a j).app _ y) Y.obj := by
      rw [reassoc_of% hu j, pre_app_comp_evalAt]
    exact (Edge.isEquivalence_iff_of_edge_eq
      (e := (Edge.mk' ((rexι (hX j) hY).app _ ((u j).app _ x))).map (evalAt y Y.obj))
      (e' := (Edge.mk' (u'.app _ x)).map (evalAt ((a j).app _ y) Y.obj))
      (congrArg (fun f : T ⟶ Y.obj ↦ f.app _ x) h)).1
      ((isEquivalence_rexι (hX j) hY ((u j).app _ x)).map (evalAt y Y.obj))
  refine ⟨l, hl₁, fun j ↦ ?_⟩
  rw [← cancel_mono (rexι (hX j) hY), Category.assoc, eHomWhiskerRight_rexHom_rexι, hu j, ← hl₂,
    Category.assoc, Category.assoc, hfa j]
  exact congrArg (l ≫ rexι hB hY ≫ ·) (NatTrans.congr_app (pre_map (a j) k) Y.obj)

end Extension

/-- Auxiliary form of `exists_rexPresentation`. Let `κ` be an uncountable
cardinal. Let `X j` be objects of `RexCardinal κ` and `a j : X j ⟶ A` maps to a small simplicial set
that are jointly surjective on vertices. There are an object `B` of `RexCardinal κ` and a map
`k : A ⟶ B` such that the composites `f j = a j ≫ k` preserve `κ`-small colimits, and such that
families of functors `A ⟶ Y` whose restrictions along the maps `a j` lie in the mapping spaces of
`RexCardinal κ` extend along `k`, relative to a given extension over a simplicial subset of the
parameters. -/
private theorem exists_rexPresentation_aux (hκ : Cardinal.aleph0 < κ) {J : Type*}
    (X : J → QCat.{max w u})
    (hX : ∀ j, IsRexObject κ (X j)) (A : SSet.{w})
    (a : ∀ j, (X j).obj ⟶ uliftFunctor.{u, w}.obj A)
    (ha : ∀ x : (uliftFunctor.{u, w}.obj A) _⦋0⦌, ∃ j y, (a j).app _ y = x) :
    ∃ (B : QCat.{max w u}) (hB : IsRexObject κ B) (k : uliftFunctor.{u, w}.obj A ⟶ B.obj)
      (f : ∀ j, X j ⟶ B) (hf : ∀ j, PreservesCardinalSmallColimits (f j).hom κ),
      (∀ j, (f j).hom = a j ≫ k) ∧
      (∃ (ι : Type w) (K : ι → SSet.{max w u}), IsCardinalShapeFamily κ K ∧
        IsColimitPresentation K (fun i φ ↦ ∃ j ψ, IsColimitCocone ψ ∧ ψ ≫ a j = φ) k) ∧
      ∀ ⦃Y : QCat.{max w u}⦄ (hY : IsRexObject κ Y) ⦃S T : SSet.{max w u}⦄ (i : S ⟶ T) [Mono i]
        (u : ∀ j, T ⟶ sHom (rexMk (X j) (hX j)) (rexMk Y hY))
        (u' : T ⟶ (ihom (uliftFunctor.{u, w}.obj A)).obj Y.obj)
        (v : S ⟶ sHom (rexMk B hB) (rexMk Y hY)),
        (∀ j, u j ≫ rexι (hX j) hY = u' ≫ (pre (a j)).app Y.obj) →
        i ≫ u' = v ≫ rexι hB hY ≫ (pre k).app Y.obj →
        ∃ l : T ⟶ sHom (rexMk B hB) (rexMk Y hY),
          i ≫ l = v ∧ ∀ j, l ≫ eHomWhiskerRight SSet (rexHom (hX j) hB (f j) (hf j)) _ = u j := by
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, u} κ
  have := hK.small
  let R (i : ι) (φ : join (K i) Δ[0] ⟶ uliftFunctor.{u, w}.obj A) : Prop :=
    ∃ j ψ, IsColimitCocone ψ ∧ ψ ≫ a j = φ
  obtain ⟨B, k, hk⟩ := exists_isColimitPresentation.{w, u} K A R
  have := hk.quasicategory
  have := (hK.hasColimitsOfShapes_iff _).1 hk.hasColimitsOfShapes
  let B' : QCat.{max w u} := ⟨uliftFunctor.{u, w}.obj B, inferInstance⟩
  have hB : IsRexObject κ B' := isRexObject_uliftFunctor hκ B
  let f (j) : X j ⟶ B' := ObjectProperty.homMk (a j ≫ uliftFunctor.{u, w}.map k)
  have hf (j) : PreservesCardinalSmallColimits (f j).hom κ :=
    have := (hX j).hasCardinalSmallColimits
    (hK.preservesColimitsOfShapes_iff _).1 fun i ψ hψ ↦ by
      have := hk.isColimitCocone _ ⟨j, ψ, hψ, rfl⟩
      rwa [Category.assoc] at this
  exact ⟨B', hB, uliftFunctor.{u, w}.map k, f, hf, fun _ ↦ rfl, ⟨ι, K, hK, hk⟩,
    fun Y hY S T i _ u u' v hu huv ↦
    hk.exists_comp_eHomWhiskerRight_eq (B := B') hK hB hX a ha (fun _ _ h ↦ h) f hf
      (fun _ ↦ rfl) hY i u u' v hu huv⟩

/-- **Quasicategories with `κ`-small colimits presented by generators.** Let `κ` be an uncountable
cardinal. Let `X j` be objects of `RexCardinal κ` and `a j : X j ⟶ A` maps to a small simplicial set
that are jointly surjective. There is an object `B` of `RexCardinal κ` with morphisms `f j` from the
`X j` such that a family `u j` of maps `T ⟶ Hom(X j, Y)` extends to a map `T ⟶ Hom(B, Y)`,
relative to a given extension over `S ⟶ T`, if the family comes from a map `T × A ⟶ Y`. The object
`B` is presented by the generators `A` and the colimit cocones in the `X j` as relations. -/
theorem exists_rexPresentation (hκ : Cardinal.aleph0 < κ) {J : Type*} (X : J → QCat.{max w u})
    (hX : ∀ j, IsRexObject κ (X j)) (A : SSet.{w})
    (a : ∀ j, (X j).obj ⟶ uliftFunctor.{u, w}.obj A)
    (ha : ∀ n (x : (uliftFunctor.{u, w}.obj A).obj n), ∃ j y, (a j).app _ y = x) :
    ∃ (B : QCat.{max w u}) (hB : IsRexObject κ B) (k : uliftFunctor.{u, w}.obj A ⟶ B.obj)
      (f : ∀ j, X j ⟶ B) (hf : ∀ j, PreservesCardinalSmallColimits (f j).hom κ),
      (∀ j, (f j).hom = a j ≫ k) ∧
      (∃ (ι : Type w) (K : ι → SSet.{max w u}), IsCardinalShapeFamily κ K ∧
        IsColimitPresentation K (fun i φ ↦ ∃ j ψ, IsColimitCocone ψ ∧ ψ ≫ a j = φ) k) ∧
      ∀ ⦃Y : QCat.{max w u}⦄ (hY : IsRexObject κ Y)
        ⦃S T : SSet.{max w u}⦄ (i : S ⟶ T) [Mono i]
        (u : ∀ j, T ⟶ sHom (rexMk (X j) (hX j)) (rexMk Y hY))
        (s : uliftFunctor.{u, w}.obj A ⟶ (ihom T).obj Y.obj)
        (v : S ⟶ sHom (rexMk B hB) (rexMk Y hY)),
        (∀ j, a j ≫ s = ihomSwapEquiv _ T Y.obj (u j ≫ rexι (hX j) hY)) →
        (∀ j, i ≫ u j = v ≫ eHomWhiskerRight SSet (rexHom (hX j) hB (f j) (hf j)) _) →
        ∃ l : T ⟶ sHom (rexMk B hB) (rexMk Y hY),
          i ≫ l = v ∧ ∀ j, l ≫ eHomWhiskerRight SSet (rexHom (hX j) hB (f j) (hf j)) _ = u j := by
  obtain ⟨B, hB, k, f, hf, hfk, hk, H⟩ := exists_rexPresentation_aux hκ X hX A a (ha _)
  refine ⟨B, hB, k, f, hf, hfk, hk, fun Y hY S T i _ u s v hs huv ↦ ?_⟩
  obtain ⟨u', rfl⟩ := (ihomSwapEquiv _ T Y.obj).surjective s
  have hu j : u j ≫ rexι (hX j) hY = u' ≫ (pre (a j)).app Y.obj :=
    (ihomSwapEquiv _ T Y.obj).injective ((hs j).symm.trans (ihomSwapEquiv_comp_pre_app _ _).symm)
  have hepi {Z : SSet.{max w u}} (g h : uliftFunctor.{u, w}.obj A ⟶ Z)
      (hgh : ∀ j, a j ≫ g = a j ≫ h) : g = h := by
    ext n x
    obtain ⟨j, y, rfl⟩ := ha n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hgh j) n) y
  refine H hY i u u' v hu ((ihomSwapEquiv _ S Y.obj).injective (hepi _ _ fun j ↦ ?_))
  rw [← ihomSwapEquiv_comp_pre_app, ← ihomSwapEquiv_comp_pre_app, Category.assoc, ← hu j,
    reassoc_of% huv j, eHomWhiskerRight_rexHom_rexι, Category.assoc, Category.assoc, hfk j]
  exact congrArg (fun g ↦ ihomSwapEquiv _ _ _ (v ≫ rexι hB hY ≫ g))
    (NatTrans.congr_app (pre_map (a j) k) Y.obj)

end SSet
