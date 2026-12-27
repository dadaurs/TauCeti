/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCells
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Small
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Quasicategories with colimits presented by generators and relations

Let `K i` be a small family of small simplicial sets. Let `A` be a small simplicial set with a small
set of cocones `K i ⋆ Δ[0] ⟶ A`. We construct a small quasicategory `B` with colimits of the
diagrams indexed by the `K i` and a map `k : A ⟶ B` that sends the given cocones to colimit
cocones, and that is universal with this property.

The universal property is formulated as a lifting property. Let `p : X ⟶ S` be a categorical
fibration of quasicategories such that `X` has colimits of the diagrams indexed by the `K i` and `p`
preserves them. Then `k` lifts against `p`, for maps `A ⟶ X` that send the given cocones to colimit
cocones and maps `B ⟶ S` that preserve the colimits. For the restriction
`Fun(L, Y) ⟶ Fun(L', Y)` along a monomorphism `L' ⟶ L`, this says that restriction along `k` from
colimit preserving functors `B ⟶ Y` to functors `A ⟶ Y` that send the given cocones to colimit
cocones is a trivial fibration.

The construction is the small object argument for simplicial sets with marked cocones. We attach
fillers of inner horns, marked cocones under all diagrams, and the simplices that make the marked
cocones colimit cocones.

## Main definitions

* `SSet.IsColimitPresentation K R k`: the universal property.

## Main results

* `SSet.exists_isColimitPresentation`: the construction.
* `SSet.IsColimitPresentation.exists_extension`: the universal property for quasicategories of
  functors.
* `SSet.IsColimitPresentation.exists_isCategoricalEquivalence`: the same, as an equivalence.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.3.6.2.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Simplicial

universe w u w'

namespace SSet

/-- Let `R` be a class of cocones `K i ⋆ Δ[0] ⟶ A`. A map `k : A ⟶ B` *presents* the quasicategory
`B` with colimits of the diagrams indexed by the `K i` by the generators `A` and the relations `R`
if `k` sends the cocones in `R` to colimit cocones and is universal with this property. The
universal property is a lifting property against the categorical fibrations that preserve
colimits. -/
structure IsColimitPresentation {ι : Type w'} (K : ι → SSet.{u}) {A B : SSet.{u}}
    (R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop) (k : A ⟶ B) : Prop where
  /-- The presented simplicial set is a quasicategory. -/
  quasicategory : Quasicategory B
  /-- It has the colimits. -/
  hasColimitsOfShapes : HasColimitsOfShapes K B
  /-- The cocones in `R` become colimit cocones. -/
  isColimitCocone {i : ι} (φ : join (K i) Δ[0] ⟶ A) (hφ : R i φ) : IsColimitCocone (φ ≫ k)
  /-- The lifting property. -/
  exists_lift ⦃X S : SSet.{u}⦄ [Quasicategory X] [Quasicategory S] (p : X ⟶ S)
    [CategoricalFibration p] (hX : HasColimitsOfShapes K X) (hp : PreservesColimitsOfShapes K p)
    (s : A ⟶ X) (t : B ⟶ S) (w : s ≫ p = k ≫ t)
    (hs : ∀ i φ, R i φ → IsColimitCocone (φ ≫ s)) (ht : PreservesColimitsOfShapes K t) :
    ∃ l : B ⟶ X, k ≫ l = s ∧ l ≫ p = t ∧ PreservesColimitsOfShapes K l

/-- **Presentations by lifting properties.** A morphism `k : A ⟶ B` of simplicial sets with marked
cocones presents `B` by the generators `A` and the marked cocones as relations, if `B` is saturated
and `k` lifts against the morphisms against which the colimit cells lift. -/
theorem IsSaturated.isColimitPresentation {ι : Type w'} {K : ι → SSet.{u}}
    {A B : ShapeMarked fun i ↦ join (K i) Δ[0]} (hB : IsSaturated K B) (k : A ⟶ B)
    (hk : ∀ ⦃M N : ShapeMarked fun i ↦ join (K i) Δ[0]⦄ (p : M ⟶ N),
      (∀ z, HasLiftingProperty (colimitCellMap K z) p) → HasLiftingProperty k p) :
    IsColimitPresentation K (fun i φ ↦ ∃ m : A.Label i, A.marked m = φ) k.right where
  quasicategory := hB.quasicategory
  hasColimitsOfShapes := hB.hasColimitsOfShapes
  isColimitCocone := by
    rintro i _ ⟨m, rfl⟩
    exact ShapeMarked.marked_comp k m ▸ hB.isColimitCocone _
  exists_lift X S _ _ p _ hX hp s t w hs ht := by
    let s' : A ⟶ markColimits K X := ShapeMarked.homMk s
      (fun i m ↦ ⟨A.marked m ≫ s, hs i _ ⟨m, rfl⟩⟩) fun _ _ ↦ rfl
    let t' : B ⟶ markColimits K S := ShapeMarked.homMk t
      (fun i m ↦ ⟨B.marked m ≫ t, ht i _ (hB.isColimitCocone m)⟩) fun _ _ ↦ rfl
    have := hk (markColimitsMap hp) (hasLiftingProperty_colimitCellMap hX hp)
    have sq : CommSq s' k (markColimitsMap hp) t' :=
      ⟨ShapeMarked.hom_ext w fun i m ↦ Subtype.ext ((Category.assoc _ _ _).trans
        ((congrArg (A.marked m ≫ ·) w).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ t) (ShapeMarked.marked_comp k m)))))⟩
    exact ⟨sq.lift.right, congrArg (·.right) sq.fac_left, congrArg (·.right) sq.fac_right,
      hB.preservesColimitsOfShapes_right (isSaturated_markColimits hX) sq.lift⟩

section Main

variable {ι : Type w} (K : ι → SSet.{max w u}) [∀ i, Small.{w} (Σ n : ℕ, K i _⦋n⦌)]

/-- Auxiliary form of `exists_isColimitPresentation`. Let `K i` be a small
family of small simplicial sets, `A` a small simplicial set and `r` a small set of cocones
`K i ⋆ Δ[0] ⟶ A`. There is a map `k : A ⟶ B` to a small quasicategory `B` with colimits of the
diagrams indexed by the `K i`, such that `k` sends the cocones `r` to colimit cocones, and such
that `k` lifts against every categorical fibration `p : X ⟶ S` for which `X` has the colimits
and `p` preserves them, by a map that preserves the colimits: here `s : A ⟶ X` sends the cocones `r`
to colimit cocones and `t : B ⟶ S` preserves the colimits. -/
private theorem exists_colimitPresentation (A : SSet.{w}) (R : ι → Type w)
    (r : ∀ i, R i → (join (K i) Δ[0] ⟶ SSet.uliftFunctor.{u, w}.obj A)) :
    ∃ (B : SSet.{w}) (k : A ⟶ B),
      Quasicategory (SSet.uliftFunctor.{u, w}.obj B) ∧
      HasColimitsOfShapes K (SSet.uliftFunctor.{u, w}.obj B) ∧
      (∀ i m, IsColimitCocone (r i m ≫ SSet.uliftFunctor.{u, w}.map k)) ∧
      ∀ ⦃X S : SSet.{max w u}⦄ [Quasicategory X] [Quasicategory S] (p : X ⟶ S)
        [CategoricalFibration p], HasColimitsOfShapes K X → PreservesColimitsOfShapes K p →
        ∀ (s : SSet.uliftFunctor.{u, w}.obj A ⟶ X) (t : SSet.uliftFunctor.{u, w}.obj B ⟶ S),
          s ≫ p = SSet.uliftFunctor.{u, w}.map k ≫ t →
          (∀ i m, IsColimitCocone (r i m ≫ s)) → PreservesColimitsOfShapes K t →
          ∃ l : SSet.uliftFunctor.{u, w}.obj B ⟶ X,
            SSet.uliftFunctor.{u, w}.map k ≫ l = s ∧ l ≫ p = t ∧
              PreservesColimitsOfShapes K l := by
  have hΔ (n : ℕ) := small_sigma_stdSimplex.{w, max w u} n
  choose T eT using fun i ↦ SSet.exists_iso_uliftFunctor_obj.{w, u} (join (K i) Δ[0])
  let e (i : ι) := (eT i).some.symm
  let A' : ShapeMarked T := .mk A R fun i m ↦
    SSet.uliftFunctor.{u, w}.preimage ((e i).inv ≫ r i m)
  let U := ShapeMarked.uliftFunctor.{w, u} e
  have hA' (i : ι) (m : (U.obj A').Label i) :
      (U.obj A').marked m = r i (ShapeMarked.uliftLabelEquiv e A' i m) :=
    (ShapeMarked.marked_uliftFunctor e A' m).trans
      ((congrArg ((e i).hom ≫ ·) (SSet.uliftFunctor.{u, w}.map_preimage _)).trans
        (Iso.hom_inv_id_assoc _ _))
  obtain ⟨B, k, hB, hk⟩ := ShapeMarked.exists_small_replacement e (colimitCellMap K) A'
  have hB' := isSaturated_of_exists_extension (U.obj B) hB
  have h := hB'.isColimitPresentation (U.map k) hk
  have hr (i : ι) (m : R i) : ∃ m', (U.obj A').marked m' = r i m :=
    ⟨(ShapeMarked.uliftLabelEquiv e A' i).symm m, (hA' i _).trans (congrArg (r i)
      (Equiv.apply_symm_apply _ _))⟩
  refine ⟨B.right, k.right, h.quasicategory, h.hasColimitsOfShapes,
    fun i m ↦ h.isColimitCocone _ (hr i m), fun X S _ _ p _ hX hp s t w hs ht ↦
      h.exists_lift p hX hp s t w ?_ ht⟩
  rintro i _ ⟨m, rfl⟩
  rw [hA']
  exact hs i _

/-- **Quasicategories with colimits presented by generators and relations.** Let `K i` be a small
family of small simplicial sets, `A` a small simplicial set and `R` a class of cocones
`K i ⋆ Δ[0] ⟶ A`. There is a small quasicategory `B` with a map `k : A ⟶ B` that is
universal among the maps to quasicategories with colimits of the diagrams indexed by the `K i` that
send the cocones in `R` to colimit cocones. -/
theorem exists_isColimitPresentation (A : SSet.{w})
    (R : ∀ i, (join (K i) Δ[0] ⟶ SSet.uliftFunctor.{u, w}.obj A) → Prop) :
    ∃ (B : SSet.{w}) (k : A ⟶ B),
      IsColimitPresentation K R (SSet.uliftFunctor.{u, w}.map k) := by
  have hΔ := small_sigma_stdSimplex.{w, max w u} 0
  choose T eT using fun i ↦ SSet.exists_iso_uliftFunctor_obj.{w, u} (join (K i) Δ[0])
  let e (i : ι) := (eT i).some.symm
  obtain ⟨B, k, h₁, h₂, h₃, h₄⟩ := exists_colimitPresentation.{w, u} K A
    (fun i ↦ {c : T i ⟶ A // R i ((e i).hom ≫ SSet.uliftFunctor.{u, w}.map c)})
    fun i c ↦ (e i).hom ≫ SSet.uliftFunctor.{u, w}.map c.val
  have hR {i : ι} (φ : join (K i) Δ[0] ⟶ SSet.uliftFunctor.{u, w}.obj A) (hφ : R i φ) :
      ∃ c : {c : T i ⟶ A // R i ((e i).hom ≫ SSet.uliftFunctor.{u, w}.map c)},
        (e i).hom ≫ SSet.uliftFunctor.{u, w}.map c.val = φ := by
    have hc : (e i).hom ≫ SSet.uliftFunctor.{u, w}.map
        (SSet.uliftFunctor.{u, w}.preimage ((e i).inv ≫ φ)) = φ := by
      rw [Functor.map_preimage, Iso.hom_inv_id_assoc]
    exact ⟨⟨_, hc.symm ▸ hφ⟩, hc⟩
  refine ⟨B, k, h₁, h₂, fun {i} φ hφ ↦ ?_, fun X S _ _ p _ hX hp s t w hs ht ↦ h₄ p hX hp s t w
    (fun i c ↦ hs i _ c.property) ht⟩
  obtain ⟨c, rfl⟩ := hR φ hφ
  exact h₃ i c

end Main

section Functors

variable {ι : Type w'} {K : ι → SSet.{u}} {A B : SSet.{u}} {R : ∀ i, (join (K i) Δ[0] ⟶ A) → Prop}
  {k : A ⟶ B}

/-- **The universal property on quasicategories of functors.** Let `k : A ⟶ B` be the universal map
that sends the cocones in `R` to colimit cocones, and `Y` a quasicategory with colimits of the
given shapes. Restriction along `k`, from colimit preserving functors `B ⟶ Y` to maps `A ⟶ Y` that
send the cocones in `R` to colimit cocones, is a trivial fibration. -/
theorem IsColimitPresentation.exists_extension (h : IsColimitPresentation K R k) {Y : SSet.{u}}
    [Quasicategory Y] (hY : HasColimitsOfShapes K Y) {S T : SSet.{u}} (j : S ⟶ T) [Mono j]
    (s : T ⟶ (ihom A).obj Y) (t : S ⟶ (ihom B).obj Y) (w : j ≫ s = t ≫ (pre k).app Y)
    (hs : ∀ (x : T _⦋0⦌) (i) (φ : join (K i) Δ[0] ⟶ A), R i φ →
      IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ (s.app _ x)))
    (ht : ∀ x : S _⦋0⦌, PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ (t.app _ x))) :
    ∃ l : T ⟶ (ihom B).obj Y, j ≫ l = t ∧ l ≫ (pre k).app Y = s ∧
      ∀ x : T _⦋0⦌, PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ (l.app _ x)) := by
  have := h.quasicategory
  have hk {U : SSet.{u}} (x : U ⟶ (ihom B).obj Y) : k ≫ ihomSwapEquiv B U Y x =
      ihomSwapEquiv A U Y (x ≫ (pre k).app Y) := (ihomSwapEquiv_comp_pre_app k x).symm
  have hj {C : SSet.{u}} (x : T ⟶ (ihom C).obj Y) : ihomSwapEquiv C T Y x ≫ (pre j).app Y =
      ihomSwapEquiv C S Y (j ≫ x) := (ihomSwapEquiv_comp j x).symm
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := h.exists_lift ((pre j).app Y) (hY.hasColimitsOfShapes_ihom T)
    (hY.preservesColimitsOfShapes_pre_app j) (ihomSwapEquiv A T Y s) (ihomSwapEquiv B S Y t)
    (by rw [hk, hj, w]) (fun i φ hφ ↦ isColimitCocone_of_forall_evalAt _ fun x ↦ by
      rw [Category.assoc, ihomSwapEquiv_evalAt]
      exact hs x i φ hφ)
    ((hY.preservesColimitsOfShapes_iff_forall_evalAt _).2 fun x ↦ by
      rw [ihomSwapEquiv_evalAt]
      exact ht x)
  obtain ⟨l, rfl⟩ := (ihomSwapEquiv B T Y).surjective l
  refine ⟨l, (ihomSwapEquiv B S Y).injective ?_, (ihomSwapEquiv A T Y).injective ?_, fun x ↦ ?_⟩
  · rw [← hj, hl₂]
  · rw [← hk, hl₁]
  · rw [← ihomSwapEquiv_evalAt]
    exact (hY.preservesColimitsOfShapes_iff_forall_evalAt _).1 hl₃ x

/-- **The universal property as an equivalence.** Let `k : A ⟶ B` be the universal map that sends
the cocones in `R` to colimit cocones, and `Y` a quasicategory with colimits of the given shapes.
Restriction along `k` is an equivalence from the quasicategory of colimit preserving functors
`B ⟶ Y` to the quasicategory of maps `A ⟶ Y` that send the cocones in `R` to colimit cocones. -/
theorem IsColimitPresentation.exists_isCategoricalEquivalence (h : IsColimitPresentation K R k)
    {Y : SSet.{u}} [Quasicategory Y] (hY : HasColimitsOfShapes K Y) :
    ∃ q : (((ihom B).obj Y).fullEnhancedSubcategory fun F ↦
          PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ F) : SSet) ⟶
        ((ihom A).obj Y).fullEnhancedSubcategory fun F ↦
          ∀ (i) (φ : join (K i) Δ[0] ⟶ A), R i φ → IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ F),
      q ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre k).app Y ∧
        QCat.IsCategoricalEquivalence
          (X := ⟨((ihom B).obj Y).fullEnhancedSubcategory _, inferInstance⟩)
          (Y := ⟨((ihom A).obj Y).fullEnhancedSubcategory _, inferInstance⟩)
          (ObjectProperty.homMk q) := by
  let P (F : ((ihom B).obj Y) _⦋0⦌) : Prop := PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ F)
  let Q (F : ((ihom A).obj Y) _⦋0⦌) : Prop := ∀ (i) (φ : join (K i) Δ[0] ⟶ A), R i φ →
    IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ F)
  have hPQ (F) (hF : P F) : Q (((pre k).app Y).app _ F) := fun i φ hφ ↦ by
    have : ihomObj₀Equiv _ _ (((pre k).app Y).app _ F) = k ≫ ihomObj₀Equiv _ _ F := by
      obtain ⟨f, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
      rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [this, ← Category.assoc]
    exact hF i _ (h.isColimitCocone φ hφ)
  refine ⟨fullEnhancedSubcategory.map ((pre k).app Y) hPQ, fullEnhancedSubcategory.map_ι _ _,
    .of_rlp_monomorphisms fun S T j hj ↦ ⟨fun {t s} sq ↦ ?_⟩⟩
  have : Mono j := hj
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := h.exists_extension hY j (s ≫ Subcomplex.ι _)
    (t ≫ Subcomplex.ι _) (by
      rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc]
      exact congrArg (t ≫ ·) (fullEnhancedSubcategory.map_ι _ hPQ))
    (fun x ↦ (mem_fullEnhancedSubcategory_obj_zero_iff Q _).1 (s.app _ x).property)
    fun x ↦ (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (t.app _ x).property
  refine ⟨⟨Subcomplex.lift l ((range_le_fullEnhancedSubcategory_iff P l).2 hl₃), ?_, ?_⟩⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hl₁]
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc]
    refine (congrArg (_ ≫ ·) (fullEnhancedSubcategory.map_ι _ hPQ)).trans ?_
    rw [Subcomplex.lift_ι_assoc, hl₂]

/-- An edge between colimit preserving functors `B ⟶ Y` is an equivalence if its restriction along
the universal map `k : A ⟶ B` is one. -/
theorem IsColimitPresentation.isEquivalence_map_pre_iff (h : IsColimitPresentation K R k)
    {Y : SSet.{u}} [Quasicategory Y] (hY : HasColimitsOfShapes K Y)
    {F G : ((ihom B).obj Y) _⦋0⦌} (hF : PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ F))
    (hG : PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ G)) (e : Edge F G) :
    (e.map ((pre k).app Y)).IsEquivalence ↔ e.IsEquivalence := by
  let P (F : ((ihom B).obj Y) _⦋0⦌) : Prop := PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ F)
  let Q (F : ((ihom A).obj Y) _⦋0⦌) : Prop := ∀ (i) (φ : join (K i) Δ[0] ⟶ A), R i φ →
    IsColimitCocone (φ ≫ ihomObj₀Equiv _ _ F)
  obtain ⟨q, hq, hq'⟩ := h.exists_isCategoricalEquivalence hY
  have hPe : e.edge ∈ (((ihom B).obj Y).fullEnhancedSubcategory P).obj _ :=
    (Edge.mem_fullEnhancedSubcategory_obj_iff P e).2 ⟨hF, hG⟩
  let e' : Edge (X := (((ihom B).obj Y).fullEnhancedSubcategory P : SSet))
      ⟨F, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hF⟩
      ⟨G, (mem_fullEnhancedSubcategory_obj_zero_iff P _).2 hG⟩ :=
    .mk ⟨e.edge, hPe⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have h₁ := Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P e'
  have h₂ := Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff Q (e'.map q)
  have h₃ : (((e'.map q).map (Subcomplex.ι _)).edge : _) = (e.map ((pre k).app Y)).edge :=
    congrArg (fun f : (((ihom B).obj Y).fullEnhancedSubcategory P : SSet) ⟶ (ihom A).obj Y ↦
      f.app _ e'.edge) hq
  rw [← Edge.isEquivalence_iff_of_edge_eq h₃]
  exact h₂.trans ((hq'.isEquivalence_map_iff e').trans h₁.symm)

end Functors

end SSet
