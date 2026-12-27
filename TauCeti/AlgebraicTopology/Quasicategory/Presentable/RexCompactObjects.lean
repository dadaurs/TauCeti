/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactGenerators
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SaturatedReplacement
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.ColimitDetection
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Generation
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Retract
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Completeness
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Recognition
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexDetection
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexFamilyDecomposition
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexLocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSaturatedModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSpanDecomposition
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexStrictification
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection
import TauCeti.AlgebraicTopology.SimplicialSet.Join.ULift
import TauCeti.AlgebraicTopology.SimplicialSet.Shrink
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices
import TauCeti.CategoryTheory.Presentable.DirectedFamily

/-!
# Compact objects of the quasicategory of small quasicategories with small colimits

Let `κ` be an uncountable regular cardinal. The quasicategories presented, under `κ`-small colimits,
by `κ`-presentable simplicial sets with marked cocones are `κ`-compact objects of `RexCardinal κ`,
and `RexCardinal κ` is `κ`-accessible. Every object is the colimit of a `κ`-directed diagram of such
quasicategories, so every `κ`-compact object is a retract of one of them.

## Main results

* `SSet.exists_rexPresentationData`: the choices that go into the presentations.
* `SSet.isCardinalAccessible_rexCardinal_and`: accessibility, and compactness of the presented
  objects.
* `SSet.IsCardinalCompact.exists_retract_saturatedVertex`: the compact objects are retracts of
  presented objects.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.7.
-/

public section

open CategoryTheory Limits Simplicial SimplicialNerve

universe w u

namespace SSet

open HomotopyCategory

/-- The cone over a small simplicial set is the universe lift of a small simplicial set. -/
private lemma exists_iso_uliftFunctor_obj_join (K : SSet.{max w u})
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] :
    ∃ T : SSet.{w}, Nonempty (join K Δ[0] ≅ uliftFunctor.{u}.obj T) := by
  have := small_sigma_stdSimplex.{w, max w u} 0
  obtain ⟨L, ⟨a⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} K
  obtain ⟨D, ⟨b⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} (Δ[0] : SSet.{max w u})
  exact ⟨join L D, ⟨{
    hom := join.map a.inv b.inv ≫ (join.uliftIso L D).inv
    inv := (join.uliftIso L D).hom ≫ join.map a.hom b.hom
    hom_inv_id := by simp [← join.map_comp]
    inv_hom_id := by simp [← join.map_comp_assoc] }⟩⟩

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- **Compact objects of `Rex_κ`.** Let `κ` be an uncountable regular cardinal, and let `R` be a
functorial cellular saturated replacement. Then `RexCardinal κ` is `κ`-accessible, the
quasicategories presented by `κ`-presentable simplicial sets with marked cocones are `κ`-compact, and the mapping
spaces out of any `κ`-compact object commute with strict `κ`-directed colimits. -/
theorem isCardinalAccessible_rexCardinal_and {ι : Type w} {K : ι → SSet.{max w u}}
    {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
    (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
    {R : ShapeMarked T ⥤ ShapeMarked T} (η : 𝟭 _ ⟶ R)
    (hR : ∀ A, HasColimitExtensions e (R.obj A)) (hη : ∀ A, IsColimitCellular e (η.app A))
    (hR' : ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
      PreservesColimitsOfShape J R) :
    IsCardinalAccessible (RexCardinal.{w, max w u} κ : SSet.{max w u + 1}) κ ∧
      (∀ (A : ShapeMarked T) [IsCardinalPresentable A κ],
        IsCardinalCompact (saturatedVertex e hκ hK ⟨R.obj A, (hR A).saturated⟩) κ) ∧
      ∀ x, IsCardinalCompact x κ → IsExactAt e hκ hK x := by
  obtain ⟨F, i, p, hip, hF, hp, hi, hF'⟩ := exists_saturated_factorization e hκ hK
  obtain ⟨P, S, hS, hSP, hPS, hPiso, hPcolim, hP, hP'⟩ := exists_rexGenerators e hκ hK η hR hη
  have := hasColimitsOfSize_rexCardinal.{w, u} hκ
  have := isLocallySmall_rexCardinal.{w, max w u} (κ := κ)
  suffices h : IsCardinalAccessible (RexCardinal.{w, max w u} κ : SSet.{max w u + 1}) κ ∧
      ∀ x, IsCardinalCompact x κ ↔ ∃ y, P y ∧ Nonempty (mk x ≅ mk y) from
    ⟨h.1, fun A _ ↦ (h.2 _).2 ⟨_, hP A, ⟨.refl _⟩⟩, fun x hx ↦
      have ⟨y, hy, hxy⟩ := (h.2 x).1 hx
      (hP' y hy).of_iso hxy⟩
  refine isCardinalAccessible_of_isColimitOfCocones.{w, u + 1} (Fact.out : κ.IsRegular) hκ S hSP
    hPS hPcolim (fun y z E hE ↦ isEquivalence_of_isWeakHomotopyEquivalence_postcomp_generators
      e hκ hK η hR hη hPiso hP E hE) (fun r hr ↦ ?_) fun I _ r hr ↦ ?_
  · obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_horn₂₀_span.{w, u}
    obtain ⟨s, a, ha⟩ := exists_isEquivalence_strictCocone_span e hκ hK η hR hη i p hip hF hp hi
      hρ₁ hρ₂ hr
    exact exists_isColimitOfCocones_span e hκ hK η hR hη i p hF hp hi hρ₁ hρ₂ hR' hF' hPiso
      hPcolim hP hP' s ⟨a, ha⟩
  · let b := equivShrink.{w} I
    let ρ : (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) ⟶
        nerve (AsSmall.{max w u + 1} (Discrete (Shrink.{w} I))) :=
      Sigma.desc fun i ↦ const (nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩))
    have hρ i : Sigma.ι _ i ≫ ρ = const (nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩)) :=
      Sigma.ι_comp_desc _ _
    obtain ⟨X, a, ha⟩ := exists_isEquivalence_strictCocone_family e hκ hK η hR hη b hρ hr
    exact exists_isColimitOfCocones_family e hκ hK η hR hη b hρ hR' hPiso hP hP' X
      ⟨a, ha⟩

variable (κ) in
/-- The data for the presentations of the objects of `RexCardinal κ`: a family of `κ`-small shapes,
and a functorial replacement of simplicial sets with marked cocones by saturated ones, which
preserves `κ`-filtered colimits. -/
theorem exists_rexPresentationData (hκ : Cardinal.aleph0 < κ) :
    ∃ (ι : Type w) (K : ι → SSet.{max w u}) (_ : IsCardinalShapeFamily κ K) (T : ι → SSet.{w})
      (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
      (R : ShapeMarked T ⥤ ShapeMarked T) (η : 𝟭 _ ⟶ R),
      (∀ A, HasColimitExtensions e (R.obj A)) ∧ (∀ A, IsColimitCellular e (η.app A)) ∧
      ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
        PreservesColimitsOfShape J R := by
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, u} κ
  have := hK.small
  choose T e' using fun i ↦ exists_iso_uliftFunctor_obj_join.{w, u} (K i)
  exact ⟨ι, K, hK, T, fun i ↦ (e' i).some, exists_saturated_replacement _ hκ hK⟩

/-- The nerve of a universe lift of a small category is small. -/
private lemma small_nerve_asSmall (D : Type w) [SmallCategory D] :
    Small.{w} (Σ n : ℕ, (nerve (AsSmall.{max w u + 1} D)) _⦋n⦌) := by
  have : Small.{w} (AsSmall.{max w u + 1} D) := inferInstanceAs (Small.{w} (ULift D))
  have : LocallySmall.{w} (AsSmall.{max w u + 1} D) := ⟨fun a b ↦
    inferInstanceAs (Small.{w} (ULift (AsSmall.down.obj a ⟶ AsSmall.down.obj b)))⟩
  exact nerve.small_sigma_of_locallySmall _

section Retract

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
  {R : ShapeMarked T ⥤ ShapeMarked T} (η : 𝟭 _ ⟶ R)
  (hR : ∀ A, HasColimitExtensions e (R.obj A)) (hη : ∀ A, IsColimitCellular e (η.app A))
  (hR' : ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
    PreservesColimitsOfShape J R)

include hR hη hR' in
/-- **Strict `κ`-directed colimits of saturated objects are colimits in `RexCardinal κ`.** -/
theorem isColimitCocone_liftDiagram {D : Type w} [Preorder D]
    [CategoryTheory.IsCardinalFiltered D κ] (G : WithTerminal D ⥤ (saturated e).FullSubcategory)
    (hG : IsColimit (((saturated e).ι ⋙ Comma.snd _ _).mapCocone (WithTerminal.toCocone G))) :
    IsColimitCocone (nerve.joinWithTerminal (AsSmall.{max w u + 1} D) ≫
      nerveToSimplicialNerve (liftDiagram e hκ hK G)) := by
  obtain ⟨_, -, h⟩ := isCardinalAccessible_rexCardinal_and e hκ hK η hR hη hR'
  have := isCardinalFiltered_nerve_asSmall.{w, max w u + 1} (κ := κ) D
  have := small_nerve_asSmall.{w, u} D
  let q := nerve.joinWithTerminal (AsSmall.{max w u + 1} D) ≫
      nerveToSimplicialNerve (liftDiagram e hκ hK G)
  let c : (coslice (join.inl _ _ ≫ q)) _⦋0⦌ := (coslice.objEquiv).symm ⟨q, rfl⟩
  have hc : (coslice.objEquiv c).val = q := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  refine (isColimitCocone_iff_of_eq rfl).2 ?_
  refine IsCardinalAccessible.isColimit_of_isCardinalFiltered (κ := κ) fun x hx ↦ ?_
  exact comma.isWeakHomotopyEquivalence_map_of_eq _ _ hc.symm (h x hx D G ⟨hG⟩)

include hη hR' in
/-- **The compact objects of `RexCardinal κ` are retracts of presented objects.** -/
theorem IsCardinalCompact.exists_retract_saturatedVertex (x : RexCardinal.{w, max w u} κ _⦋0⦌)
    [IsCardinalCompact x κ] :
    ∃ A : ShapeMarked T, IsCardinalPresentable A κ ∧
      Nonempty (Retract (HomotopyCategory.mk x)
        (HomotopyCategory.mk (saturatedVertex e hκ hK ⟨R.obj A, (hR A).saturated⟩))) := by
  have := isCardinalPresentable_shape e hκ hK
  have := ShapeMarked.isCardinalAccessibleCategory κ T
  obtain ⟨⟨N, hN⟩, ⟨i⟩⟩ := exists_iso_saturatedVertex e hκ hK x
  obtain ⟨D, _, _, Φ, c, ⟨hc⟩, hΦ, rfl⟩ := exists_isColimit_of_partialOrder κ N
  have := hR' D
  let G : WithTerminal D ⥤ (saturated e).FullSubcategory :=
    (saturated e).lift (WithTerminal.ofCocone (R.mapCocone c)) fun y ↦ match y with
      | .of d => (hR _).saturated
      | .star => (hR _).saturated
  have hq := isColimitCocone_liftDiagram e hκ hK η hR hη hR' G
    (isColimitOfPreserves (R ⋙ Comma.snd _ _) hc)
  let q := nerve.joinWithTerminal (AsSmall.{max w u + 1} D) ≫
      nerveToSimplicialNerve (liftDiagram e hκ hK G)
  let a : (coslice (join.inl _ _ ≫ q)) _⦋0⦌ := coslice.objEquiv.symm ⟨q, rfl⟩
  have ha : coslice.IsColimit _ a := (isColimitCocone_iff_of_eq rfl).1 hq
  have hstar : (coslice.π _).app _ a =
      saturatedVertex e hκ hK ⟨R.obj c.pt, (hR _).saturated⟩ := by
    rw [coslice.π_app, Equiv.apply_symm_apply, nerve.inr_joinWithTerminal_assoc]
    refine (congrArg yonedaEquiv (const_comp _ _)).trans ((yonedaEquiv_const _).trans ?_)
    exact nerveToSimplicialNerve_app_vertex _ _
  have := isIso_saturatedHom_of_cellular e hκ hK (M := ⟨c.pt, hN⟩)
    (N := ⟨R.obj c.pt, (hR _).saturated⟩) (ObjectProperty.homMk (η.app c.pt)) (hη _)
  let j : HomotopyCategory.mk ((coslice.π _).app _ a) ≅ HomotopyCategory.mk x :=
    eqToIso (congrArg _ hstar) ≪≫ (asIso (saturatedHom e hκ hK (M := ⟨c.pt, hN⟩)
      (N := ⟨R.obj c.pt, (hR _).saturated⟩) (ObjectProperty.homMk (η.app c.pt)))).symm ≪≫ i
  have := IsCardinalCompact.of_retract (κ := κ) (Retract.ofIso j)
  have := isCardinalFiltered_nerve_asSmall.{w, max w u + 1} (κ := κ) D
  have := small_nerve_asSmall.{w, u} D
  obtain ⟨k, ⟨r⟩⟩ := IsCardinalCompact.exists_retract κ ha
  obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective k
  have hd : (join.inl _ _ ≫ q).app (.op ⦋0⦌) (nerveEquiv.symm d) =
      saturatedVertex e hκ hK ⟨R.obj (Φ.obj (AsSmall.down.obj d)), (hR _).saturated⟩ := by
    have h : join.inl _ _ ≫ q = nerveMap WithTerminal.incl ≫
        nerveToSimplicialNerve (liftDiagram e hκ hK G) := nerve.inl_joinWithTerminal_assoc _
    rw [h]
    exact nerveToSimplicialNerve_app_vertex (liftDiagram e hκ hK G) (.of d)
  exact ⟨_, hΦ (AsSmall.down.obj d),
    ⟨((Retract.ofIso j.symm).trans r).trans (.ofIso (eqToIso (congrArg _ hd)))⟩⟩

end Retract

end SSet
