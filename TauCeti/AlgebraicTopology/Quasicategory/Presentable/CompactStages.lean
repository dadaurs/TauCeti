/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Cardinal
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.EdgeFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.FilteredColimitEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.GabrielUlmer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactGenerators
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactObjects
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexDetection
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSaturatedModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.CategoryTheory.Presentable.DirectedFamily
import TauCeti.CategoryTheory.Presentable.IsCardinalFiltered

/-!
# Compact stages of a presentable quasicategory

Let `κ` be an uncountable regular cardinal and `S` a `κ`-presentable quasicategory. The small
quasicategory `S^κ` is the colimit of a strict `κ`-directed diagram of `κ`-compact objects of
`RexCardinal κ`. We deduce that `S` is approximated by `κ`-presentable quasicategories `E` for which
`E^κ` is a `κ`-compact object of `RexCardinal κ`: a `κ`-small diagram of `κ`-compact objects of `S`
comes from such an `E`, and fewer than `κ` edges of `E` that become equivalences in `S` are
equivalences at a later stage (`SSet.exists_compactStages`).

## References

* J. Lurie, *Higher Topos Theory*, §5.4.2 and §5.5.7.
* P. Scholze, G. Stefanich, *Gestalten*, Proposition 2.11.
-/

public section

open CategoryTheory Limits Simplicial Opposite

universe w u

namespace SSet

open HomotopyCategory QCat

variable {κ : Cardinal.{w}} [Fact κ.IsRegular]

section Model

variable {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)

omit [Fact κ.IsRegular] in
/-- Isomorphic vertices of `RexCardinal κ` are categorically equivalent. -/
private lemma exists_isCategoricalEquivalence_of_iso {A B : QCat.{u}} {hA : IsRexObject.{w} κ A}
    {hB : IsRexObject.{w} κ B} (h : Nonempty (mk (CatInftyΔ.vertex _
      (QCat.preservesCardinalSmallColimits κ) A hA) ≅ mk (CatInftyΔ.vertex _ _ B hB))) :
    ∃ b : A ⟶ B, IsCategoricalEquivalence b := by
  obtain ⟨a, ha⟩ := nonempty_iso_mk_iff.1 h
  exact ⟨_, (CatInftyΔ.prop_functor_map_ι_iff (fun _ _ f ↦ IsCategoricalEquivalence f) hA hB a).1
    (catInfty.isCategoricalEquivalence_functor (ha.map _))⟩

/-- **Directed models.** An object of `RexCardinal κ` is equivalent to a strict `κ`-directed colimit
of `κ`-compact objects. -/
private theorem exists_directedModel {R : ShapeMarked T ⥤ ShapeMarked T} (η : 𝟭 _ ⟶ R)
    (hR : ∀ A, HasColimitExtensions e (R.obj A)) (hη : ∀ A, IsColimitCellular e (η.app A))
    (hR' : ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
      PreservesColimitsOfShape J R)
    {A : QCat.{max w u}} (hA : IsRexObject.{w} κ A) :
    ∃ (D : Type w) (_ : PartialOrder D) (_ : CategoryTheory.IsCardinalFiltered D κ)
      (G : D ⥤ (saturated e).FullSubcategory) (c : Cocone G),
      Nonempty (IsColimit (((saturated e).ι ⋙ Comma.snd _ _).mapCocone c)) ∧
      (∀ d, IsCardinalCompact (saturatedVertex e hκ hK (G.obj d)) κ) ∧
      ∃ b : saturatedQCat e c.pt ⟶ A, IsCategoricalEquivalence b := by
  obtain ⟨-, hc, -⟩ := isCardinalAccessible_rexCardinal_and e hκ hK η hR hη hR'
  have := isCardinalPresentable_shape e hκ hK
  have := ShapeMarked.isCardinalAccessibleCategory κ T
  obtain ⟨⟨N, hN⟩, ⟨i⟩⟩ := exists_iso_saturatedVertex e hκ hK
    (CatInftyΔ.vertex _ (QCat.preservesCardinalSmallColimits κ) A hA)
  obtain ⟨D, _, _, Φ, c, ⟨hc'⟩, hΦ, rfl⟩ := exists_isColimit_of_partialOrder κ N
  have := hR' D
  let V : ShapeMarked T ⥤ (saturated e).FullSubcategory :=
    (saturated e).lift R fun A ↦ (hR A).saturated
  have := isIso_saturatedHom_of_cellular e hκ hK (M := ⟨c.pt, hN⟩) (N := V.obj c.pt)
    (ObjectProperty.homMk (η.app c.pt)) (hη _)
  refine ⟨D, _, ‹_›, Φ ⋙ V, V.mapCocone c, ⟨isColimitOfPreserves (R ⋙ Comma.snd _ _) hc'⟩,
    fun d ↦ ?_, ?_⟩
  · have := hΦ d
    exact hc (Φ.obj d)
  · exact exists_isCategoricalEquivalence_of_iso (hA := isRexObject_saturatedQCat hκ hK _)
      ⟨(asIso (saturatedHom e hκ hK (M := ⟨c.pt, hN⟩) (N := V.obj c.pt)
        (ObjectProperty.homMk (η.app c.pt)))).symm ≪≫ i⟩

end Model

section Edges

omit [Fact κ.IsRegular] in
private lemma isEquivalence_map_mk'_iff {X Y : SSet.{u}} (F : X ⟶ Y) (s : X _⦋1⦌) :
    ((Edge.mk' s).map F).IsEquivalence ↔ (Edge.mk' (F.app _ s)).IsEquivalence :=
  Edge.isEquivalence_iff_of_edge_eq rfl

variable {A C : QCat.{u}} {f : A ⟶ compactPart C κ}

omit [Fact κ.IsRegular] in
private lemma isFullyFaithful_compactPartι (C : QCat.{u}) :
    IsFullyFaithful (compactPartι C κ).hom := by
  change IsFullyFaithful (C.obj.compactObjects κ).ι
  rw [compactObjects_eq]
  infer_instance

omit [Fact κ.IsRegular] in
/-- An edge between compact objects comes from an edge of a model of the compact objects, up to
equivalence. In particular a functor inverts the first edge if and only if it inverts the second
one. -/
private lemma exists_edge_of_compactPart (hf : IsCategoricalEquivalence f) {x y : C.obj _⦋0⦌}
    (q : Edge x y) (hx : IsCardinalCompact x κ) (hy : IsCardinalCompact y κ) :
    ∃ s : A.obj _⦋1⦌, ∀ {X : SSet.{u}} [Quasicategory X] (H : C.obj ⟶ X),
      (q.map H).IsEquivalence ↔
        ((Edge.mk' s).map (f.hom ≫ (compactPartι C κ).hom ≫ H)).IsEquivalence := by
  have := isFullyFaithful_compactPartι (κ := κ) C
  have := hf.isEquivalence_mapHomotopyCategory
  let F := mapHomotopyCategory f.hom ⋙ mapHomotopyCategory (compactPartι C κ).hom
  obtain ⟨l, -, hl⟩ := hf.exists_equivalentFunctors
  let x' : (compactPart C κ).obj _⦋0⦌ := ⟨x, (mem_compactObjects_obj_zero_iff _).2 hx⟩
  let y' : (compactPart C κ).obj _⦋0⦌ := ⟨y, (mem_compactObjects_obj_zero_iff _).2 hy⟩
  let i : F.obj (mk (l.app _ x')) ≅ mk x :=
    (mapHomotopyCategory (compactPartι C κ).hom).mapIso (hl.nonempty_iso_app x').some
  let j : F.obj (mk (l.app _ y')) ≅ mk y :=
    (mapHomotopyCategory (compactPartι C κ).hom).mapIso (hl.nonempty_iso_app y').some
  obtain ⟨t, ht⟩ := F.map_surjective (i.hom ≫ homMk q ≫ j.inv)
  obtain ⟨t, rfl⟩ := homMk_surjective t
  refine ⟨t.edge, fun {X} _ H ↦ ?_⟩
  refine .trans ?_ (Edge.isEquivalence_iff_of_edge_eq (e := t.map (f.hom ≫ (compactPartι C κ).hom ≫
    H)) rfl)
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
    Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  have h : (mapHomotopyCategory H).map (homMk q) = (mapHomotopyCategory H).map i.inv ≫
      (mapHomotopyCategory H).map (F.map (homMk t)) ≫ (mapHomotopyCategory H).map j.hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, ht]
    simp
  change IsIso ((mapHomotopyCategory H).map (homMk q)) ↔
    IsIso ((mapHomotopyCategory H).map (F.map (homMk t)))
  rw [h, isIso_comp_left_iff, isIso_comp_right_iff]

end Edges

/-- **Compact stages.** Let `S` be a `κ`-presentable quasicategory, for an uncountable regular
cardinal `κ`. There is a family of functors `ψ : E d ⟶ S` that preserve small colimits and
`κ`-compact objects, such that the quasicategories `E d` are `κ`-presentable and `(E d)^κ` is a
`κ`-compact object of `RexCardinal κ`, with the following properties.
* A `κ`-small diagram of `κ`-compact objects of `S` comes from a diagram of `κ`-compact objects of
  some `E d`.
* Fewer than `κ` edges of `E d` between `κ`-compact objects which become equivalences in `S` become
  equivalences in some later `E d'`. -/
theorem exists_compactStages (hκ : Cardinal.aleph0 < κ) {S : QCat.{w + 1}}
    (hS : cardinalPresentableObjects.{w, w + 1} κ S) :
    ∃ (D : Type w) (E : D → QCat.{w + 1}) (hE : ∀ d, cardinalPresentableObjects.{w, w + 1} κ (E d))
      (ψ : ∀ d, E d ⟶ S), (∀ d, IsCardinalCompact (CatInftyΔ.vertex _
        (QCat.preservesCardinalSmallColimits κ) _ (hE d).isRexObject_compactPart) κ) ∧
      (∀ d, preservesColimitsAndCompactObjects.{w} κ (ψ d)) ∧
      (∀ (N : SSet.{w}), HasCardinalLT N.N κ → ∀ Γ : uliftFunctor.{w + 1}.obj N ⟶ S.obj,
        (∀ a, IsCardinalCompact (Γ.app _ a) κ) →
        ∃ (d : D) (Γ' : uliftFunctor.{w + 1}.obj N ⟶ (E d).obj),
          (∀ a, IsCardinalCompact (Γ'.app _ a) κ) ∧ EquivalentFunctors (Γ' ≫ (ψ d).hom) Γ) ∧
      ∀ (d : D) (Z : Type w), HasCardinalLT Z κ → ∀ (x y : Z → (E d).obj _⦋0⦌)
        (q : ∀ z, Edge (x z) (y z)), (∀ z, IsCardinalCompact (x z) κ) →
        (∀ z, IsCardinalCompact (y z) κ) → (∀ z, ((q z).map (ψ d).hom).IsEquivalence) →
        ∃ (d' : D) (H : E d ⟶ E d'), preservesColimitsAndCompactObjects.{w} κ H ∧
          EquivalentFunctors (H.hom ≫ (ψ d').hom) (ψ d).hom ∧
          ∀ z, ((q z).map H.hom).IsEquivalence := by
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, w + 1} κ
  obtain ⟨T, e, R, η, hR, hη, hR'⟩ := exists_rexPresentationData.{w, w + 1} hκ hK
  obtain ⟨D, _, _, G, c, ⟨hc⟩, hG, s, hs⟩ :=
    exists_directedModel.{w, w + 1} e hκ hK η hR hη hR' hS.isRexObject_compactPart
  have := isFiltered_of_isCardinalFiltered D κ
  choose E hE f hf using fun d ↦ IsRexObject.exists_isCategoricalEquivalence_compactPart
    (Fact.out : κ.IsRegular) (isRexObject_saturatedQCat hκ hK (G.obj d))
  -- Functors out of the stages.
  have hext (d : D) (X : QCat.{w + 1}) (hX : cardinalPresentableObjects.{w, w + 1} κ X)
      (g : saturatedQCat e (G.obj d) ⟶ compactPart X κ)
      (hg : PreservesCardinalSmallColimits g.hom κ) : ∃ H : E d ⟶ X,
        preservesColimitsAndCompactObjects.{w} κ H ∧ EquivalentFunctors
          ((f d).hom ≫ (compactPartι (E d) κ).hom ≫ H.hom) (g.hom ≫ (compactPartι X κ).hom) := by
    have := (hE d).1
    have := (hE d).2
    have := hX.1
    have := hX.2
    have := IsCardinalAccessible.isLocallySmall (C := X.obj) (κ := κ)
    have : X.obj.HasCardinalSmallColimits κ := inferInstance
    have hι : PreservesCardinalSmallColimits (compactPartι X κ).hom κ :=
      inferInstanceAs (PreservesCardinalSmallColimits (X.obj.compactObjects κ).ι κ)
    have := PreservesCardinalSmallColimits.comp g.hom (compactPartι X κ).hom (κ := κ)
    obtain ⟨H, hH, hH'⟩ := exists_extension_of_compactPart (hf d)
      (g.hom ≫ (compactPartι X κ).hom)
    exact ⟨ObjectProperty.homMk H, ⟨(preservesSmallColimits_iff.{w, w + 1} _).2 hH,
      isCardinalCompact_app_of_compactPart.{w, w + 1} (hf d) hH' fun a ↦
        (mem_compactObjects_obj_zero_iff _).1 (g.hom.app _ a).property⟩, hH'⟩
  have hs' : PreservesCardinalSmallColimits s.hom κ := hs.preservesCardinalSmallColimits
  choose ψ hψ hψ' using fun d ↦ hext d S hS (saturatedQCatMap e (c.ι.app d) ≫ s)
    (have := preservesCardinalSmallColimits_saturatedQCatMap hK (c.ι.app d);
      PreservesCardinalSmallColimits.comp (saturatedQCatMap e (c.ι.app d)).hom s.hom)
  refine ⟨D, E, hE, ψ, fun d ↦ ?_, hψ, fun N hN Γ hΓ ↦ ?_, fun d Z hZ x y q hx hy hq ↦ ?_⟩
  · -- The compact part of a stage is equivalent to the corresponding term of the diagram.
    have h := isEquivalence_edgeEquiv_rexCardinal (hf d) (isRexObject_saturatedQCat hκ hK (G.obj d))
      (hE d).isRexObject_compactPart
    exact h.isCardinalCompact_iff.1 (hG d)
  · -- The factorization of small diagrams.
    obtain ⟨r, -, hr⟩ := hs.exists_equivalentFunctors
    have hΓ' : Subcomplex.range Γ ≤ S.obj.compactObjects κ := by
      rw [compactObjects_eq]
      exact (range_le_fullEnhancedSubcategory_iff _ _).2 hΓ
    let Γ₁ : uliftFunctor.{w + 1}.obj N ⟶ (compactPart S κ).obj := Subcomplex.lift Γ hΓ'
    have : IsCardinalPresentable N κ := (isCardinalPresentable_iff hκ N).2 hN
    obtain ⟨γ, hγ⟩ := uliftFunctor.{w + 1}.map_surjective (Γ₁ ≫ r)
    obtain ⟨d, γ', hγ'⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc γ
    refine ⟨d, uliftFunctor.{w + 1}.map γ' ≫ (f d).hom ≫ (compactPartι (E d) κ).hom, fun a ↦
      (mem_compactObjects_obj_zero_iff _).1 ((f d).hom.app _ _).property, ?_⟩
    have h₁ := (hψ' d).comp_left (uliftFunctor.{w + 1}.map γ')
    have h₂ : uliftFunctor.{w + 1}.map γ' ≫ (saturatedQCatMap e (c.ι.app d) ≫ s).hom ≫
        (compactPartι S κ).hom = (Γ₁ ≫ r ≫ s.hom) ≫ (compactPartι S κ).hom := by
      have h : uliftFunctor.{w + 1}.map γ' ≫ (saturatedQCatMap e (c.ι.app d)).hom = Γ₁ ≫ r := by
        refine .trans ?_ hγ
        rw [← hγ']
        exact (uliftFunctor.{w + 1}.map_comp _ _).symm
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (compactPartι S κ).hom) ?_)
      exact (Category.assoc _ (saturatedQCatMap e (c.ι.app d)).hom s.hom).symm.trans
        ((congrArg (· ≫ s.hom) h).trans (Category.assoc _ _ _))
    have h₃ : EquivalentFunctors ((Γ₁ ≫ r ≫ s.hom) ≫ (compactPartι S κ).hom) Γ :=
      ((hr.comp_left Γ₁).comp_right _).trans (.of_eq (Subcomplex.lift_ι _ hΓ'))
    exact (EquivalentFunctors.of_eq ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans
      (h₁.trans ((EquivalentFunctors.of_eq h₂).trans h₃))
  · -- Equivalences are detected at a finite stage.
    choose t ht using fun z ↦ exists_edge_of_compactPart (hf d) (q z) (hx z) (hy z)
    have h₁ (z) : ∃ (d' : D) (a : d ⟶ d'), ((Edge.mk' (t z)).map
        (saturatedQCatMap e (G.map a)).hom).IsEquivalence := by
      have h₁ := ((hψ' d).isEquivalence_map_iff (Edge.mk' (t z))).1 ((ht z _).1 (hq z))
      have h₂ : (((Edge.mk' (t z)).map ((saturatedQCatMap e (c.ι.app d)).hom)).map
          s.hom).IsEquivalence :=
        have := isFullyFaithful_compactPartι (κ := κ) S
        (Edge.isEquivalence_map_iff_of_isFullyFaithful (compactPartι S κ).hom _).1
          ((Edge.isEquivalence_iff_of_edge_eq rfl).1 h₁)
      have h₃ : (Edge.mk' ((saturatedQCatMap e (c.ι.app d)).hom.app _ (t z))).IsEquivalence :=
        (isEquivalence_map_mk'_iff _ _).1 ((hs.isEquivalence_map_iff _).1 h₂)
      obtain ⟨d', a, h⟩ := Edge.exists_isEquivalence_of_isColimit.{w, w + 1}
        (F := (G ⋙ (saturated e).ι ⋙ Comma.snd _ _) ⋙ uliftFunctor.{w + 1})
        (isColimitOfPreserves uliftFunctor.{w + 1} hc) (t z)
        h₃
      have h' : (Edge.mk' ((saturatedQCatMap e (G.map a)).hom.app _ (t z))).IsEquivalence := h
      exact ⟨d', a, (isEquivalence_map_mk'_iff _ _).2 h'⟩
    choose d₁ a h₁ using h₁
    obtain ⟨d', h₂⟩ : ∃ d', ∀ z, d₁ z ≤ d' := by
      obtain ⟨b, hb⟩ := (isCardinalFiltered_preorder_iff D κ).1 ‹_› (Set.range d₁)
        (hZ.of_surjective (Set.rangeFactorization d₁) Set.rangeFactorization_surjective)
      exact ⟨b, fun z ↦ hb ⟨z, rfl⟩⟩
    rcases isEmpty_or_nonempty Z with hZ' | ⟨⟨z₀⟩⟩
    · exact ⟨d, 𝟙 _, ⟨preservesSmallColimits.id_mem _, fun _ h ↦ h⟩,
        .of_eq (Category.id_comp _), fun z ↦ hZ'.elim z⟩
    let b : d ⟶ d' := a z₀ ≫ homOfLE (h₂ z₀)
    obtain ⟨H, hH, hH'⟩ := hext d (E d') (hE d') (saturatedQCatMap e (G.map b) ≫ f d')
      (have := preservesCardinalSmallColimits_saturatedQCatMap hK (G.map b);
        have : PreservesCardinalSmallColimits (f d').hom κ :=
          (hf d').preservesCardinalSmallColimits;
        PreservesCardinalSmallColimits.comp (saturatedQCatMap e (G.map b)).hom (f d').hom)
    have := (hE d).1
    have := hS.2
    have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} S.obj κ
    have h₃ {X : QCat.{w + 1}} {F : X ⟶ S} (hF : preservesColimitsAndCompactObjects.{w} κ F) :
        PreservesCardinalFilteredColimits F.hom κ :=
      have := (preservesSmallColimits_iff.{w, w + 1} F).1 hF.1
      PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, w + 1} F.hom κ
    have := h₃ (hψ d)
    have := h₃ (F := H ≫ ψ d') ((preservesColimitsAndCompactObjects κ).comp_mem _ _ hH (hψ d'))
    refine ⟨d', H, hH, ?_, fun z ↦ (ht z _).2 ((hH'.isEquivalence_map_iff _).2 ?_)⟩
    · refine equivalentFunctors_of_compactPart.{w, w + 1} (G := (H ≫ ψ d').hom) (hf d) ?_
      refine .trans (.of_eq ?_) ((hH'.comp_right (ψ d').hom).trans (.trans (.of_eq ?_)
        (((hψ' d').comp_left (saturatedQCatMap e (G.map b)).hom).trans
          (.trans (.of_eq ?_) (hψ' d).symm))))
      · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      · exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
      · have hb : saturatedQCatMap e (G.map b) ≫ saturatedQCatMap e (c.ι.app d') =
            saturatedQCatMap e (c.ι.app d) := by
          rw [← c.w b]
          rfl
        rw [← hb]
        exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          (Category.assoc (_ ≫ _) _ _).symm)
    · have hb : saturatedQCatMap e (G.map b) = saturatedQCatMap e (G.map (a z)) ≫
          saturatedQCatMap e (G.map (homOfLE (h₂ z))) := by
        rw [Subsingleton.elim b (a z ≫ homOfLE (h₂ z)), G.map_comp]
        rfl
      rw [hb]
      exact (Edge.isEquivalence_iff_of_edge_eq rfl).1 ((h₁ z).map
        ((saturatedQCatMap e (G.map (homOfLE (h₂ z)))).hom ≫ (f d').hom ≫
          (compactPartι (E d') κ).hom))

end SSet
