/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexFamilyDecomposition
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSpanDecomposition
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Limit.DiagramReplacement
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSaturatedModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection

/-!
# Strictification of pushouts and coproducts in `RexCardinal κ`

Every pushout cocone and every small coproduct cocone in `RexCardinal κ` is equivalent to a strict
one, given by the functorial replacements of a span or a family of simplicial sets with marked
cocones.

## Main results

* `SSet.exists_isEquivalence_strictCocone_family`: coproducts.
* `SSet.exists_isEquivalence_strictCocone_span`: pushouts.

## References

* J. Lurie, *Higher Topos Theory*, §4.2.4.
-/

public section

open CategoryTheory Limits SimplicialCategory SimplicialNerve Simplicial Opposite MorphismProperty

universe w u v

namespace SSet

open HomotopyCategory

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
  {R : ShapeMarked T ⥤ ShapeMarked T} (η : 𝟭 _ ⟶ R)
  (hR : ∀ A, HasColimitExtensions e (R.obj A)) (hη : ∀ A, IsColimitCellular e (η.app A))

/-- The morphism from a saturated object to its replacement. -/
private def toReplacement (M : (saturated e).FullSubcategory) :
    M ⟶ (⟨R.obj M.obj, (hR _).saturated⟩ : (saturated e).FullSubcategory) :=
  ObjectProperty.homMk (η.app M.obj)

include hη in
private lemma isIso_toReplacement (M : (saturated e).FullSubcategory) :
    IsIso (saturatedHom e hκ hK (toReplacement e η hR M)) :=
  isIso_saturatedHom_of_cellular e hκ hK _ (hη _)

section Family

variable {I₀ : Type w} {I : Type (max w u + 1)} (b : I ≃ I₀)
  {ρ : (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) ⟶ nerve (AsSmall.{max w u + 1} (Discrete I₀))}
  (hρ : ∀ i, Sigma.ι _ i ≫ ρ = const (nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩)))

include hη hρ in
/-- **Strictification of coproducts.** -/
theorem exists_isEquivalence_strictCocone_family
    {r : join (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) Δ[0] ⟶ RexCardinal.{w, max w u} κ}
    (hr : IsColimitCocone r) :
    ∃ (X : Discrete I₀ ⥤ ShapeMarked T) (a : Edge ((ihomObj₀Equiv _ _).symm (strictCocone ρ
        (liftDiagram e hκ hK ((familyCellularDiagram e η hR).obj X))))
      ((ihomObj₀Equiv _ _).symm r)), a.IsEquivalence := by
  let x (i : I) : RexCardinal.{w, max w u} κ _⦋0⦌ := yonedaEquiv
    (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) i ≫ join.inl _ _ ≫ r)
  choose M hM using fun i ↦ exists_iso_saturatedVertex.{w, u} e hκ hK (x i)
  let X : Discrete I₀ ⥤ ShapeMarked T := Discrete.functor fun j ↦ (M (b.symm j)).obj
  have hX (i : I) : ∃ a : Edge (saturatedVertex e hκ hK ⟨R.obj (X.obj ⟨b i⟩), (hR _).saturated⟩)
      (x i), a.IsEquivalence := by
    have := isIso_toReplacement e hκ hK η hR hη (M (b.symm (b i)))
    obtain ⟨m⟩ := hM (b.symm (b i))
    rw [← nonempty_iso_mk_iff]
    exact ⟨(asIso (saturatedHom e hκ hK (toReplacement e η hR (M (b.symm (b i)))))).symm ≪≫ m ≪≫
      eqToIso (by rw [b.symm_apply_apply])⟩
  choose a ha using hX
  refine ⟨X, (isColimitCocone_familyCellularDiagram e hκ hK η hR hη b hρ
    X).exists_isEquivalence_of_homotopy hr (coslice.exists_homotopy_sigma (fun i ↦ ?_)
      (fun i ↦ (yonedaEquiv.symm_apply_apply _).symm) a ha)⟩
  have hz : yonedaEquiv (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{max w u + 1})) i ≫ ρ) =
      nerveEquiv.symm (AsSmall.up.obj ⟨b i⟩) :=
    (congrArg yonedaEquiv ((hρ i).trans (yonedaEquiv_symm_zero _).symm)).trans
      (Equiv.apply_symm_apply _ _)
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, inl_comp_strictCocone_app_vertex, ← yonedaEquiv_comp, hz,
    Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

end Family

section Span

variable {F : Arrow (ShapeMarked T) ⥤ ShapeMarked T} (i : Arrow.leftFunc ⟶ F)
  (p : F ⟶ Arrow.rightFunc) (hip : i ≫ p = Arrow.leftToRight)
  (hF : ∀ φ, HasColimitExtensions e φ.right → HasColimitExtensions e (F.obj φ))
  (hp : ∀ φ, (monomorphisms SSet).rlp (uliftFunctor.{u}.map (p.app φ).right))
  (hi : ∀ φ, Mono (uliftFunctor.{u}.map (i.app φ).right))
  {ρ : (Λ[2, 0] : SSet.{max w u + 1}) ⟶ nerve (AsSmall.{max w u + 1} SpanShape.{w})}
  (hρ₁ : horn₂₀.ι₀₁ ≫ ρ = SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome true)))))
  (hρ₂ : horn₂₀.ι₀₂ ≫ ρ = SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome false)))))

/-- The replacement of a morphism of saturated objects by a monomorphism. -/
private def toFactorization {M N : (saturated e).FullSubcategory} (f : M ⟶ N) :
    (⟨R.obj M.obj, (hR _).saturated⟩ : (saturated e).FullSubcategory) ⟶
      ⟨F.obj (Arrow.mk (R.map f.hom)), (hF (Arrow.mk (R.map f.hom)) (hR _)).saturated⟩ :=
  ObjectProperty.homMk (i.app (Arrow.mk (R.map f.hom)))

include hη hp hip in
/-- The replacement of a morphism by a monomorphism is equivalent to the morphism. -/
private lemma exists_isIso_toFactorization {M N : (saturated e).FullSubcategory} (f : M ⟶ N)
    (a : mk (saturatedVertex e hκ hK ⟨R.obj M.obj, (hR _).saturated⟩) ⟶
      mk (saturatedVertex e hκ hK M))
    (ha : saturatedHom e hκ hK (toReplacement e η hR M) ≫ a = 𝟙 _) :
    ∃ b, IsIso b ∧ saturatedHom e hκ hK (toFactorization e hR i hF f) ≫ b =
      a ≫ saturatedHom e hκ hK f := by
  have := isIso_toReplacement e hκ hK η hR hη M
  have := isIso_toReplacement e hκ hK η hR hη N
  let q : (⟨F.obj (Arrow.mk (R.map f.hom)), (hF (Arrow.mk (R.map f.hom)) (hR _)).saturated⟩ :
    (saturated e).FullSubcategory) ⟶ ⟨R.obj N.obj, (hR _).saturated⟩ :=
    ObjectProperty.homMk (p.app (Arrow.mk (R.map f.hom)))
  have hq : IsIso (saturatedHom e hκ hK q) :=
    isIso_saturatedHom_of_isCategoricalEquivalence e hκ hK q (.of_rlp_monomorphisms (hp _))
  refine ⟨saturatedHom e hκ hK q ≫ inv (saturatedHom e hκ hK (toReplacement e η hR N)),
    inferInstance, ?_⟩
  rw [← Category.assoc, IsIso.comp_inv_eq, saturatedHom_comp, Category.assoc, saturatedHom_comp,
    ← cancel_epi (saturatedHom e hκ hK (toReplacement e η hR M)), reassoc_of% ha,
    saturatedHom_comp]
  congr 1
  ext1
  have h := NatTrans.congr_app hip (Arrow.mk (R.map f.hom))
  exact (congrArg (η.app M.obj ≫ ·) h).trans (η.naturality f.hom).symm

/-- The legs of the diagram underlying a strict cocone. -/
private lemma comp_inl_strictCocone (G : WithTerminal SpanShape.{w} ⥤ (saturated e).FullSubcategory)
    (j : Bool) {l : (Δ[1] : SSet.{max w u + 1}) ⟶ Λ[2, 0]}
    (hl : l ≫ ρ = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (isInitialSpan.{w, u}.to (AsSmall.up.obj (spanSome j))))) :
    l ≫ join.inl _ _ ≫ strictCocone ρ (liftDiagram e hκ hK G) =
      yonedaEquiv.symm (edgeMk ((saturatedToRex e hκ hK).map (spanLeg e G j))).edge := by
  rw [inl_comp_strictCocone, ← Category.assoc, hl]
  refine (yonedaEquiv_symm_comp _ _).trans
    ((congrArg yonedaEquiv.symm (nerveToSimplicialNerve_app_mk₁ _ _)).trans ?_)
  exact congrArg (fun g ↦ yonedaEquiv.symm (edgeMk ((saturatedToRex e hκ hK).map
    (G.map (WithTerminal.incl.map g)))).edge) (Subsingleton.elim _ _)

include hη hip hp hi hρ₁ hρ₂ in
/-- **Strictification of pushouts.** -/
theorem exists_isEquivalence_strictCocone_span
    {r : join Λ[2, 0] Δ[0] ⟶ RexCardinal.{w, max w u} κ} (hr : IsColimitCocone r) :
    ∃ (s : ShapeMarkedSpan T) (a : Edge ((ihomObj₀Equiv _ _).symm (strictCocone ρ
        (liftDiagram e hκ hK ((spanCellularDiagram e η hR i hF).obj s))))
      ((ihomObj₀Equiv _ _).symm r)), a.IsEquivalence := by
  let f := Edge.mk' (yonedaEquiv (horn₂₀.ι₀₁ ≫ join.inl _ _ ≫ r))
  let g' := Edge.mk' (yonedaEquiv (horn₂₀.ι₀₂ ≫ join.inl _ _ ≫ r))
  have h : SimplicialObject.δ (RexCardinal.{w, max w u} κ) 1 g'.edge =
      SimplicialObject.δ (RexCardinal.{w, max w u} κ) 1 f.edge := by
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm]
    exact ((congrArg _ (yonedaEquiv.symm_apply_apply _)).trans
      (horn₂₀.isPushout.w_assoc _).symm).trans (congrArg _ (yonedaEquiv.symm_apply_apply _).symm)
  let g := g'.ofEq h rfl
  obtain ⟨L, _, hL, a, ha⟩ := exists_isEquivalence_rexCardinal.{w, u}
    (SimplicialObject.δ (RexCardinal.{w, max w u} κ) 1 f.edge)
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 ha
  let A : (saturated e).FullSubcategory := ⟨markedModel e L, saturated_markedModel e hK hL⟩
  let a' : mk (saturatedVertex e hκ hK A) ⟶ _ := homMk a
  have : IsIso a' := this
  obtain ⟨B, m, b, _, hb⟩ := exists_saturatedHom_comp_eq e hκ hK hL a' (homMk f)
  obtain ⟨D, n, d, _, hd⟩ := exists_saturatedHom_comp_eq e hκ hK hL a' (homMk g)
  have := isIso_toReplacement e hκ hK η hR hη A
  let c := inv (saturatedHom e hκ hK (toReplacement e η hR A))
  have hc := IsIso.hom_inv_id (saturatedHom e hκ hK (toReplacement e η hR A))
  obtain ⟨b', _, hb'⟩ := exists_isIso_toFactorization e hκ hK η hR hη i p hip hF hp m c hc
  obtain ⟨d', _, hd'⟩ := exists_isIso_toFactorization e hκ hK η hR hη i p hip hF hp n c hc
  obtain ⟨a₀, ha₀⟩ := homMk_surjective (c ≫ a')
  obtain ⟨b₀, hb₀⟩ := homMk_surjective (b' ≫ b)
  obtain ⟨d₀, hd₀⟩ := homMk_surjective (d' ≫ d)
  have h₁ : saturatedHom e hκ hK (toFactorization e hR i hF m) ≫ homMk b₀ =
      homMk a₀ ≫ homMk f := by
    rw [ha₀, hb₀, Category.assoc, ← hb]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b) hb').trans (Category.assoc _ _ _))
  have h₂ : saturatedHom e hκ hK (toFactorization e hR i hF n) ≫ homMk d₀ =
      homMk a₀ ≫ homMk g := by
    rw [ha₀, hd₀, Category.assoc, ← hd]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ d) hd').trans (Category.assoc _ _ _))
  let s : ShapeMarkedSpan T := ⟨Arrow.mk m.hom, D.obj, n.hom⟩
  exact ⟨s, (isColimitCocone_spanCellularDiagram e hκ hK η hR hη i hF hi hρ₁ hρ₂
    s).exists_isEquivalence_of_homotopy hr (coslice.exists_homotopy_of_horn₂₀
      (comp_inl_strictCocone e hκ hK _ true hρ₁) (comp_inl_strictCocone e hκ hK _ false hρ₂)
      (f' := f) (g' := g) (yonedaEquiv.symm_apply_apply _).symm
      (yonedaEquiv.symm_apply_apply _).symm (a := a₀) (b := b₀) (d := d₀)
      ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
        ((congrArg (fun k ↦ IsIso k) ha₀).mpr inferInstance))
      ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
        ((congrArg (fun k ↦ IsIso k) hb₀).mpr inferInstance))
      ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
        ((congrArg (fun k ↦ IsIso k) hd₀).mpr inferInstance)) h₁ h₂)⟩

end Span

end SSet
