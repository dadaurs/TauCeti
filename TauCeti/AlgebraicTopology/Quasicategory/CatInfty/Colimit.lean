/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.EdgeFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.DiagramReplacement
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SkeletalColimits
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCoproduct
import TauCeti.AlgebraicTopology.SimplicialNerve.Colimit
import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner

/-!
# Small colimits of quasicategories

We show that the quasicategory `SSet.catInfty` of small quasicategories has small colimits. It is
enough to construct coproducts and pushouts. A family of quasicategories `X j` with maps to a
simplicial set `A` that is a coproduct, or a pushout along monomorphisms, has the homotopy colimit
`S`, for an inner anodyne extension `A ⟶ S` to a quasicategory: restriction
`Fun(S, Y) ⟶ Fun(A, Y)` is a trivial fibration for every quasicategory `Y`, and `Fun(A, Y)` is the
strict limit of the `Fun(X j, Y)`.

## Main results

* `SSet.exists_isColimit_catInfty_sigma`: coproducts.
* `SSet.exists_isColimit_catInfty_horn₂₀`: pushouts.
* `SSet.hasColimitsOfSize_catInfty`: small colimits.

## References

* J. Lurie, *Higher Topos Theory*, Section 3.3.4 and Theorem 4.2.4.1.
-/

public section

open CategoryTheory MonoidalCategory SimplicialCategory SimplicialNerve MonoidalClosed Limits
  MorphismProperty Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen

universe w

namespace SSet

open CatInftyΔ QCat HomotopyCategory

/-- The inclusion of a mapping space of the simplicial presentation of Cat∞ into the quasicategory
of functors. -/
@[expose]
noncomputable def CatInftyΔ.mapι (X Y : CatInftyΔ.{w}) :
    sHom X Y ⟶ (ihom X.obj.toSSet).obj Y.obj.toSSet :=
  forget.map X Y

instance (X Y : CatInftyΔ.{w}) : Mono (mapι X Y) := inferInstanceAs (Mono (forget.map X Y))

/-- Precomposition on the mapping spaces of the simplicial presentation of Cat∞ is the restriction
of precomposition on quasicategories of functors. -/
@[reassoc]
lemma CatInftyΔ.eHomWhiskerRight_mapι {X Y : CatInftyΔ.{w}} (f : X ⟶ Y) (Z : CatInftyΔ.{w}) :
    eHomWhiskerRight SSet f Z ≫ mapι X Z =
      mapι Y Z ≫ (pre f.hom.hom).app Z.obj.toSSet := by
  have h := CatInftyΔ.eHomWhiskerRight_comp_map forget f f.hom.hom (CoreEnriched.eHomEquiv_ι _) Z
  exact h.trans (congrArg (_ ≫ ·) (eHomWhiskerRight_eq f.hom.hom _))

/-- The edges of a mapping space of the simplicial presentation of Cat∞ are equivalences of
of functors. -/
private lemma isEquivalence_mapι_app {X Y : CatInftyΔ.{w}} (x : (sHom X Y) _⦋1⦌) :
    (Edge.mk' ((mapι X Y).app _ x)).IsEquivalence :=
  (Edge.edge_mem_core_iff _).1 x.property

/-- A family of functors whose edges are equivalences is a family in the mapping space. -/
private lemma exists_comp_mapι_eq {X Y : CatInftyΔ.{w}} {T : SSet.{w}}
    (f : T ⟶ (ihom X.obj.toSSet).obj Y.obj.toSSet)
    (hf : ∀ x : T _⦋1⦌, (Edge.mk' (f.app _ x)).IsEquivalence) :
    ∃ g : T ⟶ sHom X Y, g ≫ mapι X Y = f :=
  ⟨Subcomplex.lift f ((range_le_core_iff f).2 hf), Subcomplex.lift_ι _ _⟩

/-- Restriction along a monomorphism is a Kan fibration of mapping spaces. -/
private lemma fibration_eHomWhiskerRight {X Y : CatInftyΔ.{w}} (f : X ⟶ Y) (hf : Mono f.hom.hom)
    (Z : CatInftyΔ.{w}) : Fibration (eHomWhiskerRight SSet f Z) := by
  have : Quasicategory Z.obj.toSSet := Z.property
  have h : eHomWhiskerRight SSet f Z = core.map ((pre f.hom.hom).app Z.obj.toSSet) :=
    (cancel_mono (mapι X Z)).1
      ((eHomWhiskerRight_mapι f Z).trans (core.map_ι _).symm)
  rw [h]
  exact CategoricalFibration.fibration_core_map _

section Extension

variable {J : Type*} {X : J → CatInftyΔ.{w}} {A : SSet.{w}} (a : ∀ j, (X j).obj.toSSet ⟶ A)
  {S : CatInftyΔ.{w}} {k : A ⟶ S.obj.toSSet} (hk : innerAnodyneExtensions k)
  (f : ∀ j, X j ⟶ S) (hf : ∀ j, (f j).hom.hom = a j ≫ k)

include hk hf in
/-- The universal property of a strict homotopy colimit of quasicategories. -/
private lemma exists_comp_eHomWhiskerRight_eq
    (ha : ∀ n (x : A.obj n), ∃ j y, (a j).app _ y = x) (Y : CatInftyΔ.{w}) {U T : SSet.{w}}
    (i : U ⟶ T) [Mono i] (u : ∀ j, T ⟶ sHom (X j) Y) (s : A ⟶ (ihom T).obj Y.obj.toSSet)
    (hs : ∀ j, a j ≫ s = ihomSwapEquiv _ T Y.obj.toSSet (u j ≫ mapι (X j) Y))
    (v : U ⟶ sHom S Y) (hv : ∀ j, i ≫ u j = v ≫ eHomWhiskerRight SSet (f j) Y) :
    ∃ l : T ⟶ sHom S Y, i ≫ l = v ∧ ∀ j, l ≫ eHomWhiskerRight SSet (f j) Y = u j := by
  have := Y.property
  obtain ⟨u', rfl⟩ := (ihomSwapEquiv _ T Y.obj.toSSet).surjective s
  have hu j : u j ≫ mapι (X j) Y = u' ≫ (pre (a j)).app Y.obj.toSSet :=
    (ihomSwapEquiv _ T Y.obj.toSSet).injective
      ((hs j).symm.trans (ihomSwapEquiv_comp_pre_app _ _).symm)
  have hepi {Z : SSet.{w}} (g h : A ⟶ Z) (hgh : ∀ j, a j ≫ g = a j ≫ h) : g = h := by
    ext n x
    obtain ⟨j, y, rfl⟩ := ha n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hgh j) n) y
  have hpre j : mapι S Y ≫ (pre (f j).hom.hom).app Y.obj.toSSet =
      (mapι S Y ≫ (pre k).app Y.obj.toSSet) ≫ (pre (a j)).app Y.obj.toSSet := by
    rw [hf j]
    exact (congrArg (_ ≫ ·) (NatTrans.congr_app (pre_map (a j) k) Y.obj.toSSet)).trans
      (Category.assoc _ _ _).symm
  -- Equivalences are detected on the vertices of `A`, which come from the `X j`.
  have hu' (x : T _⦋1⦌) : (Edge.mk' (u'.app _ x)).IsEquivalence := by
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun z ↦ ?_
    obtain ⟨j, y, rfl⟩ := ha _ z
    have h : u j ≫ mapι (X j) Y ≫ evalAt y Y.obj.toSSet =
        u' ≫ evalAt ((a j).app _ y) Y.obj.toSSet := by
      rw [reassoc_of% hu j, pre_app_comp_evalAt]
    exact (Edge.isEquivalence_iff_of_edge_eq
      (e := (Edge.mk' ((mapι (X j) Y).app _ ((u j).app _ x))).map (evalAt y Y.obj.toSSet))
      (e' := (Edge.mk' (u'.app _ x)).map (evalAt ((a j).app _ y) Y.obj.toSSet))
      (congrArg (fun f : T ⟶ Y.obj.toSSet ↦ f.app _ x) h)).1
      ((isEquivalence_mapι_app ((u j).app _ x)).map (evalAt y Y.obj.toSSet))
  have hv' : i ≫ u' = v ≫ mapι S Y ≫ (pre k).app Y.obj.toSSet := by
    refine (ihomSwapEquiv _ U Y.obj.toSSet).injective (hepi _ _ fun j ↦ ?_)
    rw [← ihomSwapEquiv_comp_pre_app, ← ihomSwapEquiv_comp_pre_app]
    refine congrArg _ ?_
    rw [Category.assoc, ← hu j]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hv j)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (v ≫ ·)
      ((eHomWhiskerRight_mapι (f j) Y).trans (hpre j))).trans ?_)
    exact (Category.assoc _ _ _).symm
  have hp := hk.rlp_monomorphisms_pre_app Y.obj.toSSet i ‹Mono i›
  have := hp
  have sq : CommSq (v ≫ mapι S Y) i ((pre k).app Y.obj.toSSet) u' :=
    ⟨(Category.assoc _ _ _).trans hv'.symm⟩
  obtain ⟨l, hl⟩ := exists_comp_mapι_eq (X := S) (Y := Y) sq.lift fun x ↦ by
    refine ((IsCategoricalEquivalence.of_rlp_monomorphisms
      (X := ⟨(ihom S.obj.toSSet).obj Y.obj.toSSet, inferInstance⟩)
      (Y := ⟨(ihom A).obj Y.obj.toSSet, inferInstance⟩)
      (p := ObjectProperty.homMk ((pre k).app Y.obj.toSSet))
      (hk.rlp_monomorphisms_pre_app Y.obj.toSSet)).isEquivalence_map_iff _).1
        ((Edge.isEquivalence_iff_of_edge_eq ?_).1 (hu' x))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right.symm _) x
  refine ⟨l, (cancel_mono (mapι S Y)).1 ?_, fun j ↦ (cancel_mono (mapι (X j) Y)).1 ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) hl).trans sq.fac_left)
  · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·)
      ((eHomWhiskerRight_mapι (f j) Y).trans (hpre j))).trans ?_)
    rw [Category.assoc, reassoc_of% hl, sq.fac_right_assoc]
    exact (hu j).symm

end Extension

/-- An object of the simplicial presentation of Cat∞ given by the replacement of a simplicial set by
a quasicategory. -/
private noncomputable abbrev replacement (A : SSet.{w}) : CatInftyΔ.{w} :=
  ofQCat ⟨innerFibrantReplacement.obj A, inferInstance⟩

private lemma hasColimitsOfShape_discrete (I : Type*) [Small.{w} I] :
    HasColimitsOfShape (Discrete I) SSet.{w} :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} I).symm)

/-- **Coproducts of quasicategories.** The quasicategory of small quasicategories has small
coproducts. -/
theorem exists_isColimit_catInfty_sigma {I : Type (w + 1)} [Small.{w} I]
    (p : (∐ fun _ : I ↦ (Δ[0] : SSet.{w + 1})) ⟶ catInfty.{w}) : ∃ c, coslice.IsColimit p c := by
  have := hasColimitsOfShape_discrete.{w} I
  have := hasLimitsOfShape_widePullbackShape.{w} I
  let X (i : I) : CatInftyΔ.{w} :=
    vertexEquiv _ (SSet.yonedaEquiv (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{w + 1})) i ≫ p))
  let A : SSet.{w} := ∐ fun i ↦ (X i).obj.toSSet
  let a (i : I) : (X i).obj.toSSet ⟶ A := Sigma.ι (fun i ↦ (X i).obj.toSSet) i
  let f (i : I) : X i ⟶ replacement A :=
    ObjectProperty.homMk (InducedCategory.homMk (a i ≫ innerFibrantReplacementι.app A))
  refine exists_isColimit_sigma f (fun Y S T i hi ↦ ⟨fun {t b} sq ↦ ?_⟩) fun i ↦
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
      (congrArg _ ((vertexEquiv _).symm_apply_apply _).symm)
  have : Mono i := hi
  let u (j : I) : T ⟶ sHom (X j) Y := b ≫ WidePullback.π _ j
  obtain ⟨l, hl₁, hl₂⟩ := exists_comp_eHomWhiskerRight_eq a
    (innerAnodyneExtensions_innerFibrantReplacementι_app A) f (fun _ ↦ rfl) (fun n x ↦ by
      obtain ⟨⟨i⟩, y, hy⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj n)
          (coproductIsCoproduct fun i ↦ (X i).obj.toSSet)) x
      exact ⟨i, y, hy⟩) Y i u
    (Sigma.desc fun j ↦ ihomSwapEquiv _ T Y.obj.toSSet (u j ≫ mapι (X j) Y))
    (fun j ↦ Sigma.ι_comp_desc _ _) t (fun j ↦ by
      rw [← reassoc_of% sq.w, WidePullback.lift_π])
  exact ⟨⟨l, hl₁, WidePullback.hom_ext _ _ _ (fun j ↦ by
    rw [Category.assoc, WidePullback.lift_π]
    exact hl₂ j) (SemiCartesianMonoidalCategory.toUnit_unique _ _)⟩⟩

/-- Pushouts of quasicategories along monomorphisms. -/
private lemma exists_isColimit_of_mono {A B D : CatInftyΔ.{w}} (f : A ⟶ B) (g : A ⟶ D)
    (hf : Mono f.hom.hom) (hg : Mono g.hom.hom) {p : (Λ[2, 0] : SSet.{w + 1}) ⟶ catInfty.{w}}
    (hp₁ : horn₂₀.ι₀₁ ≫ p = SSet.yonedaEquiv.symm (edgeMk f).edge)
    (hp₂ : horn₂₀.ι₀₂ ≫ p = SSet.yonedaEquiv.symm (edgeMk g).edge) :
    ∃ c, coslice.IsColimit p c := by
  let P : SSet.{w} := pushout f.hom.hom g.hom.hom
  let X (b : Bool) : CatInftyΔ.{w} := cond b B D
  let a : ∀ b, (X b).obj.toSSet ⟶ P := fun b ↦
    match b with
    | true => pushout.inl f.hom.hom g.hom.hom
    | false => pushout.inr f.hom.hom g.hom.hom
  let l (b : Bool) : X b ⟶ replacement P :=
    ObjectProperty.homMk (InducedCategory.homMk (a b ≫ innerFibrantReplacementι.app P))
  have po : IsPushout f.hom.hom g.hom.hom (a true) (a false) := .of_hasPushout _ _
  have w : f ≫ l true = g ≫ l false := by
    refine ObjectProperty.hom_ext _ (InducedCategory.hom_ext ?_)
    exact po.w_assoc _
  refine exists_isColimit_horn₂₀ f g (l true) (l false) w (fibration_eHomWhiskerRight f hf)
    (fibration_eHomWhiskerRight g hg) (fun Y S T i hi ↦ ⟨fun {t b} sq ↦ ?_⟩) hp₁ hp₂
  have : Mono i := hi
  let v (c : Bool) : T ⟶ sHom (X c) Y :=
    match c with
    | true => b ≫ pullback.fst _ _
    | false => b ≫ pullback.snd _ _
  obtain ⟨m, hm₁, hm₂⟩ := exists_comp_eHomWhiskerRight_eq a
    (innerAnodyneExtensions_innerFibrantReplacementι_app P) l (fun _ ↦ rfl) (fun n x ↦ by
      obtain ⟨y, hy⟩ | ⟨y, hy⟩ := Limits.Types.eq_or_eq_of_isPushout (po.app n) x
      · exact ⟨true, y, hy⟩
      · exact ⟨false, y, hy⟩) Y i v
    (po.desc (ihomSwapEquiv _ T Y.obj.toSSet (v true ≫ mapι B Y))
      (ihomSwapEquiv _ T Y.obj.toSSet (v false ≫ mapι D Y)) (by
        have h := congrArg (· ≫ mapι A Y) (b ≫= pullback.condition
          (f := eHomWhiskerRight SSet f Y) (g := eHomWhiskerRight SSet g Y))
        simp only [Category.assoc, eHomWhiskerRight_mapι] at h
        rw [← ihomSwapEquiv_comp_pre_app, ← ihomSwapEquiv_comp_pre_app]
        exact congrArg _ (by simpa [v] using h)))
    (Bool.forall_bool.2 ⟨po.inr_desc _ _ _, po.inl_desc _ _ _⟩) t
    (Bool.forall_bool.2 ⟨by rw [← reassoc_of% sq.w, pullback.lift_snd], by
      rw [← reassoc_of% sq.w, pullback.lift_fst]⟩)
  exact ⟨⟨m, hm₁, pullback.hom_ext (by
    rw [Category.assoc, pullback.lift_fst]
    exact hm₂ true) (by
    rw [Category.assoc, pullback.lift_snd]
    exact hm₂ false)⟩⟩

/-- An edge of Cat∞ given by a categorical equivalence is an equivalence. -/
theorem isEquivalence_edgeMk_catInfty {X Y : CatInftyΔ.{w}} (f : X ⟶ Y)
    (hf : IsCategoricalEquivalence (toQCat.map f)) : (edgeMk f).IsEquivalence := by
  let P : ObjectProperty QCat.{w} := ⊤
  let W : FunctorProperty.{w} := ⊤
  let f' : objMk P W (toQCat.obj X) trivial ⟶ objMk P W (toQCat.obj Y) trivial :=
    homMk P W trivial trivial (toQCat.map f) trivial
  have h : (edgeMk f').IsEquivalence :=
    (congrArg Edge.IsEquivalence ((Equiv.symm_apply_eq _).2
      (edgeEquiv_edgeMk P W _ _ f').symm)).mp
      (CatInftyΔ.isEquivalence_edgeEquiv_symm P W (X := toQCat.obj X) (Y := toQCat.obj Y)
        trivial trivial hf trivial fun _ _ ↦ trivial)
  refine (Edge.isEquivalence_iff_of_edge_eq ((congrArg Edge.edge
    (edgeMk_map_simplicialNerveMap _ f')).trans ((Edge.ofEq_edge _ _ _).trans ?_))).1
      (h.map (CatInftyΔ.ι P W))
  exact congrArg (fun g : X ⟶ Y ↦ (edgeMk g).edge) ((Equiv.symm_apply_eq _).2
    (WideSubcategory.eHomEquiv_ι f'.hom))

/-- **Equivalences in Cat∞.** An edge of Cat∞ is an equivalence if its functor is a categorical
equivalence. -/
theorem catInfty.isEquivalence_iff {x y : catInfty.{w} _⦋0⦌} (e : Edge x y) :
    e.IsEquivalence ↔ IsCategoricalEquivalence (catInfty.functor e) := by
  refine ⟨fun h ↦ catInfty.isCategoricalEquivalence_functor h, fun h ↦ ?_⟩
  obtain ⟨X, rfl⟩ := (vertexEquiv _).symm.surjective x
  obtain ⟨Y, rfl⟩ := (vertexEquiv _).symm.surjective y
  obtain ⟨f, rfl⟩ := edgeMk_surjective e
  refine isEquivalence_edgeMk_catInfty f ?_
  exact (congrArg (fun a : Arrow QCat.{w} ↦ IsCategoricalEquivalence a.hom)
    (catInfty.arrow_functor_edgeMk f)).mp h

/-- Every edge of Cat∞ is equivalent to a monomorphism with the same source. -/
private lemma exists_mono_model {A B : CatInftyΔ.{w}} (f : A ⟶ B) :
    ∃ (E : CatInftyΔ.{w}) (i : A ⟶ E) (r : E ⟶ B), Mono i.hom.hom ∧ i ≫ r = f ∧
      (edgeMk r).IsEquivalence := by
  let d := factorizationData (monomorphisms SSet.{w}) I.rlp f.hom.hom
  have hd : (monomorphisms SSet.{w}).rlp d.p := by rw [rlp_monomorphisms]; exact d.hp
  have : Quasicategory B.obj.toSSet := B.property
  have : Quasicategory d.Z := by
    have := (rlp_monomorphisms_iff.1 hd).1
    exact quasicategory_of_innerFibration d.p
  refine ⟨ofQCat ⟨d.Z, inferInstance⟩, ObjectProperty.homMk (InducedCategory.homMk d.i),
    ObjectProperty.homMk (InducedCategory.homMk d.p), d.hi,
    ObjectProperty.hom_ext _ (InducedCategory.hom_ext d.fac),
    isEquivalence_edgeMk_catInfty _ (.of_rlp_monomorphisms hd)⟩

/-- **Pushouts of quasicategories.** The quasicategory of small quasicategories has pushouts. -/
theorem exists_isColimit_catInfty_horn₂₀ (p : (Λ[2, 0] : SSet.{w + 1}) ⟶ catInfty.{w}) :
    ∃ c, coslice.IsColimit p c := by
  let e := Edge.mk' (SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ p))
  let e' := Edge.mk' (SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ p))
  have h : SimplicialObject.δ catInfty.{w} 1 e'.edge =
      SimplicialObject.δ catInfty.{w} 1 e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm]
    exact ((congrArg _ (SSet.yonedaEquiv.symm_apply_apply _)).trans
      (horn₂₀.isPushout.w_assoc p).symm).trans
        (congrArg _ (SSet.yonedaEquiv.symm_apply_apply _).symm)
  have key {A : CatInftyΔ.{w}} {y : catInfty.{w} _⦋0⦌} (e : Edge ((vertexEquiv _).symm A) y) :
      ∃ (E : CatInftyΔ.{w}) (i : A ⟶ E) (b : Edge ((vertexEquiv _).symm E) y), Mono i.hom.hom ∧
        b.IsEquivalence ∧ homMk (edgeMk i) ≫ homMk b = homMk (.id _) ≫ homMk e := by
    obtain ⟨B, rfl⟩ := (vertexEquiv _).symm.surjective y
    obtain ⟨f, rfl⟩ := edgeMk_surjective e
    obtain ⟨E, i, r, hi, rfl, hr⟩ := exists_mono_model f
    refine ⟨E, i, edgeMk r, hi, hr, (homMk_edgeMk_comp _ _).trans ?_⟩
    rw [homMk_id, Category.id_comp]
  obtain ⟨A, hA⟩ := (vertexEquiv _).symm.surjective (SimplicialObject.δ catInfty.{w} 1 e.edge)
  obtain ⟨B, i, b, hi, hb, hi'⟩ := key (e.ofEq hA.symm rfl)
  obtain ⟨D, j, d, hj, hd, hj'⟩ := key (e'.ofEq (h.trans hA.symm) rfl)
  let q : (Λ[2, 0] : SSet.{w + 1}) ⟶ catInfty.{w} :=
    horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm (edgeMk i).edge)
      (SSet.yonedaEquiv.symm (edgeMk j).edge) (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq,
          Edge.src_eq])
  have hq₁ : horn₂₀.ι₀₁ ≫ q = _ := horn₂₀.isPushout.inl_desc _ _ _
  have hq₂ : horn₂₀.ι₀₂ ≫ q = _ := horn₂₀.isPushout.inr_desc _ _ _
  exact (coslice.exists_isColimit_iff_of_horn₂₀ (p := q) (q := p) hq₁ hq₂
    (f' := e.ofEq hA.symm rfl) (g' := e'.ofEq (h.trans hA.symm) rfl)
    (SSet.yonedaEquiv.symm_apply_apply _).symm (SSet.yonedaEquiv.symm_apply_apply _).symm
    (Edge.isEquivalence_id _) hb hd hi' hj').1 (exists_isColimit_of_mono i j hi hj hq₁ hq₂)

/-- **Small colimits of quasicategories.** The quasicategory of small quasicategories has small
colimits. -/
theorem hasColimitsOfSize_catInfty : HasColimitsOfSize.{w, w + 1} catInfty.{w} :=
  hasColimitsOfSize_of_pushouts_and_coproducts.{w, w + 1} exists_isColimit_catInfty_horn₂₀
    fun _ _ ↦ exists_isColimit_catInfty_sigma

end SSet
