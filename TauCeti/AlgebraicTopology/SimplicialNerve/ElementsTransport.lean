/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.CollageSimplex
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Strict transport of the elements of a simplicial copresheaf

Let `M` be a simplicial copresheaf on `C`, let `T : L ⥤ C` be an ordinary functor, and let
`s : T ⟶ X` be a cocone on `T`. A simplex of the elements of `M` over the nerve of `L` consists of
compatible families of maps to the `M (T l)`, and composing them with the maps `M (T l) ⟶ M X` given
by the cocone defines a map to the model `SSet.fiberModel.obj (M X)` for the fibre over `X`. This
construction is strictly natural in `L` and in the cocone.

## Main definitions

* `CategoryTheory.nerveToSimplicialNerve T`: the map from the nerve of `L` to the simplicial nerve
  of `C` given by an ordinary functor `T`.
* `CategoryTheory.SimplicialCopresheaf.elementsFunctor e`: the simplicial functor to the collage
  given by a simplex `e` of the elements of `M`.
* `CategoryTheory.SimplicialCopresheaf.transport`: the map above.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.2.
-/

public section

open CategoryTheory EnrichedCategory Simplicial Opposite Limits

universe v u

namespace CategoryTheory

open SSet SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The functor from the vertices of a simplex, in a larger universe, to the category `Fin`. -/
@[expose]
def verticesDown (n : ℕ) : ULift.{v} (Fin (n + 1)) ⥤ Fin (n + 1) :=
  Monotone.functor (f := ULift.down) fun _ _ h ↦ h

/-- The map from the nerve of `L` to the simplicial nerve of `C` given by a functor `L ⥤ C`. -/
@[expose]
def nerveToSimplicialNerve {L : Type (max u v)} [SmallCategory L] (T : L ⥤ C) :
    nerve L ⟶ SimplicialNerve C where
  app n := ↾fun σ ↦ SimplicialThickening.ofFunctor (verticesDown.{v} n.unop.len ⋙ σ ⋙ T)
  naturality _ _ _ := by
    ext σ
    refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun _ _ ↦ ?_
    ext k p
    rfl

namespace SimplicialCopresheaf

variable {M : SimplicialCopresheaf C}

section elementsHom

variable {n m : ℕ}

/-- The simplex of the simplicial nerve of the collage given by a simplex of the elements. -/
noncomputable def elementsHom (f : Δ[n] ⟶ M.elements) : Δ[n + 1] ⟶ SimplicialNerve (Collage M) :=
  (join.coneIso n).inv ≫ (coslice.homEquiv (f ≫ M.elementsι)).val

private lemma const_zero_comp_elementsHom (f : Δ[n] ⟶ M.elements) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ elementsHom f = M.coneMap := by
  rw [elementsHom, join.const_zero_comp_coneIso_inv_assoc]
  exact (coslice.homEquiv (f ≫ M.elementsι)).property

private lemma δ_zero_comp_elementsHom (f : Δ[n] ⟶ M.elements) :
    stdSimplex.δ 0 ≫ elementsHom f = (f ≫ M.elementsπ) ≫ simplicialNerveMap M.collageι := by
  rw [elementsHom, join.δ_zero_comp_coneIso_inv_assoc, Category.assoc, ← M.isPullback_elements.w,
    ← Category.assoc, coslice.comp_π]

private lemma vertexJoin_map_comp_elementsHom (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : Δ[n] ⟶ M.elements) :
    SSet.stdSimplex.map (SimplexCategory.vertexJoin.map θ) ≫ elementsHom f =
      elementsHom (SSet.stdSimplex.map θ ≫ f) := by
  refine (join.vertexJoin_map_comp_coneIso_inv_assoc θ _).trans ?_
  rw [elementsHom, Category.assoc, coslice.homEquiv_comp_coe (SSet.stdSimplex.map θ)]
  exact Category.assoc _ _ _

private lemma elementsHom_injective {f g : Δ[n] ⟶ M.elements} (h : elementsHom f = elementsHom g)
    (h' : f ≫ M.elementsπ = g ≫ M.elementsπ) : f = g :=
  elements_hom_ext ((cancel_epi _).1 h) h'

private lemma elementsHom_elementsSimplex (k : Δ[n + 1] ⟶ SimplicialNerve (Collage M))
    (t : Δ[n] ⟶ SimplicialNerve C) (h₀ h₁) : elementsHom (elementsSimplex k t h₀ h₁) = k := by
  rw [elementsHom, homEquiv_elementsSimplex, Iso.inv_hom_id_assoc]

end elementsHom

variable {n m : SimplexCategoryᵒᵖ}

/-- The simplicial functor from the simplicial thickening to the collage given by an element. -/
noncomputable def elementsFunctor (e : M.elements.obj n) : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 2)))) (Collage M) :=
  (SSet.yonedaEquiv (elementsHom (n := n.unop.len) (SSet.yonedaEquiv.symm e)) :
    (SimplicialNerve (Collage M)).obj (op ⦋n.unop.len + 1⦌))

lemma elementsFunctor_eq (e : M.elements.obj n) :
    (elementsFunctor e : (SimplicialNerve (Collage M)).obj (op ⦋n.unop.len + 1⦌)) =
      SSet.yonedaEquiv ((join.coneIso n.unop.len).inv ≫
        (coslice.homEquiv (SSet.yonedaEquiv.symm e ≫ M.elementsι)).val) := (rfl)

lemma elementsFunctor_obj_zero (e : M.elements.obj n) :
    (elementsFunctor e).obj ⟨⟨0⟩⟩ = Collage.conePt M := by
  have h := (SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ 0) _).trans
    (congrArg SSet.yonedaEquiv (const_zero_comp_elementsHom (n := n.unop.len)
      (SSet.yonedaEquiv.symm e)))
  replace h := h.trans ((congrArg SSet.yonedaEquiv M.coneMap_eq).trans (Equiv.apply_symm_apply _ _))
  rw [Equiv.eq_symm_apply, vertexEquiv_apply, map_apply_obj] at h
  exact h

lemma functor_comp_elementsFunctor (e : M.elements.obj n) :
    (SimplicialThickening.functor (succHom n.unop.len)).comp SSet (elementsFunctor e) =
      EnrichedFunctor.comp SSet (M.elementsπ.app n e :) M.collageι := by
  have h := (SSet.yonedaEquiv_naturality (SimplexCategory.δ 0) _).trans
    (congrArg SSet.yonedaEquiv (δ_zero_comp_elementsHom (n := n.unop.len)
      (SSet.yonedaEquiv.symm e)))
  refine h.trans ?_
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  refine (congrArg (fun x ↦ (simplicialNerveMap M.collageι).app n (M.elementsπ.app n x))
    (SSet.yonedaEquiv.apply_symm_apply e)).trans ?_
  exact simplicialNerveMap_app M.collageι n _

lemma elementsFunctor_map (θ : n ⟶ m) (e : M.elements.obj n) :
    elementsFunctor (M.elements.map θ e) = (SimplicialThickening.functor
      (SimplexCategory.vertexJoin.map θ.unop).toOrderHom.uliftMap).comp SSet
        (elementsFunctor e) := by
  have h := (SSet.yonedaEquiv_naturality (SimplexCategory.vertexJoin.map θ.unop) _).trans
    (congrArg SSet.yonedaEquiv (vertexJoin_map_comp_elementsHom (n := n.unop.len)
      (m := m.unop.len) θ.unop (SSet.yonedaEquiv.symm e)))
  refine .trans (congrArg (fun f ↦ SSet.yonedaEquiv (elementsHom (n := m.unop.len) f)) ?_) h.symm
  exact (SSet.yonedaEquiv_symm_naturality_left θ.unop e).symm

lemma elements_ext {e e' : M.elements.obj n} (h : elementsFunctor e = elementsFunctor e')
    (h' : M.elementsπ.app n e = M.elementsπ.app n e') : e = e' := by
  refine SSet.yonedaEquiv.symm.injective (elementsHom_injective (n := n.unop.len)
    (SSet.yonedaEquiv.injective h) ?_)
  exact (SSet.yonedaEquiv_symm_comp e _).trans
    ((congrArg SSet.yonedaEquiv.symm h').trans (SSet.yonedaEquiv_symm_comp e' _).symm)

lemma exists_elementsFunctor_eq (H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 2)))) (Collage M))
    (t : (SimplicialNerve C).obj n) (h₀ : H.obj ⟨⟨0⟩⟩ = Collage.conePt M)
    (h : (SimplicialThickening.functor (succHom n.unop.len)).comp SSet H =
      EnrichedFunctor.comp SSet t M.collageι) :
    ∃ e : M.elements.obj n, elementsFunctor e = H ∧ M.elementsπ.app n e = t := by
  let k : (SimplicialNerve (Collage M)) _⦋n.unop.len + 1⦌ := H
  let t' : (SimplicialNerve C) _⦋n.unop.len⦌ := t
  let f := elementsSimplex (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm t') (by
      refine (SSet.yonedaEquiv_symm_naturality_left _ k).trans
        (.trans (congrArg SSet.yonedaEquiv.symm ?_) M.coneMap_eq.symm)
      rw [Equiv.eq_symm_apply, vertexEquiv_apply, map_apply_obj]
      exact h₀) (by
      refine (stdSimplex.δ_comp_yonedaEquiv_symm k 0).trans
        ((congrArg SSet.yonedaEquiv.symm ?_).trans (SSet.yonedaEquiv_symm_comp t' _).symm)
      exact h.trans (simplicialNerveMap_app M.collageι n t).symm)
  refine ⟨SSet.yonedaEquiv f, ?_, ?_⟩
  · refine (congrArg (fun g ↦ SSet.yonedaEquiv (elementsHom (n := n.unop.len) g))
      (SSet.yonedaEquiv.symm_apply_apply f)).trans ?_
    rw [elementsHom_elementsSimplex]
    exact SSet.yonedaEquiv.apply_symm_apply k
  · refine (SSet.yonedaEquiv_comp f _).symm.trans ?_
    rw [elementsSimplex_π]
    exact SSet.yonedaEquiv.apply_symm_apply t'

/-- The simplicial functor to the collage given by the image of an element. -/
lemma elementsFunctor_elementsMap {N : SimplicialCopresheaf C} (φ : Hom M N)
    (e : M.elements.obj n) :
    elementsFunctor (φ.elementsMap.app n e) = (elementsFunctor e).comp SSet φ.collageMap := by
  have h : elementsHom (n := n.unop.len) (SSet.yonedaEquiv.symm (φ.elementsMap.app n e)) =
      elementsHom (n := n.unop.len) (SSet.yonedaEquiv.symm e) ≫
        simplicialNerveMap φ.collageMap := by
    rw [elementsHom, elementsHom, Category.assoc, ← homEquiv_comp_elementsMap]
    exact congrArg (fun f ↦ (join.coneIso n.unop.len).inv ≫
      (coslice.homEquiv (f ≫ N.elementsι)).val) (SSet.yonedaEquiv_symm_comp e _).symm
  refine (congrArg SSet.yonedaEquiv h).trans ((SSet.yonedaEquiv_comp _ _).trans ?_)
  exact simplicialNerveMap_app _ _ _

section transport

variable {L : Type (max u v)} [SmallCategory L] {T : L ⥤ C} {X : C}

private lemma elementsFunctor_obj_succ {e : M.elements.obj n} {σ : ComposableArrows L n.unop.len}
    (he : M.elementsπ.app n e = (nerveToSimplicialNerve T).app n σ) (i : Vertices.{v} n) :
    (elementsFunctor e).obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M (T.obj (σ.obj i.down)) :=
  (congrArg (fun F ↦ F.obj ⟨i⟩) (functor_comp_elementsFunctor e)).trans
    (congrArg (fun F : EnrichedFunctor SSet.{v} (SimplicialThickening (Vertices.{v} n)) C ↦
      Collage.incl M (F.obj ⟨i⟩)) he)

/-- The compatible family of maps to `M X` given by a simplex of the elements over a simplex `σ` of
the nerve of `L` and by a cocone `T ⟶ X`. -/
noncomputable def transportFamily (s : T ⟶ (Functor.const L).obj X) (e : M.elements.obj n)
    (σ : ComposableArrows L n.unop.len)
    (he : M.elementsπ.app n e = (nerveToSimplicialNerve T).app n σ) :
    CoherentFamily (M.obj X) n where
  app i := coneValue (elementsFunctor e) rfl rfl (elementsFunctor_obj_zero e)
    (elementsFunctor_obj_succ he i) ≫ M.toFunctor.map (s.app (σ.obj i.down))
  comp i j h := by
    have h₁ := incl_comp_coneValue (elementsFunctor e) (verticesDown.{v} n.unop.len ⋙ σ ⋙ T)
      (elementsFunctor_obj_zero e) (elementsFunctor_obj_succ he)
      ((functor_comp_elementsFunctor e).trans (congrArg (fun F : EnrichedFunctor SSet.{v}
        (SimplicialThickening (Vertices.{v} n)) C ↦ F.comp SSet M.collageι) he)) h
    refine (congrArg (· ≫ M.toFunctor.map (s.app (σ.obj j.down))) h₁).trans
      (congrArg (fun f ↦ (nerveMapOrderHom (TopSet.trunc i j) ≫ coneValue (elementsFunctor e) rfl
        rfl (elementsFunctor_obj_zero e) (elementsFunctor_obj_succ he i)) ≫ f)
        ((M.toFunctor.map_comp _ _).symm.trans (congrArg M.toFunctor.map ?_)))
    exact (s.naturality (σ.map (homOfLE h))).trans (Category.comp_id _)

private lemma coneValue_congr {k : ℕ} (H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (k + 2)))) (Collage M)) {i : ULift.{v} (Fin (k + 1))}
    {a a' b b' : ULift.{v} (Fin (k + 2))} (haa' : a = a') (hbb' : b = b') (ha : a.down = 0)
    (hb : b.down = i.down.succ) {Y : C} (h₀ : H.obj ⟨a⟩ = Collage.conePt M)
    (h₁ : H.obj ⟨b⟩ = Collage.incl M Y) : coneValue H ha hb h₀ h₁ =
      coneValue H (haa' ▸ ha) (hbb' ▸ hb) (haa' ▸ h₀) (hbb' ▸ h₁) := by
  subst haa' hbb'
  rfl

lemma coneValue_restrict {k l : ℕ} {H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (k + 2)))) (Collage M)} {H' : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (l + 2)))) (Collage M)}
    (f : ULift.{v} (Fin (l + 2)) →o ULift.{v} (Fin (k + 2)))
    (g : ULift.{v} (Fin (l + 1)) →o ULift.{v} (Fin (k + 1)))
    (hH : H' = (SimplicialThickening.functor f).comp SSet H)
    (hf₀ : f ⟨0⟩ = ⟨0⟩) (hf : ∀ i, f ⟨i.down.succ⟩ = ⟨(g i).down.succ⟩)
    (i : ULift.{v} (Fin (l + 1))) {Y : C} (h₀' : H'.obj ⟨⟨0⟩⟩ = Collage.conePt M)
    (h₁' : H'.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M Y)
    (h₀ : H.obj ⟨⟨0⟩⟩ = Collage.conePt M)
    (h₁ : H.obj ⟨⟨(g i).down.succ⟩⟩ = Collage.incl M Y) :
    coneValue H' rfl rfl h₀' h₁' =
      nerveMapOrderHom (TopSet.map g i) ≫ coneValue H rfl rfl h₀ h₁ := by
  subst hH
  refine (coneValue_comp H f g (congrArg ULift.down hf₀) (fun i ↦ congrArg ULift.down (hf i))
    rfl rfl h₀' h₁').trans (congrArg _ ?_)
  exact coneValue_congr H hf₀ (hf i) _ _ _ _

private lemma transportFamily_restrict (s : T ⟶ (Functor.const L).obj X) (θ : n ⟶ m)
    {e : M.elements.obj n} {e' : M.elements.obj m} {σ : ComposableArrows L n.unop.len}
    {σ' : ComposableArrows L m.unop.len}
    (he : M.elementsπ.app n e = (nerveToSimplicialNerve T).app n σ)
    (he' : M.elementsπ.app m e' = (nerveToSimplicialNerve T).app m σ')
    (h : e' = M.elements.map θ e) (h' : σ' = (nerve L).map θ σ) :
    transportFamily s e' σ' he' = (transportFamily s e σ he).restrict θ := by
  subst h h'
  ext1
  funext i
  have h₀ := coneValue_restrict _ θ.unop.toOrderHom.uliftMap (elementsFunctor_map θ e)
    (ULift.ext (SimplexCategory.vertexJoin_map_zero θ.unop))
    (fun i ↦ ULift.ext (SimplexCategory.vertexJoin_map_succ θ.unop i.down)) i
    (elementsFunctor_obj_zero _) (elementsFunctor_obj_succ he' i) (elementsFunctor_obj_zero e)
    (elementsFunctor_obj_succ he _)
  exact congrArg (· ≫ M.toFunctor.map (s.app (σ.obj (θ.unop.toOrderHom i.down)))) h₀

/-- The map to the model for the fibre over `X` given by a map to the elements of `M` over the nerve
of `L` and by a cocone `T ⟶ X` on `L`. -/
noncomputable def transport {P : SSet.{max u v}} (a : P ⟶ M.elements) (b : P ⟶ nerve L)
    (w : a ≫ M.elementsπ = b ≫ nerveToSimplicialNerve T) (s : T ⟶ (Functor.const L).obj X) :
    P ⟶ fiberModel.{u, v}.obj (M.obj X) where
  app n := ↾fun y ↦ ⟨transportFamily s (a.app n y) (b.app n y)
    (ConcreteCategory.congr_hom (NatTrans.congr_app w n) y)⟩
  naturality n m θ := by
    ext y : 3
    have h (n) (y : P.obj n) := ConcreteCategory.congr_hom (NatTrans.congr_app w n) y
    exact ULift.ext (transportFamily_restrict s θ (h n y) (h m (P.map θ y))
      (NatTrans.naturality_apply a θ y) (NatTrans.naturality_apply b θ y))

variable {P : SSet.{max u v}} (a : P ⟶ M.elements) (b : P ⟶ nerve L)
  (w : a ≫ M.elementsπ = b ≫ nerveToSimplicialNerve T) (s : T ⟶ (Functor.const L).obj X)

/-- The construction is natural in the simplicial set over the nerve. -/
lemma comp_transport {Q : SSet.{max u v}} (g : Q ⟶ P) :
    g ≫ transport a b w s =
      transport (g ≫ a) (g ≫ b) (by rw [Category.assoc, w, Category.assoc]) s := by
  rfl

/-- The construction is natural in the category `L`. -/
lemma transport_whiskerLeft {L' : Type (max u v)} [SmallCategory L'] (G : L ⥤ L') {T' : L' ⥤ C}
    (w : a ≫ M.elementsπ = b ≫ nerveToSimplicialNerve (G ⋙ T'))
    (s : T' ⟶ (Functor.const L').obj X) :
    transport a b w (Functor.whiskerLeft G s) = transport a (b ≫ nerveMap G) (T := T') w s := by
  rfl

/-- The construction is natural in the cone point. -/
lemma transport_postcomp {Y : C} (f : X ⟶ Y) :
    transport a b w (s ≫ (Functor.const L).map f) =
      transport a b w s ≫ fiberModel.{u, v}.map (M.toFunctor.map f) := by
  ext n y : 4
  refine ULift.ext (CoherentFamily.ext (funext fun i ↦ ?_))
  exact (congrArg _ (M.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _).symm

/-- The constant simplex of the nerve of `L` at an object `l`. -/
private abbrev constSimplex {A : Type*} [Category* A] (l : A) (n : SimplexCategoryᵒᵖ) :
    ComposableArrows A n.unop.len :=
  (Functor.const _).obj l

private lemma nerveToSimplicialNerve_app_constSimplex (l : L) (n : SimplexCategoryᵒᵖ) :
    (nerveToSimplicialNerve T).app n (constSimplex l n) =
      SimplicialThickening.ofFunctor ((Functor.const (Vertices.{v} n)).obj (T.obj l)) :=
  congrArg SimplicialThickening.ofFunctor
    (Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ (T.map_id l).trans
      ((Category.id_comp _).trans (Category.id_comp _)).symm)

private lemma transportFamily_injective (l : L) [IsIso (s.app l)] {e e' : M.elements.obj n}
    (he : M.elementsπ.app n e = (nerveToSimplicialNerve T).app n (constSimplex l n))
    (he' : M.elementsπ.app n e' = (nerveToSimplicialNerve T).app n (constSimplex l n))
    (h : transportFamily s e _ he = transportFamily s e' _ he') : e = e' := by
  refine elements_ext (eq_of_coneValue_eq (X := fun _ ↦ T.obj l) (elementsFunctor_obj_zero e)
    (elementsFunctor_obj_zero e') (elementsFunctor_obj_succ he) (elementsFunctor_obj_succ he')
    ?_ fun i ↦ ?_) (he.trans he'.symm)
  · exact (functor_comp_elementsFunctor e).trans ((congrArg (fun F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (Vertices.{v} n)) C ↦ F.comp SSet M.collageι) (he.trans he'.symm)).trans
        (functor_comp_elementsFunctor e').symm)
  · exact (cancel_mono (M.toFunctor.map (s.app l))).1 (congrFun (congrArg CoherentFamily.app h) i)

private lemma exists_transportFamily_eq (l : L) [IsIso (s.app l)]
    (z : CoherentFamily (M.obj X) n) : ∃ (e : M.elements.obj n)
      (he : M.elementsπ.app n e = (nerveToSimplicialNerve T).app n (constSimplex l n)),
      transportFamily s e _ he = z := by
  let φ : T.obj l ≅ X := asIso (s.app l)
  obtain ⟨H, h₀, h, hH, hz⟩ := exists_coneValue_eq (z.postcomp (M.toFunctor.map φ.inv))
  obtain ⟨e, rfl, he⟩ := exists_elementsFunctor_eq H _ h₀ hH
  refine ⟨e, he.trans (nerveToSimplicialNerve_app_constSimplex l n).symm,
    CoherentFamily.ext (funext fun i ↦ ?_)⟩
  refine (congrArg (· ≫ M.toFunctor.map φ.hom) (hz i)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ ((M.toFunctor.map_comp _ _).symm.trans
    ((congrArg M.toFunctor.map φ.inv_hom_id).trans (M.toFunctor.map_id X)))).trans
      (Category.comp_id _))

include s in
/-- **The fibres of the elements are given by the model.** If the simplicial set `P` is the fibre
of the elements of `M` over an object `X = T l`, then its map to the model is an isomorphism. -/
theorem isIso_transport (l : L) (hb : ∀ n y, b.app n y = ((Functor.const _).obj l :
    ComposableArrows L n.unop.len)) [IsIso (s.app l)]
    (hP : ∀ n (e : M.elements.obj n), M.elementsπ.app n e = (nerveToSimplicialNerve T).app n
      ((Functor.const _).obj l : ComposableArrows L n.unop.len) → ∃! y, a.app n y = e) :
    IsIso (transport a b w s) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  have hy₀ (y : P.obj n) := ConcreteCategory.congr_hom (NatTrans.congr_app w n) y
  have hy (y : P.obj n) : M.elementsπ.app n (a.app n y) =
      (nerveToSimplicialNerve T).app n (constSimplex l n) :=
    (hy₀ y).trans (congrArg ((nerveToSimplicialNerve T).app n) (hb n y))
  have key (y : P.obj n) (σ : ComposableArrows L n.unop.len) (hσ : σ = constSimplex l n) (h) :
      transportFamily s (a.app n y) σ h = transportFamily s (a.app n y) _ (hy y) := by
    subst hσ
    rfl
  constructor
  · intro y y' h
    exact (hP n _ (hy y')).unique (transportFamily_injective s l (hy y) (hy y')
      ((key y _ (hb n y) (hy₀ y)).symm.trans
        ((congrArg (fun z : ULift.{u} (CoherentFamily (M.obj X) n) ↦ z.down) h).trans
          (key y' _ (hb n y') (hy₀ y'))))) rfl
  · intro z
    let z' : ULift.{u} (CoherentFamily (M.obj X) n) := z
    obtain ⟨e, he, hz⟩ := exists_transportFamily_eq s l z'.down
    obtain ⟨y, rfl, -⟩ := hP n e he
    exact ⟨y, ULift.ext ((key y _ (hb n y) (hy₀ y)).trans hz)⟩

end transport

end SimplicialCopresheaf

end CategoryTheory
