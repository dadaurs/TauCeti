/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CorepresentableDiagram
public import TauCeti.AlgebraicTopology.SimplicialNerve.CographSimplex

/-!
# Natural transformations to the simplicial nerve given by sections of coherent points

Let `Θ` be a contravariant diagram, indexed by a category `L`, of simplicial copresheaves on a
simplicial category `D`. Let `E : I ⥤ L` be a functor and let `s : N(I) ⟶ N(D)` be a homotopy
coherent diagram. For `l` in `L` consider the category `l / E` of arrows `l ⟶ E i`. A system of
coherent points of `Θ(l)` along the restriction of `s` to `l / E`, natural in `l`, gives a natural
transformation from `E` to `s` in the simplicial nerve of the cograph of `Θ`, whose component at `i`
is the point at the identity of `E i`.

## Main definitions

* `CategoryTheory.CopresheafDiagram.ConeSection`: a natural system of coherent points.
* `CategoryTheory.CopresheafDiagram.ConeSection.element`: its elements at the identities.

## Main results

* `CategoryTheory.CopresheafDiagram.ConeSection.exists_homotopy`: the natural transformation.

## References

* J. Lurie, *Higher Topos Theory*, §4.2.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SimplicialNerve SSet SimplicialCopresheaf

universe v u

namespace CategoryTheory.CopresheafDiagram

variable {L : Type u} [Category.{v} L] {D : Type u} [Category.{v} D] [SimplicialCategory D]
  {I : Type (max u v)} [SmallCategory I]

/-- Coherent points of the copresheaves `Θ(l)` along the restriction of `s` to the category of
arrows `l ⟶ E i`, natural in `l`. -/
structure ConeSection (Θ : CopresheafDiagram L D) (E : I ⥤ L) (s : nerve I ⟶ SimplicialNerve D) where
  /-- The coherent points. -/
  app (l : L) : nerve (StructuredArrow l E) ⟶ points (Θ.obj l)
  app_π (l : L) : app l ≫ pointsπ _ = nerveMap (StructuredArrow.proj l E) ≫ s
  naturality {l l' : L} (f : l ⟶ l') :
    nerveMap (StructuredArrow.map f) ≫ app l = app l' ≫ (Θ.map f).pointsMap

namespace ConeSection

variable {Θ : CopresheafDiagram L D} {E : I ⥤ L} {s : nerve I ⟶ SimplicialNerve D}
  (t : ConeSection Θ E s)

/-- The element of `Θ(E i)` at the object of `s` at `i` given by the identity of `E i`. -/
@[expose]
def element (i : I) : ((Θ.obj (E.obj i)).obj (((t.app (E.obj i)).app (op ⦋0⦌)
    (nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj i))))).1.obj ⟨⟨0⟩⟩)) _⦋0⦌ :=
  (((t.app (E.obj i)).app (op ⦋0⦌)
    (nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj i))))).2.app ⟨0⟩).app _
      (nerveEquiv.symm ⟨{⟨0⟩}, rfl, fun _ hk ↦ hk.le⟩)

section Chain

variable {J J' : Type} [Category.{0} J] [Category.{0} J']

/-- A diagram of arrows from `l`. -/
@[expose, simps]
def chain {l : L} (σ : J ⥤ I) (f : ∀ j, l ⟶ E.obj (σ.obj j))
    (hf : ∀ ⦃j j'⦄ (a : j ⟶ j'), f j ≫ E.map (σ.map a) = f j') : J ⥤ StructuredArrow l E where
  obj j := StructuredArrow.mk (f j)
  map a := StructuredArrow.homMk (σ.map a) (hf a)

lemma chain_congr {l : L} {σ : J ⥤ I} {f f' : ∀ j, l ⟶ E.obj (σ.obj j)}
    {hf : ∀ ⦃j j'⦄ (a : j ⟶ j'), f j ≫ E.map (σ.map a) = f j'}
    {hf' : ∀ ⦃j j'⦄ (a : j ⟶ j'), f' j ≫ E.map (σ.map a) = f' j'} (h : f = f') :
    chain σ f hf = chain σ f' hf' := by
  subst h
  rfl

lemma chain_congr_of_eq {l : L} {σ σ' : J ⥤ I} {f : ∀ j, l ⟶ E.obj (σ.obj j)}
    {f' : ∀ j, l ⟶ E.obj (σ'.obj j)} {hf : ∀ ⦃j j'⦄ (a : j ⟶ j'), f j ≫ E.map (σ.map a) = f j'}
    {hf' : ∀ ⦃j j'⦄ (a : j ⟶ j'), f' j ≫ E.map (σ'.map a) = f' j'} (h : σ = σ')
    (h' : ∀ j, f j ≫ E.map (eqToHom (congrArg (fun σ ↦ σ.obj j) h)) = f' j) :
    chain σ f hf = chain σ' f' hf' := by
  subst h
  refine chain_congr (funext fun j ↦ ?_)
  rw [← h' j, eqToHom_refl, E.map_id, Category.comp_id]

end Chain

section CutData

variable {n : SimplexCategoryᵒᵖ}

/-- The monotone map given by a simplex of `Δ[1]`. -/
private def cutHom {n : SimplexCategoryᵒᵖ} (φ : (Δ[1] : SSet.{v}).obj n) : Fin (n.unop.len + 1) →o Fin 2 :=
  (stdSimplex.objEquiv φ).toOrderHom

/-- The first element after a cut, or the last element. -/
private noncomputable def start {n : ℕ} (φ : Fin (n + 1) →o Fin 2) : Fin (n + 1) :=
  open scoped Classical in
  if h : (Finset.univ.filter fun i ↦ φ i = 1).Nonempty then Finset.min' _ h else Fin.last _

private lemma start_le {n : ℕ} {φ : Fin (n + 1) →o Fin 2} {i : Fin (n + 1)}
    (h : φ i = 1) : start φ ≤ i := by
  classical
  have h' : i ∈ Finset.univ.filter fun i ↦ φ i = 1 := by simpa using h
  rw [start, dite_eq_left ⟨i, h'⟩]
  exact Finset.min'_le _ _ h'

private lemma apply_start {n : ℕ} {φ : Fin (n + 1) →o Fin 2} {i : Fin (n + 1)}
    (h : φ i = 1) : φ (start φ) = 1 := by
  classical
  have h' : (Finset.univ.filter fun i ↦ φ i = 1).Nonempty := ⟨i, by simpa using h⟩
  rw [start, dite_eq_left h']
  simpa using Finset.min'_mem _ h'

private lemma le_start {n : ℕ} {φ : Fin (n + 1) →o Fin 2} {i : Fin (n + 1)}
    (h : φ i ≠ 1) : i ≤ start φ := by
  by_contra hi
  by_cases h' : ∃ j, φ j = 1
  · obtain ⟨j, hj⟩ := h'
    have h₁ := apply_start hj
    have h₂ : φ (start φ) ≤ φ i := φ.monotone (not_le.1 hi).le
    rw [h₁] at h₂
    exact h (le_antisymm (Fin.le_last _) h₂)
  · classical
    rw [start, dite_eq_right (by rintro ⟨j, hj⟩; exact h' ⟨j, by simpa using hj⟩)] at hi
    exact hi (Fin.le_last _)

/-- The map that sends the elements before `c` to `c`. -/
private def pushTo (c : Fin (n.unop.len + 1)) : n.unop ⟶ n.unop :=
  SimplexCategory.Hom.mk ⟨fun j ↦ max c j, fun _ _ h ↦ max_le_max_left c h⟩

private lemma eqToHom_eq_map {I : Type*} [Category* I] {n : ℕ} (σ : ComposableArrows I n)
    {i j : Fin (n + 1)}
    (h : i = j) : eqToHom (congrArg σ.obj h) = σ.map (homOfLE h.le) := by
  subst h
  exact (σ.map_id i).symm

private lemma map_comp_map (E : I ⥤ L) {n : ℕ} (σ : ComposableArrows I n) {i j k : Fin (n + 1)}
    (f : i ⟶ j) (g : j ⟶ k) (h : i ⟶ k) :
    E.map (σ.map f) ≫ E.map (σ.map g) = E.map (σ.map h) := by
  rw [← E.map_comp, ← σ.map_comp, Subsingleton.elim (f ≫ g) h]

/-- The simplex of arrows from `E i` given by a simplex of `I`, for a vertex `i ≤ c`. -/
private def arrows (σ : ComposableArrows I n.unop.len) (c i : Fin (n.unop.len + 1)) (h : i ≤ c) :
    (nerve (StructuredArrow (E.obj (σ.obj i)) E)).obj n :=
  chain ((show Fin (n.unop.len + 1) ⥤ I from (nerve I).map (pushTo c).op σ))
    (fun j ↦ E.map (σ.map (homOfLE (h.trans (le_max_left c j))))) fun _ _ _ ↦
      map_comp_map E σ _ _ _

/-- The coherent point given by a simplex of `points`. -/
private def pointOf {M : SimplicialCopresheaf D} (p : (points M).obj n) (F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) D) (h : (pointsπ M).app n p = F) :
    CoherentPoint M F :=
  h ▸ p.2

private lemma mk_pointOf {M : SimplicialCopresheaf D} (p : (points M).obj n)
    (F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) D) (h : (pointsπ M).app n p = F) :
    (⟨F, pointOf p F h⟩ : Σ F, CoherentPoint M F) = p := by
  subst h
  rfl

variable (σ : (nerve I).obj n) (φ : Fin (n.unop.len + 1) →o Fin 2)

private lemma app_arrows_π (c i : Fin (n.unop.len + 1)) (h : i ≤ c) :
    (pointsπ _).app n ((t.app _).app n (arrows (E := E) σ c i h)) =
      s.app n ((nerve I).map (pushTo c).op σ) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (t.app_π _) n) _

/-- The cut with coherent points given by a simplex of the cylinder. -/
private noncomputable def cutData : CutData Θ n.unop.len where
  cut i := decide (φ i.down = 1)
  cut_mono i j h hi := by
    rw [decide_eq_true_eq] at hi ⊢
    have h' : φ i.down ≤ φ j.down := φ.monotone h
    rw [hi] at h'
    exact le_antisymm (Fin.le_last _) h'
  left := verticesDown.{v} n.unop.len ⋙ (show ComposableArrows I n.unop.len from σ) ⋙ E
  right := s.app n ((nerve I).map (pushTo (start φ)).op σ)
  point i hi := pointOf _ _ (t.app_arrows_π σ (start φ) i.down (le_start (of_decide_eq_false hi)))
  point_map i j h hi hj := by
    let σ' : ComposableArrows I n.unop.len := σ
    have hi' := le_start (of_decide_eq_false hi)
    have hj' := le_start (of_decide_eq_false hj)
    refine eq_of_heq (Sigma.mk.inj (?_ : (⟨_, (pointOf _ _ (t.app_arrows_π σ (start φ) j.down
      hj')).postcomp _⟩ : Σ F, CoherentPoint _ F) = ⟨_, pointOf _ _ (t.app_arrows_π σ (start φ)
        i.down hi')⟩)).2
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (t.naturality (E.map (σ'.map (homOfLE (leOfHom h : i ≤ j))))) n)
        (arrows (E := E) σ (start φ) j.down hj')
    refine (congrArg ((Θ.map _).pointsMap.app n) (mk_pointOf _ _ (t.app_arrows_π σ (start φ) j.down
      hj'))).trans (h₁.symm.trans (.trans (congrArg ((t.app _).app n) ?_) (mk_pointOf _ _ _).symm))
    exact chain_congr (J := Fin (n.unop.len + 1))
      (σ := (show Fin (n.unop.len + 1) ⥤ I from (nerve I).map (pushTo (start φ)).op σ)) (hf := fun _ _ _ ↦
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (map_comp_map E σ' _ _ _)))
        (hf' := fun _ _ _ ↦ map_comp_map E σ' _ _ _) (funext fun k ↦ map_comp_map E σ' _ _ _)

private lemma functor_cutData_map {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (t.cutData ((nerve I).map θ σ) (φ.comp θ.unop.toOrderHom)).functor =
      (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet
        (t.cutData σ φ).functor := by
  by_cases h : ∃ j, φ (θ.unop.toOrderHom j) = 1
  · obtain ⟨j₀, hj₀⟩ := h
    let c := start φ
    let c' := start (φ.comp θ.unop.toOrderHom)
    have hc : c ≤ θ.unop.toOrderHom c' :=
      start_le (apply_start (φ := φ.comp θ.unop.toOrderHom) hj₀)
    let ψ : m.unop ⟶ n.unop := pushTo c' ≫ θ.unop
    have hψ : ψ ≫ pushTo c = ψ := by
      ext j : 3
      exact max_eq_right (hc.trans (θ.unop.toOrderHom.monotone (le_max_left c' j)))
    have hψ' (j : ULift.{v} (Fin (m.unop.len + 1)))
        (hj : (t.cutData σ φ).cut (θ.unop.toOrderHom.uliftMap j) = true) :
        ψ.toOrderHom.uliftMap j = θ.unop.toOrderHom.uliftMap j :=
      congrArg (fun k ↦ ULift.up (θ.unop.toOrderHom k))
        (max_eq_right (start_le (φ := φ.comp θ.unop.toOrderHom) (of_decide_eq_true hj)))
    have hσ : (nerve I).map (pushTo c').op ((nerve I).map θ σ) =
        (nerve I).map ψ.op ((nerve I).map (pushTo c).op σ) := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, hψ]
      rfl
    refine .trans ?_ ((t.cutData σ φ).functor_restrict hψ')
    refine congrArg CutData.functor (CutData.mk_eq ?_ fun i hi ↦ ?_)
    · exact (congrArg (s.app m) hσ).trans (NatTrans.naturality_apply s ψ.op _)
    · have hi' : i.down ≤ c' := le_start (of_decide_eq_false hi)
      have hi'' : θ.unop.toOrderHom i.down ≤ c := le_start (of_decide_eq_false hi)
      refine (mk_pointOf _ _ (t.app_arrows_π ((nerve I).map θ σ) c' i.down hi')).trans ?_
      refine .trans ?_ (congrArg ((points _).map ψ.op) (mk_pointOf _ _ (t.app_arrows_π σ c
        (θ.unop.toOrderHom i.down) hi''))).symm
      refine .trans (congrArg ((t.app _).app m) ?_)
        (NatTrans.naturality_apply (t.app _) ψ.op _)
      let σ' : ComposableArrows I n.unop.len := σ
      refine chain_congr_of_eq (J := Fin (m.unop.len + 1)) (hf' := fun _ _ _ ↦
        map_comp_map E σ' _ _ _) hσ fun j ↦ ?_
      have h₁ := congrArg (fun f ↦ f.toOrderHom j) hψ
      refine (congrArg (fun f ↦ E.map (σ'.map _) ≫ E.map f) (eqToHom_eq_map σ' h₁.symm)).trans ?_
      exact map_comp_map E σ' _ _ _
  · have h' (j : ULift.{v} (Fin (m.unop.len + 1))) :
        (t.cutData σ φ).cut (θ.unop.toOrderHom.uliftMap j) = false :=
      decide_eq_false fun hj ↦ h ⟨j.down, hj⟩
    refine .trans ?_ ((t.cutData σ φ).functor_restrict
      (ψ := θ.unop.toOrderHom.uliftMap) fun _ _ ↦ rfl)
    rw [CutData.functor_of_cut_eq_false _ h', CutData.functor_of_cut_eq_false _ h']
    rfl

private lemma functor_cutData_of_eq_one (h : ∀ i, φ i = 1) :
    (t.cutData σ φ).functor = (simplicialNerveMap (Cograph.inr Θ)).app n (s.app n σ) := by
  have h₀ : start φ = 0 := Fin.le_zero_iff.1 (start_le (h 0))
  have h₁ : pushTo (start φ) = 𝟙 n.unop := by
    rw [h₀]
    ext j : 3
    exact max_eq_right (Fin.zero_le j)
  have h₂ : (nerve I).map (pushTo (start φ)).op σ = σ := by
    rw [h₁]
    exact (nerve I).map_id_apply n σ
  have h₃ : (t.cutData σ φ).right = s.app n σ := congrArg (s.app n) h₂
  rw [CutData.functor_of_cut_eq_true _ fun i ↦ decide_eq_true (h i.down), simplicialNerveMap_app,
    h₃]

/-- The homotopy on the cylinder. -/
private noncomputable def cylinderMap : nerve I ⊗ Δ[1] ⟶ SimplicialNerve (Cograph Θ) where
  app _ := ↾fun x ↦ (t.cutData x.1 (cutHom x.2)).functor
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x ↦
    t.functor_cutData_map x.1 (cutHom x.2) θ

private noncomputable def homotopy : Homotopy (nerveToSimplicialNerve (E ⋙ Cograph.inl Θ))
    (s ≫ simplicialNerveMap (Cograph.inr Θ)) where
  h := t.cylinderMap
  h₀ := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    (t.cutData σ _).functor_of_cut_eq_false fun _ ↦ rfl)
  h₁ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    t.functor_cutData_of_eq_one σ _ fun _ ↦ rfl)
  rel := by
    ext n ⟨⟨_, h⟩, _⟩
    exact h.elim

/-- The functor from `{0, 1}` to the cograph given by a coherent point. -/
private def arrowFunctor {l : L} (q : (points (Θ.obj l)) _⦋1⦌) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) (Cograph Θ) :=
  SimplicialThickening.ofFunctor (Monotone.functor (f := (ULift.down : ULift.{v} (Fin 2) → _))
    (fun _ _ h ↦ h) ⋙ ComposableArrows.mk₁ (Cograph.homOfElement ((q.2.app ⟨1⟩).app (op ⦋0⦌)
      (nerveEquiv.symm ⟨{⟨1⟩}, rfl, fun _ hk ↦ hk.le⟩))))

private lemma arrowFunctor_pointOf {l : L} (q : (points (Θ.obj l)) _⦋1⦌)
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) D)
    (h : (pointsπ _).app _ q = F) :
    SimplicialThickening.ofFunctor (Monotone.functor (f := (ULift.down : ULift.{v} (Fin 2) → _))
      (fun _ _ h ↦ h) ⋙ ComposableArrows.mk₁ (Cograph.homOfElement
        (((pointOf (n := op ⦋1⦌) q F h).app ⟨1⟩).app (op ⦋0⦌)
          (nerveEquiv.symm ⟨{⟨1⟩}, rfl, fun _ hk ↦ hk.le⟩)))) = arrowFunctor q := by
  subst h
  rfl

private lemma component_homotopy_edge (i : I) :
    (t.homotopy.component (nerveEquiv.symm i)).edge = (Cograph.elementEdge (t.element i)).edge := by
  let c : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋1⦌ := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  let x : (nerve I) _⦋0⦌ := nerveEquiv.symm i
  let x' : (nerve (StructuredArrow (E.obj i) E)) _⦋0⦌ :=
    nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj i)))
  let p := (t.app (E.obj i)).app (op ⦋0⦌) x'
  let φ : Fin 2 →o Fin 2 := OrderHom.id
  have h₀ : (t.cutData ((nerve I).map c x) φ).cut ⟨0⟩ = false := rfl
  have hc (h) : arrows (E := E) ((nerve I).map c x) (start φ) 0 h = (nerve _).map c x' :=
    chain_congr (J := Fin 2)
      (σ := (show Fin 2 ⥤ I from (nerve I).map (pushTo (start φ)).op ((nerve I).map c x)))
      (f := fun j ↦ E.map (Functor.map (show Fin 2 ⥤ I from (nerve I).map c x) (X := 0)
        (Y := max (start φ) j) (homOfLE (h.trans (le_max_left _ j))))) (hf := fun _ _ _ ↦
        (E.map_comp (𝟙 i) (𝟙 i)).symm.trans (congrArg E.map (Category.id_comp (𝟙 i))))
      (hf' := fun _ _ _ ↦ (Category.id_comp _).trans (E.map_id i)) (funext fun _ ↦ E.map_id i)
  refine (Homotopy.component_edge _ _).trans ?_
  refine (CutData.functor_eq_ofFunctor_mk₁ (t.cutData ((nerve I).map c x) φ) h₀ rfl).trans ?_
  refine (arrowFunctor_pointOf _ _ _).trans ?_
  refine (congrArg arrowFunctor ((congrArg ((t.app (E.obj i)).app _) (hc _)).trans
    (NatTrans.naturality_apply (t.app (E.obj i)) c x'))).trans ?_
  refine .trans ?_ (Cograph.elementEdge_edge _).symm
  refine .trans ?_ ((edgeMk_edge _).trans (fromNerve_app_apply _ _ _)).symm
  refine congrArg (fun y ↦ SimplicialThickening.ofFunctor (Monotone.functor
    (f := (ULift.down : ULift.{v} (Fin 2) → _)) (fun _ _ h ↦ h) ⋙ ComposableArrows.mk₁
      (Cograph.homOfElement (l := E.obj i) ((p.2.app ⟨0⟩).app (op ⦋0⦌) y)))) ?_
  refine nerve.ext_of_isThin (C := TopSet (⟨0⟩ : ULift.{v} (Fin 1))) (funext fun t ↦
    Subtype.ext ?_)
  exact Set.image_singleton

/-- **The natural transformation given by a section of coherent points.** Its components are the
elements of the section at the identities. -/
theorem exists_homotopy :
    ∃ U : Homotopy (nerveToSimplicialNerve (E ⋙ Cograph.inl Θ))
      (s ≫ simplicialNerveMap (Cograph.inr Θ)),
      ∀ i, (U.component (nerveEquiv.symm i)).edge = (Cograph.elementEdge (t.element i)).edge :=
  ⟨t.homotopy, t.component_homotopy_edge⟩

end CutData

end ConeSection

end CategoryTheory.CopresheafDiagram
