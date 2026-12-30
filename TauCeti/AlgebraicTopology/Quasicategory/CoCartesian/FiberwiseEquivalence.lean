/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyPostcomposition
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalProduct
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseTrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.BoundaryOne

/-!
# Fibrewise equivalences of coCartesian fibrations

Let `p : V ⟶ S` and `p' : W ⟶ S` be coCartesian fibrations over a quasicategory, and `F` a functor
over `S` which preserves coCartesian edges and is a categorical equivalence on every fibre. Then `F`
is the composite of a section of a trivial fibration and a trivial fibration, both over `S`.
Consequently postcomposition with `F` is a categorical equivalence of the quasicategories of
functors over `S` which send given edges to coCartesian edges.

The intermediate object is the relative path fibration of `F`: a vertex of `V` over `s` together
with an equivalence out of its image in the fibre of `W` over `s`. Such equivalences are the
coCartesian edges over the constant edges of `S`.

## Main results

* `SSet.CoCartesianFunctor.exists_factorization`: the factorization.
* `SSet.CoCartesianFunctor.IsFiberwiseEquivalence.exists_inverse`: fibrewise equivalences are
  invertible.
* `SSet.CoCartesianFunctor.isCategoricalEquivalence_mapMarkedFamily`: postcomposition is a
  categorical equivalence.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 3.1.3.5 and 3.3.1.5.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty

namespace SSet

variable {V W S : SSet.{u}}

namespace relativePath

/-- The edges of `W` which are coCartesian over a constant edge of `S`. -/
private noncomputable abbrev obj (p : W ⟶ S) : SSet.{u} :=
  markedFamily p (snd (Δ[1] : SSet.{u}) S) {yonedaEquiv (𝟙 _)}

/-- The source and the target of an edge. -/
private noncomputable def eval (p : W ⟶ S) (i : Fin 2) : obj p ⟶ W :=
  markedFamily.ι p (snd (Δ[1] : SSet.{u}) S) _ ≫
    ihomFamily.evalAt p _ (stdSimplex.obj₀Equiv.symm i)

private lemma eval_def (p : W ⟶ S) (i : Fin 2) : eval p i =
    markedFamily.ι p _ _ ≫ ihomFamily.evalAt p _ (stdSimplex.obj₀Equiv.symm i) := rfl

private lemma eval_comp (p : W ⟶ S) (i : Fin 2) :
    eval p i ≫ p = markedFamily.ι p _ _ ≫ ihomFamily.π p _ := by
  rw [eval_def, Category.assoc, ihomFamily.evalAt_eq, Category.assoc, ihomFamily.ev_comp,
    CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc,
    Category.id_comp]

private lemma ι₀_braiding (X : SSet.{u}) : (ι₀ : X ⟶ _) ≫ (β_ _ _).hom =
    CartesianMonoidalCategory.lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := rfl

private lemma ι₁_braiding (X : SSet.{u}) : (ι₁ : X ⟶ _) ≫ (β_ _ _).hom =
    CartesianMonoidalCategory.lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := rfl

/-- The tautological homotopy from the source to the target. -/
private noncomputable def homotopy (p : W ⟶ S) : Homotopy (eval p 0) (eval p 1) :=
  .mk' ((β_ _ _).hom ≫ _ ◁ markedFamily.ι p _ _ ≫ ihomFamily.ev p _)
    (by
      rw [eval_def, ihomFamily.comp_evalAt, ← Category.assoc, ι₀_braiding,
        CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp])
    (by
      rw [eval_def, ihomFamily.comp_evalAt, ← Category.assoc, ι₁_braiding,
        CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp])

private lemma homotopy_h (p : W ⟶ S) : (homotopy p).h =
    (β_ _ _).hom ≫ _ ◁ markedFamily.ι p _ _ ≫ ihomFamily.ev p _ := rfl

private lemma homotopy_comp (p : W ⟶ S) : (homotopy p).h ≫ p = fst _ _ ≫ eval p 0 ≫ p := by
  rw [homotopy_h, eval_comp, Category.assoc, Category.assoc, ihomFamily.ev_comp,
    CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  rfl

private lemma isCoCartesian_component (p : W ⟶ S) (x : (obj p) _⦋0⦌) :
    ((homotopy p).component x).IsCoCartesian p := by
  refine (markedFamily.isCoCartesian_of_app (𝟙 (obj p)) x (Edge.mk' (yonedaEquiv (𝟙 _)))
    (Set.mem_singleton _)).of_edge_eq ?_
  rw [Homotopy.component_edge, homotopy_h, Category.id_comp, Edge.map_edge, Edge.mk'_edge,
    ← yonedaEquiv_comp]
  rfl

private lemma hom_ext {p : W ⟶ S} {K : SSet.{u}} {l l' : K ⟶ obj p}
    (h : l ▷ _ ≫ (homotopy p).h = l' ▷ _ ≫ (homotopy p).h) : l = l' := by
  have h₀ : l ≫ eval p 0 = l' ≫ eval p 0 := by
    rw [← (homotopy p).h₀, ← ι₀_comp_assoc, h, ι₀_comp_assoc]
  refine markedFamily.hom_ext ?_ ?_
  · rw [← eval_comp p 0, reassoc_of% h₀]
  · have h' := (β_ _ _).hom ≫= h
    rw [homotopy_h, BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_left_assoc, SymmetricCategory.symmetry_assoc,
      SymmetricCategory.symmetry_assoc] at h'
    simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using h'

/-- Homotopies over `S` with coCartesian components are the maps to the relative path object. -/
private lemma exists_lift {p : W ⟶ S} {K : SSet.{u}} (z : K ⟶ S) (H : K ⊗ Δ[1] ⟶ W)
    (hp : H ≫ p = fst _ _ ≫ z)
    (hc : ∀ x, (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))).IsCoCartesian p) :
    ∃ l : K ⟶ obj p, l ▷ _ ≫ (homotopy p).h = H := by
  have hg : ((β_ _ _).hom ≫ H) ≫ p = _ ◁ z ≫ snd _ _ := by
    rw [Category.assoc, hp, CartesianMonoidalCategory.whiskerLeft_snd]
    rfl
  refine ⟨markedFamily.lift z ((β_ _ _).hom ≫ H) hg ?_, ?_⟩
  · rintro w k k' e he
    refine (hc w).of_edge_eq ?_
    rw [Edge.map_edge, Set.mem_singleton_iff.1 he, ← yonedaEquiv_comp]
    rfl
  · rw [homotopy_h, BraidedCategory.braiding_naturality_left_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, markedFamily.lift_ι,
      ihomFamily.whiskerLeft_lift_ev, SymmetricCategory.symmetry_assoc]

private lemma rlp_eval_zero (p : W ⟶ S) [CoCartesianFibration p] :
    (monomorphisms SSet.{u}).rlp (eval p 0) := by
  intro A K i (hi : Mono i)
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨H, hi, h₀, hp, hc⟩ := CoCartesianFibration.exists_lift_homotopy_extension p i b
    (fst _ _ ≫ b ≫ p) (by simp) (t ▷ _ ≫ (homotopy p).h)
    (by rw [ι₀_comp_assoc, Homotopy.h₀, sq.w])
    (by
      rw [Category.assoc, homotopy_comp, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
        ← sq.w_assoc])
    (fun x ↦ (isCoCartesian_component p (t.app _ x)).of_edge_eq (by
      rw [Homotopy.component_edge, ← Category.assoc, lift_whiskerRight, const_comp]
      rfl))
  obtain ⟨l, hl⟩ := exists_lift _ H hp hc
  refine ⟨⟨⟨l, hom_ext ?_, ?_⟩⟩⟩
  · rw [comp_whiskerRight, Category.assoc, hl, hi]
  · rw [← (homotopy p).h₀, ← ι₀_comp_assoc, hl, h₀]

/-- The constant paths. -/
private lemma exists_constant (p : W ⟶ S) [InnerFibration p] [S.Quasicategory] :
    ∃ c : W ⟶ obj p, c ≫ eval p 0 = 𝟙 _ ∧ c ≫ eval p 1 = 𝟙 _ := by
  have := quasicategory_of_innerFibration p
  obtain ⟨c, hc⟩ := exists_lift (p := p) p (fst _ _) rfl fun x ↦
    ((Edge.isEquivalence_id x).isCoCartesian p).of_edge_eq (by
      rw [lift_fst, Edge.mk'_edge, yonedaEquiv_const_one])
  exact ⟨c, by rw [← (homotopy p).h₀, ← ι₀_comp_assoc, hc, ι₀_fst],
    by rw [← (homotopy p).h₁, ← ι₁_comp_assoc, hc, ι₁_fst]⟩

/-- Extension of families of edges with prescribed sources and targets along inner horns. -/
private lemma exists_lift_horn (p : W ⟶ S) [InnerFibration p] {n : ℕ} {i : Fin (n + 3)}
    (h0 : 0 < i) (hn : i < Fin.last (n + 2)) (t : (Λ[n + 2, i] : SSet.{u}) ⟶ obj p)
    (a b : Δ[n + 2] ⟶ W) (hab : a ≫ p = b ≫ p)
    (ha : t ≫ eval p 0 = Λ[n + 2, i].ι ≫ a) (hb : t ≫ eval p 1 = Λ[n + 2, i].ι ≫ b) :
    ∃ l : Δ[n + 2] ⟶ obj p, Λ[n + 2, i].ι ≫ l = t ∧ l ≫ eval p 0 = a ∧ l ≫ eval p 1 = b := by
  let f' : (∂Δ[1] : SSet.{u}) ⊗ S ⟶ S := snd _ _
  have hf' : f' = ∂Δ[1].ι ▷ S ≫ snd _ _ := (whiskerRight_snd _ _).symm
  let ρ := ihomFamily.restr p ∂Δ[1].ι hf'
  have hρ (j : Fin 2) : ρ ≫ ihomFamily.evalAt p f' (boundary.vertex 0 j) =
      ihomFamily.evalAt p _ (stdSimplex.obj₀Equiv.symm j) := by
    rw [ihomFamily.restr_evalAt]
    exact congrArg _ (boundary.vertex_val 0 j)
  obtain ⟨e₀, he₀, he₁⟩ := exists_ihom_boundary_one a b
  have he : e₀ ≫ (ihom _).map p = (a ≫ p) ≫ MonoidalClosed.curry f' := by
    refine ihom_boundary_one_hom_ext fun j ↦ ?_
    rw [Category.assoc, ihom_map_evalAt, Category.assoc, curry_evalAt, lift_snd, Category.comp_id]
    fin_cases j
    · exact (reassoc_of% he₀) p
    · exact ((reassoc_of% he₁) p).trans hab.symm
  let e := (ihomFamily.isPullback p f').lift e₀ (a ≫ p) he
  have heπ : e ≫ ihomFamily.π p f' = a ≫ p := IsPullback.lift_snd _ _ _ _
  have hev (j : Fin 2) : e ≫ ihomFamily.evalAt p f' (boundary.vertex 0 j) =
      e₀ ≫ evalAt (boundary.vertex 0 j) W := by
    rw [← ihomFamily.toIhom_evalAt, ← Category.assoc]
    exact congrArg (· ≫ _) (IsPullback.lift_fst _ _ _ _)
  have sq : CommSq t Λ[n + 2, i].ι (markedFamily.ι p _ _ ≫ ρ) e := ⟨by
    refine (ihomFamily.isPullback p f').hom_ext (ihom_boundary_one_hom_ext fun j ↦ ?_) ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        ihomFamily.toIhom_evalAt, hρ, hev, ← eval_def]
      fin_cases j
      · exact ha.trans (congrArg _ he₀.symm)
      · exact hb.trans (congrArg _ he₁.symm)
    · rw [Category.assoc, Category.assoc, Category.assoc, ihomFamily.restr_π, heπ, ← eval_comp p 0,
        reassoc_of% ha]⟩
  have := innerFibrations.comp_mem _ _ (mem_innerFibrations (markedFamily.ι p (snd _ S)
    {yonedaEquiv (𝟙 _)})) (mem_innerFibrations ρ) _ (horn_ι_mem_innerHornInclusions h0 hn)
  have hl (j : Fin 2) : sq.lift ≫ eval p j = e₀ ≫ evalAt (boundary.vertex 0 j) W := by
    refine Eq.trans ?_ (hev j)
    rw [eval_def, ← hρ]
    simpa only [Category.assoc] using sq.fac_right =≫ ihomFamily.evalAt p f' (boundary.vertex 0 j)
  exact ⟨sq.lift, sq.fac_left, (hl 0).trans he₀, (hl 1).trans he₁⟩

/-- An edge in a fibre is a vertex of the relative path object. -/
private lemma exists_app_eq (p : W ⟶ S) [InnerFibration p] [S.Quasicategory] {s : S _⦋0⦌}
    {x y : (fiber p s : SSet) _⦋0⦌} (e : Edge x y) (he : e.IsEquivalence) :
    ∃ z : (obj p) _⦋0⦌, (eval p 0).app _ z = x.val ∧ (eval p 1).app _ z = y.val := by
  have := quasicategory_of_innerFibration p
  have he' := (he.map (fiber p s).ι).isCoCartesian p
  obtain ⟨l, hl⟩ := exists_lift (p := p) (K := Δ[0]) (const s)
    (snd _ _ ≫ yonedaEquiv.symm (e.map (fiber p s).ι).edge) (by
      rw [Category.assoc, Edge.map_edge, ← yonedaEquiv_symm_comp, Category.assoc, fiber.ι_comp]
      rfl) fun x ↦ he'.of_edge_eq (by
      rw [lift_snd_assoc, Category.id_comp, Edge.mk'_edge, Equiv.apply_symm_apply])
  refine ⟨yonedaEquiv l, ?_, ?_⟩
  · rw [← yonedaEquiv_comp, ← (homotopy p).h₀, ← ι₀_comp_assoc, hl]
    refine Eq.trans ?_ (e.map (fiber p s).ι).yonedaEquiv_symm_edge_app_zero
    rfl
  · rw [← yonedaEquiv_comp, ← (homotopy p).h₁, ← ι₁_comp_assoc, hl]
    refine Eq.trans ?_ (e.map (fiber p s).ι).yonedaEquiv_symm_edge_app_one
    rfl

end relativePath

/-- A functor of inner fibrations over the base is a fibrewise equivalence if it induces categorical
equivalences of the fibres. -/
@[expose]
def CoCartesianFunctor.IsFiberwiseEquivalence {p : V ⟶ S} {p' : W ⟶ S} [InnerFibration p]
    [InnerFibration p'] (F : CoCartesianFunctor p p') : Prop :=
  ∀ s, QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
    (Y := ⟨fiber p' s, inferInstance⟩) (ObjectProperty.homMk (F.fiberMap s))

open relativePath in
/-- **Factorization of fibrewise equivalences.** A functor of coCartesian fibrations over a
quasicategory which preserves coCartesian edges and is a categorical equivalence on every fibre is a
section of a trivial fibration over the base, followed by a trivial fibration over the base. -/
theorem CoCartesianFunctor.exists_factorization [S.Quasicategory] {p : V ⟶ S} {p' : W ⟶ S}
    [CoCartesianFibration p] [CoCartesianFibration p'] (F : CoCartesianFunctor p p')
    (hF : F.IsFiberwiseEquivalence) :
    ∃ (P : SSet.{u}) (r : P ⟶ V) (u : P ⟶ W) (c : V ⟶ P), (monomorphisms SSet.{u}).rlp r ∧
      (monomorphisms SSet.{u}).rlp u ∧ c ≫ r = 𝟙 V ∧ c ≫ u = F.hom ∧ u ≫ p' = r ≫ p := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration p'
  obtain ⟨k, hk₀, hk₁⟩ := exists_constant p'
  let P := pullback F.hom (eval p' 0)
  let r : P ⟶ V := pullback.fst _ _
  let u : P ⟶ W := pullback.snd _ _ ≫ eval p' 1
  let c : V ⟶ P := pullback.lift (𝟙 _) (F.hom ≫ k) (by
    rw [Category.assoc, hk₀, Category.comp_id, Category.id_comp])
  have hr : (monomorphisms SSet.{u}).rlp r :=
    MorphismProperty.pullback_fst _ _ (rlp_eval_zero p')
  have hcr : c ≫ r = 𝟙 V := pullback.lift_fst _ _ _
  have hcu : c ≫ u = F.hom := by
    rw [← Category.assoc, pullback.lift_snd, Category.assoc, hk₁, Category.comp_id]
  have hu : u ≫ p' = r ≫ p := by
    rw [← F.hom_comp, ← Category.assoc r, pullback.condition, Category.assoc, Category.assoc,
      eval_comp, eval_comp]
  have : CoCartesianFibration r :=
    { toInnerFibration := (CategoricalFibration.of_rlp_monomorphisms hr).toInnerFibration
      exists_isCoCartesian_lift := fun {x z} e ↦
        have ⟨x', f, hf⟩ := Edge.exists_lift_of_rlp hr e
        ⟨x', f, f.isCoCartesian_of_rlp hr, hf⟩ }
  have : InnerFibration u := by
    refine ⟨?_⟩
    rintro _ _ _ ⟨i, h0, hn⟩
    refine ⟨fun {t b} sq ↦ ?_⟩
    have sq' : CommSq (t ≫ r) Λ[_, i].ι p (b ≫ p') := ⟨by
      rw [Category.assoc, ← hu, sq.w_assoc]⟩
    have := (mem_innerFibrations p) _ (horn_ι_mem_innerHornInclusions h0 hn)
    obtain ⟨l, hl, hl₀, hl₁⟩ := exists_lift_horn p' h0 hn (t ≫ pullback.snd _ _)
      (sq'.lift ≫ F.hom) b (by rw [Category.assoc, F.hom_comp, sq'.fac_right])
      (by rw [Category.assoc, ← pullback.condition, sq'.fac_left_assoc, Category.assoc])
      (by rw [Category.assoc, sq.w])
    exact ⟨⟨{
      l := pullback.lift sq'.lift l hl₀.symm
      fac_left := by
        ext1
        · rw [Category.assoc, pullback.lift_fst, sq'.fac_left]
        · rw [Category.assoc, pullback.lift_snd, hl]
      fac_right := by rw [← Category.assoc, pullback.lift_snd, hl₁] }⟩⟩
  refine ⟨P, r, u, c, hr, ?_, hcr, hcu, hu⟩
  have hmap (s) {Y : SSet.{u}} {q : Y ⟶ S} [InnerFibration q] (g : P ⟶ Y) (hg : g ≫ q = r ≫ p)
      (f : V ⟶ Y) (hf : f ≫ q = p) (hc : c ≫ r ≫ p = p) (h : c ≫ g = f) :
      ObjectProperty.homMk (X := (⟨fiber p s, inferInstance⟩ : QCat.{u}))
          (Y := ⟨fiber (r ≫ p) s, inferInstance⟩) (fiber.map c hc s) ≫
        ObjectProperty.homMk (Y := (⟨fiber q s, inferInstance⟩ : QCat.{u})) (fiber.map g hg s) =
      ObjectProperty.homMk (fiber.map f hf s) := by
    subst h
    ext1
    exact (fiber.map_comp c hc g hg s).symm
  have hfib (s) : QCat.IsCategoricalEquivalence (X := ⟨fiber (r ≫ p) s, inferInstance⟩)
      (Y := ⟨fiber p' s, inferInstance⟩) (ObjectProperty.homMk (fiber.map u hu s)) := by
    have hc : c ≫ r ≫ p = p := by rw [reassoc_of% hcr]
    refine QCat.IsCategoricalEquivalence.of_comp_left (X := ⟨fiber p s, inferInstance⟩)
      (f := ObjectProperty.homMk (fiber.map c hc s)) ?_ ?_
    · refine .of_comp_right (fiber.isCategoricalEquivalence_map_of_rlp (p := p) hr s) ?_
      rw [hmap s r rfl (𝟙 V) (Category.id_comp p) hc hcr]
      have h : (ObjectProperty.homMk (fiber.map (𝟙 V) (Category.id_comp p) s) :
          (⟨fiber p s, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber p s, inferInstance⟩) = 𝟙 _ := by
        ext1
        exact fiber.map_id p s
      exact h ▸ .id _
    · rw [hmap s u hu F.hom F.hom_comp hc hcu]
      exact hF s
  refine rlp_monomorphisms_of_isWeakHomotopyEquivalence_fiber_map (p := r ≫ p) (p' := p') u hu
    (fun x y e he ↦ ?_) (fun s x y ↦
      (hfib s).isWeakHomotopyEquivalence_rightMappingSpace_map x y) fun w ↦ ?_
  · have h₁ := F.isCoCartesian_map _ ((Edge.isCoCartesian_comp_iff_of_rlp hr e).1 he)
    refine ((homotopy p').isCoCartesian_map_right (e.map (pullback.snd _ _))
      (isCoCartesian_component p' _) (isCoCartesian_component p' _) (h₁.of_edge_eq ?_)).of_edge_eq
      rfl
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := F.hom)
      (g := eval p' 0)) _) e.edge
  · obtain ⟨x, e, he⟩ := ((QCat.isCategoricalEquivalence_iff _).1 (hF (p'.app _ w))).2
      ⟨w, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simp)⟩
    obtain ⟨z, hz₀, hz₁⟩ := exists_app_eq p' e he
    refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm x.val) (yonedaEquiv.symm z) (by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hz₀]
      exact congrArg _ (fiber.coe_map_app F.hom F.hom_comp _ _).symm)), ?_⟩
    rw [← yonedaEquiv_comp, pullback.lift_snd_assoc, yonedaEquiv_symm_comp,
      Equiv.apply_symm_apply, hz₁]

namespace CoCartesianFunctor

section

variable {K Z : SSet.{u}} {p : V ⟶ S} {p' : W ⟶ S} (f : K ⊗ Z ⟶ S) (M : Set (K _⦋1⦌))

/-- Postcomposition with a functor preserving coCartesian edges, on families of functors which send
given edges to coCartesian edges. -/
noncomputable abbrev mapMarkedFamily (F : CoCartesianFunctor p p') :
    markedFamily p f M ⟶ markedFamily p' f M :=
  markedFamily.postcomp f F.hom F.hom_comp fun _ hG ↦
    hG.postcomp F.hom_comp (P := Set.univ) (fun _ _ _ ↦ trivial)
      fun _ _ e _ he ↦ F.isCoCartesian_map e he

variable {f M} in
@[reassoc]
lemma mapMarkedFamily_ι (F : CoCartesianFunctor p p') : F.mapMarkedFamily f M ≫
    markedFamily.ι p' f M = markedFamily.ι p f M ≫ ihomFamily.postcomp f F.hom F.hom_comp :=
  fullEnhancedSubcategory.map_ι _ _

/-- If a map over the base preserves and detects coCartesian edges, then postcomposition with it
preserves and detects the condition on marked edges. -/
private lemma preservesMarked_postcomp_iff {t : V ⟶ W} (ht : t ≫ p' = p)
    (h : ∀ ⦃x y : V _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p ↔ (e.map t).IsCoCartesian p')
    (G : (ihomFamily p f) _⦋0⦌) : ihomFamily.PreservesMarked M G ↔
      ihomFamily.PreservesMarked M ((ihomFamily.postcomp f t ht).app _ G) := by
  rw [ihomFamily.preservesMarked_iff, ihomFamily.preservesMarked_iff]
  refine forall₄_congr fun k k' e _ ↦ (h _).trans ?_
  have h' := ihomFamily.map_ev_tensor_id_postcomp_edge t ht G e
  exact ⟨fun h ↦ h.of_edge_eq h'.symm, fun h ↦ h.of_edge_eq h'⟩

/-- **Invariance of quasicategories of sections.** Postcomposition with a fibrewise equivalence of
coCartesian fibrations is a categorical equivalence of the families of functors over the base which
send given edges to coCartesian edges. -/
theorem isCategoricalEquivalence_mapMarkedFamily [S.Quasicategory] [Z.Quasicategory]
    [CoCartesianFibration p] [CoCartesianFibration p'] (F : CoCartesianFunctor p p')
    (hF : F.IsFiberwiseEquivalence) :
    QCat.IsCategoricalEquivalence (X := ⟨markedFamily p f M, inferInstance⟩)
      (Y := ⟨markedFamily p' f M, inferInstance⟩)
      (ObjectProperty.homMk (F.mapMarkedFamily f M)) := by
  obtain ⟨P, r, u, c, hr, hu, hcr, hcu, hur⟩ := F.exists_factorization hF
  have hr' {x y : P _⦋0⦌} (e : Edge x y) : e.IsCoCartesian (r ≫ p) ↔ (e.map r).IsCoCartesian p :=
    e.isCoCartesian_comp_iff_of_rlp hr
  have hu' {x y : P _⦋0⦌} (e : Edge x y) : e.IsCoCartesian (r ≫ p) ↔ (e.map u).IsCoCartesian p' :=
    hur ▸ e.isCoCartesian_comp_iff_of_rlp hu
  have hc : c ≫ r ≫ p = p := by rw [reassoc_of% hcr]
  let C : CoCartesianFunctor p (r ≫ p) :=
    { hom := c
      hom_comp := hc
      isCoCartesian_map e he := (hr' _).2 (he.of_edge_eq
        (ConcreteCategory.congr_hom (NatTrans.congr_app hcr _) e.edge).symm) }
  let R : CoCartesianFunctor (r ≫ p) p := ⟨r, rfl, fun e he ↦ (hr' e).1 he⟩
  let U : CoCartesianFunctor (r ≫ p) p' := ⟨u, hur, fun e he ↦ (hu' e).1 he⟩
  have hR : (monomorphisms SSet.{u}).rlp (R.mapMarkedFamily f M) :=
    markedFamily.rlp_postcomp r rfl hr (preservesMarked_postcomp_iff f M rfl fun _ _ ↦ hr')
  have hU : (monomorphisms SSet.{u}).rlp (U.mapMarkedFamily f M) :=
    markedFamily.rlp_postcomp u hur hu (preservesMarked_postcomp_iff f M hur fun _ _ ↦ hu')
  have : InnerFibration r := (CategoricalFibration.of_rlp_monomorphisms hr).toInnerFibration
  have : InnerFibration (r ≫ p) :=
    ⟨innerFibrations.comp_mem _ _ (mem_innerFibrations r) (mem_innerFibrations p)⟩
  have hCR : C.mapMarkedFamily f M ≫ R.mapMarkedFamily f M = 𝟙 _ := by
    rw [← cancel_mono (markedFamily.ι p f M), Category.assoc, mapMarkedFamily_ι,
      mapMarkedFamily_ι_assoc, ihomFamily.postcomp_postcomp _ _ _ _ (by rw [hcr, Category.id_comp])]
    simp only [C, R, hcr, ihomFamily.postcomp_id, Category.comp_id, Category.id_comp]
  have hCU : C.mapMarkedFamily f M ≫ U.mapMarkedFamily f M = F.mapMarkedFamily f M := by
    rw [← cancel_mono (markedFamily.ι p' f M), Category.assoc, mapMarkedFamily_ι,
      mapMarkedFamily_ι_assoc, mapMarkedFamily_ι,
      ihomFamily.postcomp_postcomp _ _ _ _ (by rw [hcu, F.hom_comp])]
    simp only [C, U, hcu]
  let A : QCat.{u} := ⟨markedFamily p f M, inferInstance⟩
  let B : QCat.{u} := ⟨markedFamily (r ≫ p) f M, inferInstance⟩
  let D : QCat.{u} := ⟨markedFamily p' f M, inferInstance⟩
  let c' : A ⟶ B := ObjectProperty.homMk (C.mapMarkedFamily f M)
  let r' : B ⟶ A := ObjectProperty.homMk (R.mapMarkedFamily f M)
  let u' : B ⟶ D := ObjectProperty.homMk (U.mapMarkedFamily f M)
  have h₁ : c' ≫ r' = 𝟙 A := by ext1; exact hCR
  have h₂ : c' ≫ u' = ObjectProperty.homMk (F.mapMarkedFamily f M) := by ext1; exact hCU
  have h₃ : QCat.IsCategoricalEquivalence c' :=
    .of_comp_right (g := r') (.of_rlp_monomorphisms hR) (h₁ ▸ .id A)
  exact h₂ ▸ h₃.comp (.of_rlp_monomorphisms hU)

end

section

variable {U : SSet.{u}} {p : V ⟶ S} {p' : W ⟶ S} {p'' : U ⟶ S}

lemma isFiberwiseEquivalence_id [InnerFibration p] : (id p).IsFiberwiseEquivalence := fun s ↦ by
  rw [id_fiberMap]
  exact .id _

lemma IsFiberwiseEquivalence.comp [InnerFibration p] [InnerFibration p'] [InnerFibration p'']
    {F : CoCartesianFunctor p p'} {G : CoCartesianFunctor p' p''} (hF : F.IsFiberwiseEquivalence)
    (hG : G.IsFiberwiseEquivalence) : (F.comp G).IsFiberwiseEquivalence := fun s ↦ by
  rw [comp_fiberMap]
  exact (hF s).comp (hG s)

/-- A trivial fibration over the base is a fibrewise equivalence, and so are its sections. -/
private lemma isCategoricalEquivalence_fiberMap_of_rlp [InnerFibration p] [InnerFibration p']
    {t : V ⟶ W} (ht : t ≫ p' = p) (h : (monomorphisms SSet.{u}).rlp t) (s : S _⦋0⦌) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := ⟨fiber p' s, inferInstance⟩) (ObjectProperty.homMk (fiber.map t ht s)) := by
  subst ht
  exact .of_rlp_monomorphisms (MorphismProperty.of_isPullback (fiber.isPullback_map t rfl s) h)

/-- **Inverses of fibrewise equivalences.** If there is a fibrewise equivalence of coCartesian
fibrations over a quasicategory, then there is one in the other direction. -/
theorem IsFiberwiseEquivalence.exists_inverse [S.Quasicategory] [CoCartesianFibration p]
    [CoCartesianFibration p'] {F : CoCartesianFunctor p p'} (hF : F.IsFiberwiseEquivalence) :
    ∃ G : CoCartesianFunctor p' p, G.IsFiberwiseEquivalence := by
  obtain ⟨P, r, u, c, hr, hu, -, -, hur⟩ := F.exists_factorization hF
  have := (CategoricalFibration.of_rlp_monomorphisms hr).toInnerFibration
  have : InnerFibration (r ≫ p) :=
    ⟨innerFibrations.comp_mem _ _ (mem_innerFibrations r) (mem_innerFibrations p)⟩
  obtain ⟨d, hd⟩ : ∃ d : W ⟶ P, d ≫ u = 𝟙 W :=
    have := hu (initial.to W) (.infer_property _)
    have sq : CommSq (initial.to P) (initial.to W) u (𝟙 W) := ⟨initial.hom_ext _ _⟩
    ⟨sq.lift, sq.fac_right⟩
  have hd' : d ≫ r ≫ p = p' := by rw [← hur, reassoc_of% hd]
  let G : CoCartesianFunctor p' p :=
    { hom := d ≫ r
      hom_comp := by rw [Category.assoc, hd']
      isCoCartesian_map e he := by
        have h₁ : (e.map d).IsCoCartesian (r ≫ p) := by
          rw [← hur, (e.map d).isCoCartesian_comp_iff_of_rlp hu]
          exact he.of_edge_eq
            (ConcreteCategory.congr_hom (NatTrans.congr_app hd _) e.edge).symm
        exact ((e.map d).isCoCartesian_comp_iff_of_rlp hr).1 h₁ }
  refine ⟨G, fun s ↦ ?_⟩
  let A : QCat.{u} := ⟨fiber p' s, inferInstance⟩
  let B : QCat.{u} := ⟨fiber (r ≫ p) s, inferInstance⟩
  let D : QCat.{u} := ⟨fiber p s, inferInstance⟩
  let d' : A ⟶ B := ObjectProperty.homMk (fiber.map d hd' s)
  let u' : B ⟶ A := ObjectProperty.homMk (fiber.map u hur s)
  let r' : B ⟶ D := ObjectProperty.homMk (fiber.map r rfl s)
  have hu' : QCat.IsCategoricalEquivalence u' :=
    isCategoricalEquivalence_fiberMap_of_rlp hur hu s
  have hr' : QCat.IsCategoricalEquivalence r' :=
    isCategoricalEquivalence_fiberMap_of_rlp rfl hr s
  have h₁ : d' ≫ u' = 𝟙 A := by
    refine ObjectProperty.hom_ext _ ((fiber.map_comp d hd' u hur s).symm.trans ?_)
    rw [← cancel_mono (fiber p' s).ι, fiber.map_ι, hd, Category.comp_id]
    exact (Category.id_comp _).symm
  have h₂ : d' ≫ r' = ObjectProperty.homMk (G.fiberMap s) :=
    ObjectProperty.hom_ext _ (fiber.map_comp d hd' r rfl s).symm
  exact h₂ ▸ (QCat.IsCategoricalEquivalence.of_comp_right (g := u') hu' (h₁ ▸ .id A)).comp hr'

end

end CoCartesianFunctor

end SSet
