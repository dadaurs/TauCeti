/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.MarkedFunctorFamily
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FunctorFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalExtension
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalRestriction

/-!
# The Segal condition for families of functors relative to a restriction

Let `q : X ⟶ B` be a coCartesian fibration, `f : K × Z ⟶ B` a family of maps and `K₀ ⊆ K` a
simplicial subset, and suppose that restriction of functors from `K` to `K₀` is a coCartesian
fibration. Let `σ` be a family, with parameters in `S`, of functors on `K₀`. We show that the family
of the extensions of these functors to `K` satisfies the Segal condition along edges `φ(e i)` of `S`
if `q` satisfies it along the edges `f(k, φ(e i))` for all `k`. Modules over a given algebra are an
example.

## Main results

* `SSet.markedFamily.isSegalAlong_of_isPullback_restr`.

## References

* J. Lurie, *Higher Algebra*, §3.3.3 and Theorem 4.5.2.1.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite

namespace SSet.markedFamily

section discrete

variable {J : Type u} {V P : SSet.{u}}

private def discreteDesc (g : J → (V ⟶ P)) :
    (Functor.const SimplexCategoryᵒᵖ).obj J ⊗ V ⟶ P where
  app n := ↾fun x ↦ (g x.1).app n x.2
  naturality m n α := by
    ext x
    exact NatTrans.naturality_apply (g x.1) α x.2

private lemma lift_discreteDesc (g : J → (V ⟶ P)) (j : J) :
    CartesianMonoidalCategory.lift (const j) (𝟙 V) ≫ discreteDesc g = g j := rfl

private lemma discrete_hom_ext {g g' : (Functor.const SimplexCategoryᵒᵖ).obj J ⊗ V ⟶ P}
    (h : ∀ j : J, CartesianMonoidalCategory.lift (const j) (𝟙 V) ≫ g =
      CartesianMonoidalCategory.lift (const j) (𝟙 V) ≫ g') : g = g' := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h x.1) n) x.2

private lemma lift_const_points {C : SSet.{u}} (v : J → C _⦋0⦌) (j : J) :
    CartesianMonoidalCategory.lift (const j) (𝟙 V) ≫ points v ▷ V =
      CartesianMonoidalCategory.lift (const (v j)) (𝟙 V) := by
  rw [lift_whiskerRight, const_comp, points_app_zero]

end discrete

variable {X B K K₀ Z S P C : SSet.{u}} {q : X ⟶ B} {f : K ⊗ Z ⟶ B} {f' : K₀ ⊗ Z ⟶ B}
  {M : Set (K _⦋1⦌)} {M₀ : Set (K₀ _⦋1⦌)} [B.Quasicategory] [K.Quasicategory] [Z.Quasicategory]
  [S.Quasicategory] [CoCartesianFibration q]

/-- **The Segal condition relative to a restriction.** Let `P` be the family of functors on `K`
whose restriction to `K₀` is given by `σ`. Let `c` be a contraction of `C` onto a vertex `v₀`, with
edges `e i : v₀ ⟶ v i`, and `φ : C ⟶ S` a map such that `σ` sends the edges in the image of `φ` to
coCartesian edges. If `q` satisfies the Segal condition along the edges `f(k, φ(e i))` for all
vertices `k` of `K`, then `P` satisfies it along the edges `φ(e i)`. -/
theorem isSegalAlong_of_isPullback_restr (a : K₀ ⟶ K) [Mono a] (hf' : f' = a ▷ Z ≫ f)
    (ha : ∀ e ∈ M₀, a.app _ e ∈ M) [CoCartesianFibration (restr q a hf' ha)]
    {t : P ⟶ markedFamily q f M} {p : P ⟶ S} {σ : S ⟶ markedFamily q f' M₀}
    (sq : IsPullback t p (restr q a hf' ha) σ) [CoCartesianFibration p]
    {v₀ : C _⦋0⦌} (c : C ⊗ Δ[1] ⟶ C) (hc₀ : ι₀ ≫ c = const v₀) (hc₁ : ι₁ ≫ c = 𝟙 _)
    (hc : CartesianMonoidalCategory.lift (const v₀) (𝟙 Δ[1]) ≫ c = const v₀) {J : Type u}
    {v : J → C _⦋0⦌} (hv : Function.Injective v) (e : ∀ i, Edge v₀ (v i)) (φ : C ⟶ S)
    (hσ : ∀ ⦃x y : C _⦋0⦌⦄ (ε : Edge x y),
      (ε.map (φ ≫ σ)).IsCoCartesian (ι q f' M₀ ≫ ihomFamily.π q f'))
    (h : ∀ k : K _⦋0⦌, IsSegalAlong q fun i ↦ ((Edge.id k).tensor (e i)).map
      (K ◁ (φ ≫ σ ≫ ι q f' M₀ ≫ ihomFamily.π q f') ≫ f)) :
    IsSegalAlong p fun i ↦ (e i).map φ := by
  let D : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj J
  let ζ : C ⟶ Z := φ ≫ σ ≫ ι q f' M₀ ≫ ihomFamily.π q f'
  let πE : markedFamily q f M ⟶ Z := ι q f M ≫ ihomFamily.π q f
  let πY : markedFamily q f' M₀ ⟶ Z := ι q f' M₀ ≫ ihomFamily.π q f'
  have hsπ : restr q a hf' ha ≫ πY = πE := by
    rw [restr_ι_assoc, ihomFamily.restr_π]
  have htπ : t ≫ πE = p ≫ σ ≫ πY := by rw [← hsπ, reassoc_of% sq.w]
  -- CoCartesian edges of `P` are pointwise coCartesian.
  have key {W : SSet.{u}} (g : W ⟶ P) {x y : W _⦋0⦌} (ε : Edge x y)
      (hg : (ε.map (g ≫ p ≫ σ)).IsCoCartesian πY) : (ε.map g).IsCoCartesian p ↔
        ∀ k, (((ε.map (g ≫ t))).map (ι q f M ≫ ihomFamily.evalAt q f k)).IsCoCartesian q := by
    rw [Edge.isCoCartesian_iff_map_of_isPullback sq, ← isCoCartesian_iff_forall_evalAt,
      ← Edge.map_comp]
    change _ ↔ (ε.map (g ≫ t)).IsCoCartesian πE
    rw [← hsπ]
    refine (Edge.isCoCartesian_comp_iff ?_).symm
    refine hg.of_edge_eq (congrArg (fun k ↦ k.app _ ε.edge) (?_ : g ≫ p ≫ σ = (g ≫ t) ≫ _))
    rw [Category.assoc, sq.w]
  -- A version for families of edges with parameters.
  have key' {W : SSet.{u}} (g : C ⊗ W ⟶ P) (hg : g ≫ p = fst _ _ ≫ φ) {x x' : C _⦋0⦌}
      (ε : Edge x x') (d : W _⦋0⦌) :
      (ε.map (CartesianMonoidalCategory.lift (𝟙 C) (const d) ≫ g)).IsCoCartesian p ↔
        ∀ k, (((Edge.id k).tensor (ε.tensor (Edge.id d))).map
          (K ◁ ((g ≫ t) ≫ ι q f M) ≫ ihomFamily.ev q f)).IsCoCartesian q := by
    have h₁ : (ε.map (CartesianMonoidalCategory.lift (𝟙 C) (const d) ≫ g)).edge =
        ((ε.tensor (Edge.id d)).map g).edge :=
      congrArg (fun z ↦ g.app _ (ε.edge, z)) (const_app_one d ε.edge)
    have h₂ : (((ε.tensor (Edge.id d))).map (g ≫ p ≫ σ)).IsCoCartesian πY := by
      refine (hσ ε).of_edge_eq ?_
      rw [reassoc_of% hg]
      rfl
    refine .trans ⟨fun h ↦ h.of_edge_eq h₁, fun h ↦ h.of_edge_eq h₁.symm⟩ ((key g _ h₂).trans ?_)
    refine forall_congr' fun k ↦ ?_
    have h₃ := map_map_evalAt_edge (g ≫ t) (ε.tensor (Edge.id d)) k
    exact ⟨fun h ↦ h.of_edge_eq h₃, fun h ↦ h.of_edge_eq h₃.symm⟩
  refine isSegalAlong_of_rlp_eval c hc₀ hc₁ hc e φ fun U V i hi ↦ ⟨fun {b b'} sq' ↦ ?_⟩
  have : Mono i := hi
  let gU : C ⊗ U ⟶ P := (coCartesianLifts.homEquiv b).val
  have hgU : gU ≫ p = fst _ _ ≫ φ := (coCartesianLifts.homEquiv b).property.1
  have hgU' : gU = C ◁ b ≫ coCartesianLifts.universal p φ := coCartesianLifts.homEquiv_coe b
  let w₀ : D ⊗ V ⟶ P := discreteDesc fun j ↦ b' ≫ Pi.π _ j ≫ (fiber p _).ι
  have hw₀ : w₀ ≫ p = points v ▷ V ≫ fst _ _ ≫ φ := by
    refine discrete_hom_ext fun j ↦ ?_
    rw [reassoc_of% lift_discreteDesc, reassoc_of% lift_const_points, lift_fst_assoc, const_comp,
      Category.assoc, Category.assoc, fiber.ι_comp, comp_const, comp_const]
  have hw₀U : points v ▷ U ≫ gU = D ◁ i ≫ w₀ := by
    refine discrete_hom_ext fun j ↦ ?_
    have h₁ : CartesianMonoidalCategory.lift (const j) (𝟙 U) ≫ D ◁ i =
        i ≫ CartesianMonoidalCategory.lift (const (Y := D) j) (𝟙 V) := by
      rw [lift_whiskerLeft, comp_lift, comp_const, Category.id_comp, Category.comp_id]
    have h₂ : b ≫ coCartesianLifts.eval p (v j) rfl = i ≫ b' ≫ Pi.π _ j := by
      rw [← reassoc_of% sq'.w, Pi.lift_comp_π]
    rw [reassoc_of% lift_const_points, reassoc_of% h₁, lift_discreteDesc, ← reassoc_of% h₂,
      coCartesianLifts.eval_ι, comp_lift_assoc, comp_const, Category.comp_id,
      hgU', lift_whiskerLeft_assoc, Category.id_comp]
  let ev' {W : SSet.{u}} (g : W ⟶ P) : K ⊗ W ⟶ X := K ◁ ((g ≫ t) ≫ ι q f M) ≫ ihomFamily.ev q f
  have hev' {W W' : SSet.{u}} (h : W ⟶ W') (g : W' ⟶ P) : ev' (h ≫ g) = K ◁ h ≫ ev' g := by
    simp only [ev', Category.assoc, MonoidalCategory.whiskerLeft_comp]
  have hev'q {W : SSet.{u}} (g : W ⟶ P) : ev' g ≫ q = K ◁ (g ≫ p ≫ σ ≫ πY) ≫ f := by
    rw [whiskerLeft_ev_comp]
    change K ◁ ((g ≫ t) ≫ πE) ≫ f = _
    rw [Category.assoc, htπ]
  let y : K₀ ⊗ (C ⊗ V) ⟶ X :=
    K₀ ◁ ((fst _ _ ≫ φ ≫ σ) ≫ ι q f' M₀) ≫ ihomFamily.ev q f'
  have hres {W : SSet.{u}} (g : W ⟶ P) : a ▷ W ≫ ev' g =
      K₀ ◁ ((g ≫ p ≫ σ) ≫ ι q f' M₀) ≫ ihomFamily.ev q f' := by
    rw [← whiskerLeft_comp_restr_ev a hf' ha, Category.assoc, reassoc_of% sq.w, Category.assoc,
      Category.assoc]
  obtain ⟨l, hlq, hlu, hly, hlw, hlC, hlM⟩ := exists_segalExtension (q := q) c hc₀ hc₁ hc hv e
    (K ◁ ζ ≫ f) h a i (ev' gU) y (ev' w₀)
    (by
      rw [hev'q, reassoc_of% hgU, ← MonoidalCategory.whiskerLeft_comp_assoc])
    (by
      rw [whiskerLeft_ev_comp]
      refine (congrArg (K₀ ◁ ((fst _ _ ≫ φ ≫ σ) ≫ πY) ≫ ·) hf').trans ?_
      rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
        Category.assoc])
    (by
      rw [hev'q, reassoc_of% hw₀, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc])
    (by
      rw [hres, reassoc_of% hgU]
      rfl)
    (by rw [← hev', ← hev', hw₀U])
    (by
      rw [hres, reassoc_of% hw₀]
      rfl)
    (fun k d x x' ε ↦ (key' gU hgU ε d).1 ((coCartesianLifts.homEquiv b).property.2 d ε) k)
    (fun k d x x' ε ↦ by
      have h₁ : ((ε.tensor (Edge.id d)).map (fst C V ≫ φ ≫ σ)).IsCoCartesian πY :=
        (hσ ε).of_edge_eq rfl
      exact ((isCoCartesian_iff_forall_evalAt _).1 h₁ k).of_edge_eq
        (map_map_evalAt_edge (fst C V ≫ φ ≫ σ) (ε.tensor (Edge.id d)) k))
  let lE : C ⊗ V ⟶ markedFamily q f M := lift (fst _ _ ≫ ζ) l
    (by rw [hlq, ← MonoidalCategory.whiskerLeft_comp_assoc]) fun x k k' g hg ↦ by
      refine (hlM g x.2 (fun j ↦ ?_) x.1).of_edge_eq ?_
      · refine (isCoCartesian_of_app (w₀ ≫ t) (j, x.2) g hg).of_edge_eq ?_
        exact congrArg₂ (fun z z' ↦ (ev' w₀).app _ (g.edge, z, z'))
          (const_app_one (X := D) j g.edge) (const_app_one x.2 g.edge)
      · exact congrArg₂ (fun z z' ↦ l.app _ (g.edge, z, z'))
          (const_app_one x.1 g.edge).symm (const_app_one x.2 g.edge).symm
  have hlEv : K ◁ (lE ≫ ι q f M) ≫ ihomFamily.ev q f = l := by
    rw [lift_ι, ihomFamily.whiskerLeft_lift_ev]
  have hlEπ : lE ≫ πE = fst _ _ ≫ ζ := by
    rw [lift_ι_assoc, ihomFamily.lift_π]
  have hlEs : lE ≫ restr q a hf' ha = (fst _ _ ≫ φ) ≫ σ := by
    refine hom_ext ?_ ?_
    · change (lE ≫ _) ≫ πY = _
      rw [Category.assoc, hsπ, hlEπ]
      rfl
    · rw [Category.assoc, whiskerLeft_comp_restr_ev, hlEv, hly]
      rfl
  let L : C ⊗ V ⟶ P := sq.lift lE (fst _ _ ≫ φ) hlEs
  have hLp : L ≫ p = fst _ _ ≫ φ := sq.lift_snd _ _ _
  have hLt : L ≫ t = lE := sq.lift_fst _ _ _
  have hLv : ev' L = l := by
    change K ◁ ((L ≫ t) ≫ _) ≫ _ = l
    rw [hLt, hlEv]
  have hLC (d : V _⦋0⦌) ⦃x x' : C _⦋0⦌⦄ (ε : Edge x x') :
      (ε.map (CartesianMonoidalCategory.lift (𝟙 C) (const d) ≫ L)).IsCoCartesian p := by
    refine (key' L hLp ε d).2 fun k ↦ ?_
    change (((Edge.id k).tensor (ε.tensor (Edge.id d))).map (ev' L)).IsCoCartesian q
    rw [hLv]
    exact hlC k d ε
  -- Maps to `P` are determined by their images in `S` and by the functors which they define.
  have hext {W : SSet.{u}} {g g' : W ⟶ P} (h₁ : g ≫ p = g' ≫ p) (h₂ : ev' g = ev' g') :
      g = g' := by
    refine sq.hom_ext (hom_ext ?_ h₂) h₁
    change (g ≫ t) ≫ πE = (g' ≫ t) ≫ πE
    rw [Category.assoc, Category.assoc, htπ, reassoc_of% h₁]
  have hLU : C ◁ i ≫ L = gU :=
    hext (by rw [Category.assoc, hLp, hgU]; rfl) (by rw [hev', hLv, hlu])
  have hLw : points v ▷ V ≫ L = w₀ :=
    hext (by rw [Category.assoc, hLp, hw₀]) (by rw [hev', hLv, hlw])
  have hL (l' : V ⟶ coCartesianLifts p φ) (hl' : (coCartesianLifts.homEquiv l').val = L) :
      i ≫ l' = b ∧ l' ≫ Pi.lift (fun i ↦ coCartesianLifts.eval p (v i) rfl) = b' := by
    refine ⟨coCartesianLifts.homEquiv.injective (Subtype.ext ?_), Pi.hom_ext _ _ fun j ↦ ?_⟩
    · rw [coCartesianLifts.homEquiv_comp_coe, hl', hLU]
    · rw [← cancel_mono (fiber p _).ι, Category.assoc l', Pi.lift_comp_π, Category.assoc,
        coCartesianLifts.eval_ι, comp_lift_assoc, comp_const, Category.comp_id]
      have h₁ := congrArg (CartesianMonoidalCategory.lift (const j) (𝟙 V) ≫ ·) hLw
      rw [coCartesianLifts.homEquiv_coe] at hl'
      rw [reassoc_of% lift_const_points, lift_discreteDesc, ← hl', lift_whiskerLeft_assoc,
        Category.id_comp] at h₁
      rw [h₁, Category.assoc]
  obtain ⟨h₁, h₂⟩ := hL (coCartesianLifts.homEquiv.symm ⟨L, hLp, hLC⟩)
    (by rw [Equiv.apply_symm_apply])
  exact ⟨⟨⟨_, h₁, h₂⟩⟩⟩

end SSet.markedFamily
