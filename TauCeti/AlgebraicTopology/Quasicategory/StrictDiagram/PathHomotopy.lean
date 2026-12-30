/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.IsomHomotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeightedHom

/-!
# Homotopies of weighted nerves given by natural families of paths

Let `a, b : Φ ⟶ Ψ` be natural transformations between diagrams of simplicial sets. A natural family
of equivalences `a x ⟶ b x`, given by maps from the values of `Φ` to the quasicategories of
equivalences of the values of `Ψ`, induces a homotopy between the maps `∫ Φ ⟶ ∫ Ψ`. It lies over the
nerve of the indexing category and its components are equivalences.

## Main definitions

* `SSet.isom.weightedNerveHomotopy`: the homotopy.

## References

* J. Lurie, *Higher Topos Theory*, §3.2.5.
-/

public section

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  Functor

variable {B : Type u} [Category.{v} B] {Φ Ψ Θ : B ⥤ SSet.{max u v}}

namespace CategoryTheory.Functor.weightedNerve

variable {K V : SSet.{max u v}} (θ : ∀ b, K ⊗ Φ.obj b ⟶ Ψ.obj b)
  (hθ : ∀ {b b' : B} (f : b ⟶ b'), K ◁ Φ.map f ≫ θ b' = θ b ≫ Ψ.map f)

/-- The pushforward of a family of points of one value of the diagram. -/
private lemma push_comp_ι_app {b c : B} (y : V ⟶ Φ.obj c) (t : V ⟶ nerve (Over b))
    (h : (y ≫ ι Φ c) ≫ π Φ = t ≫ nerve.overForget b) {n : ℕ} (x : V _⦋n⦌) {f : c ⟶ b}
    (hf : ∀ h₁, eqToHom h₁ ≫ ((t.app _ x : ComposableArrows (Over b) n).obj (Fin.last n)).hom = f) :
    (push (y ≫ ι Φ c) t h).app _ x = (Φ.map f).app _ (y.app _ x) := by
  have h₀ : (Functor.const (Fin (n + 1))).obj c =
      (t.app _ x : ComposableArrows (Over b) n) ⋙ Over.forget b :=
    (π_app (Φ := Φ) (n := op ⦋n⦌) ((ι Φ c).app _ (y.app _ x))).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) x).trans
        (nerve.overForget_app (n := op ⦋n⦌) b _))
  refine (push_app _ t h x rfl rfl h₀).trans ?_
  refine Eq.trans (congrArg (fun g ↦ (Φ.map g).app (op ⦋n⦌) _) (hf _)) ?_
  exact congrArg _ (ι_app_fib_last c (y.app _ x))

omit θ hθ in
private lemma comp_ι_π {c : B} (y : V ⟶ Φ.obj c) (y' : V ⟶ Ψ.obj c) :
    (y ≫ ι Φ c) ≫ π Φ = (y' ≫ ι Ψ c) ≫ π Ψ := by
  rw [Category.assoc, Category.assoc, ι_π, ι_π]
  rfl

/-- The value of `tensorMap` on the values of the diagram. -/
@[reassoc]
lemma whiskerLeft_ι_tensorMap (c : B) : K ◁ ι Φ c ≫ tensorMap θ hθ = θ c ≫ ι Ψ c := by
  refine hom_ext_push (by rw [Category.assoc, tensorMap_π, whiskerLeft_snd_assoc,
    ← Category.assoc, comp_ι_π _ (θ c)]) fun n v b t ht ↦ ?_
  have h₁ : ((v ≫ snd _ _) ≫ ι Φ c) ≫ π Φ = t ≫ nerve.overForget b := by
    rw [← ht, Category.assoc (K ◁ _), tensorMap_π, whiskerLeft_snd_assoc, Category.assoc,
      Category.assoc]
  have h₂ : ((v ≫ θ c) ≫ ι Ψ c) ≫ π Ψ = t ≫ nerve.overForget b := by
    rw [← h₁, comp_ι_π]
  have h₃ : v ≫ K ◁ ι Φ c ≫ tensorMap θ hθ =
      CartesianMonoidalCategory.lift (v ≫ fst _ _) ((v ≫ snd _ _) ≫ ι Φ c) ≫ tensorMap θ hθ := by
    rw [← Category.assoc]
    congr 1
  refine (push_congr h₃ t _).trans ((push_comp_tensorMap θ hθ _ _ t h₁).trans
    (Eq.trans ?_ (push_congr (Category.assoc _ _ _) t h₂)))
  refine NatTrans.ext (funext fun ⟨⟨m⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  have h₀ : (Functor.const (Fin (m + 1))).obj c =
      (t.app _ x : ComposableArrows (Over b) m) ⋙ Over.forget b :=
    (π_app (Φ := Φ) (n := op ⦋m⦌) ((ι Φ c).app _ ((v ≫ snd _ _).app _ x))).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋m⦌)) x).trans
        (nerve.overForget_app (n := op ⦋m⦌) b _))
  let f : c ⟶ b := eqToHom (Functor.congr_obj h₀ (Fin.last m)) ≫
    ((t.app _ x : ComposableArrows (Over b) m).obj (Fin.last m)).hom
  refine Eq.trans ?_ (push_comp_ι_app (v ≫ θ c) t h₂ x (f := f) fun _ ↦ rfl).symm
  have h₄ := push_comp_ι_app (v ≫ snd _ _) t h₁ x (f := f) fun _ ↦ rfl
  refine (congrArg (fun a ↦ (θ b).app _ ((v.app _ x).1, a)) h₄).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hθ f) (op ⦋m⦌)) (v.app _ x)

/-- Precomposition with a natural transformation. -/
lemma whiskerLeft_map_tensorMap (α : Θ ⟶ Φ) {θ' : ∀ b, K ⊗ Θ.obj b ⟶ Ψ.obj b}
    (hθ' : ∀ {b b' : B} (f : b ⟶ b'), K ◁ Θ.map f ≫ θ' b' = θ' b ≫ Ψ.map f)
    (h : ∀ b, K ◁ α.app b ≫ θ b = θ' b) :
    K ◁ map α ≫ tensorMap θ hθ = tensorMap θ' hθ' := by
  refine hom_ext_push (by rw [Category.assoc, tensorMap_π, tensorMap_π, whiskerLeft_snd_assoc,
    map_π]) fun n v b t ht ↦ ?_
  have h₁ : (v ≫ snd _ _) ≫ π Θ = t ≫ nerve.overForget b := by
    rw [← ht, Category.assoc (K ◁ _), tensorMap_π, whiskerLeft_snd_assoc, map_π, Category.assoc]
  have h₃ : v ≫ K ◁ map α ≫ tensorMap θ hθ =
      CartesianMonoidalCategory.lift (v ≫ fst _ _) ((v ≫ snd _ _) ≫ map α) ≫ tensorMap θ hθ := by
    rw [← Category.assoc]
    congr 1
  have h₄ : v = CartesianMonoidalCategory.lift (v ≫ fst _ _) (v ≫ snd _ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  refine (push_congr h₃ t _).trans ((push_comp_tensorMap θ hθ _ _ t
    (by rw [Category.assoc, map_π, h₁])).trans (Eq.trans ?_ ((push_congr (congrArg
      (· ≫ tensorMap θ' hθ') h₄) t _).trans (push_comp_tensorMap θ' hθ' _ _ t h₁)).symm))
  rw [← h, ← push_comp_app _ _ h₁, lift_whiskerLeft_assoc]

/-- The map given by a natural transformation, regarded as a family which is constant in `K`. -/
lemma tensorMap_eq_snd_comp (α : Φ ⟶ Ψ) (h : ∀ b, θ b = snd _ _ ≫ α.app b) :
    tensorMap θ hθ = snd _ _ ≫ map α := by
  refine hom_ext_push (by rw [Category.assoc, tensorMap_π, map_π]) fun n v b t ht ↦ ?_
  have h₁ : (v ≫ snd _ _) ≫ π Φ = t ≫ nerve.overForget b := by
    rw [← ht, tensorMap_π, Category.assoc]
  have h₄ : v = CartesianMonoidalCategory.lift (v ≫ fst _ _) (v ≫ snd _ _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  refine ((push_congr (congrArg (· ≫ tensorMap θ hθ) h₄) t _).trans
    (push_comp_tensorMap θ hθ _ _ t h₁)).trans (Eq.trans ?_
      (push_congr (Category.assoc _ _ _) t (by rw [Category.assoc, map_π, h₁])))
  rw [h, lift_snd_assoc, push_comp_app]

/-- Restriction to a vertex of `K`. -/
lemma lift_const_tensorMap (k : K _⦋0⦌) (α : Φ ⟶ Ψ)
    (hα : ∀ b, CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫ θ b = α.app b) :
    CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫ tensorMap θ hθ = map α := by
  refine hom_ext_push (by rw [Category.assoc, tensorMap_π, map_π, lift_snd_assoc,
    Category.id_comp]) fun n v b t ht ↦ ?_
  have h₁ : v ≫ π Φ = t ≫ nerve.overForget b := by
    rw [← ht, Category.assoc, tensorMap_π, lift_snd_assoc, Category.id_comp]
  have h₃ : v ≫ CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫ tensorMap θ hθ =
      CartesianMonoidalCategory.lift (SSet.const k) v ≫ tensorMap θ hθ := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.comp_id]
  refine (push_congr h₃ t _).trans ((push_comp_tensorMap θ hθ _ _ t h₁).trans ?_)
  rw [← push_comp_app _ _ h₁, ← hα, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
    SSet.comp_const, Category.comp_id]

end CategoryTheory.Functor.weightedNerve

namespace SSet.isom

open CategoryTheory.Functor.weightedNerve

variable (τ : ∀ c, Φ.obj c ⟶ isom (Ψ.obj c))
  (hτ : ∀ {c c' : B} (f : c ⟶ c'), Φ.map f ≫ τ c' = τ c ≫ isom.map (Ψ.map f))

include hτ in
private lemma whiskerLeft_uncurry {c c' : B} (f : c ⟶ c') :
    Δ[1] ◁ Φ.map f ≫ uncurry (τ c' ≫ (isom _).ι) = uncurry (τ c ≫ (isom _).ι) ≫ Ψ.map f := by
  rw [← uncurry_natural_left, ← uncurry_natural_right, Category.assoc, ← Category.assoc, hτ,
    Category.assoc, isom.map_ι]

private lemma lift_const_uncurry {K Y : SSet.{w}} (h : K ⟶ isom Y) (j : (Δ[1] : SSet) _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const j) (𝟙 _) ≫ uncurry (h ≫ (isom Y).ι) =
      h ≫ (isom Y).ι ≫ evalAt j Y := by
  rw [← curry_evalAt, curry_uncurry, Category.assoc]

variable {a b : Φ ⟶ Ψ} (ha : ∀ c, τ c ≫ isomSource _ = a.app c)
  (hb : ∀ c, τ c ≫ isomTarget _ = b.app c)

/-- **The homotopy given by a natural family of equivalences.** -/
noncomputable def weightedNerveHomotopy : Homotopy (weightedNerve.map a) (weightedNerve.map b) :=
  .mk' ((β_ _ _).hom ≫ tensorMap _ (whiskerLeft_uncurry τ hτ))
    (by
      rw [← lift_const_tensorMap _ (whiskerLeft_uncurry τ hτ) (stdSimplex.obj₀Equiv.symm 0) a
        fun c ↦ (lift_const_uncurry _ _).trans (ha c), ← lift_braiding_hom_assoc]
      rfl)
    (by
      rw [← lift_const_tensorMap _ (whiskerLeft_uncurry τ hτ) (stdSimplex.obj₀Equiv.symm 1) b
        fun c ↦ (lift_const_uncurry _ _).trans (hb c), ← lift_braiding_hom_assoc]
      rfl)

private lemma weightedNerveHomotopy_h : (weightedNerveHomotopy τ hτ ha hb).h =
    (β_ _ _).hom ≫ tensorMap _ (whiskerLeft_uncurry τ hτ) := (rfl)

/-- The homotopy lies over the nerve of the indexing category. -/
@[reassoc]
lemma weightedNerveHomotopy_h_π :
    (weightedNerveHomotopy τ hτ ha hb).h ≫ π Ψ = fst _ _ ≫ π Φ := by
  rw [weightedNerveHomotopy_h, Category.assoc, tensorMap_π, braiding_hom_snd_assoc]

/-- The homotopy is an equivalence. -/
lemma isEquivalence_component_weightedNerveHomotopy (x : Φ.weightedNerve _⦋0⦌) :
    ((weightedNerveHomotopy τ hτ ha hb).component x).IsEquivalence := by
  obtain ⟨c, x, rfl⟩ : ∃ c x', (ι Φ c).app _ x' = x :=
    ⟨_, _, (vertexEquiv_symm_apply _).symm.trans ((vertexEquiv Φ).symm_apply_apply x)⟩
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    ((isEquivalence_component_homotopy (τ c) x).map (ι Ψ c))
  rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
    homotopy_h, weightedNerveHomotopy_h, Category.assoc, Category.assoc,
    ← whiskerLeft_ι_tensorMap _ (whiskerLeft_uncurry τ hτ),
    ← BraidedCategory.braiding_naturality_left_assoc,
    lift_whiskerRight_assoc, SSet.const_comp]

/-- If the family of equivalences is constant along a natural transformation `α`, then so is the
homotopy. -/
lemma whiskerRight_weightedNerveHomotopy_h (α : Θ ⟶ Φ)
    (hα : ∀ c, α.app c ≫ τ c = (α ≫ a).app c ≫ isom.const _) :
    weightedNerve.map α ▷ _ ≫ (weightedNerveHomotopy τ hτ ha hb).h =
      fst _ _ ≫ weightedNerve.map (α ≫ a) := by
  have h (c : B) : Δ[1] ◁ α.app c ≫ uncurry (τ c ≫ (isom _).ι) = snd _ _ ≫ (α ≫ a).app c := by
    rw [← uncurry_natural_left, ← Category.assoc, hα, Category.assoc, uncurry_natural_left,
      const_ι, uncurry_curry, whiskerLeft_snd]
  have hθ' {c c' : B} (f : c ⟶ c') : Δ[1] ◁ Θ.map f ≫ snd _ _ ≫ (α ≫ a).app c' =
      (snd _ _ ≫ (α ≫ a).app c) ≫ Ψ.map f := by
    rw [whiskerLeft_snd_assoc, NatTrans.naturality, Category.assoc]
  rw [weightedNerveHomotopy_h, BraidedCategory.braiding_naturality_left_assoc,
    whiskerLeft_map_tensorMap _ _ α hθ' h, tensorMap_eq_snd_comp _ hθ' (α ≫ a) fun _ ↦ rfl,
    braiding_hom_snd_assoc]

end SSet.isom

end
