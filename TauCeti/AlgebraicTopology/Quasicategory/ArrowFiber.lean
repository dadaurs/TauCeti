/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Arrow
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.BoundaryOne
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Op

/-!
# Arrows with a fixed end

Let `X` be a quasicategory and let `y` be an object of `X`. The arrows of `X` with source `y` form
the fibre `P` of `Fun(Δ[1], X) ⟶ X` at `y`, where the map is evaluation at the source. We show that
the target `P ⟶ X` is a left fibration (`SSet.leftFibration_comp_evalAt_one`), that the source is a
right fibration on the arrows with target `y` (`SSet.rightFibration_comp_evalAt_zero`), and that the
identity of `y` is terminal among the latter (`SSet.isTerminalVertex_of_isPullback_evalAt_one`).
So these arrows are a second model of the slice of `X` over `y`; the first one is `SSet.slice`.

The statements are for any pullback square, so that they apply to the values of a diagram of
pullbacks.

## Main results

* `SSet.leftFibration_comp_evalAt_one`, `SSet.rightFibration_comp_evalAt_zero`: arrows with a fixed
  source, respectively target, form a left, respectively right, fibration.
* `SSet.isTerminalVertex_of_isPullback_evalAt_one`: the identity is terminal among the arrows with
  a fixed target.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 2.1.2.2 and Proposition 4.2.1.5.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X P : SSet.{u}}

/-- Lifting along the restriction `Fun(K, X) ⟶ Fun(T, X)` amounts to extending maps along the
inclusion of `(A × K) ∪ (Z × T)`. -/
private lemma exists_lift_pre_of_unionProd {Z K : SSet.{u}} (A : Z.Subcomplex) (T : K.Subcomplex)
    (t : (A : SSet) ⟶ (ihom K).obj X) (b : Z ⟶ (ihom (T : SSet)).obj X)
    (w : t ≫ (pre T.ι).app X = A.ι ≫ b)
    (H : ∀ φ : (Subcomplex.unionProd A T : SSet) ⟶ X,
      Subcomplex.unionProd.ι₁ A T ≫ φ = (β_ _ _).hom ≫ uncurry b →
      ∃ ψ, (Subcomplex.unionProd A T).ι ≫ ψ = φ) :
    ∃ l : Z ⟶ (ihom K).obj X, A.ι ≫ l = t ∧ l ≫ (pre T.ι).app X = b := by
  have hpush := Subcomplex.unionProd.isPushout A T
  have w' : A.ι ▷ (T : SSet) ≫ (β_ _ _).hom ≫ uncurry b =
      (A : SSet) ◁ T.ι ≫ (β_ _ _).hom ≫ uncurry t := by
    have h := congrArg uncurry w
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc] at h
    rw [BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc, ← h, uncurry_eq]
  obtain ⟨ψ, hψ⟩ := H (hpush.desc _ _ w') (hpush.inl_desc _ _ _)
  refine ⟨curry ((β_ _ _).hom ≫ ψ), ?_, ?_⟩
  · rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
      ← Subcomplex.unionProd.ι₂_ι, Category.assoc, hψ, hpush.inr_desc,
      SymmetricCategory.symmetry_assoc, curry_uncurry]
  · rw [curry_pre_app, BraidedCategory.braiding_naturality_left_assoc,
      ← Subcomplex.unionProd.ι₁_ι, Category.assoc, hψ, hpush.inl_desc,
      SymmetricCategory.symmetry_assoc, curry_uncurry]

/-- **Arrows with a fixed source form a left fibration.** Here `P` is the category of arrows
of `X` with source `y`. A horn `Λ[n, 0]` in `P` extends because its first edge is constant at the
source, so that the prism over the horn has an invertible initial edge. -/
theorem leftFibration_comp_evalAt_one [X.Quasicategory] {a : P ⟶ (ihom Δ[1]).obj X} {y : X _⦋0⦌}
    {t : P ⟶ Δ[0]}
    (h : IsPullback a t (evalAt (stdSimplex.obj₀Equiv.symm 0) X) (const y)) :
    LeftFibration (a ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) X) := by
  have hv (i : Fin 2) : ∂Δ[1].ι.app _ (boundary.vertex 0 i) =
      (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) := boundary.vertex_val 0 i
  obtain ⟨e, he₀, he₁⟩ := exists_ihom_boundary_one (const y : X ⟶ X) (𝟙 X)
  have hae : a ≫ (pre ∂Δ[1].ι).app X = (a ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) X) ≫ e := by
    refine ihom_boundary_one_hom_ext fun i ↦ ?_
    rw [Category.assoc, pre_app_comp_evalAt, hv, Category.assoc, Category.assoc]
    fin_cases i
    · refine h.w.trans ?_
      refine Eq.trans ?_ (congrArg (fun r ↦ a ≫ evalAt _ X ≫ r) he₀.symm)
      simp
    · exact (Category.comp_id _).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (fun r ↦ a ≫ evalAt _ X ≫ r) he₁.symm))
  rw [leftFibration_iff_hasLiftingProperty]
  rintro (_ | m) i hi
  · fin_cases i; exact absurd hi (lt_irrefl _)
  refine ⟨fun {u v} sq ↦ ?_⟩
  obtain ⟨l, hl₁, hl₂⟩ := exists_lift_pre_of_unionProd Λ[m + 1, i] ∂Δ[1] (u ≫ a) (v ≫ e)
    (by rw [Category.assoc, hae, sq.w_assoc]) fun φ hφ ↦ by
      by_cases h0 : i = 0
      · subst h0
        let z : (Δ[m + 1] ⊗ (∂Δ[1] : SSet.{u})) _⦋1⦌ :=
          (stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _),
          (const (boundary.vertex 0 0) : (Δ[m + 1] : SSet.{u}) ⟶ _).app _
            (stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _)))
        have hz : ((Subcomplex.unionProd.ι₁ Λ[m + 1, 0] ∂Δ[1]).app _ z).val =
            (stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _), stdSimplex.const 1 0 _) := by
          have h₂ : (const (boundary.vertex 0 0) : (Δ[m + 1] : SSet.{u}) ⟶ _) ≫ ∂Δ[1].ι =
              const (stdSimplex.obj₀Equiv.symm 0) := by rw [const_comp, hv]
          refine Prod.ext rfl ((congrArg (fun g ↦ g.app _
            (stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _))) h₂).trans
              (stdSimplex.ext _ _ fun j ↦ ?_))
          rfl
        have hmem := hz ▸ ((Subcomplex.unionProd.ι₁ Λ[m + 1, 0] ∂Δ[1]).app _ z).property
        refine prodStdSimplex.exists_ext_unionProd_horn_zero φ hmem ?_
        have h₁ : φ.app _ ⟨_, hmem⟩ = (Edge.id y).edge := by
          have h₂ : (Subcomplex.unionProd.ι₁ Λ[m + 1, 0] ∂Δ[1]).app _ z = ⟨_, hmem⟩ :=
            Subtype.ext hz
          have h₃ : lift (𝟙 Δ[m + 1]) (const (boundary.vertex.{u} 0 0)) ≫
              Subcomplex.unionProd.ι₁ Λ[m + 1, 0] ∂Δ[1] ≫ φ = const y := by
            rw [hφ, lift_braiding_hom_assoc, ← comp_const v y, ← he₀, ← Category.assoc,
              ← curry_uncurry (v ≫ e), curry_evalAt, uncurry_curry]
          rw [← h₂]
          exact (congrArg (fun g ↦ g.app (Opposite.op ⦋1⦌)
            (stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _))) h₃).trans (const_app_one _ _)
        exact (Edge.isEquivalence_iff_of_edge_eq h₁.symm).1 (Edge.isEquivalence_id y)
      · have := innerAnodyneExtensions_unionProd_ι'.{u} Λ[m + 1, i] ∂Δ[1]
          (innerAnodyneExtensions.horn_ι (Fin.pos_iff_ne_zero.2 h0) hi) (terminal.from X)
            (mem_innerFibrations _)
        have sq' : CommSq φ (Subcomplex.unionProd Λ[m + 1, i] ∂Δ[1]).ι (terminal.from X)
          (terminal.from _) := ⟨terminal.hom_ext _ _⟩
        exact ⟨sq'.lift, sq'.fac_left⟩
  have hl₀ : l ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X =
      stdSimplex.isTerminalObj₀.from _ ≫ const y := by
    have := congrArg (· ≫ evalAt (boundary.vertex 0 0) X) hl₂
    simp only [Category.assoc, pre_app_comp_evalAt, hv, he₀, comp_const] at this
    rw [this, comp_const]
  refine ⟨⟨⟨h.lift l _ hl₀, h.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _), ?_⟩⟩⟩
  · rw [Category.assoc, h.lift_fst, hl₁]
  · have := congrArg (· ≫ evalAt (boundary.vertex 0 1) X) hl₂
    simp only [Category.assoc, pre_app_comp_evalAt, hv, he₁, Category.comp_id] at this
    rw [h.lift_fst_assoc, this]

/-- **Arrows with a fixed target form a right fibration.** This is
`SSet.leftFibration_comp_evalAt_one` for the opposite of `X`. -/
theorem rightFibration_comp_evalAt_zero [X.Quasicategory] {a : P ⟶ (ihom Δ[1]).obj X} {y : X _⦋0⦌}
    {t : P ⟶ Δ[0]}
    (h : IsPullback a t (evalAt (stdSimplex.obj₀Equiv.symm 1) X) (const y)) :
    RightFibration (a ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X) := by
  let φ : Δ[1] ≅ (Δ[1] : SSet.{u}).op := (stdSimplex.opIso ⦋1⦌).symm
  let E : ((ihom Δ[1]).obj X).op ≅ (ihom Δ[1]).obj X.op :=
    ihomOpIso _ _ ≪≫
      { hom := (pre φ.hom).app X.op
        inv := (pre φ.inv).app X.op
        hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, φ.inv_hom_id, pre_id, NatTrans.id_app]
        inv_hom_id := by
          rw [← NatTrans.comp_app, ← pre_map, φ.hom_inv_id, pre_id, NatTrans.id_app] }
  have hφ (i j : Fin 2) (hij : j = i.rev) : φ.hom.app _ (stdSimplex.obj₀Equiv.symm j) =
      opObjEquiv.symm (stdSimplex.obj₀Equiv.symm i) := by
    have h₁ : φ.inv.app _ (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm i)) =
        stdSimplex.obj₀Equiv.symm j := by
      subst hij
      exact stdSimplex.ext _ _ fun k ↦ rfl
    rw [← h₁, ← NatTrans.comp_app_apply, φ.inv_hom_id]
    rfl
  have hφ₀ : φ.hom.app _ (stdSimplex.obj₀Equiv.symm 0) =
      opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 1) := hφ 1 0 rfl
  have hφ₁ : φ.hom.app _ (stdSimplex.obj₀Equiv.symm 1) =
      opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0) := hφ 0 1 rfl
  have hE₀ : E.hom ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X.op =
      opFunctor.map (evalAt (stdSimplex.obj₀Equiv.symm 1) X) := by
    simp only [E, Iso.trans_hom, Category.assoc, pre_app_comp_evalAt, hφ₀,
      ihomOpIso_hom_comp_evalAt]
  have hE₁ : E.hom ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) X.op =
      opFunctor.map (evalAt (stdSimplex.obj₀Equiv.symm 0) X) := by
    simp only [E, Iso.trans_hom, Category.assoc, pre_app_comp_evalAt, hφ₁,
      ihomOpIso_hom_comp_evalAt]
  rw [← leftFibration_opFunctor_map_iff, Functor.map_comp, ← hE₁, ← Category.assoc]
  refine leftFibration_comp_evalAt_one (y := opObjEquiv.symm y)
    (t := opFunctor.map t ≫ (stdSimplex.opIso ⦋0⦌).hom) ?_
  refine (h.map opFunctor).of_iso (Iso.refl _) E (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.comp_id _).trans hE₀.symm
  · refine (Category.comp_id _).trans ((opFunctor_map_const _).trans (comp_const _ _).symm)

/-- The pointwise maximum of two maps to `Δ[1]`. -/
private noncomputable def maxMap : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ((stdSimplex.asOrderHom x.1) ⊔ (stdSimplex.asOrderHom x.2)))

private lemma maxMap_apply {n : ℕ} (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) (j : Fin (n + 1)) :
    (maxMap.app _ x : (Δ[1] : SSet.{u}) _⦋n⦌) j = max (x.1 j) (x.2 j) :=
  rfl

private lemma lift_const_one_left {W : SSet.{u}} (f : W ⟶ Δ[1]) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) f ≫ maxMap =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  ext n x
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  exact stdSimplex.ext _ _ fun j ↦ (maxMap_apply _ j).trans (max_eq_left (Fin.le_last _))

private lemma lift_const_one_right {W : SSet.{u}} (f : W ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 1)) ≫ maxMap =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  ext n x
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  exact stdSimplex.ext _ _ fun j ↦ (maxMap_apply _ j).trans (max_eq_right (Fin.le_last _))

private lemma lift_const_zero_right {W : SSet.{u}} (f : W ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 0)) ≫ maxMap = f := by
  ext n x
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  exact stdSimplex.ext _ _ fun j ↦ (maxMap_apply _ j).trans (max_eq_left (Fin.zero_le _))

/-- **The identity is terminal among the arrows with a fixed target.** The arrows
`φ : x ⟶ y` contract to the identity of `y` by restricting `φ` along the maps
`Δ[1] ⟶ Δ[1]`, `t ↦ max t s`. -/
theorem isTerminalVertex_of_isPullback_evalAt_one [X.Quasicategory] {a : P ⟶ (ihom Δ[1]).obj X}
    {y : X _⦋0⦌} {t : P ⟶ Δ[0]}
    (h : IsPullback a t (evalAt (stdSimplex.obj₀Equiv.symm 1) X) (const y)) {s : P _⦋0⦌}
    (hs : a.app _ s = (ihomObj₀Equiv _ _).symm (const y)) :
    P.IsTerminalVertex s := by
  have := rightFibration_comp_evalAt_zero h
  have : P.Quasicategory := quasicategory_of_innerFibration
    (a ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X)
  let K : P ⊗ Δ[1] ⟶ (ihom Δ[1]).obj X :=
    curry (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ maxMap) ≫
      (β_ _ _).hom ≫ uncurry a)
  have hK {Z : SSet.{u}} (p : Z ⟶ P) (r : Z ⟶ Δ[1]) : lift p r ≫ K =
      curry (lift (snd _ _ ≫ p) (lift (fst _ _) (snd _ _ ≫ r) ≫ maxMap) ≫
        (β_ _ _).hom ≫ uncurry a) := by
    rw [← curry_natural_left]
    simp [comp_lift_assoc]
  have ha₁ {Z : SSet.{u}} (p : Z ⟶ P) :
      lift p (const (stdSimplex.obj₀Equiv.symm 1)) ≫ (β_ _ _).hom ≫ uncurry a = const y := by
    rw [lift_braiding_hom_assoc, ← comp_const p y, ← comp_const t y, ← h.w, ← curry_uncurry a,
      curry_evalAt, uncurry_curry, comp_lift_assoc, comp_const, Category.comp_id]
  have hK₁ : K ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) X = const y := by
    rw [curry_evalAt, comp_lift_assoc, comp_lift_assoc, lift_fst, lift_snd_assoc, lift_snd_assoc,
      Category.id_comp, Category.id_comp, lift_const_one_left, ha₁]
  let H : P ⊗ Δ[1] ⟶ P := h.lift K (stdSimplex.isTerminalObj₀.from _) (by rw [hK₁, comp_const])
  have hH : H ≫ a = K := h.lift_fst _ _ _
  have hsa {Z : SSet.{u}} : (const s : Z ⟶ P) ≫ a = curry (const y) := by
    rw [const_comp, hs, const_ihomObj₀Equiv_symm, comp_const]
  refine isTerminalVertex_of_contraction s H
    (h.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (h.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (h.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  · rw [Category.assoc, hH, ι₀, hK, comp_const, lift_const_zero_right]
    have h₁ : lift (snd Δ[1] P ≫ 𝟙 P) (fst _ _) ≫ (β_ _ _).hom ≫ uncurry a = uncurry a := by
      rw [lift_braiding_hom_assoc, Category.comp_id, lift_fst_snd, Category.id_comp]
    rw [h₁, curry_uncurry, Category.id_comp]
  · rw [Category.assoc, hH, ι₁, hK, comp_const, lift_const_one_right, ha₁, hsa]
  · rw [Category.assoc, hH, hK, hsa]
    refine congrArg curry ?_
    have h₁ : lift (snd Δ[1] Δ[1] ≫ const s)
        (lift (fst _ _) (snd _ _ ≫ 𝟙 _) ≫ maxMap) ≫ (β_ _ _).hom ≫ uncurry a =
        lift (lift (fst _ _) (snd _ _) ≫ maxMap) (snd _ _) ≫ uncurry (const s ≫ a) := by
      rw [uncurry_natural_left, lift_whiskerLeft_assoc, lift_braiding_hom_assoc, Category.comp_id]
    rw [h₁, hsa, uncurry_curry, comp_const]

end SSet
