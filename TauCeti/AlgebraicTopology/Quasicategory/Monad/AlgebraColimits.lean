/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.Algebras
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Conservative
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence

/-!
# The quasicategory of algebras over a coherent monad

Let `T` be a homotopy coherent monad on a quasicategory `X`. This file deduces from the extension
theorem `SSet.CoherentMonad.algebras.exists_extension` that the simplicial set of algebras over `T`
is a quasicategory, that the forgetful functor `U : T.algebras ⟶ X` is conservative, and that `U`
creates the colimits which are preserved by all the powers `T^c` of the monad. These are the
formal properties of the forgetful functor in the Barr-Beck-Lurie theorem; see Lurie,
*Higher Algebra*, §4.2.3 for the analogous results on modules, and Riehl and Verity, *Homotopy
coherent adjunctions and the formal theory of monads*, §6.3.

## Main results

* `SSet.CoherentMonad.algebras.quasicategory`: algebras form a quasicategory.
* `SSet.CoherentMonad.algebras.isEquivalence_map_forget_iff`: the forgetful functor is
  conservative.
* `SSet.CoherentMonad.algebras.isColimitCocone_of_forall_pow`: a cocone of algebras is a colimit
  cocone if its underlying cocone is a colimit cocone which is preserved by the powers of `T`.
* `SSet.CoherentMonad.algebras.exists_isColimitCocone_of_forall_pow`: such colimits are created by
  the forgetful functor.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  MonoidalClosed

namespace SSet.CoherentMonad.algebras

variable {X : SSet.{u}} {T : CoherentMonad X}

/-- Every cocone in the terminal simplicial set is a colimit cocone. -/
private lemma isColimitCocone_toUnit {K : SSet.{u}} (φ : join K Δ[0] ⟶ 𝟙_ SSet.{u}) :
    IsColimitCocone φ :=
  isColimitCocone_of_exists_extension fun _ _ _ _ _ ↦
    ⟨toUnit _, toUnit_unique _ _, toUnit_unique _ _⟩

/-- The values of a family of simplices whose boundary has vertices of the form `T^c v`. -/
private lemma exists_comp_evalAt_eq {A B : SSet.{u}} {i : A ⟶ B} {v : B ⟶ X} {n : ℕ}
    {a : A ⟶ (ihom Δ[n + 1]).obj X} {b : B ⟶ (ihom (∂Δ[n + 1] : SSet)).obj X}
    (h : a ≫ (pre ∂Δ[n + 1].ι).app X = i ≫ b)
    (hb : ∀ j, ∃ c, b ≫ evalAt (boundary.vertex n j) X = v ≫ T.pow c)
    (s : (Δ[n + 1] : SSet.{u}) _⦋0⦌) : ∃ c, a ≫ evalAt s X = i ≫ v ≫ T.pow c := by
  obtain ⟨c, hc⟩ := hb (stdSimplex.obj₀Equiv s)
  have hs : ∂Δ[n + 1].ι.app _ (boundary.vertex n (stdSimplex.obj₀Equiv s)) = s :=
    (boundary.vertex_val n _).trans (Equiv.symm_apply_apply _ _)
  refine ⟨c, ?_⟩
  rw [← hc, ← reassoc_of% h, pre_app_comp_evalAt, hs]

/-- Algebras over a homotopy coherent monad on a quasicategory form a quasicategory. -/
instance quasicategory [X.Quasicategory] : (T.algebras : SSet).Quasicategory where
  hornFilling' n i σ h₀ hn := by
    obtain ⟨v, hv⟩ := Quasicategory.hornFilling h₀ hn (σ ≫ T.forget)
    obtain ⟨w, hw, -⟩ := exists_extension Λ[n + 2, i].ι σ v hv.symm fun m a b hab _ _ ↦ by
      have := (mem_innerFibrations ((pre ∂Δ[m + 1].ι).app X)) _
        (horn_ι_mem_innerHornInclusions h₀ hn)
      have sq : CommSq a Λ[n + 2, i].ι ((pre ∂Δ[m + 1].ι).app X) b := ⟨hab⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    exact ⟨w, hw.symm⟩

/-- The forgetful functor from algebras is conservative. -/
theorem isEquivalence_map_forget_iff [X.Quasicategory] {x y : (T.algebras : SSet) _⦋0⦌}
    (e : Edge x y) : (e.map T.forget).IsEquivalence ↔ e.IsEquivalence := by
  refine ⟨fun he ↦ (Edge.isEquivalence_iff_hornFilling_zero e).2 fun n σ hσ ↦ ?_, fun h ↦ h.map _⟩
  obtain ⟨v, hv⟩ := Quasicategory.hornFilling_zero (σ ≫ T.forget)
    ((Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := e.map T.forget)
      (congrArg (T.forget.app _) hσ)).2 he)
  obtain ⟨w, hw, -⟩ := exists_extension Λ[n + 2, 0].ι σ v hv.symm fun m a b hab hb _ ↦ by
    have hf : (Edge.mk' (a.app _
        (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsEquivalence := by
      rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
      intro s
      obtain ⟨c, hc⟩ := exists_comp_evalAt_eq hab hb s
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (he.map (T.pow c))
      rw [← Category.assoc, ← hv] at hc
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hc _) _).trans ?_
      exact congrArg (fun z ↦ (T.pow c).app _ (T.forget.app _ z)) hσ
    obtain ⟨l, hl, hl'⟩ := (hf.isCoCartesian ((pre ∂Δ[m + 1].ι).app X)).exists_lift_horn_zero a rfl
      b hab
    exact ⟨l, hl, hl'⟩
  exact ⟨w, hw.symm⟩

/-- The forgetful functor from algebras reflects isomorphisms in the homotopy category. -/
instance reflectsIsomorphisms_forget [X.Quasicategory] :
    (mapHomotopyCategory T.forget).ReflectsIsomorphisms :=
  (reflectsIsomorphisms_mapHomotopyCategory_iff _).2 fun _ _ e ↦
    (isEquivalence_map_forget_iff e).1

/-- A cocone of algebras is a colimit cocone if the underlying cocone is a colimit cocone and stays
one after applying the powers of the monad. -/
theorem isColimitCocone_of_forall_pow [X.Quasicategory] {K : SSet.{u}}
    {φ : join K Δ[0] ⟶ T.algebras} (h : ∀ c, IsColimitCocone (φ ≫ T.forget ≫ T.pow c)) :
    IsColimitCocone φ := by
  refine isColimitCocone_of_exists_extension fun n a b ha hab ↦ ?_
  let P := pushout (join.map (join.inl K Δ[0]) (𝟙 (∂Δ[n] : SSet))) (join.map (𝟙 K) ∂Δ[n].ι)
  let u : P ⟶ join (join K Δ[0]) Δ[n] := pushout.desc (join.map (𝟙 _) ∂Δ[n].ι)
    (join.map (join.inl K Δ[0]) (𝟙 _)) (by simp [← join.map_comp])
  let t : P ⟶ T.algebras := pushout.desc a b hab
  have hu : pushout.inl _ _ ≫ u = join.map (𝟙 _) ∂Δ[n].ι := pushout.inl_desc _ _ _
  have hu' : pushout.inr _ _ ≫ u = join.map (join.inl K Δ[0]) (𝟙 _) := pushout.inr_desc _ _ _
  have ht : join.inl _ _ ≫ pushout.inl _ _ ≫ t = φ := by rw [pushout.inl_desc, ha]
  -- Extend the underlying map first.
  have h₀ : IsColimitCocone (φ ≫ T.forget) := by simpa using h 0
  have sq : CommSq (t ≫ T.forget) u (toUnit X) (toUnit _) := ⟨toUnit_unique _ _⟩
  have : InnerFibration (toUnit X) :=
    (quasicategory_iff_of_isTerminal _ isTerminalTensorUnit).1 inferInstance
  have := IsColimitCocone.hasLift (p := toUnit X) (K := K) (j := ∂Δ[n].ι)
     (IsPushout.of_hasPushout _ _) hu hu' sq
    (by rwa [reassoc_of% ht]) (isColimitCocone_toUnit _)
  obtain ⟨v, hv'⟩ : ∃ v, u ≫ v = t ≫ T.forget := ⟨sq.lift, sq.fac_left⟩
  have hv : join.inl _ _ ≫ v = φ ≫ T.forget := by
    rw [← ht, Category.assoc, Category.assoc, ← hv', reassoc_of% hu, join.inl_map_assoc,
      Category.id_comp]
  obtain ⟨w, hw, -⟩ := exists_extension u t v hv' fun m a' b' hab' hb' _ ↦ by
    have sq' : CommSq a' u ((pre ∂Δ[m + 1].ι).app X) b' := ⟨hab'⟩
    have := IsColimitCocone.hasLift (K := K) (j := ∂Δ[n].ι)
      (IsPushout.of_hasPushout _ _) hu hu' sq'
      (isColimitCocone_of_forall_evalAt _ fun s ↦ by
        obtain ⟨c, hc⟩ := exists_comp_evalAt_eq hab' hb' s
        rw [Category.assoc, Category.assoc, hc, reassoc_of% hv', reassoc_of% ht]
        exact h c)
      (isColimitCocone_of_forall_evalAt _ fun s ↦ by
        obtain ⟨j, rfl⟩ : ∃ j, boundary.vertex m j = s :=
          ⟨stdSimplex.obj₀Equiv s.val, Subtype.ext
            ((boundary.vertex_val m _).trans (Equiv.symm_apply_apply _ _))⟩
        obtain ⟨c, hc⟩ := hb' j
        rw [Category.assoc, hc, reassoc_of% hv]
        exact h c)
    exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  exact ⟨w, by rw [← hu, Category.assoc, hw, pushout.inl_desc],
    by rw [← hu', Category.assoc, hw, pushout.inr_desc]⟩

/-- **Creation of colimits.** A diagram of algebras has a colimit if the underlying diagram has a
colimit which is preserved by the powers of the monad, and every such colimit cocone lifts to a
colimit cocone of algebras. -/
theorem exists_isColimitCocone_of_forall_pow [X.Quasicategory] {K : SSet.{u}}
    (p : K ⟶ T.algebras) (ψ : join K Δ[0] ⟶ X) (hψ : join.inl _ _ ≫ ψ = p ≫ T.forget)
    (h : ∀ c, IsColimitCocone (ψ ≫ T.pow c)) :
    ∃ φ : join K Δ[0] ⟶ T.algebras,
      join.inl _ _ ≫ φ = p ∧ φ ≫ T.forget = ψ ∧ IsColimitCocone φ := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_extension (join.inl K Δ[0]) p ψ hψ fun m a b hab hb _ ↦ by
    have ha (s : (Δ[m + 1] : SSet.{u}) _⦋0⦌) : ∃ θ : join K Δ[0] ⟶ X,
        join.inl _ _ ≫ θ = a ≫ evalAt s X ∧ IsColimitCocone θ := by
      obtain ⟨c, hc⟩ := exists_comp_evalAt_eq hab hb s
      exact ⟨_, hc.symm, h c⟩
    obtain ⟨θ, hθ, hθ'⟩ := (exists_isColimitCocone_iff a).2
      (coslice.exists_isColimit_of_forall_evalAt fun s ↦ (exists_isColimitCocone_iff _).1 (ha s))
    obtain ⟨l, -, hl, hl'⟩ := exists_isColimitCocone_lift (p := (pre ∂Δ[m + 1].ι).app X) hθ hθ'
      (isColimitCocone_of_forall_evalAt _ fun s ↦ by
        rw [Category.assoc, pre_app_comp_evalAt]
        exact hθ'.comp_evalAt (fun s ↦ by rw [hθ]; exact ha s) _)
      (ψ := b) (isColimitCocone_of_forall_evalAt _ fun s ↦ by
        obtain ⟨j, rfl⟩ : ∃ j, boundary.vertex m j = s :=
          ⟨stdSimplex.obj₀Equiv s.val, Subtype.ext
            ((boundary.vertex_val m _).trans (Equiv.symm_apply_apply _ _))⟩
        obtain ⟨c, hc⟩ := hb j
        rw [hc]
        exact h c) hab.symm
    exact ⟨l, hl, hl'⟩
  exact ⟨φ, hφ, hφ', isColimitCocone_of_forall_pow fun c ↦ by
    rw [← Category.assoc, hφ']; exact h c⟩

end SSet.CoherentMonad.algebras
