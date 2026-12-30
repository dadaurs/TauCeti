/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SegalPushforward
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer

/-!
# Properties closed under the tensor product

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory with tensor product `t : C × C ⟶ C`.
A property `P` of the objects of `C` which is closed under equivalences is closed under the tensor
product, in the sense that it defines a symmetric monoidal subcategory, when the unit has `P` and
`t(a, b)` has `P` as soon as `a` and `b` have `P`. We also show that `t` is symmetric.

## Main results

* `SSet.IsTensorFunctor.swap`: the tensor product is symmetric.
* `SSet.IsTensorFunctor.isTensorClosed`: closure under the tensor product, from the unit and the
  functor `t`.
* `SSet.IsTensorFunctor.prop_app`, `SSet.SymmetricMonoidal.IsTensorClosed.prop_unit`: the converse.

## References

* J. Lurie, *Higher Algebra*, Proposition 2.2.1.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  SSet.SymmetricMonoidal

namespace SSet

/-- Equivalent functors have equivalent values. -/
lemma EquivalentFunctors.prop_app {W C : SSet.{u}} [Quasicategory C] {f g : W ⟶ C}
    (h : EquivalentFunctors f g) {P : C _⦋0⦌ → Prop} (hP : IsClosedUnderEquivalences P) {x : W _⦋0⦌}
    (hx : P (f.app _ x)) : P (g.app _ x) := by
  obtain ⟨G, hG⟩ := h.exists_homotopy
  exact isClosedUnderEquivalences_iff.1 hP _ (hG x) hx

variable {X W : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

/-- The maps of the strict model are pushforwards. -/
lemma strictModel.isCoCartesianPushforward_map [CoCartesianFibration q] {m n : FinPointed.{u}}
    (f : m ⟶ n) (σ : W ⟶ (strictModel q).obj m) :
    IsCoCartesianPushforward q (s := m.vertex) (t := n.vertex) (nerve.edgeMk f)
      (σ ≫ strictModel.eval q m ≫ (fiber q m.vertex).ι)
      (σ ≫ (strictModel q).map f ≫ strictModel.eval q n) := by
  obtain ⟨F⟩ := CoCartesianFibration.exists_transport q (nerve.edgeMk f)
  have : Quasicategory (fiber q (nerveEquiv.symm n) : SSet) := inferInstanceAs
    (Quasicategory (fiber q n.vertex : SSet))
  have h := (F.isCoCartesianPushforward (σ ≫ strictModel.eval q m)).of_equivalentFunctors
    (g' := σ ≫ (strictModel q).map f ≫ strictModel.eval q n) (by
      rw [Category.assoc]
      exact (EquivalentFunctors.iff_exists_edge.2
        (strictModel.exists_isEquivalence_map_eval q f F)).comp_left σ)
  rwa [Category.assoc] at h

/-- The target of a coCartesian edge has a property when the pushforward has it. -/
lemma IsCoCartesianPushforward.prop_basePoint [CoCartesianFibration q] {n : FinPointed.{u}}
    {f : n ⟶ .mk 1} {s : W ⟶ X} {g : W ⟶ (fiber q (FinPointed.mk 1).vertex : SSet)}
    (h : IsCoCartesianPushforward q (nerve.edgeMk f) s g)
    {P : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌ → Prop} (hP : IsClosedUnderEquivalences P)
    {x : W _⦋0⦌} {z : X _⦋0⦌} {k : Edge (s.app _ x) z} (hk : k.IsCoCartesian q)
    (hk' : (k.map q).edge = (nerve.edgeMk f).edge) (hz : q.app _ z = (FinPointed.mk 1).vertex) :
    P (fiber.basePoint q hz) ↔ P (g.app _ x) := by
  obtain ⟨c, hc, hc'⟩ := h.exists_edge x
  have hx : fiber.basePoint q (fiber.app_coe_obj₀ q (g.app _ x)) = g.app _ x :=
    Subtype.ext (fiber.coe_basePoint _ _)
  constructor
  · intro H
    rw [← hx]
    exact hP.prop_of_isCoCartesian hk hc (hk'.trans hc'.symm) hz _ H
  · intro H
    rw [← hx] at H
    exact hP.prop_of_isCoCartesian hc hk (hc'.trans hk'.symm) _ hz H

/-- An object of `C^⊗` lies in the full subcategory defined by `P` if and only if its components
have `P`. -/
lemma mem_fullSubcategory_iff_of_isCoCartesianPushforward [CoCartesianFibration q]
    {n : FinPointed.{u}} {s : W ⟶ X}
    {g : Fin n.len → (W ⟶ (fiber q (FinPointed.mk 1).vertex : SSet))}
    (h : ∀ i, IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.ρ i)) s (g i))
    (hs : s ≫ q = const n.vertex)
    {P : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌ → Prop} (hP : IsClosedUnderEquivalences P)
    (x : W _⦋0⦌) :
    s.app _ x ∈ (fullSubcategory q P).obj (op ⦋0⦌) ↔ ∀ i, P ((g i).app _ x) := by
  refine ⟨fun H i ↦ ?_, fun H ↦ (mem_fullSubcategory_obj_zero_iff _).2 fun z f hf hi hz ↦ ?_⟩
  · obtain ⟨c, hc, hc'⟩ := (h i).exists_edge x
    refine ((h i).prop_basePoint hP hc hc' (fiber.app_coe_obj₀ q _)).1 ?_
    exact (mem_fullSubcategory_obj_zero_iff _).1 H c hc
      ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hc').2
        ((FinPointed.inert_iff _).2 (FinPointed.isInert_ρ i))) _
  · have hy : q.app _ (s.app _ x) = n.vertex :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) x
    obtain ⟨φ, hφ⟩ := nerve.exists_edge_eq_edgeMk (f.map q) hy hz
    obtain ⟨i, rfl⟩ := ((FinPointed.inert_iff φ).1
      ((nerve.morphismProperty_edge_hom_iff FinPointed.inert hφ).1 hi)).exists_eq_ρ
    exact ((h i).prop_basePoint hP hf hφ hz).2 (H i)

namespace IsTensorFunctor

variable {t : (fiber q (FinPointed.mk 1).vertex : SSet) ⊗ (fiber q (FinPointed.mk 1).vertex : SSet) ⟶
  (fiber q (FinPointed.mk 1).vertex : SSet)}
  {P : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌ → Prop}

/-- **Closure under the tensor product.** A property which holds for the unit and for the tensor
product of two objects with this property is closed under the tensor product. -/
theorem isTensorClosed [SymmetricMonoidal q] (ht : IsTensorFunctor q t)
    (hP : IsClosedUnderEquivalences P)
    (unit : ∀ (s : Δ[0] ⟶ X) (g : Δ[0] ⟶ (fiber q (FinPointed.mk 1).vertex : SSet)),
      IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.fold (.mk 0))) s g → P (yonedaEquiv g))
    (tensor : ∀ a b, P a → P b → P (t.app _ (a, b))) : IsTensorClosed q P := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : Quasicategory (fiber q (FinPointed.mk 1).vertex : SSet) := inferInstance
  have key {n : FinPointed.{u}} {y : X _⦋0⦌} (hy : q.app _ y = n.vertex) (f : n ⟶ .mk 1) :
      ∃ g, IsCoCartesianPushforward q (nerve.edgeMk f) (const (X := Δ[0]) y) g := by
    obtain ⟨T⟩ := CoCartesianFibration.exists_transport q (nerve.edgeMk f)
    have h := T.isCoCartesianPushforward (const (X := Δ[0]) (fiber.basePoint q hy))
    rw [const_comp] at h
    refine ⟨_, (congrArg (fun y ↦ IsCoCartesianPushforward q (nerve.edgeMk f)
      (const (X := Δ[0]) y) _) (fiber.coe_basePoint q hy)).mp h⟩
  let x : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  have hx (y : X _⦋0⦌) : (const (X := Δ[0]) y).app _ x = y :=
    congrArg Prod.snd (lift_id_const_app_zero y x)
  refine isTensorClosed_of_unit_of_tensor hP (fun y z hy f hf hf' hz ↦ ?_)
    fun y z hyP hy f hf hf' hz ↦ ?_
  · obtain ⟨g, hg⟩ := key hy (FinPointed.fold (.mk 0))
    exact (hg.prop_basePoint hP (x := x)
      (k := f.ofEq (hx y).symm rfl) (hf.of_edge_eq rfl) hf' hz).2 (unit _ _ hg)
  · obtain ⟨g, hg⟩ := key hy (FinPointed.fold (.mk 2))
    obtain ⟨g₀, hg₀⟩ := key hy (FinPointed.ρ (n := .mk 2) (0 : Fin 2))
    obtain ⟨g₁, hg₁⟩ := key hy (FinPointed.ρ (n := .mk 2) (1 : Fin 2))
    have h := (mem_fullSubcategory_iff_of_isCoCartesianPushforward (n := .mk 2) (g := ![g₀, g₁])
      (Fin.forall_fin_two.2 ⟨hg₀, hg₁⟩) hg.comp_eq hP x).1
        (by rwa [hx])
    refine (hg.prop_basePoint hP (x := x)
      (k := f.ofEq (hx y).symm rfl) (hf.of_edge_eq rfl) hf' hz).2 ?_
    refine (ht.equivalentFunctors hg₀ hg₁ hg).symm.prop_app hP ?_
    exact tensor _ _ (h (0 : Fin 2)) (h (1 : Fin 2))

/-- A property closed under the tensor product holds for the tensor product of two objects with
this property. -/
theorem prop_app [CoCartesianFibration q] (ht : IsTensorFunctor q t)
    (hP : IsClosedUnderEquivalences P)
    (h : IsTensorClosed q P) {a b : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌} (ha : P a)
    (hb : P b) : P (t.app _ (a, b)) := by
  obtain ⟨s, h₀, h₁, h₂⟩ := ht
  obtain ⟨c, hc, hc'⟩ := h₂.exists_edge (a, b)
  refine (h₂.prop_basePoint hP hc hc' (fiber.app_coe_obj₀ q _)).1 ?_
  refine isTensorClosed_iff.1 h ?_ c hc ?_ _
  · exact (mem_fullSubcategory_iff_of_isCoCartesianPushforward (n := .mk 2)
      (g := ![fst _ _, snd _ _]) (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) h₂.comp_eq hP (a, b)).2
        (Fin.forall_fin_two.2 ⟨ha, hb⟩)
  · exact (nerve.morphismProperty_edge_hom_iff FinPointed.active hc').2
      ((FinPointed.active_iff _).2 (FinPointed.isActive_fold _))

/-- **The tensor product is symmetric.** -/
theorem swap [SymmetricMonoidal q] (ht : IsTensorFunctor q t) :
    EquivalentFunctors t (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ t) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have ht' := ht
  obtain ⟨s, h₀, h₁, h₂⟩ := ht'
  obtain ⟨σ, -, h⟩ := strictModel.exists_lift (m := .mk 2) s h₂.comp_eq
  let τ : FinPointed.mk.{u} 2 ⟶ .mk 2 := FinPointed.Hom.mk (Equiv.swap (1 : Fin 3) 2) (by decide)
  have hτ₀ : τ ≫ FinPointed.ρ (n := .mk 2) (0 : Fin 2) = FinPointed.ρ (n := .mk 2) (1 : Fin 2) :=
    FinPointed.hom_ext fun i ↦ by
      rw [FinPointed.comp_toFun, FinPointed.ρ_toFun, FinPointed.ρ_toFun]
      revert i
      decide
  have hτ₁ : τ ≫ FinPointed.ρ (n := .mk 2) (1 : Fin 2) = FinPointed.ρ (n := .mk 2) (0 : Fin 2) :=
    FinPointed.hom_ext fun i ↦ by
      rw [FinPointed.comp_toFun, FinPointed.ρ_toFun, FinPointed.ρ_toFun]
      revert i
      decide
  have hτ : τ ≫ FinPointed.fold (.mk 2) = FinPointed.fold (.mk 2) :=
    FinPointed.hom_ext fun i ↦ by
      rw [FinPointed.comp_toFun, FinPointed.fold_toFun, FinPointed.fold_toFun]
      revert i
      decide
  have key {f g : FinPointed.mk.{u} 2 ⟶ .mk 1} (hfg : τ ≫ f = g)
      {k : _ ⟶ (fiber q (FinPointed.mk 1).vertex : SSet)}
      (hk : IsCoCartesianPushforward q (nerve.edgeMk g) s k) :
      IsCoCartesianPushforward q (s := (FinPointed.mk 2).vertex) (nerve.edgeMk f)
        ((σ ≫ (strictModel q).map τ) ≫ strictModel.eval q _ ≫ (fiber q (FinPointed.mk 2).vertex).ι)
        k := by
    refine (strictModel.isCoCartesianPushforward_map f _).of_equivalentFunctors ?_
    refine .trans (.of_eq ?_) (h g k hk)
    rw [← hfg, Functor.map_comp, Category.assoc, Category.assoc]
  exact ht.equivalentFunctors (key hτ₀ h₁) (key hτ₁ h₀) (key hτ h₂)

end IsTensorFunctor

/-- The objects of `C^⊗` over `⟨0⟩` have equivalent pushforwards along `⟨0⟩ ⟶ ⟨1⟩`: the unit is
unique. -/
lemma equivalentFunctors_unit [SymmetricMonoidal q] {s s' : W ⟶ X}
    {g g' : W ⟶ (fiber q (FinPointed.mk 1).vertex : SSet)}
    (hg : IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.fold (.mk 0))) s g)
    (hg' : IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.fold (.mk 0))) s' g') :
    EquivalentFunctors g g' :=
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  SymmetricMonoidal.isSegal.equivalentFunctors_of_pushforwards (n := .mk 0) (g := Fin.elim0)
    (g' := Fin.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) hg.comp_eq hg'.comp_eq
      _ hg hg'

/-- The unit has every property which is closed under the tensor product. -/
theorem SymmetricMonoidal.IsTensorClosed.prop_unit [CoCartesianFibration q]
    {P : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌ → Prop} (h : IsTensorClosed q P)
    (hP : IsClosedUnderEquivalences P)
    {s : W ⟶ X} {g : W ⟶ (fiber q (FinPointed.mk 1).vertex : SSet)}
    (hg : IsCoCartesianPushforward q (nerve.edgeMk (FinPointed.fold (.mk 0))) s g) (x : W _⦋0⦌) :
    P (g.app _ x) := by
  obtain ⟨c, hc, hc'⟩ := hg.exists_edge x
  refine (hg.prop_basePoint hP hc hc' (fiber.app_coe_obj₀ q _)).1 ?_
  refine isTensorClosed_iff.1 h ?_ c hc ?_ _
  · exact (mem_fullSubcategory_iff_of_isCoCartesianPushforward (n := .mk 0) (g := Fin.elim0)
      (fun i ↦ i.elim0) hg.comp_eq hP x).2 fun i ↦ i.elim0
  · exact (nerve.morphismProperty_edge_hom_iff FinPointed.active hc').2
      ((FinPointed.active_iff _).2 (FinPointed.isActive_fold _))

end SSet
