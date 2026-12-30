/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Sections
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.SmallLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseCompact
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Completeness
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactSection
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseEmbedding
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Object
import TauCeti.CategoryTheory.Category.Pointed.Countable
import Mathlib.Basic.Countable.Small

/-!
# Commutative algebras with compact values

Let `κ` be an uncountable regular cardinal and `q : C^⊗ ⟶ N(Fin_*)` a symmetric monoidal
quasicategory with `κ`-accessible fibres. The commutative algebras whose values are `κ`-compact form
a small family up to equivalence. Every map from a `κ`-compact object `c` to the underlying object
of a commutative algebra factors through such an algebra. Hence there is a small family of maps from
`c` to underlying objects of commutative algebras through which all others factor.

## Main results

* `SSet.algebraFunctors.exists_small_compact`: a small family of algebras with compact values.
* `SSet.algebraFunctors.exists_small_weaklyInitial`: the small family of maps out of a compact
  object.

## References

* J. Lurie, *Higher Algebra*, Corollary 3.2.3.5.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.FinPointed

namespace SSet.algebraFunctors

open HomotopyCategory

/-- Two commutative algebras are equivalent if the corresponding functors are. -/
theorem exists_isEquivalence_of_equivalentFunctors {X : SSet.{u}}
    {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q] {A B : (algebraFunctors q) _⦋0⦌}
    (h : EquivalentFunctors (toSection A) (toSection B)) :
    ∃ e : Edge A B, e.IsEquivalence := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨H, hH⟩ := h.exists_homotopy
  let H' : Homotopy (𝟙 (nerve FinPointed.{u})) (𝟙 _) := .mk' (H.h ≫ q)
    (by rw [H.h₀_assoc, toSection_comp]) (by rw [H.h₁_assoc, toSection_comp])
  have hH' : H'.h = fst _ _ := homotopy_h_eq_fst _ ((Edge.isEquivalence_iff_of_edge_eq (by
    rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, Homotopy.mk'_h,
      ← yonedaEquiv_comp, Category.assoc])).1 ((hH _).map q))
  obtain ⟨e, he⟩ := exists_edge H hH'
  exact ⟨e, isEquivalence_of_evalAt_one e
    ((Edge.isEquivalence_iff_of_edge_eq (he _).symm).1 (hH _))⟩

variable {X : SSet.{w + 1}} {q : X ⟶ nerve FinPointed.{w + 1}} {κ : Cardinal.{w}}

private lemma small_nerve : Small.{w} (Σ n : ℕ, (nerve FinPointed.{w + 1}) _⦋n⦌) :=
  nerve.small_sigma_of_locallySmall.{w} FinPointed.{w + 1}

/-- **The commutative algebras with compact values form a small family**, up to equivalence. -/
theorem exists_small_compact [CoCartesianFibration q] (hs : SymmetricMonoidal q)
    (hq : HasAccessibleFibers κ q) :
    ∃ T : Set ((algebraFunctors q) _⦋0⦌), Small.{w} T ∧ ∀ A : (algebraFunctors q) _⦋0⦌,
      (∀ k, IsFiberwiseCompact κ q ((toSection A).app _ k)) →
        ∃ B ∈ T, ∃ e : Edge B A, e.IsEquivalence := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have := small_nerve
  have := small_obj_of_small_sigma.{w} (nerve FinPointed.{w + 1}) 0
  obtain ⟨_, _⟩ := isLocallySmall_and_essentiallySmall_of_small.{w, w + 1}
    (nerve FinPointed.{w + 1})
  have := hq.isLocallySmall
  have := hq.essentiallySmall_isFiberwiseCompact
  let P := X.fullEnhancedSubcategory (IsFiberwiseCompact κ q)
  have : IsLocallySmall.{w} (P : SSet) := inferInstance
  have := essentiallySmall_homotopyCategory_ihom.{w, w + 1} (nerve FinPointed.{w + 1}) (P : SSet)
  obtain ⟨S, _, hS⟩ := exists_small_representatives.{w} ((ihom (nerve FinPointed.{w + 1})).obj
    (P : SSet))
  let S' := {F : S // ∃ B : (algebraFunctors q) _⦋0⦌,
    EquivalentFunctors (toSection B) (ihomObj₀Equiv _ _ F.val ≫ P.ι)}
  choose B hB using fun F : S' ↦ F.property
  refine ⟨Set.range B, inferInstance, fun A hA ↦ ?_⟩
  let A' : nerve FinPointed.{w + 1} ⟶ (P : SSet) := Subcomplex.lift (toSection A)
    ((range_le_fullEnhancedSubcategory_iff _ _).2 hA)
  obtain ⟨F, hF, e, he⟩ := hS ((ihomObj₀Equiv _ _).symm A')
  obtain ⟨F, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
  have h : EquivalentFunctors (toSection A) (F ≫ P.ι) :=
    (EquivalentFunctors.iff_exists_edge.2 ⟨e, he⟩).comp_right P.ι
  let F' : S' := ⟨⟨_, hF⟩, A, by rwa [Equiv.apply_symm_apply]⟩
  have h' := hB F'
  rw [Equiv.apply_symm_apply] at h'
  exact ⟨_, ⟨F', rfl⟩, exists_isEquivalence_of_equivalentFunctors (h'.trans h.symm)⟩

private lemma countable_nerve (C : Type*) [Category C] [Countable C]
    [∀ a b : C, Finite (a ⟶ b)] : Countable (nerve C).S := by
  have (n : ℕ) : Countable (Fin (n + 1) ⥤ C) := by
    let F (x : Fin (n + 1) ⥤ C) : Σ o : Fin (n + 1) → C, ∀ i j, (i ⟶ j) → (o i ⟶ o j) :=
      ⟨x.obj, fun _ _ f ↦ x.map f⟩
    refine Function.Injective.countable (f := F) fun x y h ↦ ?_
    obtain ⟨o, f, _, _⟩ := x
    obtain ⟨o', f', _, _⟩ := y
    obtain rfl : o = o' := congrArg Sigma.fst h
    obtain rfl : @f = @f' := eq_of_heq (Sigma.mk.inj h).2
    rfl
  exact Function.Injective.countable (β := Σ n, Fin (n + 1) ⥤ C)
    (f := fun x ↦ ⟨x.dim, x.simplex⟩) (by
    rintro ⟨x⟩ ⟨y⟩ h
    cases h
    rfl)

private lemma hasCardinalLT_nerve (hκ : Cardinal.aleph0 < κ) :
    HasCardinalLT (nerve FinPointed.{w + 1}).N κ := by
  have := countable_nerve FinPointed.{w + 1}
  obtain ⟨f, hf⟩ := exists_injective_nat (nerve FinPointed.{w + 1}).S
  refine .of_injective ?_ (fun x ↦ f x.toS) (hf.comp fun x y h ↦ (N.ext_iff _ _).2 h)
  simpa [HasCardinalLT] using hκ

private lemma homMk_comp_eq_of_map_ι [InnerFibration q] {s : (nerve FinPointed.{w + 1}) _⦋0⦌}
    {x y z : (fiber q s : SSet) _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (h : homMk (e.map (fiber q s).ι) ≫ homMk (f.map (fiber q s).ι) = homMk (g.map (fiber q s).ι)) :
    homMk e ≫ homMk f = homMk g := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨d, hd⟩ := homMk_surjective (homMk e ≫ homMk f)
  obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hd.symm
  rw [← hd]
  exact homMk_eq_of_map_ι ((homMk_comp_homMk (σ.map _)).symm.trans h)

/-- **A small weakly initial family.** The maps from a compact object `c` to the underlying objects
of commutative algebras have a small weakly initial family. -/
theorem exists_small_weaklyInitial [CoCartesianFibration q] (hs : SymmetricMonoidal q)
    (hq : HasAccessibleFibers κ q) (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    {c : (fiber q (FinPointed.mk 1).vertex : SSet) _⦋0⦌} (hc : IsCardinalCompact c κ) :
    ∃ T : Set ((comma (forget q) c) _⦋0⦌), Small.{w} T ∧
      ∀ x, ∃ t ∈ T, Nonempty ((comma (forget q) c).Edge t x) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have := small_nerve
  have := small_obj_of_small_sigma.{w} (nerve FinPointed.{w + 1}) 0
  obtain ⟨_, _⟩ := isLocallySmall_and_essentiallySmall_of_small.{w, w + 1}
    (nerve FinPointed.{w + 1})
  have := hq.isCardinalAccessible (FinPointed.mk 1).vertex
  have : IsLocallySmall.{w} (fiber q (FinPointed.mk 1).vertex : SSet) :=
    IsCardinalAccessible.isLocallySmall (κ := κ)
  obtain ⟨S, _, hS⟩ := exists_small_compact hs hq
  let G := forget q
  let I := Σ s : S, π₀ (fiber (comma.π G c) s.val : SSet.{w + 1})
  have (s : S) : Small.{w} (π₀ (fiber (comma.π G c) s.val : SSet.{w + 1})) :=
    (comma.hasSmallSpaceModel_fiber G c _).small_π₀
  choose v hv using fun s : S ↦ π₀.mk_surjective (X := (fiber (comma.π G c) s.val : SSet.{w + 1}))
  refine ⟨Set.range fun i : I ↦ (v i.1 i.2).val, inferInstance, fun x ↦ ?_⟩
  have hG (A B : (algebraFunctors q) _⦋0⦌) (e : Edge A B) :
      ((e.map G).map (fiber q _).ι).edge = (e.map (eval q (FinPointed.mk 1).vertex)).edge := by
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, forget_ι]
  have hG₀ (A : (algebraFunctors q) _⦋0⦌) :
      (G.app _ A).val = (toSection A).app _ (FinPointed.mk 1).vertex := by
    rw [toSection_app, ← forget_ι]
    rfl
  have hd (x : (nerve FinPointed.{w + 1}) _⦋0⦌) :
      (nerve FinPointed.{w + 1}).σ 0 x ∈ algebraInertEdges := by
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective x
    exact (inert_iff _).1 (inert.id_mem _)
  -- Factor the leg of `x` through an algebra with compact values.
  let A := (comma.π G c).app _ x
  obtain ⟨A₁, k, f, hA₁, hk, hc₁, hi, hf⟩ := hq.exists_compact_section hκ hκ'
    (hasCardinalLT_nerve hκ')
    (toSection_comp A) (M := algebraInertEdges) hd
    (fun s t e he ↦ isCoCartesian_map_toSection A e he) (FinPointed.mk 1).vertex
    (c := c.val) ⟨_, c, rfl, hc⟩ (((comma.leg x).map (fiber q _).ι).ofEq rfl (hG₀ A))
  obtain ⟨A₁, rfl⟩ := exists_toSection_eq A₁ hA₁ hi
  obtain ⟨a, ha⟩ := exists_edge k hk
  obtain ⟨B, hB, b, hb⟩ := hS A₁ hc₁
  let a' := (a.map (eval q (FinPointed.mk 1).vertex)).ofEq (toSection_app _ _).symm
    (toSection_app _ _).symm
  have ha' : a'.edge = (k.component (FinPointed.mk 1).vertex).edge :=
    (Edge.ofEq_edge _ (toSection_app _ _).symm (toSection_app _ _).symm).trans (ha _)
  have hf' : homMk f ≫ homMk a' = homMk (((comma.leg x).map (fiber q _).ι).ofEq rfl (hG₀ A)) :=
    homMk_comp_homMk_eq_of_edge_eq rfl ha'.symm rfl hf
  obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hf'
  have hfq : (f.map q).edge = (nerve FinPointed.{w + 1}).σ 0 (FinPointed.mk 1).vertex := by
    refine ((Edge.CompStruct.compId (f.map q)).edge_eq_of_isStrictSegal (τ.map q) rfl ?_).trans ?_
    · rw [Edge.map_edge, ha', Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, hk,
        lift_fst]
      have h : q.app _ ((toSection A₁).app _ (FinPointed.mk 1).vertex) =
          (FinPointed.mk 1).vertex := by
        rw [← NatTrans.comp_app_apply, hA₁]
        rfl
      exact congrArg (ConcreteCategory.hom (SimplicialObject.σ (nerve FinPointed.{w + 1}) 0)) h
    · refine (congrArg (q.app _) (Edge.ofEq_edge _ rfl (hG₀ A))).trans ?_
      have := (mem_fiber_iff _ _ _).1 (comma.leg x).edge.property
      exact this
  let f₁ : Edge c (G.app _ A₁) := .mk ⟨f.edge, mem_fiber_of_app_eq_map _ _ _ (SimplexCategory.σ 0)
    hfq⟩ (Subtype.ext f.src_eq) (Subtype.ext (f.tgt_eq.trans (hG₀ A₁).symm))
  have hf₁ : homMk f₁ ≫ homMk (a.map G) = homMk (comma.leg x) := homMk_comp_eq_of_map_ι
    (homMk_comp_homMk_eq_of_edge_eq (e := f) (f := a')
      (g := ((comma.leg x).map (fiber q _).ι).ofEq rfl (hG₀ A)) rfl
      ((Edge.ofEq_edge _ (toSection_app _ _).symm (toSection_app _ _).symm).trans (hG _ _ a).symm)
      (Edge.ofEq_edge _ rfl (hG₀ A)) hf')
  -- Replace this algebra by the chosen equivalent one.
  have : IsIso (homMk (b.map G)) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hb.map G)
  obtain ⟨u, hu⟩ := homMk_surjective (homMk f₁ ≫ inv (homMk (b.map G)))
  obtain ⟨r, hr⟩ := homMk_surjective (homMk b ≫ homMk a)
  obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hr.symm
  obtain ⟨y, hy, hyu⟩ := comma.exists_leg_edge_eq B u
  obtain ⟨e⟩ : Nonempty ((comma G c).Edge y x) := by
    refine comma.nonempty_edge_of_leg_edge_eq hy hyu r ?_
    rw [hu, ← homMk_comp_homMk (σ.map G), Category.assoc, IsIso.inv_hom_id_assoc, hf₁]
  let s : S := ⟨_, hB⟩
  let y' : (fiber (comma.π G c) s.val : SSet.{w + 1}) _⦋0⦌ :=
    ⟨y, by simp [s, SimplexCategory.const_eq_id, hy]⟩
  obtain ⟨b'⟩ := (π₀.mk_eq_mk_iff_nonempty_edge _ y').1 (hv s (π₀.mk y'))
  obtain ⟨r', -⟩ := Edge.exists_compStruct (b'.map (fiber (comma.π G c) _).ι) e
  exact ⟨_, ⟨⟨s, π₀.mk y'⟩, rfl⟩, ⟨r'⟩⟩

end SSet.algebraFunctors
