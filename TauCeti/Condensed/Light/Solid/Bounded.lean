/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.NullSequence.Combination
public import TauCeti.Condensed.Light.NullSequence.PiFamilies
public import TauCeti.Condensed.Light.Solid.Derived
public import TauCeti.Condensed.Light.Solid.Product

import TauCeti.Algebra.Homology.DerivedCategory.Telescoping
import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.Submodule
import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# The bounded part of the countable product of discrete coefficients

Let `P = ∏_ℕ R` be the countable product of discrete copies of `R`, in light condensed modules. Its
bounded part `B` (`TauCeti.boundedPi R`) has as sections over `S` the sequences of locally constant
functions `bₘ : S → R` which take only finitely many values altogether. It contains the null
sequence of unit vectors, `TauCeti.nullSeqToBoundedPi R : nullSeq R ⟶ B`.

Suppose that `R` is a quotient of `ℤ`. We show that restriction along the null sequence is a
bijection from the maps `B[n] ⟶ Y` to the maps `(nullSeq R)[n] ⟶ Y`, for every derived solid complex
`Y` (`TauCeti.singleFunctor_map_nullSeqToBoundedPi_comp_bijective`). The reason is that a bounded
sequence `b` is the sum of the null sequence of its multiples `bₘ • eₘ` of the unit vectors, where
the family `m ↦ bₘ • eₘ` can already be formed in `nullSeq R`, because the coefficients take only
finitely many values. This is an instance of the telescoping criterion of
`TauCeti.Algebra.Homology.DerivedCategory.Telescoping`.

This is the first half of the comparison of the derived category of light solid modules with the
derived category of light condensed modules. The method is that of Clausen–Scholze for the
analytic ring structure `ℤ^■`, where bounded sequences appear as `⋃ₙ ∏_ℕ (ℤ ∩ [-n, n])`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory LightCondensed Opposite
  LightProfinite TopologicalSpace LightCondMod DerivedCategory

namespace TauCeti

variable {R : Type u} [CommRing R] {S T : LightProfinite.{u}}

local notation "P" => piObj (β := ℕ) fun _ ↦
  Functor.obj (LightCondMod.LocallyConstant.functor R) (ModuleCat.of R R)

section Defs

variable (R) in
/-- The sections of the countable product whose coordinates take only finitely many values
altogether. -/
private def boundedSections (S : LightProfinite.{u}) : Submodule R ((P).obj.obj (op S)) where
  carrier := {a | ∃ F : Finset R, ∀ m s, lightPiCoord m a s ∈ F}
  zero_mem' := ⟨{0}, fun m s ↦ by simp [map_zero]⟩
  add_mem' := by
    classical
    rintro a b ⟨F, hF⟩ ⟨F', hF'⟩
    refine ⟨Finset.image₂ (· + ·) F F', fun m s ↦ ?_⟩
    rw [lightPiCoord_add_apply]
    exact Finset.mem_image₂_of_mem (hF m s) (hF' m s)
  smul_mem' := by
    classical
    rintro r a ⟨F, hF⟩
    refine ⟨F.image (r * ·), fun m s ↦ ?_⟩
    rw [map_smul]
    exact Finset.mem_image_of_mem _ (hF m s)

private lemma mem_boundedSections {a : (P).obj.obj (op S)} :
    a ∈ boundedSections R S ↔ ∃ F : Finset R, ∀ m s, lightPiCoord m a s ∈ F := Iff.rfl

private lemma map_mem_boundedSections ⦃S T : LightProfinite.{u}⦄ (f : T ⟶ S) :
    ∀ x ∈ boundedSections R S, (P).obj.map f.op x ∈ boundedSections R T := by
  rintro x ⟨F, hF⟩
  exact ⟨F, fun m t ↦ lightPiCoord_map f m x t ▸ hF m _⟩

private lemma mem_boundedSections_of_cover ⦃S : LightProfinite.{u}⦄ (x : (P).obj.obj (op S))
    (α : Type) [Finite α] (T : α → LightProfinite.{u}) (π : (a : α) → T a ⟶ S)
    (hπ : ∀ s, ∃ a t, π a t = s)
    (h : ∀ a, (P).obj.map (π a).op x ∈ boundedSections R (T a)) : x ∈ boundedSections R S := by
  classical
  have := Fintype.ofFinite α
  choose F hF using h
  refine ⟨Finset.univ.biUnion F, fun m s ↦ ?_⟩
  obtain ⟨a, t, rfl⟩ := hπ s
  exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, lightPiCoord_map (π a) m x t ▸ hF a m t⟩

variable (R) in
/-- The bounded part of the countable product of discrete copies of `R`: the sections over `S` are
the sequences of locally constant functions on `S` with only finitely many values altogether. -/
noncomputable def boundedPi : LightCondMod R :=
  ofSubmodules (M := P) (boundedSections R) map_mem_boundedSections mem_boundedSections_of_cover

variable (R) in
/-- The inclusion of the bounded part into the countable product. -/
noncomputable def boundedPiι : boundedPi R ⟶ P :=
  ofSubmodulesι (M := P) (boundedSections R) map_mem_boundedSections mem_boundedSections_of_cover

/-- The inclusion of the bounded part is injective on sections. -/
lemma boundedPiι_injective : Function.Injective ((boundedPiι R).hom.app (op S)) :=
  ofSubmodulesι_injective _ _ _ S

/-- The sections of the product which come from the bounded part are those with only finitely many
values. -/
lemma exists_boundedPiι_eq_iff {a : (P).obj.obj (op S)} :
    (∃ b, (boundedPiι R).hom.app (op S) b = a) ↔ ∃ F : Finset R, ∀ m s, lightPiCoord m a s ∈ F :=
  (exists_ofSubmodulesι_eq_iff _ _ _).trans mem_boundedSections

end Defs

/-- Sections of the bounded part with the same coordinates are equal. -/
lemma boundedPi_ext {a b : (boundedPi R).obj.obj (op S)}
    (h : ∀ m s, lightPiCoord m ((boundedPiι R).hom.app (op S) a) s =
      lightPiCoord m ((boundedPiι R).hom.app (op S) b) s) : a = b :=
  boundedPiι_injective (lightPiCoord_ext h)

/-- The coordinates of a restriction of a section of the bounded part. -/
lemma lightPiCoord_boundedPiι_map (f : T ⟶ S) (m : ℕ) (b : (boundedPi R).obj.obj (op S)) (t : T) :
    lightPiCoord m ((boundedPiι R).hom.app (op T) ((boundedPi R).obj.map f.op b)) t =
      lightPiCoord m ((boundedPiι R).hom.app (op S) b) (f t) := by
  rw [← lightPiCoord_map]
  exact congrArg (lightPiCoord m · t) (NatTrans.naturality_apply (boundedPiι R).hom f.op b)

/-- Families of null sequences in the bounded part with the same coordinates are equal. -/
lemma nullFamily_boundedPi_ext {x y : ((ihom (nullSeq R)).obj (boundedPi R)).obj.obj (op S)}
    (h : ∀ m k s, lightPiCoord m ((boundedPiι R).hom.app _ (nullFamily x))
        (prodMk (sequencePoint k) s) =
      lightPiCoord m ((boundedPiι R).hom.app _ (nullFamily y)) (prodMk (sequencePoint k) s)) :
    x = y := by
  have h' : ((ihom (nullSeq R)).map (boundedPiι R)).hom.app (op S) x =
      ((ihom (nullSeq R)).map (boundedPiι R)).hom.app (op S) y :=
    nullFamily_lightPiCoord_ext fun m k s ↦ by rw [nullFamily_ihom_map, nullFamily_ihom_map, h]
  refine nullFamily_injective (boundedPiι_injective ?_)
  rw [← nullFamily_ihom_map, h', nullFamily_ihom_map]

/-- **Bounded families of null sequences lift to the bounded part**: a family of null sequences in
the countable product with only finitely many values altogether comes from the bounded part. -/
lemma exists_ihom_map_boundedPiι_eq (x : ((ihom (nullSeq R)).obj P).obj.obj (op S)) (F : Finset R)
    (hF : ∀ m k s, lightPiCoord m (nullFamily x) (prodMk (sequencePoint k) s) ∈ F) :
    ∃ y, ((ihom (nullSeq R)).map (boundedPiι R)).hom.app (op S) y = x := by
  classical
  obtain ⟨a, ha⟩ := (exists_boundedPiι_eq_iff (a := nullFamily x)).2 ⟨insert 0 F, fun m p ↦ by
    induction p using prodMk_induction with | h k s
    induction k using liftedSequence_cases with
    | hpoint k => exact Finset.mem_insert_of_mem (hF m k s)
    | hinfty =>
      rw [lightPiCoord_nullFamily_sequenceInfty]
      exact Finset.mem_insert_self _ _⟩
  obtain ⟨y, rfl⟩ := exists_nullFamily_eq a (boundedPiι_injective (by
    rw [map_zero, ← map_inftyPoint_nullFamily x, ← ha]
    exact NatTrans.naturality_apply (boundedPiι R).hom (inftyPoint ▷ S).op a))
  exact ⟨y, nullFamily_injective (by rw [nullFamily_ihom_map, ha])⟩

/-- Every bounded double sequence `c m k` of locally constant functions, such that for each
coordinate `m` almost all `c m k` vanish, is a family of null sequences in the bounded part. -/
lemma exists_nullFamily_boundedPi_eq (c : ℕ → ℕ → LocallyConstant S R)
    (hc : ∀ m, ∃ K, ∀ k, K ≤ k → c m k = 0) (F : Finset R) (hF : ∀ m k s, c m k s ∈ F) :
    ∃ x : ((ihom (nullSeq R)).obj (boundedPi R)).obj.obj (op S), ∀ m k s,
      lightPiCoord m ((boundedPiι R).hom.app _ (nullFamily x)) (prodMk (sequencePoint k) s) =
        c m k s := by
  obtain ⟨x, hx⟩ := exists_nullFamily_lightPiCoord_eq c hc
  obtain ⟨y, rfl⟩ := exists_ihom_map_boundedPiι_eq x F fun m k s ↦ hx m k s ▸ hF m k s
  exact ⟨y, fun m k s ↦ by rw [← hx m k s, nullFamily_ihom_map]⟩

private lemma lightPiCoord_nullSeqToPi (k : ℕ) :
    lightPiCoord k ((nullSeqToPi R).hom.app _ (nullSeqSection R)) =
      (ModuleCat.of R R).lightLocallyConstantSectionsEquiv liftedSequence
        (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) _
          ((ModuleCat.nullSeqHomEquivFinsupp (ModuleCat.of R R)).symm
            (Finsupp.single k 1))).val := by
  rw [lightPiCoord_apply, ← nullSeqToPi_comp_π, ← hom_app_nullSeqSection]
  rfl

/-- The coordinates of the unit vectors. -/
@[simp]
lemma lightPiCoord_nullSeqToPi_sequencePoint (k n : ℕ) :
    lightPiCoord k ((nullSeqToPi R).hom.app _ (nullSeqSection R)) (sequencePoint n) =
      if n = k then 1 else 0 := by
  rw [lightPiCoord_nullSeqToPi,
    ModuleCat.reducedLightFreeHomEquiv_nullSeqHomEquivFinsupp_symm_apply,
    Finsupp.single_apply]

/-- The null sequence of unit vectors vanishes at infinity. -/
@[simp]
lemma lightPiCoord_nullSeqToPi_sequenceInfty (k : ℕ) :
    lightPiCoord k ((nullSeqToPi R).hom.app _ (nullSeqSection R)) sequenceInfty = 0 := by
  rw [lightPiCoord_nullSeqToPi,
    ModuleCat.lightLocallyConstantSectionsEquiv_reducedLightFreeHomEquiv_sequenceInfty]

private lemma exists_comp_boundedPiι_eq : ∃ v : nullSeq R ⟶ boundedPi R,
    v ≫ boundedPiι R = nullSeqToPi R := by
  classical
  obtain ⟨b, hb⟩ := (exists_boundedPiι_eq_iff
    (a := (nullSeqToPi R).hom.app _ (nullSeqSection R))).2 ⟨{0, 1}, fun m s ↦ by
      induction s using liftedSequence_cases with
      | hpoint k => rw [lightPiCoord_nullSeqToPi_sequencePoint]; split_ifs <;> simp
      | hinfty =>
        rw [lightPiCoord_nullSeqToPi_sequenceInfty]
        exact Finset.mem_insert_self _ _⟩
  obtain ⟨v, hv⟩ := exists_nullSeqSection_eq b (boundedPi_ext fun m s ↦ by
    rw [lightPiCoord_boundedPiι_map, hb, inftyPoint_apply, lightPiCoord_nullSeqToPi_sequenceInfty]
    exact (congrArg (fun x ↦ lightPiCoord m x s) (map_zero _)).trans
      (congrArg (· s) (map_zero (lightPiCoord (R := R) m))) |>.symm)
  exact ⟨v, nullSeq_hom_ext ((congrArg _ hv).trans hb)⟩

variable (R) in
/-- The null sequence of unit vectors, in the bounded part of the countable product. -/
noncomputable def nullSeqToBoundedPi : nullSeq R ⟶ boundedPi R :=
  exists_comp_boundedPiι_eq.choose

variable (R) in
/-- The null sequence of unit vectors in the bounded part is the one of the product. -/
@[reassoc (attr := simp)]
lemma nullSeqToBoundedPi_comp_boundedPiι :
    nullSeqToBoundedPi R ≫ boundedPiι R = nullSeqToPi R :=
  exists_comp_boundedPiι_eq.choose_spec

/-- The coordinates of the family of unit vectors `eₘ` on the clopen subsets `Aₘ`. -/
private lemma lightPiCoord_indicatorNullFamily (A : ℕ → Clopens S) (j m : ℕ) (s : S)
    [Decidable (s ∈ A m)] :
    lightPiCoord j ((boundedPiι R).hom.app _ ((nullSeqToBoundedPi R).hom.app _
      (indicatorNullFamily R A))) (prodMk (sequencePoint m) s) =
      if s ∈ A m ∧ m = j then 1 else 0 := by
  classical
  have h : (nullSeqToBoundedPi R).hom.app _ (indicatorNullFamily R A) =
      (boundedPi R).obj.map (sequenceIndicator A).op
        ((nullSeqToBoundedPi R).hom.app _ (nullSeqSection R)) := by
    rw [indicatorNullFamily_def]
    exact NatTrans.naturality_apply (nullSeqToBoundedPi R).hom _ _
  have h' : (boundedPiι R).hom.app _ ((nullSeqToBoundedPi R).hom.app _ (nullSeqSection R)) =
      (nullSeqToPi R).hom.app _ (nullSeqSection R) :=
    congrArg (fun f : nullSeq R ⟶ P ↦ f.hom.app _ (nullSeqSection R))
      (nullSeqToBoundedPi_comp_boundedPiι R)
  rw [h, lightPiCoord_boundedPiι_map, h', sequenceIndicator_prodMk_sequencePoint]
  by_cases hs : s ∈ A m
  · rw [ite_eq_left hs, lightPiCoord_nullSeqToPi_sequencePoint]
    simp [hs]
  · rw [ite_eq_right hs, lightPiCoord_nullSeqToPi_sequenceInfty]
    simp [hs]

/-- The family of null sequences `m ↦ bₘ • eₘ` in the null-sequence module, for a bounded sequence
`b`. -/
private lemma exists_combination (hR : Function.Surjective (Int.cast : ℤ → R)) :
    ∃ g : boundedPi R ⟶ (ihom (nullSeq R)).obj (nullSeq R), ∀ (S : LightProfinite.{u}) b
      (F : Finset R), (∀ m s, lightPiCoord m ((boundedPiι R).hom.app (op S) b) s ∈ F) →
        nullFamily (g.hom.app (op S) b) = ∑ r ∈ F, r • indicatorNullFamily R fun m ↦
          fibreClopens (lightPiCoord m ((boundedPiι R).hom.app (op S) b)) r := by
  classical
  refine exists_hom_of_forall_existsUnique hR
    (fun S b y ↦ ∀ F : Finset R, (∀ m s, lightPiCoord m ((boundedPiι R).hom.app (op S) b) s ∈ F) →
      nullFamily y = ∑ r ∈ F, r • indicatorNullFamily R fun m ↦
        fibreClopens (lightPiCoord m ((boundedPiι R).hom.app (op S) b)) r)
    (fun S b ↦ ?_) (fun {S b y y'} h h' ↦ ?_) (fun {S b b' y y'} h h' ↦ ?_) fun {S T} f b y h ↦ ?_
  · obtain ⟨F, hF⟩ := exists_boundedPiι_eq_iff.1 ⟨b, rfl⟩
    obtain ⟨y, hy⟩ := exists_nullFamily_eq (∑ r ∈ F, r • indicatorNullFamily R fun m ↦
      fibreClopens (lightPiCoord m ((boundedPiι R).hom.app (op S) b)) r) (by
        rw [map_sum]
        exact Finset.sum_eq_zero fun r _ ↦ by
          rw [map_smul, map_inftyPoint_indicatorNullFamily, smul_zero])
    exact ⟨y, fun F' hF' ↦ hy.trans (sum_smul_indicatorNullFamily_eq hF hF' id id fun _ _ ↦ rfl)⟩
  · obtain ⟨F, hF⟩ := exists_boundedPiι_eq_iff.1 ⟨b, rfl⟩
    exact nullFamily_injective ((h F hF).trans (h' F hF).symm)
  · intro G hG
    obtain ⟨F, hF⟩ := exists_boundedPiι_eq_iff.1 ⟨b, rfl⟩
    obtain ⟨F', hF'⟩ := exists_boundedPiι_eq_iff.1 ⟨b', rfl⟩
    let c (m : ℕ) := lightPiCoord m ((boundedPiι R).hom.app (op S) b)
    let c' (m : ℕ) := lightPiCoord m ((boundedPiι R).hom.app (op S) b')
    let ℓ (m : ℕ) : LocallyConstant S (R × R) :=
      ⟨fun s ↦ (c m s, c' m s), (c m).isLocallyConstant.prodMk (c' m).isLocallyConstant⟩
    have hℓ (m : ℕ) (s : S) : ℓ m s ∈ F ×ˢ F' := Finset.mk_mem_product (hF m s) (hF' m s)
    rw [map_add, h F hF, h' F' hF', sum_smul_indicatorNullFamily_eq hF hℓ (fun r ↦ r) Prod.fst
      fun _ _ ↦ rfl, sum_smul_indicatorNullFamily_eq hF' hℓ (fun r ↦ r) Prod.snd fun _ _ ↦ rfl,
      ← Finset.sum_add_distrib]
    simp_rw [← add_smul]
    exact sum_smul_indicatorNullFamily_eq hℓ hG (fun p ↦ p.1 + p.2) id fun m s ↦ by
      rw [map_add, lightPiCoord_add_apply]
      rfl
  · intro G hG
    obtain ⟨F, hF⟩ := exists_boundedPiι_eq_iff.1 ⟨b, rfl⟩
    rw [nullFamily_map, h F hF, map_sum]
    refine (Finset.sum_congr rfl fun r _ ↦ (?_ : _ = r • indicatorNullFamily R fun m ↦
      fibreClopens (lightPiCoord m ((boundedPiι R).hom.app (op T)
        ((boundedPi R).obj.map f.op b))) r)).trans
      (sum_smul_indicatorNullFamily_eq (fun m t ↦ ?_) hG id id fun _ _ ↦ rfl)
    · rw [map_smul, map_indicatorNullFamily]
      refine congrArg (fun A ↦ r • indicatorNullFamily R A) (funext fun m ↦ SetLike.ext fun t ↦ ?_)
      rw [mem_fibreClopens, lightPiCoord_boundedPiι_map]
      exact mem_fibreClopens
    · rw [lightPiCoord_boundedPiι_map]
      exact hF m _

/-- The remainders of the sum of the null sequence `m ↦ bₘ • eₘ`. -/
private lemma exists_remainder (hR : Function.Surjective (Int.cast : ℤ → R)) :
    ∃ η : boundedPi R ⟶ (ihom (nullSeq R)).obj (boundedPi R), ∀ (S : LightProfinite.{u}) b j k s,
      lightPiCoord j ((boundedPiι R).hom.app _ (nullFamily (η.hom.app (op S) b)))
        (prodMk (sequencePoint k) s) =
          if k ≤ j then lightPiCoord j ((boundedPiι R).hom.app (op S) b) s else 0 := by
  classical
  refine exists_hom_of_forall_existsUnique hR (fun S b y ↦ ∀ j k s,
      lightPiCoord j ((boundedPiι R).hom.app _ (nullFamily y)) (prodMk (sequencePoint k) s) =
        if k ≤ j then lightPiCoord j ((boundedPiι R).hom.app (op S) b) s else 0)
    (fun S b ↦ ?_) (fun h h' ↦ ?_) (fun h h' ↦ ?_) fun f b y h ↦ ?_
  · obtain ⟨F, hF⟩ := exists_boundedPiι_eq_iff.1 ⟨b, rfl⟩
    refine (exists_nullFamily_boundedPi_eq (fun j k ↦ if k ≤ j then
      lightPiCoord j ((boundedPiι R).hom.app (op S) b) else 0) (fun j ↦ ⟨j + 1, fun k hk ↦ ?_⟩)
        (insert 0 F) fun j k s ↦ ?_).imp fun x hx j k s ↦ ?_
    · rw [ite_eq_right (by omega)]
    · split_ifs
      · exact Finset.mem_insert_of_mem (hF j s)
      · exact Finset.mem_insert_self _ _
    · rw [hx]
      split_ifs <;> rfl
  · exact nullFamily_boundedPi_ext fun j k s ↦ (h j k s).trans (h' j k s).symm
  · intro j k s
    rw [map_add, map_add, lightPiCoord_add_apply, map_add, lightPiCoord_add_apply, h, h']
    split_ifs <;> simp
  · intro j k s
    rw [nullFamily_map, lightPiCoord_boundedPiι_map, lightPiCoord_boundedPiι_map,
      whiskerLeft_prodMk, h]

/-- The map `(m, n) ↦ n` for `m ≤ n`, and `(m, n) ↦ ∞` otherwise. -/
private lemma exists_sequenceTail : ∃ θ : liftedSequence.{u} ⊗ liftedSequence ⟶ liftedSequence,
    (∀ m n, θ (prodMk (sequencePoint m) (sequencePoint n)) =
      if m ≤ n then sequencePoint n else sequenceInfty) ∧
    (∀ s, θ (prodMk sequenceInfty s) = sequenceInfty) ∧
    ∀ s, θ (prodMk s sequenceInfty) = sequenceInfty := by
  classical
  let q (p : (liftedSequence.{u} ⊗ liftedSequence : LightProfinite.{u})) : Prop :=
    ∃ m n, m ≤ n ∧ fst liftedSequence _ p = sequencePoint m ∧
      snd liftedSequence _ p = sequencePoint n
  have hq (m n : ℕ) : q (prodMk (sequencePoint m) (sequencePoint n)) ↔ m ≤ n :=
    ⟨fun ⟨m', n', h, hm, hn⟩ ↦ by
      rwa [sequencePoint_injective hm, sequencePoint_injective hn], fun h ↦ ⟨m, n, h, rfl, rfl⟩⟩
  have hc : Continuous fun p ↦ if q p then snd liftedSequence.{u} liftedSequence p
      else sequenceInfty := by
    refine continuous_of_isClopen_preimage_sequencePoint fun k ↦ ?_
    refine (congrArg IsClopen ?_).mpr ((isClopen_biUnion_finset (s := Finset.range (k + 1))
      fun m _ ↦ (isClopen_singleton_sequencePoint m).preimage
        (fst liftedSequence.{u} liftedSequence.{u}).hom.hom.continuous).inter
      ((isClopen_singleton_sequencePoint k).preimage
        (snd liftedSequence.{u} liftedSequence.{u}).hom.hom.continuous))
    refine Set.ext fun p ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iUnion,
      Finset.mem_range, exists_prop]
    constructor
    · intro h
      split_ifs at h with hp
      · obtain ⟨m, n, hmn, hm, hn⟩ := hp
        obtain rfl := sequencePoint_injective (hn.symm.trans h)
        exact ⟨⟨m, by omega, hm⟩, h⟩
      · exact absurd h (sequenceInfty_ne_sequencePoint k)
    · rintro ⟨⟨m, hm, hm'⟩, hk⟩
      rw [ite_eq_left ⟨m, k, by omega, hm', hk⟩]
      exact hk
  refine ⟨CompHausLike.ofHom _ ⟨_, hc⟩, fun m n ↦ if_congr (hq m n) rfl rfl, fun s ↦ ?_,
    fun s ↦ ite_self _⟩
  exact ite_eq_right fun ⟨m, _, _, hm, _⟩ ↦ sequenceInfty_ne_sequencePoint m hm

/-- The coordinates of the difference of a family of null sequences in the bounded part. -/
private lemma lightPiCoord_nullFamily_lightSolidDifference
    (x : ((ihom (nullSeq R)).obj (boundedPi R)).obj.obj (op S)) (j k : ℕ) (s : S) :
    lightPiCoord j ((boundedPiι R).hom.app _ (nullFamily
      ((lightSolidDifference (boundedPi R)).hom.app (op S) x))) (prodMk (sequencePoint k) s) =
      lightPiCoord j ((boundedPiι R).hom.app _ (nullFamily x)) (prodMk (sequencePoint k) s) -
      lightPiCoord j ((boundedPiι R).hom.app _ (nullFamily x))
        (prodMk (sequencePoint (k + 1)) s) := by
  rw [lightSolidDifference_app_apply, map_sub, map_sub, map_sub, sub_apply, nullShift_def,
    nullFamily_pre_nullSeqMap, lightPiCoord_boundedPiι_map, whiskerRight_prodMk,
    natShift_apply_sequencePoint]

/-- The remainders of the sum of the null sequence of the generators of the null-sequence module
with only one nonzero term. -/
private lemma exists_nullSeq_remainder : ∃ η : nullSeq R ⟶ (ihom (nullSeq R)).obj (nullSeq R),
    η ≫ (ihomCounit (nullSeq R)).app _ = 𝟙 _ ∧
      nullFamily ((η ≫ lightSolidDifference _).hom.app _ (nullSeqSection R)) =
        indicatorNullFamily R fun m ↦ ⟨{sequencePoint m}, isClopen_singleton_sequencePoint m⟩ := by
  classical
  obtain ⟨θ, hθ, hθ₁, hθ₂⟩ := exists_sequenceTail.{u}
  obtain ⟨y, hy⟩ := exists_nullFamily_eq ((nullSeq R).obj.map θ.op (nullSeqSection R)) (by
    have h : inftyPoint ▷ liftedSequence ≫ θ = fst _ _ ≫ inftyPoint := by
      refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
      induction p using prodMk_induction with | h m s
      simp [hθ₁]
    rw [LightCondMod.map_map, h, ← LightCondMod.map_map, map_inftyPoint_nullSeqSection, map_zero])
  obtain ⟨η, hη⟩ := exists_nullSeqSection_eq y (nullFamily_injective (by
    have h : liftedSequence ◁ inftyPoint ≫ θ = snd _ _ ≫ inftyPoint := by
      refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
      induction p using prodMk_induction with | h m s
      simp [hθ₂]
    rw [nullFamily_map, hy, LightCondMod.map_map, h, ← LightCondMod.map_map,
      map_inftyPoint_nullSeqSection, map_zero, map_zero]))
  refine ⟨η, nullSeq_hom_ext ?_, ?_⟩
  · have h : sequenceHead _ ≫ θ = 𝟙 _ := by
      refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
      rw [ConcreteCategory.comp_apply, sequenceHead_apply]
      induction p using liftedSequence_cases with
      | hpoint n => exact (hθ 0 n).trans (ite_eq_left (Nat.zero_le n))
      | hinfty => exact hθ₂ _
    refine (congrArg _ hη).trans ((ihomCounit_nullSeq_app y).trans ?_)
    rw [hy, LightCondMod.map_map, h, op_id, CategoryTheory.Functor.map_id]
    rfl
  · have h : (η ≫ lightSolidDifference _).hom.app _ (nullSeqSection R) =
        (lightSolidDifference _).hom.app _ y := congrArg _ hη
    rw [h, lightSolidDifference_app_apply, map_sub, nullShift_def, nullFamily_pre_nullSeqMap, hy,
      LightCondMod.map_map, sub_eq_iff_eq_add, indicatorNullFamily_def]
    refine map_eq_map_add_map_of_sequence (map_inftyPoint_nullSeqSection (R := R)) _ _ _ fun p ↦ ?_
    induction p using prodMk_induction with | h m n
    rw [ConcreteCategory.comp_apply, whiskerRight_prodMk]
    induction m using liftedSequence_cases with
    | hpoint m =>
      induction n using liftedSequence_cases with
      | hpoint n =>
        rw [natShift_apply_sequencePoint, hθ, hθ, sequenceIndicator_prodMk_sequencePoint]
        have hmn : (sequencePoint n ∈ (⟨{sequencePoint m}, isClopen_singleton_sequencePoint m⟩ :
            Clopens liftedSequence.{u})) ↔ n = m := sequencePoint_inj
        rcases lt_trichotomy m n with h | rfl | h
        · exact .inl ⟨ite_eq_right (by rw [hmn]; omega), by
            rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]⟩
        · exact .inr ⟨ite_eq_right (by omega), by rw [ite_eq_left le_rfl, ite_eq_left (hmn.2 rfl)]⟩
        · exact .inl ⟨ite_eq_right (by rw [hmn]; omega), by
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
      | hinfty =>
        rw [hθ₂, hθ₂]
        exact .inr ⟨rfl, ((sequenceIndicator_prodMk_sequencePoint _ _ _).trans
          (ite_eq_right fun h ↦ sequenceInfty_ne_sequencePoint m h)).symm⟩
    | hinfty =>
      rw [natShift_apply_infty, hθ₁, sequenceIndicator_prodMk_sequenceInfty]
      exact .inl ⟨rfl, rfl⟩

/-- **Bounded sequences are sums of null sequences.** Let `R` be a quotient of `ℤ` and let `Y` be a
complex of light condensed modules on which the derived null-sequence difference is invertible.
Restriction along the null sequence of unit vectors is a bijection from the morphisms out of the
bounded part of the countable product, placed in any degree, to the morphisms out of the
null-sequence module placed in the same degree. -/
theorem singleFunctor_map_nullSeqToBoundedPi_comp_bijective
    [HasDerivedCategory (LightCondMod R)] (hR : Function.Surjective (Int.cast : ℤ → R))
    {Y : DerivedCategory (LightCondMod R)}
    (hY : IsIso ((NatTrans.mapDerivedCategory (lightSolidDifferenceNatTrans R)).app Y)) (n : ℤ) :
    Function.Bijective fun f : (singleFunctor (LightCondMod R) n).obj (boundedPi R) ⟶ Y ↦
      (singleFunctor (LightCondMod R) n).map (nullSeqToBoundedPi R) ≫ f := by
  classical
  obtain ⟨g, hg⟩ := exists_combination hR
  obtain ⟨η₂, hη₂⟩ := exists_remainder hR
  obtain ⟨η₁, hη₁, hη₁'⟩ := exists_nullSeq_remainder (R := R)
  refine singleFunctor_map_comp_bijective_of_telescoping (ε := ihomCounit (nullSeq R)) _ η₁ η₂ g
    hη₁ ?_ ?_ ?_ hY n
  · ext S b
    refine boundedPi_ext fun j s ↦ ?_
    refine (congrArg (fun x ↦ lightPiCoord j ((boundedPiι R).hom.app S x) s)
      (ihomCounit_nullSeq_app (S := S.unop) (η₂.hom.app S b))).trans ?_
    refine (lightPiCoord_boundedPiι_map _ _ _ _).trans ?_
    rw [sequenceHead_apply]
    exact (hη₂ S.unop b j 0 s).trans (ite_eq_left (Nat.zero_le j))
  · refine nullSeq_hom_ext (nullFamily_injective ?_)
    rw [lightSolidDifferenceNatTrans_app, hη₁']
    let c (m : ℕ) : LocallyConstant liftedSequence.{u} ℤ :=
      LocallyConstant.charFn ℤ (isClopen_singleton_sequencePoint m)
    have hc (m : ℕ) (s : liftedSequence.{u}) : c m s = if s = sequencePoint m then 1 else 0 :=
      (congrFun (LocallyConstant.coe_charFn ℤ _) s).trans (Set.indicator_apply _ _ _)
    have hb (m : ℕ) (s : liftedSequence.{u}) : lightPiCoord m ((boundedPiι R).hom.app _
        ((nullSeqToBoundedPi R).hom.app _ (nullSeqSection R))) s = (c m s : R) := by
      refine (congrArg (fun f : nullSeq R ⟶ P ↦ lightPiCoord m (f.hom.app _ (nullSeqSection R)) s)
        (nullSeqToBoundedPi_comp_boundedPiι R)).trans ?_
      rw [hc]
      induction s using liftedSequence_cases with
      | hpoint k => rw [lightPiCoord_nullSeqToPi_sequencePoint]; simp [sequencePoint_inj]
      | hinfty => rw [lightPiCoord_nullSeqToPi_sequenceInfty]; simp
    refine Eq.trans ?_ (hg _ ((nullSeqToBoundedPi R).hom.app _ (nullSeqSection R)) {0, 1}
      fun m s ↦ ?_).symm
    · rw [sum_smul_indicatorNullFamily_eq (ℓ' := c) (I' := {0, 1}) (fun m s ↦ ?_) (fun m s ↦ ?_)
        (fun r ↦ r) (fun z ↦ (z : R)) hb, Finset.sum_pair zero_ne_one, Int.cast_zero, zero_smul,
        zero_add, Int.cast_one, one_smul]
      · refine congrArg _ (funext fun m ↦ SetLike.ext fun s ↦ Iff.trans ?_ mem_fibreClopens.symm)
        rw [hc]
        refine Iff.trans (b := s = sequencePoint m) Iff.rfl ?_
        split_ifs with h <;> simp [h]
      · rw [hb, hc]
        split_ifs <;> simp
      · rw [hc]
        split_ifs <;> simp
    · rw [hb, hc]
      split_ifs <;> simp
  · rw [lightSolidDifferenceNatTrans_app]
    ext S b
    refine nullFamily_boundedPi_ext fun j k s ↦ ?_
    obtain ⟨F, hF⟩ := exists_boundedPiι_eq_iff.1 ⟨b, rfl⟩
    refine (lightPiCoord_nullFamily_lightSolidDifference (η₂.hom.app S b) j k s).trans ?_
    refine Eq.trans ?_ (congrArg (fun x ↦ lightPiCoord j ((boundedPiι R).hom.app _ x)
      (prodMk (sequencePoint k) s)) (nullFamily_ihom_map (nullSeqToBoundedPi R)
        (g.hom.app S b))).symm
    rw [hη₂, hη₂, hg _ _ F hF]
    simp only [map_sum, map_smul, sum_apply, smul_apply, lightPiCoord_indicatorNullFamily,
      mem_fibreClopens]
    rcases lt_trichotomy k j with h | rfl | h
    · rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h), sub_self]
      simp [h.ne]
    · rw [ite_eq_left le_rfl, ite_eq_right (by omega), sub_zero]
      simp [hF k s]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
      simp [h.ne']

end TauCeti
