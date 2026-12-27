/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.OppositeCone
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseZero
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TrivialFibration

/-!
# Functors that send given cones to limit cones

Let `K` be a simplicial set with a class `W` of cones in `K`, and `C` a quasicategory. The maps
`K ⟶ C` that send every cone in `W` to a limit cone form a full subcategory `Fun^W(K, C)` of
`Fun(K, C)`. An example is the quasicategory of sheaves, or of hypersheaves, with values in `C` on a
site: there `K` is the nerve of the opposite of the site, and the cones are given by the covers, or
by the hypercovers.

Limits commute with limits, so `Fun^W(K, C)` is closed under all limits in `Fun(K, C)` that are
computed objectwise. In particular it has the limits that `C` has.

## Main definitions

* `SSet.ConeClass K`: a class of cones in `K`.
* `SSet.conePreserving W C`: the quasicategory `Fun^W(K, C)`.

## Main results

* `SSet.slice.isLimit_map_iff_of_rlp`: trivial fibrations preserve and reflect limit cones.
* `SSet.slice.isLimit_map_of_forall_isTerminalVertex`: a map all of whose values are terminal
  vertices sends every cone to a limit cone.
* `SSet.conePreserving.exists_isLimit`: `Fun^W(K, C)` has the limits that `C` has, and they are
  computed objectwise.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 5.5.2.3 and Section 6.2.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite MorphismProperty

namespace SSet

variable {C D J K S Z : SSet.{u}}

namespace slice

/-- Trivial fibrations preserve and reflect limit cones. -/
theorem isLimit_map_iff_of_rlp {f : C ⟶ D} (hf : (monomorphisms SSet.{u}).rlp f) {q : J ⟶ C}
    {r : J ⟶ D} (h : 𝟙 J ≫ q ≫ f = r) (c : (slice q) _⦋0⦌) :
    IsLimit r ((map (𝟙 J) f h).app _ c) ↔ IsLimit q c := by
  rw [isLimit_map_iff_isColimit_opCocone f h (by rw [← h]; simp),
    coslice.isColimit_map_iff_of_rlp ((rlp_monomorphisms_opFunctor_map_iff f).2 hf),
    isLimit_iff_isColimit_opCocone]

/-- A map to a quasicategory all of whose values are terminal vertices sends every cone to a limit
cone: it is the objectwise limit of the empty diagram. -/
theorem isLimit_map_of_forall_isTerminalVertex [Quasicategory C] {f : S ⟶ C}
    (hf : ∀ x, C.IsTerminalVertex (f.app _ x)) {q : J ⟶ S} {r : J ⟶ C} (h : 𝟙 J ≫ q ≫ f = r)
    (e : (slice q) _⦋0⦌) : IsLimit r ((map (𝟙 J) f h).app _ e) := by
  have hE : ¬ ((⊥ : S.Subcomplex) : SSet).Nonempty := Subcomplex.not_nonempty_bot
  let p : ((⊥ : S.Subcomplex) : SSet) ⟶ (ihom S).obj C :=
    (⊥ : S.Subcomplex).ι ≫ const ((ihomObj₀Equiv S C).symm f)
  have := isIso_π p hE
  let c : (slice p) _⦋0⦌ := (inv (π p)).app _ ((ihomObj₀Equiv S C).symm f)
  have hc : (π p).app _ c = (ihomObj₀Equiv S C).symm f := by simp [c]
  have key := isLimit_map_of_forall_isLimit c (fun x ↦ by
    rw [isLimit_iff_isTerminalVertex_π _ hE, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      map_π, NatTrans.comp_app, ConcreteCategory.comp_apply, hc, evalAt_app_ihomObj₀Equiv_symm]
    exact hf x) e (fun k ↦ (hE ⟨k⟩).elim) (r := r) (by rw [hc, Equiv.apply_symm_apply, h])
  refine (isLimit_iff_of_val_eq ?_).1 key
  rw [objEquiv_map_app_coe, objEquiv_map_app_coe, hc, Equiv.apply_symm_apply]

end slice

/-- A class of cones in a simplicial set `K`. -/
abbrev ConeClass (K : SSet.{u}) := ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ K), Set ((slice q) _⦋0⦌)

/-- A map `f : K ⟶ C` *preserves the cones* in `W` if it sends them to limit cones. -/
def PreservesCones (W : ConeClass K) (f : K ⟶ C) : Prop :=
  ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ K), ∀ e ∈ W q,
    slice.IsLimit (q ≫ f) ((slice.map (𝟙 J) f (Category.id_comp _)).app _ e)

lemma preservesCones_iff (W : ConeClass K) (f : K ⟶ C) : PreservesCones W f ↔
    ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ K), ∀ e ∈ W q,
      slice.IsLimit (q ≫ f) ((slice.map (𝟙 J) f (Category.id_comp _)).app _ e) := Iff.rfl

variable {W : ConeClass K}

namespace PreservesCones

/-- Postcomposition with a trivial fibration does not change which cones are preserved. -/
lemma comp_iff_of_rlp {f : K ⟶ C} {g : C ⟶ D} (hg : (monomorphisms SSet.{u}).rlp g) :
    PreservesCones W (f ≫ g) ↔ PreservesCones W f := by
  refine forall₂_congr fun J q ↦ forall₂_congr fun e _ ↦ ?_
  rw [← slice.isLimit_map_iff_of_rlp hg (Category.id_comp ((q ≫ f) ≫ g))]
  refine slice.isLimit_iff_of_val_eq ?_
  rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe]
  simp

/-- A map all of whose values are terminal vertices preserves all cones. -/
lemma of_forall_isTerminalVertex [Quasicategory C] {f : K ⟶ C}
    (hf : ∀ x, C.IsTerminalVertex (f.app _ x)) : PreservesCones W f :=
  fun _ _ e _ ↦ slice.isLimit_map_of_forall_isTerminalVertex hf _ e

/-- An objectwise limit of maps that preserve the cones in `W` preserves them. -/
lemma of_forall_isLimit [Quasicategory C] {p : J ⟶ (ihom K).obj C} (c : (slice p) _⦋0⦌)
    (hc : ∀ x, slice.IsLimit (p ≫ evalAt x C)
      ((slice.map (𝟙 J) (evalAt x C) (Category.id_comp _)).app _ c))
    (h : ∀ j, PreservesCones W (ihomObj₀Equiv K C (p.app _ j))) :
    PreservesCones W (ihomObj₀Equiv K C ((slice.π p).app _ c)) :=
  fun _ q e he ↦ slice.isLimit_map_of_forall_isLimit c hc e (fun j ↦ h j q e he) _

end PreservesCones

/-- The quasicategory `Fun^W(K, C)` of maps `K ⟶ C` that send the cones in `W` to limit cones. -/
@[expose] noncomputable def conePreserving (W : ConeClass K) (C : SSet.{u}) :
    ((ihom K).obj C).Subcomplex :=
  fullEnhancedSubcategory _ fun F ↦ PreservesCones W (ihomObj₀Equiv K C F)

namespace conePreserving

/-- The definition of `SSet.conePreserving` as a full subcategory. -/
lemma eq_fullEnhancedSubcategory : conePreserving W C =
    fullEnhancedSubcategory _ fun F ↦ PreservesCones W (ihomObj₀Equiv K C F) := (rfl)

/-- The vertices of `SSet.conePreserving` are the maps that preserve the cones in `W`. -/
lemma mem_iff (F : ((ihom K).obj C) _⦋0⦌) :
    F ∈ (conePreserving W C).obj _ ↔ PreservesCones W (ihomObj₀Equiv K C F) :=
  mem_fullEnhancedSubcategory_obj_zero_iff _ _

instance [Quasicategory C] : Quasicategory (conePreserving W C : SSet) := by
  unfold conePreserving
  infer_instance

/-- A family of maps that preserve the cones in `W`, as a map to `SSet.conePreserving`. -/
noncomputable def lift (f : Z ⟶ (ihom K).obj C)
    (hf : ∀ z : Z _⦋0⦌, PreservesCones W (ihomObj₀Equiv K C (f.app _ z))) :
    Z ⟶ (conePreserving W C : SSet) :=
  Subcomplex.lift f ((range_le_fullEnhancedSubcategory_iff _ _).2 hf)

/-- The family of maps underlying `SSet.conePreserving.lift`. -/
@[reassoc (attr := simp)]
lemma lift_ι (f : Z ⟶ (ihom K).obj C)
    (hf : ∀ z : Z _⦋0⦌, PreservesCones W (ihomObj₀Equiv K C (f.app _ z))) :
    lift f hf ≫ (conePreserving W C).ι = f :=
  Subcomplex.lift_ι _ _

/-- If `C` has a zero vertex, then `Fun^W(K, C)` has a zero vertex which is a zero vertex of
`Fun(K, C)`: the constant map at a zero vertex. -/
lemma exists_isZeroVertex_ι [Quasicategory C] (h₀ : C.HasZeroVertex) :
    ∃ F : (conePreserving W C : SSet) _⦋0⦌, (conePreserving W C : SSet).IsZeroVertex F ∧
      ((ihom K).obj C).IsZeroVertex ((conePreserving W C).ι.app _ F) := by
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 h₀
  let F : ((ihom K).obj C) _⦋0⦌ := (ihomObj₀Equiv _ C).symm (const o)
  have hF : F ∈ (conePreserving W C).obj _ :=
    (mem_iff F).2 (.of_forall_isTerminalVertex fun x ↦ by
      rw [Equiv.apply_symm_apply]
      simpa using ho.isTerminalVertex)
  have hF' : ((ihom K).obj C).IsZeroVertex F := isZeroVertex_of_forall_evalAt fun k ↦ by
    rw [evalAt_app_ihomObj₀Equiv_symm]
    simpa using ho
  exact ⟨⟨F, hF⟩, fullEnhancedSubcategory.isZeroVertex_of_app _ _ hF', hF'⟩

/-- `Fun^W(K, C)` has a zero vertex if `C` has one: the constant map at a zero vertex. -/
theorem hasZeroVertex [Quasicategory C] (h₀ : C.HasZeroVertex) :
    (conePreserving W C : SSet).HasZeroVertex :=
  have ⟨F, hF, _⟩ := exists_isZeroVertex_ι h₀
  hasZeroVertex_iff.2 ⟨F, hF⟩

/-- A diagram in `Fun^W(K, C)` has a limit in `Fun(K, C)` which lies in `Fun^W(K, C)`. -/
theorem exists_isLimit_ι [Quasicategory C] (hC : ∀ q : J ⟶ C, ∃ c, slice.IsLimit q c)
    (q : J ⟶ (conePreserving W C : SSet)) :
    ∃ c, slice.IsLimit (q ≫ (conePreserving W C).ι) c ∧
      PreservesCones W (ihomObj₀Equiv K C ((slice.π (q ≫ (conePreserving W C).ι)).app _ c)) := by
  obtain ⟨c, hc⟩ := slice.exists_forall_isLimit_evalAt (p := q ≫ (conePreserving W C).ι)
    fun s ↦ hC _
  exact ⟨c, slice.isLimit_of_forall_evalAt c hc,
    .of_forall_isLimit c hc fun j ↦ (mem_iff _).1 (q.app _ j).property⟩

/-- **`Fun^W(K, C)` has the limits that `C` has**, and they are computed objectwise. -/
theorem exists_isLimit [Quasicategory C] (hC : ∀ q : J ⟶ C, ∃ c, slice.IsLimit q c)
    (q : J ⟶ (conePreserving W C : SSet)) : ∃ c, slice.IsLimit q c := by
  obtain ⟨c, hc, hP⟩ := exists_isLimit_ι hC q
  obtain ⟨d, hd, -⟩ := slice.exists_isLimit_map_fullEnhancedSubcategory_ι_eq _ q c hc hP
  exact ⟨d, hd⟩

end conePreserving

end SSet
