/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.SquareFlip
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Transport of a basis on the ordinary residue fibre

The residue vectors form a basis after completed scalar extension.
Extend coordinate functionals to prove independence and test against
the quotient by the span to prove generation. Neither argument requires
flatness or a finite basis.
-/

public noncomputable section

open Ideal ModuleCat
open scoped Pointwise

universe u

namespace TauCeti.IsCompleteSquare

local notation "q" => Ideal.Quotient.mk

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {j : S →+* B} {k : R →+* S} {f : A →+* B}
  {I : Ideal R} {J : Ideal A} {K : Ideal S} {L : Ideal B}
  {h : f.comp i = j.comp k} (hs : IsCompleteSquare (I.map i) h)
  (hk : I.map k ≤ K) (hj : K.map j = L)
  [Module (R ⧸ I) (A ⧸ J)] [Module (S ⧸ K) (B ⧸ L)]
  (hi' : ∀ r a, q I r • q J a = q J (i r * a))
  (hj' : ∀ s b, q K s • q L b = q L (j s * b))

local notation "σ" => Ideal.quotientMap K k (Ideal.map_le_iff_le_comap.mp hk)

include hs hk hj hi' hj' in
theorem lift_coordinate (l : (A ⧸ J) →ₗ[R ⧸ I] (R ⧸ I)) :
    ∃ v : (B ⧸ L) →ₗ[S ⧸ K] (S ⧸ K), ∀ a, v (q L (f a)) = σ (l (q J a)) := by
  let Z := viaRing (q K)
  have hz : IsDerivedComplete (I.map k) Z := by
    apply IsDerivedComplete.restrict (q K) _ isDerivedComplete_bot
    rw [map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact hk
  let g : A →+ Z := (σ).toAddMonoidHom.comp (l.toAddMonoidHom.comp (q J).toAddMonoidHom)
  have hg (r : R) (a : A) : g (i r * a) = k r • g a := by
    change σ (l (q J (i r * a))) = q K (k r) * σ (l (q J a))
    rw [← hi', map_smul, smul_eq_mul, map_mul, Ideal.quotientMap_mk]
  obtain ⟨v, hv⟩ := hs.flip.lift hz g hg
  let w : B →+ (S ⧸ K) := v.toAddMonoidHom
  have hv' (s : S) (b : B) : w (j s * b) = q K s * w b :=
    map_smul v s (show viaRing j from b)
  have hw : ∀ b ∈ L, w b = 0 := by
    rw [← hj, Ideal.map]
    intro b hb
    suffices ∀ a, w (b * a) = 0 by simpa using this 1
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨s, hs, rfl⟩ := hb
      intro a
      exact (hv' s a).trans (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs, zero_mul])
    | zero => intro a; rw [zero_mul, map_zero]
    | add x y _ _ hx hy => intro a; rw [add_mul, map_add, hx, hy, zero_add]
    | smul c x _ hx => intro a; rw [smul_eq_mul, mul_comm c, mul_assoc, hx]
  let W : (B ⧸ L) →+ (S ⧸ K) := QuotientAddGroup.lift L.toAddSubgroup w hw
  have hW (b : B) : W (q L b) = w b := rfl
  refine ⟨{ toFun := W
            map_add' := map_add W
            map_smul' := ?_ }, hv⟩
  intro s b
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [hj', hW, hW]
  exact hv' _ _

variable {ι : Type*} {u : ι → A}
  (hind : LinearIndependent (R ⧸ I) (fun a ↦ q J (u a)))
  (hgen : Submodule.span (R ⧸ I) (Set.range (fun a ↦ q J (u a))) = ⊤)

include hs hk hj hi' hj' hind hgen in
theorem independent :
    LinearIndependent (S ⧸ K) (fun a ↦ q L (f (u a))) := by
  refine linearIndependent_iff'.mpr ?_
  intro t c he a ha
  let l := (Module.Basis.mk hind hgen.ge).coord a
  obtain ⟨v, hv⟩ := hs.lift_coordinate hk hj hi' hj' l
  have ht := congrArg v he
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem a ha] at ht
  · rw [map_smul, hv, show l (q J (u a)) = 1 from Module.Basis.mk_coord_apply_eq a,
      map_one, smul_eq_mul, mul_one] at ht
    exact ht
  · intro b _ hb
    rw [map_smul, hv, show l (q J (u b)) = 0 from Module.Basis.mk_coord_apply_ne hb,
      map_zero, smul_zero]

include hs hk hi' hj' hgen in
theorem span_eq_top (hf : J.map f ≤ L) :
    Submodule.span (S ⧸ K) (Set.range (fun a ↦ q L (f (u a)))) = ⊤ := by
  let M := Submodule.span (S ⧸ K) (Set.range (fun a ↦ q L (f (u a))))
  let Z := (restrictScalars (q K)).obj (ModuleCat.of (S ⧸ K) ((B ⧸ L) ⧸ M))
  have hz : IsDerivedComplete (I.map k) Z := by
    apply IsDerivedComplete.restrict (q K) _ isDerivedComplete_bot
    rw [map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact hk
  let F := Ideal.quotientMap L f (Ideal.map_le_iff_le_comap.mp hf)
  have hF (a : A) : F (q J a) = q L (f a) := rfl
  have hF' (r : R ⧸ I) (a : A ⧸ J) : F (r • a) = σ r • F a := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hi', hF, hF, Ideal.quotientMap_mk, hj', map_mul, show f (i r) = j (k r) from
      RingHom.congr_fun h r]
  have hm (a : A ⧸ J) : F a ∈ M := by
    have ha : a ∈ Submodule.span (R ⧸ I) (Set.range (fun a ↦ q J (u a))) := by
      rw [hgen]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact Submodule.subset_span ⟨a, rfl⟩
    | zero => rw [map_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact M.add_mem hx hy
    | smul c x _ hx => rw [hF']; exact M.smul_mem _ hx
  let v : viaRing j →ₗ[S] Z :=
    { toFun := fun b ↦ M.mkQ (q L b)
      map_add' := fun b c ↦ by
        change M.mkQ (q L ((@id B b) + (@id B c))) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun s b ↦ by
        change M.mkQ (q L (j s * (@id B b))) = q K s • M.mkQ (q L b)
        rw [← hj', map_smul]
        rfl }
  have hv : v = 0 := hs.flip.ext hz v 0 fun a ↦ Submodule.Quotient.mk_eq_zero M |>.mpr (hm (q J a))
  apply top_unique
  intro x _
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (Submodule.Quotient.mk_eq_zero M).mp (show v b = 0 by rw [hv]; rfl)

end TauCeti.IsCompleteSquare
