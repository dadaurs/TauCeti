/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import TauCeti.Algebra.Homology.ModuleCat.CocycleLifting
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module

/-!
# Detecting quasi-isomorphisms after reduction by a regular element

For termwise derived complete complexes on which a scalar acts injectively,
a quasi-isomorphism on the ordinary termwise reductions lifts to a
quasi-isomorphism. We solve the simultaneous cocycle lifting problem by
successive approximation using the telescope operator.
-/

public section

open CategoryTheory HomologicalComplex TauCeti

universe u v

variable {R : Type u} [CommRing R]

/-- Binary products of derived complete modules are derived complete. -/
theorem TauCeti.IsDerivedComplete.prod {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {I : Ideal R}
    (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N) :
    IsDerivedComplete I (M × N) := by
  rw [isDerivedComplete_iff]
  intro r hr
  constructor
  · intro a b h
    have h₁ : Prod.fst ∘ a = Prod.fst ∘ b :=
      (hM.bijective hr).injective (funext fun i ↦ by
        simpa using congrArg Prod.fst (congrFun h i))
    have h₂ : Prod.snd ∘ a = Prod.snd ∘ b :=
      (hN.bijective hr).injective (funext fun i ↦ by
        simpa using congrArg Prod.snd (congrFun h i))
    exact funext fun i ↦ Prod.ext (congrFun h₁ i) (congrFun h₂ i)
  · intro a
    obtain ⟨x, hx⟩ := (hM.bijective hr).surjective (Prod.fst ∘ a)
    obtain ⟨y, hy⟩ := (hN.bijective hr).surjective (Prod.snd ∘ a)
    refine ⟨fun i ↦ (x i, y i), funext fun i ↦ Prod.ext ?_ ?_⟩
    · simpa using congrFun hx i
    · simpa using congrFun hy i

namespace CochainComplex

variable {K L K' L' : CochainComplex (ModuleCat.{v} R) ℕ} {r : R}

/-- A termwise quotient by a regular scalar, with its given reduction map. -/
structure IsRegularReduction (r : R) (a : K ⟶ K') : Prop where
  /-- Scalar multiplication by the element is injective on the original terms. -/
  regular (i : ℕ) : IsSMulRegular (K.X i) r
  /-- Each element of a reduced term lifts. -/
  surjective (i : ℕ) : Function.Surjective (a.f i)
  /-- The kernel consists of the multiples of the given scalar. -/
  ker (i : ℕ) (x : K.X i) : a.f i x = 0 ↔ ∃ y, x = r • y

local notation "prev" n:max => ComplexShape.prev (ComplexShape.up ℕ) n

variable {a : K ⟶ K'} {b : L ⟶ L'} {f : K ⟶ L} {g : K' ⟶ L'}
  (ha : IsRegularReduction r a) (hb : IsRegularReduction r b) (h : f ≫ b = a ≫ g)
  (hg : QuasiIso g)

include h in
private theorem square_apply (n : ℕ) (x : K.X n) :
    b.f n (f.f n x) = g.f n (a.f n x) :=
  ConcreteCategory.congr_hom (congrArg (fun e ↦ e.f n) h) x

/-- A cocycle and a primitive of its image. -/
private def Pairs (f : K ⟶ L) (n : ℕ) : Set (K.X (n + 1) × L.X n) :=
  {z | K.d (n + 1) (n + 2) z.1 = 0 ∧ f.f (n + 1) z.1 = L.d n (n + 1) z.2}

private noncomputable def boundaries (f : K ⟶ L) (n : ℕ) :
    K.X n × L.X (prev n) →ₗ[R] K.X (n + 1) × L.X n :=
  ((K.d n (n + 1)).hom.comp (LinearMap.fst _ _ _)).prod
    (((f.f n).hom.comp (LinearMap.fst _ _ _)) -
      ((L.d (prev n) n).hom.comp (LinearMap.snd _ _ _)))

include ha hb h hg in
private theorem pair_step (n : ℕ) (z : Pairs f n) :
    ∃ (m : K.X n × L.X (prev n)) (w : Pairs f n),
      z.val = boundaries f n m + r • w.val := by
  obtain ⟨⟨x, y⟩, hx, hy⟩ := z
  change K.d (n + 1) (n + 2) x = 0 at hx
  change f.f (n + 1) x = L.d n (n + 1) y at hy
  have hx' : K'.d (n + 1) (n + 2) (a.f (n + 1) x) = 0 := by
    rw [Hom.comm_apply, hx, map_zero]
  have hy' : g.f (n + 1) (a.f (n + 1) x) = L'.d n (n + 1) (b.f n y) := by
    rw [← square_apply h, hy, Hom.comm_apply]
  obtain ⟨s, t, hs, ht⟩ := liftsCocycles_of_quasiIso g hg n _ _ hx' hy'
  obtain ⟨u, rfl⟩ := ha.surjective n s
  obtain ⟨v, rfl⟩ := hb.surjective (prev n) t
  obtain ⟨x', he⟩ := (ha.ker (n + 1) (x - K.d n (n + 1) u)).mp (by
    rw [map_sub, ← Hom.comm_apply, hs, sub_self])
  obtain ⟨y', he'⟩ := (hb.ker n (y - (f.f n u - L.d (prev n) n v))).mp (by
    rw [map_sub, map_sub, square_apply h, ← Hom.comm_apply, ht, sub_self])
  have hx'' : K.d (n + 1) (n + 2) x' = 0 := by
    apply ha.regular (n + 2)
    dsimp only
    rw [← map_smul, ← he, map_sub, d_comp_d_apply, hx, sub_zero, smul_zero]
  have hy'' : f.f (n + 1) x' = L.d n (n + 1) y' := by
    apply hb.regular (n + 1)
    dsimp only
    rw [← map_smul, ← map_smul, ← he, ← he', map_sub, map_sub, map_sub, d_comp_d_apply,
      sub_zero, Hom.comm_apply, hy]
  refine ⟨(u, v), ⟨(x', y'), hx'', hy''⟩, Prod.ext ?_ ?_⟩
  · exact (sub_eq_iff_eq_add'.mp he)
  · exact (sub_eq_iff_eq_add'.mp he')

variable (hK : ∀ i, IsDerivedComplete (Ideal.span {r}) (K.X i))
  (hL : ∀ i, IsDerivedComplete (Ideal.span {r}) (L.X i))

include ha hb h hg hK hL in
private theorem liftsCocycles_of_reduction : LiftsCocycles f := by
  intro n x y hx hy
  have hr := Ideal.mem_span_singleton_self r
  have h₁ := ((hK n).prod (hL (prev n))).bijective hr
  have h₂ := ((hK (n + 1)).prod (hL n)).bijective hr
  obtain ⟨⟨u, v⟩, he⟩ := mem_range_of_telescope_approx h₁.surjective h₂.injective
    (boundaries f n).toAddMonoidHom (fun m ↦ map_smul (boundaries f n) r m)
    (fun z : Pairs f n ↦ z.val) (pair_step ha hb h hg n) ⟨(x, y), hx, hy⟩
  exact ⟨u, v, congrArg Prod.fst he, congrArg Prod.snd he⟩

include ha hb h hg hK in
private theorem injectiveOnZeroCocycles_of_reduction : InjectiveOnZeroCocycles f := by
  intro x hx hy
  let Z := {z : K.X 0 // K.d 0 1 z = 0 ∧ f.f 0 z = 0}
  have hs (z : Z) : ∃ (_ : K.X 0) (w : Z), z.val = (0 : K.X 0) + r • w.val := by
    obtain ⟨z, hz, hz'⟩ := z
    have he : a.f 0 z = 0 :=
      injectiveOnZeroCocycles_of_quasiIso g hg _
        (by rw [Hom.comm_apply, hz, map_zero]) (by rw [← square_apply h, hz', map_zero])
    obtain ⟨w, hw⟩ := (ha.ker 0 z).mp he
    have hd : K.d 0 1 w = 0 := by
      apply ha.regular 1
      dsimp only
      rw [← map_smul, ← hw, hz, smul_zero]
    have hf : f.f 0 w = 0 := by
      apply hb.regular 0
      dsimp only
      rw [← map_smul, ← hw, hz', smul_zero]
    exact ⟨0, ⟨w, hd, hf⟩, hw.trans (zero_add _).symm⟩
  have ht := (hK 0).bijective (Ideal.mem_span_singleton_self r)
  obtain ⟨_, he⟩ := mem_range_of_telescope_approx ht.surjective ht.injective
    (0 : K.X 0 →+ K.X 0) (by simp) (fun z : Z ↦ z.val) hs ⟨x, hx, hy⟩
  exact he.symm

/-- **Derived Nakayama for a map of nonnegative cochain complexes.**
Let a square of cochain maps exhibit the bottom map as the termwise reduction
of the top map by a scalar acting regularly on the terms of both complexes.
If the terms are derived complete for this scalar, a quasi-isomorphism on the
bottom implies a quasi-isomorphism on top. No flatness or boundedness above
is required. -/
theorem quasiIso_of_regularReduction (ha : IsRegularReduction r a)
    (hb : IsRegularReduction r b) (h : f ≫ b = a ≫ g) (hg : QuasiIso g)
    (hK : ∀ i, IsDerivedComplete (Ideal.span {r}) (K.X i))
    (hL : ∀ i, IsDerivedComplete (Ideal.span {r}) (L.X i)) : QuasiIso f :=
  (quasiIso_iff_liftsCocycles f).mpr
    ⟨injectiveOnZeroCocycles_of_reduction ha hb h hg hK,
      liftsCocycles_of_reduction ha hb h hg hK hL⟩

end CochainComplex
