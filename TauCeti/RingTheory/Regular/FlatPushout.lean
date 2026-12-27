/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Regular.Pushout
public import TauCeti.RingTheory.QuotSMulTop.FlatMap

/-!
# Regularity in iterated pushouts

The second factor need only be flat over the original base modulo the
chosen element. In particular, it need not be flat over an intermediate
polynomial ring. The change of coefficients in the first row need not be
flat either.
-/

public section

open CategoryTheory TensorProduct

namespace CommRingCat

universe u

variable {R A B S D T : Type u} [CommRing R] [CommRing A] [CommRing B]
  [CommRing S] [CommRing D] [CommRing T]
  {f : R →+* A} {g : R →+* B} {k : A →+* S} {l : B →+* S}
  (h : IsPushout (ofHom f) (ofHom g) (ofHom k) (ofHom l))

include h in
/-- A flat map on principal quotients preserves regularity in a pushout
of torsion-free rings. -/
theorem isRegular_of_flat_quotientMap {r : R}
    (hf : (Ideal.quotientMap (Ideal.span {g r}) g
      (g.span_le_comap_of_apply_eq r _ rfl)).Flat)
    (ha : IsRegular (f r)) (hb : IsRegular (g r)) :
    IsRegular (k (f r)) := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Module.Flat (R ⧸ Ideal.span {r}) (QuotSMulTop r B) :=
    (g.flat_quotientMap_iff_quotSMulTop r _ rfl).mp hf
  have h₁ : IsSMulRegular A r := (isSMulRegular_algebraMap_iff A).mp ha.left
  have h₂ : IsSMulRegular B r := (isSMulRegular_algebraMap_iff B).mp hb.left
  exact isRegular_of_flat_quotSMulTop (k := k) (l := l) h h₁ h₂

local notation "F" n:max U:max e:max =>
  Ideal.quotientMap (Ideal.span {((n : ℕ) : U)}) e Ideal.span_natCast_le_comap

include h in
theorem isRegular_natCast_of_flat_quotientMap {n : ℕ} (hf : (F n B g).Flat)
    (ha : IsRegular (n : A)) (hb : IsRegular (n : B)) :
    IsRegular (n : S) :=
  isRegular_natCast_of_flat_quotSMulTop h
    ((g.flat_quotientMap_natCast_iff_quotSMulTop n).mp hf) ha hb

variable {a : B →+* D} {b : S →+* T} {c : D →+* T}
  (t : IsPushout (ofHom l) (ofHom a) (ofHom b) (ofHom c))

include h t in
/-- For two pushout squares one above the other, the flatness hypothesis
can be made on the composite left edge modulo the integer. -/
theorem isRegular_natCast_paste_vert {n : ℕ} (hf : (F n D(a.comp g)).Flat)
    (ha : IsRegular (n : A)) (hd : IsRegular (n : D)) : IsRegular (n : T) :=
  isRegular_natCast_of_flat_quotientMap (k := b.comp k) (g := a.comp g)
    (h.paste_vert t) hf ha hd

include h in
/-- Completing the second pushout preserves the same regularity. -/
theorem isRegular_natCast_completed_paste [Algebra B D] {n : ℕ}
    (hf : (F n D((algebraMap B D).comp g)).Flat)
    (ha : IsRegular (n : A)) (hd : IsRegular (n : D)) :
    letI := l.toAlgebra
    IsRegular (n : AdicCompletion (Ideal.span {(n : S ⊗[B] D)}) (S ⊗[B] D)) := by
  let := l.toAlgebra
  have hr := isRegular_natCast_paste_vert h (isPushout_tensorProduct B S D) hf ha hd
  simpa only [map_natCast] using hr.adicCompletion

end CommRingCat
