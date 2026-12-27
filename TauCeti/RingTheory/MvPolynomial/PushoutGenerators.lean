/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Polynomial generators after a change of coefficients

If a family generates an algebra over a ring, its images generate any
pushout of that algebra over the new base. The same holds for coefficients
in a ring surjecting onto the new base. No flatness assumptions are needed.
-/

public section

open CategoryTheory

universe u

variable {A B R S D σ : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [CommRing D] {f : A →+* B} {k : R →+* S}

namespace CommRingCat

/-- A subring of a pushout containing the two images contains every element. -/
theorem mem_subring_of_isPushout {a : A →+* R} {b : B →+* S}
    (hp : IsPushout (ofHom a) (ofHom f) (ofHom k) (ofHom b))
    (T : Subring S) (hl : ∀ r, k r ∈ T) (hr : ∀ x, b x ∈ T) (s : S) : s ∈ T := by
  let l := ofHom (k.codRestrict T hl)
  let r := ofHom (b.codRestrict T hr)
  have h : ofHom a ≫ l = ofHom f ≫ r := by
    apply hom_ext
    apply RingHom.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (congrArg Hom.hom hp.w) x)
  let d := hp.desc l r h
  have he : d ≫ ofHom T.subtype = 𝟙 (of S) := by
    apply hp.hom_ext
    · rw [← Category.assoc, show ofHom k ≫ d = l from hp.inl_desc _ _ h, Category.comp_id]
      rfl
    · rw [← Category.assoc, show ofHom b ≫ d = r from hp.inr_desc _ _ h, Category.comp_id]
      rfl
  exact (show (d.hom s : S) = s from DFunLike.congr_fun (congrArg Hom.hom he) s) ▸
    (d.hom s).property

end CommRingCat

namespace MvPolynomial

variable [Algebra A R] {s : σ → R}

/-- The images of the original generators generate the pushout. -/
theorem surjective_aeval_of_isPushout [Algebra B S]
    (hp : IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap B S)))
    (hs : Function.Surjective (aeval (R := A) s)) :
    Function.Surjective (aeval (R := B) (k ∘ s)) := by
  let w := (aeval (R := B) (k ∘ s)).toRingHom
  have he : w.comp (map f) = k.comp (aeval (R := A) s).toRingHom := by
    apply ringHom_ext
    · intro a
      have ha : k (algebraMap A R a) = algebraMap B S (f a) :=
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hp.w) a
      simp [w, ha]
    · intro i
      simp [w]
  intro x
  refine CommRingCat.mem_subring_of_isPushout hp w.range ?_ ?_ x
  · intro r
    obtain ⟨y, rfl⟩ := hs r
    exact ⟨map f y, DFunLike.congr_fun he y⟩
  · intro b
    exact ⟨C b, aeval_C _ _⟩

/-- The generators can also be taken over any ring surjecting onto the new base. -/
theorem surjective_aeval_of_isPushout_quotient [Algebra D S]
    {q : B →+* D} (hq : Function.Surjective q)
    (hp : IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom (q.comp f))
      (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap D S)))
    (hs : Function.Surjective (aeval (R := A) s)) :
    letI := ((algebraMap D S).comp q).toAlgebra
    Function.Surjective (aeval (R := B) (k ∘ s)) := by
  let := ((algebraMap D S).comp q).toAlgebra
  have h : (aeval (R := B) (k ∘ s)).toRingHom =
      (aeval (R := D) (k ∘ s)).toRingHom.comp (map q) := by
    apply ringHom_ext
    · intro b
      simp
      rfl
    · intro i
      simp
  change Function.Surjective (aeval (R := B) (k ∘ s)).toRingHom
  rw [h]
  exact (surjective_aeval_of_isPushout hp hs).comp (map_surjective q hq)

/-- Any nonempty family of copies of the generating set presents the same algebra.
In the polynomial Čech diagram one can use the first vertex. -/
theorem surjective_aeval_comp_snd {ι : Type*} [Nonempty ι]
    (hs : Function.Surjective (aeval (R := A) s)) :
    Function.Surjective (aeval (R := A) (s ∘ (Prod.snd : ι × σ → σ))) := by
  intro x
  obtain ⟨y, rfl⟩ := hs x
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨rename (Prod.mk i) y, aeval_rename _ _ _⟩

end MvPolynomial
