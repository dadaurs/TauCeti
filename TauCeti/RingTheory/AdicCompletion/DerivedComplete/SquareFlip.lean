/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Square
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Coextend

/-!
# Symmetry of completed extension squares

Coextension of scalars turns the universal property over one side of a
square into a balanced pairing property over the original ring. This
allows interchanging the two factors, even before taking any reductions.
-/

public noncomputable section

open CategoryTheory ModuleCat

universe u

namespace TauCeti.IsCompleteSquare

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {j : S →+* B} {k : R →+* S} {f : A →+* B}
  {D : Ideal R} {h : f.comp i = j.comp k} (hs : IsCompleteSquare (D.map i) h)
  {Z : ModuleCat.{u} R} (hz : IsDerivedComplete D Z)

/-- Currying an additive map with the base scalar law. -/
def curryBase (g : B →+ Z) (hg : ∀ a b, g (f (i a) * b) = a • g b) :
    viaRing f →ₗ[A] (coextendScalars i).obj Z where
  toFun b := (CoextendScalars.equiv i Z).symm
    { toFun := fun a ↦ g (f a * (@id B b))
      map_add' := fun a a' ↦ by
        change g (f ((@id A a) + (@id A a')) * (@id B b)) = _
        rw [map_add, add_mul, map_add]
        rfl
      map_smul' := fun a a' ↦ by
        change g (f (i a * (@id A a')) * (@id B b)) = a • g (f a' * (@id B b))
        erw [map_mul f, mul_assoc, hg]
        rfl }
  map_add' b b' := by
    apply CoextendScalars.ext
    apply LinearMap.ext
    intro a
    change g (f a * ((@id B b) + (@id B b'))) = g (f a * (@id B b)) + g (f a * (@id B b'))
    rw [mul_add, map_add]
  map_smul' a b := by
    apply CoextendScalars.ext
    apply LinearMap.ext
    intro x
    change g (f x * (f a * (@id B b))) = g (f ((@id A x) * a) * (@id B b))
    erw [map_mul f, mul_assoc]
    rfl

theorem curryBase_apply (g : B →+ Z) (hg : ∀ a b, g (f (i a) * b) = a • g b)
    (b : B) (a : A) : curryBase g hg b a = g (f a * b) := by rfl

include hs hz in
/-- Uniqueness for maps obeying the base scalar law. -/
theorem ext_base (g g' : B →+ Z) (hg : ∀ a b, g (f (i a) * b) = a • g b)
    (hg' : ∀ a b, g' (f (i a) * b) = a • g' b)
    (he : ∀ (s : S) (a : A), g (f a * j s) = g' (f a * j s)) : g = g' := by
  have hw : IsDerivedComplete (D.map i) ((coextendScalars i).obj Z) :=
    IsDerivedComplete.coextend i hz
  have hh : curryBase g hg = curryBase g' hg' := by
    apply hs.ext hw
    intro s
    apply CoextendScalars.ext
    exact LinearMap.ext fun a ↦ he s a
  ext b
  have he' : curryBase g hg b (1 : A) = curryBase g' hg' b (1 : A) := by rw [hh]
  simpa only [curryBase_apply, map_one, one_mul] using he'

include hs hz in
/-- Existence for a pairing linear in one variable and balanced
over the original base. -/
theorem lift_base (l : S →+ (viaRing i →ₗ[R] Z))
    (hl : ∀ r s (x : A), l (k r * s) x = l s ((x : A) * i r)) :
    ∃ g : B →+ Z, (∀ a b, g (f (i a) * b) = a • g b) ∧
      ∀ (s : S) (x : A), g (f x * j s) = l s x := by
  let E := CoextendScalars.equiv i Z
  let p : S →+ (coextendScalars i).obj Z := E.symm.toAddMonoidHom.comp l
  have hp : ∀ r s, p (k r * s) = i r • p s := by
    intro r s
    apply CoextendScalars.ext
    apply LinearMap.ext
    intro x
    exact hl r s x
  have hw : IsDerivedComplete (D.map i) ((coextendScalars i).obj Z) :=
    IsDerivedComplete.coextend i hz
  obtain ⟨v, hv⟩ := hs.lift hw p hp
  let g : B →+ Z :=
    { toFun := fun b ↦ v b (1 : A)
      map_zero' := by
        change v (0 : viaRing f) (1 : A) = 0
        rw [map_zero]
        rfl
      map_add' := fun b b' ↦ by
        change v ((show viaRing f from b) + (show viaRing f from b')) (1 : A) = _
        rw [map_add]
        rfl }
  have he (x : A) (b : B) : g (f x * b) = v b x := by
    change v (x • (show viaRing f from b)) (1 : A) = _
    rw [map_smul, CoextendScalars.smul_apply, one_mul]
  refine ⟨g, fun a b ↦ (he (i a) b).trans ?_, fun s x ↦ (he x (j s)).trans ?_⟩
  · have hh := map_smul (E (v b)) a (show viaRing i from (1 : A))
    change v b (i a * 1) = a • g b at hh
    exact (congrArg (fun x : A ↦ v b x) (mul_one (i a)).symm).trans hh
  · rw [hv]
    rfl

include hs in
/-- The two base rings play symmetric roles when both ideals of
definition come from the original base. -/
theorem flip : IsCompleteSquare (D.map k) h.symm := by
  intro Y hy
  let T := (restrictScalars k).obj Y
  have ht : IsDerivedComplete D T := IsDerivedComplete.restrict k le_rfl hy
  have hh (r : R) : f (i r) = j (k r) := RingHom.congr_fun h r
  constructor
  · intro u v huv
    have he (a : A) : u (f a) = v (f a) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom huv) a
    have hl (t : viaRing j ⟶ Y) (r : R) (b : B) : t (f (i r) * b) = k r • t b := by
      rw [hh]
      exact map_smul t.hom _ _
    have hc : (show B →+ T from u.hom.toAddMonoidHom) = v.hom.toAddMonoidHom := by
      refine hs.ext_base ht _ _ (hl u) (hl v) ?_
      intro s a
      change u (f a * j s) = v (f a * j s)
      rw [mul_comm]
      exact (map_smul u.hom s (show viaRing j from f a)).trans
        ((congrArg (s • ·) (he a)).trans (map_smul v.hom s (show viaRing j from f a)).symm)
    ext b
    exact DFunLike.congr_fun hc b
  · intro l
    let p : S →+ (viaRing i →ₗ[R] T) :=
      { toFun := fun s ↦
          { toFun := fun a ↦ s • (show Y from l a)
            map_add' := by intro a b; rw [map_add]; exact smul_add s _ _
            map_smul' := by intro r a; rw [map_smul]; exact smul_comm s (k r) (l a : Y) }
        map_zero' := LinearMap.ext fun a ↦ zero_smul S (l a : Y)
        map_add' := fun s t ↦ LinearMap.ext fun a ↦ add_smul s t (l a : Y) }
    have hp (r : R) (s : S) (a : A) : p (k r * s) a = p s (a * i r) := by
      rw [mul_comm a]
      change (k r * s) • (l a : Y) = s • (l (r • (show viaRing i from a)) : Y)
      rw [map_smul, mul_comm, mul_smul]
      rfl
    obtain ⟨g, hg, hv⟩ := hs.lift_base ht p hp
    have hs' (s : S) (b : B) : g (j s * b) = s • (g b : Y) := by
      let L := g.comp (AddMonoidHom.mulLeft (j s))
      let M : B →+ T :=
        { toFun := fun b ↦ s • (g b : Y)
          map_zero' := by rw [map_zero]; exact smul_zero s
          map_add' := by intro a b; rw [map_add]; exact smul_add s _ _ }
      suffices L = M from DFunLike.congr_fun this b
      apply hs.ext_base ht
      · intro a x
        change g (j s * (f (i a) * x)) = (a • g (j s * x) : T)
        rw [mul_left_comm, hg]
      · intro a x
        change s • (g (f (i a) * x) : Y) = k a • s • (g x : Y)
        rw [hg]
        exact smul_comm s (k a) (g x : Y)
      · intro t a
        change g (j s * (f a * j t)) = s • (g (f a * j t) : Y)
        rw [mul_left_comm, ← map_mul j, hv, hv]
        exact mul_smul s t (l a : Y)
    let v : viaRing j →ₗ[S] Y :=
      { toFun := g
        map_add' := map_add g
        map_smul' := hs' }
    refine ⟨ModuleCat.ofHom (X := viaRing j) (Y := Y) v, ?_⟩
    ext a
    have he := hv 1 a
    rw [map_one, mul_one] at he
    exact he.trans (one_smul S (l a : Y))

end TauCeti.IsCompleteSquare
