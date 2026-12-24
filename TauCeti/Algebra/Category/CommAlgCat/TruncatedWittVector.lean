/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Basic

/-!
# Truncated Witt vectors of commutative algebras

Let `p` be a prime, `R` a commutative ring and `n` a natural number. The truncated Witt vectors
`W_n(S)` of a commutative `R`-algebra `S` form a `W_n(R)`-algebra through `W_n(R) → W_n(S)`,
functorially in `S`. The corresponding functor for the full Witt vectors is
`CommAlgCat.wittVector`.

## Main definitions

* `CommAlgCat.truncatedWittVector p n R`: the functor `S ↦ W_n(S)` from `R`-algebras to
  `W_n(R)`-algebras.
-/

public section

open CategoryTheory

universe u w

namespace CommAlgCat

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (R : Type u) [CommRing R]

-- The body is exposed so that the ring `(truncatedWittVector p n R).obj S` is seen to be `W_n(S)`.
/-- The functor `S ↦ W_n(S)` from commutative `R`-algebras to commutative `W_n(R)`-algebras, where
`W_n(R)` acts on `W_n(S)` through `W_n(R) → W_n(S)`. -/
@[expose]
noncomputable def truncatedWittVector :
    CommAlgCat.{w} R ⥤ CommAlgCat.{w} (TruncatedWittVector p n R) where
  obj S :=
    letI := (TruncatedWittVector.map (p := p) n (algebraMap R S)).toAlgebra
    of (TruncatedWittVector p n R) (TruncatedWittVector p n S)
  map {S T} φ :=
    letI := (TruncatedWittVector.map (p := p) n (algebraMap R S)).toAlgebra
    letI := (TruncatedWittVector.map (p := p) n (algebraMap R T)).toAlgebra
    ofHom { TruncatedWittVector.map n (φ.hom : S →+* T) with
      commutes' := TruncatedWittVector.map_map_algebraMap n φ.hom }
  map_id S := by
    ext1
    exact DFunLike.ext _ _ fun x ↦ congr($(TruncatedWittVector.map_id (p := p) (A := S) n) x)
  map_comp {S T U} φ ψ := by
    ext1
    exact DFunLike.ext _ _ fun x ↦
      congr($(TruncatedWittVector.map_comp (p := p) n φ.hom.toRingHom ψ.hom.toRingHom) x)

variable {R}

/-- `W_n(R)` acts on `W_n(S)` through `W_n(R) → W_n(S)`. -/
@[simp]
theorem algebraMap_truncatedWittVector_obj (S : CommAlgCat.{w} R) (x : TruncatedWittVector p n R) :
    algebraMap (TruncatedWittVector p n R) ((truncatedWittVector p n R).obj S) x =
      TruncatedWittVector.map n (algebraMap R S) x :=
  (rfl)

/-- The functor `S ↦ W_n(S)` acts on morphisms by functoriality of truncated Witt vectors. -/
@[simp]
theorem truncatedWittVector_map_hom_apply {S T : CommAlgCat.{w} R} (φ : S ⟶ T)
    (x : TruncatedWittVector p n S) :
    ((truncatedWittVector p n R).map φ).hom x = TruncatedWittVector.map n (φ.hom : S →+* T) x :=
  (rfl)

end CommAlgCat
