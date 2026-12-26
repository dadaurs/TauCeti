/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.PerfAlg

/-!
# Pushouts of perfect rings

For a prime `p`, the pushout of maps `A ⟶ B` and `A ⟶ C` in the category `TauCeti.PerfAlg p` of
perfect rings in which `p = 0` is the tensor product `B ⊗[A] C`, which is again perfect. This file
gives names to this pushout and its two maps, for algebras `B` and `C` over `A`.

## Main declarations

* `TauCeti.PerfAlg.tensorObj A B C`: the tensor product `B ⊗[A] C`, with the maps
  `TauCeti.PerfAlg.tensorInl A B C` and `TauCeti.PerfAlg.tensorInr A B C` from `B` and `C`.
* `TauCeti.PerfAlg.isPushout_tensorObj`: it is a pushout.
* `TauCeti.PerfAlg.desc_tmul`: the values on pure tensors of the maps given by the universal
  property.
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.PerfAlg

variable {p : ℕ} [Fact p.Prime] (A B C : PerfAlg.{u} p) [Algebra A.obj B.obj] [Algebra A.obj C.obj]

/-- The tensor product `B ⊗[A] C` of perfect rings in which `p = 0`, as an object of
`TauCeti.PerfAlg p`. -/
abbrev tensorObj : PerfAlg.{u} p :=
  ⟨.of (B.obj ⊗[A.obj] C.obj), A.property.tensorProduct B.property C.property⟩

/-- The map `b ↦ b ⊗ 1` from `B` to `B ⊗[A] C`. -/
abbrev tensorInl : B ⟶ tensorObj A B C :=
  ObjectProperty.homMk (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)

/-- The map `c ↦ 1 ⊗ c` from `C` to `B ⊗[A] C`. -/
abbrev tensorInr : C ⟶ tensorObj A B C :=
  ObjectProperty.homMk (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)

variable {A B C}

/-- The tensor product is the pushout of perfect rings. -/
theorem isPushout_tensorObj {f : A ⟶ B} {g : A ⟶ C}
    (hf : algebraMap A.obj B.obj = f.hom.hom) (hg : algebraMap A.obj C.obj = g.hom.hom) :
    IsPushout f g (tensorInl A B C) (tensorInr A B C) := by
  have h := CommRingCat.isPushout_tensorProduct A.obj B.obj C.obj
  rw [hf, hg] at h
  exact .of_map_of_faithful (ObjectProperty.ι _) h

/-- The map out of the pushout `B ⊗[A] C` given by `u : B ⟶ D` and `v : C ⟶ D` sends `b ⊗ c` to
`u b * v c`. -/
theorem desc_tmul {f : A ⟶ B} {g : A ⟶ C}
    (h : IsPushout f g (tensorInl A B C) (tensorInr A B C)) {D : PerfAlg.{u} p} (u : B ⟶ D)
    (v : C ⟶ D) (w : f ≫ u = g ≫ v) (b : B.obj) (c : C.obj) :
    (h.desc u v w).hom.hom (b ⊗ₜ c) = u.hom.hom b * v.hom.hom c := by
  have hb : (h.desc u v w).hom.hom (b ⊗ₜ 1) = u.hom.hom b :=
    congr(($(h.inl_desc u v w)).hom.hom b)
  have hc : (h.desc u v w).hom.hom (1 ⊗ₜ c) = v.hom.hom c :=
    congr(($(h.inr_desc u v w)).hom.hom c)
  rw [← hb, ← hc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end TauCeti.PerfAlg
