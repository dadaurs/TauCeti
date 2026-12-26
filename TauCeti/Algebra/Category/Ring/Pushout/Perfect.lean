/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.PerfAlg
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Algebra.Category.Ring.Pushout

/-!
# Pushouts of perfect rings

For a prime `p`, the pushout of maps `A ⟶ B` and `A ⟶ C` in the category `TauCeti.PerfAlg p` of
perfect rings in which `p = 0` is the tensor product `B ⊗[A] C`, which is again perfect. This file
gives names to this pushout and its two maps, for algebras `B` and `C` over `A`, and shows that
finite v-covering families of perfect rings are stable under pushout.

## Main declarations

* `TauCeti.PerfAlg.tensorObj A B C`: the tensor product `B ⊗[A] C`, with the maps
  `TauCeti.PerfAlg.tensorInl A B C` and `TauCeti.PerfAlg.tensorInr A B C` from `B` and `C`.
* `TauCeti.PerfAlg.isPushout_tensorObj`: it is a pushout.
* `TauCeti.PerfAlg.desc_tmul`: the values on pure tensors of the maps given by the universal
  property.
* `TauCeti.PerfAlg.exists_isPushout_isVCover`: the pushout of a finite v-covering family of perfect
  rings is a v-covering family.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1.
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

omit [Algebra A.obj B.obj] in
/-- **Base change of finite v-covering families of perfect rings.** Let `f k : A ⟶ R k` be a finite
family which is jointly a v-cover. Its pushout along `g : A ⟶ B` is again jointly a v-cover. -/
theorem exists_isPushout_isVCover {ι : Type} [Finite ι] {R : ι → PerfAlg.{u} p} (f : ∀ k, A ⟶ R k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) (g : A ⟶ B) :
    ∃ (S : ι → PerfAlg.{u} p) (d : ∀ k, B ⟶ S k) (c : ∀ k, R k ⟶ S k),
      (RingHom.pi fun k ↦ (d k).hom.hom).IsVCover ∧ ∀ k, IsPushout (f k) g (c k) (d k) := by
  let := g.hom.hom.toAlgebra
  let (k : ι) : Algebra A.obj (R k).obj := (f k).hom.hom.toAlgebra
  exact ⟨fun k ↦ tensorObj A B (R k), fun k ↦ tensorInl A B (R k), fun k ↦ tensorInr A B (R k),
    RingHom.IsVCover.pi_of_isPushout.{u, 0} hf fun k ↦
      .map (ObjectProperty.ι _) (isPushout_tensorObj (B := B) (C := R k) rfl rfl).flip,
    fun k ↦ (isPushout_tensorObj rfl rfl).flip⟩

end TauCeti.PerfAlg
