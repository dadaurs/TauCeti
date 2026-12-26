/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.PicardGroup.RankOne
import TauCeti.RingTheory.Support.BaseChange

/-!
# Generation of modules on functors at perfect fields

Let `M` be a Cartesian module on a functor `F` of perfect rings, with finitely generated values. By
Nakayama's lemma, elements of the value of `M` at a point over `A` generate it if their images
generate the values over all perfect fields which receive `A`. In particular, sections of a line
bundle on `F` generate all its values, if at every point over a perfect field one of them is not
zero.

## Main results

* `TauCeti.PointModule.IsCartesian.span_range_eq_top_of_forall_isField`: generation of a value is
  detected at perfect fields.
* `TauCeti.PointModule.IsVectorBundle.invertible`: the values of a line bundle are invertible
  modules.
* `TauCeti.PointModule.IsVectorBundle.span_range_eval_eq_top`: sections of a line bundle without
  common zero over perfect fields generate its values.

## References

* [The Stacks Project, Lemma 10.20.1](https://stacks.math.columbia.edu/tag/00DV) (Nakayama's
  lemma).
-/

public section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} [Fact p.Prime] {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F}
  {A : PerfAlg.{u} p} {ι : Type*}

/-- **Generation is detected at perfect fields.** Let `M` be a Cartesian module on `F` whose value
at `x ∈ F(A)` is finitely generated. Elements `m i` of `M_x` generate it if their images generate
`M_{F(φ) x}` for every map `φ : A ⟶ K` to a perfect field. The images belong to a restriction of
scalars of this `K`-module, and are read as its elements. -/
theorem IsCartesian.span_range_eq_top_of_forall_isField (hM : M.IsCartesian) {x : F.obj A}
    [Module.Finite A.obj (M.value x)] {m : ι → M.value x}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K), Submodule.span K.obj
      (Set.range fun i ↦ (show M.value (F.map φ x) from M.restrict φ rfl (m i))) = ⊤) :
    Submodule.span A.obj (Set.range m) = ⊤ := by
  set N := Submodule.span A.obj (Set.range m)
  by_contra hne
  -- The quotient by the span is not zero, so its annihilator lies in a maximal ideal.
  have hQ : Module.annihilator A.obj (M.value x ⧸ N) ≠ ⊤ := by
    rwa [Ne, Module.annihilator_eq_top_iff, Submodule.Quotient.subsingleton_iff]
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hQ
  obtain ⟨K, _, _, _, φ, rfl⟩ := 𝔪.exists_ringHom_perfectField_ker_eq A.natCast_eq_zero
  let K' : PerfAlg.{u} p := ⟨.of K, isPerfectFpAlgebra_iff.mpr ⟨‹_›, CharP.cast_eq_zero K p⟩⟩
  let f : A ⟶ K' := ObjectProperty.homMk (CommRingCat.ofHom φ)
  let : Algebra A.obj K := φ.toAlgebra
  -- The base change of the quotient to `K` vanishes, since the `m i` generate over `K`.
  have hK : Subsingleton (K ⊗[A.obj] (M.value x ⧸ N)) := by
    let l : M.value x →ₛₗ[f.hom.hom] K ⊗[A.obj] (M.value x ⧸ N) :=
      { toFun a := 1 ⊗ₜ N.mkQ a
        map_add' a b := by rw [map_add, tmul_add]
        map_smul' r a := by
          rw [map_smul, tmul_smul, ← algebraMap_smul K]
          rfl }
    obtain ⟨ψ, hψ, -⟩ := hM.existsUnique_linearMap f (rfl : F.map f x = _) l
    have hψ0 : ψ = 0 := LinearMap.ext_on_range (h K' (Field.toIsField K) f) fun i ↦
      (hψ (m i)).trans <| (congrArg (_ ⊗ₜ[A.obj] ·)
        ((Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span ⟨i, rfl⟩))).trans
          (tmul_zero _ _)
    refine subsingleton_of_forall_eq 0 fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul c q =>
      obtain ⟨a, rfl⟩ := N.mkQ_surjective q
      have h1 : (1 : K) ⊗ₜ[A.obj] N.mkQ a = 0 := (hψ a).symm.trans (by rw [hψ0]; rfl)
      rw [← mul_one c, ← smul_eq_mul, ← smul_tmul', h1, smul_zero]
    | add s t hs ht => rw [hs, ht, add_zero]
  rw [← TauCeti.Module.annihilator_map_eq_top_iff_subsingleton_tensorProduct,
    RingHom.algebraMap_toAlgebra,
    (Ideal.map_eq_bot_iff_le_ker _).mpr hle] at hK
  exact bot_ne_top hK

omit [Fact p.Prime] in
/-- The values of a line bundle are invertible modules. -/
theorem IsVectorBundle.invertible (hM : M.IsVectorBundle 1) (x : F.obj A) :
    Module.Invertible A.obj (M.value x) :=
  have := hM.finite x
  have := hM.projective x
  .of_rankAtStalk_eq_one (hM.rank x)

omit [Fact p.Prime] in
/-- Over a field, a nonzero element of the value of a line bundle generates it. -/
private theorem span_singleton_eq_top_of_ne_zero (hM : M.IsVectorBundle 1) (hA : IsField A.obj)
    {x : F.obj A} {a : M.value x} (ha : a ≠ 0) : Submodule.span A.obj {a} = ⊤ := by
  have := hM.invertible x
  let := hA.toField
  exact (finrank_eq_one_iff_of_ne_zero a ha).mp (Module.Invertible.finrank_eq_one ..)

/-- **Sections of a line bundle without common zero generate it.** If at every point over a perfect
field one of the sections `s i` of the line bundle `M` is not zero, then the values of the `s i` at
every point generate the value of `M`. -/
theorem IsVectorBundle.span_range_eval_eq_top (hM : M.IsVectorBundle 1) {s : ι → M.sections}
    (hs : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y : F.obj K), ∃ i, eval (s i) y ≠ 0)
    (x : F.obj A) : Submodule.span A.obj (Set.range fun i ↦ eval (s i) x) = ⊤ := by
  have := hM.finite x
  refine hM.isCartesian.span_range_eq_top_of_forall_isField fun K hK φ ↦ ?_
  obtain ⟨i, hi⟩ := hs K hK (F.map φ x)
  refine top_unique ((span_singleton_eq_top_of_ne_zero hM hK hi).ge.trans
    (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i, restrict_eval (s i) φ rfl⟩)))

end TauCeti.PointModule
