import re
P='/home/user/TauCeti/TauCeti/RingTheory/'
f=P+'RingHom/VCover/PerfectField.lean'; s=open(f).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r('''public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Algebra.Algebra.Pi
import TauCeti.RingTheory.Flat.BaseChangeSubmodule
import TauCeti.RingTheory.Flat.Reduced.PrimeDetection
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.RingTheory.RingHom.VCover.Equalizer
import TauCeti.RingTheory.RingHom.VCover.FiniteFamily
''','''public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Algebra.Algebra.Pi
import TauCeti.RingTheory.Flat.Reduced.PerfectField
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.RingTheory.RingHom.VCover.Equalizer
import TauCeti.RingTheory.RingHom.VCover.FiniteFamily
import TauCeti.RingTheory.RingHom.VCover.PerfectRefinement
''')
a=s.index('# Perfect fields, v-covers'); b=s.index('## References')
s=s[:a]+'''# Perfect fields and v-covers

Let `A` be a ring in which `p = 0`, for a prime number `p`, and let `A → B k` be a finite family of
ring homomorphisms. This file relates descent along such a family to perfect fields.

* If `A` is perfect, the rings `B k` are reduced and the family is jointly a v-cover, elements
  `t k ∈ P ⊗[A] B k` for a flat `A`-module `P` come from a unique element of `P` as soon as `t k`
  and `t l` have the same image in `P ⊗[A] K` for all homomorphisms over `A` from `B k` and `B l` to
  a perfect field `K`. So the condition of `RingHom.IsVCover.existsUnique_forall_tmul_one_eq` on
  `B k ⊗[A] B l` can be checked at perfect fields.
* If the family is jointly surjective on prime spectra, a homomorphism from `A` to a field of
  characteristic `p` extends to some member of the family after an extension of the field, which can
  be taken perfect.

## Main results

* `RingHom.exists_perfectField_comp_eq`: extension of homomorphisms to fields.
* `RingHom.IsVCover.existsUnique_forall_tmul_one_eq_of_perfectField`: descent of elements, with
  compatibility at perfect fields.

'''+s[b:]
a=s.index('/-- **Perfect fields detect'); b=s.index('/-- Let `f k : A →+* B k`')
s=s[:a]+s[b:]
a=s.index('/-- Let `f k : A →+* B k`'); b=s.index('    {K : Type u} [Field K] [CharP K p] (φ')
s=s[:a]+'''/-- Let `f k : A →+* B k` be a finite family which is jointly surjective on prime spectra, for
instance jointly a v-cover, and `φ : A →+* K` a homomorphism to a field of characteristic `p`. There
are a perfect field `L` over `K` and an index `k` such that `A → K → L` extends to `B k`. -/
theorem RingHom.exists_perfectField_comp_eq {A : Type u} [CommRing A] {ι : Type} [_root_.Finite ι]
    {B : ι → Type u} [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k}
    (hf : Function.Surjective (PrimeSpectrum.comap (RingHom.pi f)))
'''+s[b:]
r('hf.comap_surjective ⟨','hf ⟨')
a=s.index('/-- **Descent of elements')
s=s[:a]+'namespace RingHom.IsVCover\n\n'+s[a:]
r('''/-- **Descent of elements, with compatibility at perfect fields.** Let `A` be a perfect ring in
which `p = 0`, `A → B k` a finite family of homomorphisms to perfect rings which is jointly a
v-cover, and `P` a flat `A`-module. A family of elements `t k` of `P ⊗[A] B k` comes from a unique
element of `P` if for all `k` and `l`, all perfect fields `K` over `A` and all `A`-algebra
homomorphisms `B k → K` and `B l → K`, the images of `t k` and `t l` in `P ⊗[A] K` are equal. -/
theorem existsUnique_forall_tmul_one_eq_of_perfectField {A''','''/-- `RingHom.IsVCover.existsUnique_forall_tmul_one_eq_of_perfectField` for perfect rings `B k`. In
this case the rings `B k ⊗[A] B l` are perfect, hence reduced. -/
private theorem existsUnique_forall_tmul_one_eq_of_perfectRing {A''')
r('''
end RingHom.IsVCover''','''
/-- **Descent of elements, with compatibility at perfect fields.** Let `A` be a perfect ring in
which `p = 0`, `A → B k` a finite family of homomorphisms to reduced rings which is jointly a
v-cover, and `P` a flat `A`-module. A family of elements `t k` of `P ⊗[A] B k` comes from a unique
element of `P` if for all `k` and `l`, all perfect fields `K` over `A` and all `A`-algebra
homomorphisms `B k → K` and `B l → K`, the images of `t k` and `t l` in `P ⊗[A] K` are equal. -/
theorem existsUnique_forall_tmul_one_eq_of_perfectField {A : Type u}
    [CommRing A] [PerfectRing A p] (hA : (p : A) = 0) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, IsReduced (B k)] [∀ k, Algebra A (B k)]
    (hB : (RingHom.pi fun k ↦ algebraMap A (B k)).IsVCover) {P : Type*} [AddCommGroup P]
    [Module A P] [Module.Flat A P] (t : ∀ k, P ⊗[A] B k)
    (ht : ∀ (k l : ι) (K : Type u) [Field K] [CharP K p] [PerfectRing K p] [Algebra A K]
      (g : B k →ₐ[A] K) (g' : B l →ₐ[A] K),
      g.toLinearMap.lTensor P (t k) = g'.toLinearMap.lTensor P (t l)) :
    ∃! x : P, ∀ k, x ⊗ₜ[A] (1 : B k) = t k := by
  -- Pass to the perfections `C k` of the `B k`.
  obtain ⟨C, _, _, j, _, hC⟩ := hB.exists_perfectRing_isPRadical p fun k ↦ by
    rw [← map_natCast (algebraMap A (B k)), hA, map_zero]
  let (k : ι) : Algebra A (C k) := ((j k).comp (algebraMap A (B k))).toAlgebra
  let j' (k : ι) : B k →ₐ[A] C k := { j k with commutes' := fun _ ↦ rfl }
  -- As `B k` is reduced and `P` is flat, `P ⊗[A] B k` embeds into `P ⊗[A] C k`.
  have hj (k : ι) : Function.Injective ((j' k).toLinearMap.lTensor P) := by
    refine Module.Flat.lTensor_preserves_injective_linearMap _ ((injective_iff_map_eq_zero (j k)).2
      fun x hx ↦ IsReduced.eq_zero _ ?_)
    rw [← mem_nilradical, ← pNilradical_eq_nilradical (Fact.out : p.Prime).one_lt]
    exact IsPRadical.ker_le (j k) p hx
  refine (existsUnique_congr fun x ↦ forall_congr' fun k ↦ ?_).1
    (existsUnique_forall_tmul_one_eq_of_perfectRing p hA hC (P := P)
      (fun k ↦ (j' k).toLinearMap.lTensor P (t k)) fun k l K _ _ _ _ g g' ↦ ?_)
  · rw [← (hj k).eq_iff]
    simp
  · rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
    exact ht k l K (g.comp (j' k)) (g'.comp (j' l))

end RingHom.IsVCover''')
open(f,'w').write(s)

f=P+'Filtration/DeterminantLine/Adic/Algebra.lean'; s=open(f).read()
r("rw [← mul_one r, ← smul_eq_mul, ← smul_tmul']","rw [tmul_eq_smul_one_tmul]")
r('''    (hG : ∀ i ≤ h, ((F.N i).baseChange B).map e.toLinearMap = G.N i) (hG₀ : G.N 0 = ⊤)
    (hGh : G.N h = ⊥) (x : F.detLine h) :
    detLineBaseChangeAdicEquiv hD hG₀ hGh (1 ⊗ₜ detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ x)) =
''','''    (hG : ∀ i ≤ h, ((F.N i).baseChange B).map e.toLinearMap = G.N i) (x : F.detLine h) :
    detLineBaseChangeAdicEquiv (F := G) (h := h) hD (by simp [← hG 0 h.zero_le, h₀])
        (by simp [← hG h le_rfl, hh]) (1 ⊗ₜ detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ x)) =
''')
r('''  have := hasFiniteProjectiveGradedPieces_baseChange hD hG₀
''','''  have := hasFiniteProjectiveGradedPieces_baseChange (F := G) hD
    (by simp [← hG 0 h.zero_le, h₀])
''')
r('''= G.N i) (hG₀ : G.N 0 = ⊤)
        (hGh : G.N h = ⊥) (x : F.detLine h),
        detLineBaseChangeAdicEquiv hD hG₀ hGh (1 ⊗ₜ detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ x)) =
''','''= G.N i) (x : F.detLine h),
        detLineBaseChangeAdicEquiv (F := G) (h := h) hD (by simp [← hG 0 h.zero_le, h₀])
            (by simp [← hG h le_rfl, hh]) (1 ⊗ₜ detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ x)) =
''')
r('''fun h₀ hh _ _ hinj hG hG₀ hGh x ↦''','''fun h₀ hh _ _ hinj hG x ↦''')
r('''h₀ hh hinj hG hG₀ hGh x''','''h₀ hh hinj hG x''')
open(f,'w').write(s)
