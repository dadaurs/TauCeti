module

public import PS
public import TauCeti.Algebra.Category.Ring.PerfAlg
public import TauCeti.Algebra.Category.Ring.WittVector
public import TauCeti.RingTheory.RingHom.VCover
import TauCeti.RingTheory.RingHom.VCover.FiniteFamily
import TauCeti.RingTheory.WittVector.Truncated.Basic
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.Algebra.Category.Ring.Perfect
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.Algebra.CharP.CharAndCard

public section

open CategoryTheory Opposite TensorProduct

universe u v w t

namespace TauCeti.vect

variable (p : ℕ) [Fact p.Prime]

/-- the coefficient ring -/
abbrev perfRing (p : ℕ) : (PerfAlg.{u} p)ᵒᵖᵒᵖ ⥤ CommRingCat.{u} :=
  unopUnop _ ⋙ ObjectProperty.ι _

/-- const coeff -/
@[expose]
noncomputable def wittConst : perfRing.{u} p ⋙ CommRingCat.wittVector p ⟶ perfRing p where
  app _ := CommRingCat.ofHom WittVector.constantCoeff
  naturality _ _ f := by
    ext x
    exact WittVector.map_coeff ((perfRing p).map f).hom x 0

/-- const coeff -/
@[expose]
noncomputable def truncatedWittConst (m : ℕ) [NeZero m] :
    perfRing.{u} p ⋙ CommRingCat.truncatedWittVector p m ⟶ perfRing p where
  app _ := CommRingCat.ofHom TruncatedWittVector.constantCoeff
  naturality _ _ f := by
    ext x
    exact TruncatedWittVector.constantCoeff_map ((perfRing p).map f).hom x

section Family

variable {p} {κ : Type} [Finite κ] {A : PerfAlg.{u} p} {B : κ → PerfAlg.{u} p} {f : ∀ k, A ⟶ B k}

theorem glues_perfRing (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) :
    Glues (perfRing p) fun k ↦ (f k).op := by
  intro c hc
  let (k : κ) : Algebra A.obj (B k).obj := (f k).hom.hom.toAlgebra
  have h := hf.existsUnique_forall_tmul_one_eq p A.natCast_eq_zero (P := A.obj)
    (B := fun k ↦ (B k).obj) (fun k ↦ (1 : A.obj) ⊗ₜ[A.obj] (c k : (B k).obj)) fun k l ↦ ?_
  · refine (existsUnique_congr fun a ↦ forall_congr' fun k ↦ ?_).mp h
    rw [← (TensorProduct.lid A.obj (B k).obj).injective.eq_iff, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, one_smul, Algebra.smul_def, mul_one]
    rfl
  · let C : PerfAlg.{u} p := ⟨.of ((B k).obj ⊗[A.obj] (B l).obj),
      A.property.tensorProduct (B k).property (B l).property⟩
    let g₁ : B k ⟶ C := ObjectProperty.homMk (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : (B k).obj →ₐ[A.obj] _).toRingHom)
    let g₂ : B l ⟶ C := ObjectProperty.homMk (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (B l).obj →ₐ[A.obj] _).toRingHom)
    refine congrArg (fun x : C.obj ↦ (1 : A.obj) ⊗ₜ[A.obj] x)
      (hc (Y := op C) (i := k) (j := l) g₁.op g₂.op (Quiver.Hom.unop_inj ?_))
    ext a
    exact ((Algebra.TensorProduct.includeLeft : (B k).obj →ₐ[A.obj] _).commutes a).trans
      ((Algebra.TensorProduct.includeRight : (B l).obj →ₐ[A.obj] (B k).obj ⊗[A.obj] _).commutes
        a).symm

theorem glues_wittVector (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) :
    Glues (perfRing p ⋙ CommRingCat.wittVector p) fun k ↦ (f k).op := by
  intro c hc
  have (n : ℕ) := glues_perfRing hf (fun k ↦ (c k).coeff n) fun Y i j u v huv ↦ by
    have := congrArg (fun x : WittVector p Y.unop.obj ↦ x.coeff n) (hc u v huv)
    exact (WittVector.map_coeff _ (c i) n).symm.trans (this.trans (WittVector.map_coeff _ (c j) n))
  choose a ha ha' using this
  refine ⟨WittVector.mk p a, fun k ↦ WittVector.ext fun n ↦ ?_, fun b hb ↦ WittVector.ext fun n ↦ ?_⟩
  · exact (WittVector.map_coeff _ _ n).trans (ha n k)
  · refine ha' n (b.coeff n) fun k ↦ (WittVector.map_coeff _ b n).symm.trans ?_
    exact congrArg (fun x : WittVector p (B k).obj ↦ x.coeff n) (hb k)

theorem glues_truncatedWittVector (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) (m : ℕ) :
    Glues (perfRing p ⋙ CommRingCat.truncatedWittVector p m) fun k ↦ (f k).op := by
  intro c hc
  have (n : Fin m) := glues_perfRing hf (fun k ↦ TruncatedWittVector.coeff n (c k)) fun Y i j u v huv ↦ by
    have := congrArg (fun x : TruncatedWittVector p m Y.unop.obj ↦ x.coeff n) (hc u v huv)
    exact (TruncatedWittVector.map_coeff _ _ (c i) n).symm.trans
      (this.trans (TruncatedWittVector.map_coeff _ _ (c j) n))
  choose a ha ha' using this
  refine ⟨TruncatedWittVector.mk p a, fun k ↦ TruncatedWittVector.ext (p := p) fun n ↦ ?_,
    fun b hb ↦ TruncatedWittVector.ext (p := p) fun n ↦ ?_⟩
  · refine (TruncatedWittVector.map_coeff _ _ _ n).trans ?_
    rw [TruncatedWittVector.coeff_mk]
    exact ha n k
  · rw [TruncatedWittVector.coeff_mk]
    refine ha' n (TruncatedWittVector.coeff n b) fun k ↦
      (TruncatedWittVector.map_coeff _ _ b n).symm.trans ?_
    exact congrArg (fun x : TruncatedWittVector p m (B k).obj ↦ x.coeff n) (hb k)

end Family

section Ring

variable {p} {T : Type u} [CommRing T] [PerfectRing T p] (hT : (p : T) = 0)
include hT

omit [PerfectRing T p] in
private theorem subsingleton_or_charP : Subsingleton T ∨ CharP T p := by
  rcases subsingleton_or_nontrivial T with h | h
  · exact .inl h
  · exact .inr ((CharP.charP_iff_prime_eq_zero Fact.out).mpr hT)

private theorem dvd_of_coeff_zero_eq_zero {a : WittVector p T} (h : a.coeff 0 = 0) :
    (p : WittVector p T) ∣ a := by
  rcases subsingleton_or_charP hT with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  · exact Ideal.mem_span_singleton.mp ((WittVector.mem_span_p_iff_coeff_zero_eq_zero a).mpr h)

private theorem isAdicComplete_wittVector :
    IsAdicComplete (Ideal.span {(p : WittVector p T)}) (WittVector p T) := by
  rcases subsingleton_or_charP hT with _ | _
  · infer_instance
  · infer_instance

private theorem eq_of_natCast_pow_mul_eq {k : ℕ} {a b : WittVector p T}
    (h : (p : WittVector p T) ^ k * a = (p : WittVector p T) ^ k * b) : a = b := by
  rcases subsingleton_or_charP hT with _ | _
  · exact Subsingleton.elim _ _
  induction k with
  | zero => simpa using h
  | succ k ih =>
    refine ih (sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero _ ?_))
    linear_combination h

private theorem wittVector_dvd {k : ℕ} {a b : WittVector p T}
    (h : (p : WittVector p T) ^ k * a = (p : WittVector p T) ^ (k + 1) * b) :
    (p : WittVector p T) ∣ a :=
  ⟨b, eq_of_natCast_pow_mul_eq hT (k := k) (by rw [h, pow_succ, mul_assoc])⟩

omit hT [PerfectRing T p] in
private theorem subsingleton_truncatedWittVector (m : ℕ) [Subsingleton T] :
    Subsingleton (TruncatedWittVector p m T) :=
  ⟨fun _ _ ↦ TruncatedWittVector.ext fun _ ↦ Subsingleton.elim _ _⟩

omit [PerfectRing T p] in
private theorem truncatedWittVector_natCast_pow (m : ℕ) : (p : TruncatedWittVector p m T) ^ m = 0 := by
  rcases subsingleton_or_charP hT with _ | _
  · have := subsingleton_truncatedWittVector (p := p) (T := T) m
    exact Subsingleton.elim _ _
  · rw [← Nat.cast_pow, CharP.cast_eq_zero]

private theorem truncatedWittVector_dvd {m k : ℕ} (hk : k < m) {a b : TruncatedWittVector p m T}
    (h : (p : TruncatedWittVector p m T) ^ k * a = (p : TruncatedWittVector p m T) ^ (k + 1) * b) :
    (p : TruncatedWittVector p m T) ∣ a := by
  rcases subsingleton_or_charP hT with _ | _
  · have := subsingleton_truncatedWittVector (p := p) (T := T) m
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p m T a
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p m T b
  have h1 : (p : WittVector p T) ^ k * a - (p : WittVector p T) ^ (k + 1) * b ∈
      RingHom.ker (WittVector.truncate (p := p) (R := T) m) := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, map_pow, map_pow, map_natCast, h, sub_self]
  rw [WittVector.ker_truncate, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h2 : a = p * (b + p ^ n * c) := eq_of_natCast_pow_mul_eq hT (k := k) (by
    linear_combination hc)
  exact ⟨WittVector.truncate _ (b + p ^ n * c), by rw [h2, map_mul, map_natCast]⟩

private theorem truncatedWittVector_dvd_of_constantCoeff {m : ℕ} [NeZero m]
    {a : TruncatedWittVector p m T} (h : TruncatedWittVector.constantCoeff a = 0) :
    (p : TruncatedWittVector p m T) ∣ a := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p m _ a
  rw [TruncatedWittVector.constantCoeff_wittVector_truncate] at h
  obtain ⟨b, rfl⟩ := dvd_of_coeff_zero_eq_zero hT h
  exact ⟨WittVector.truncate m b, by rw [map_mul, map_natCast]⟩

omit [PerfectRing T p] in
private theorem isAdicComplete_truncatedWittVector (m : ℕ) :
    IsAdicComplete (Ideal.span {(p : TruncatedWittVector p m T)}) (TruncatedWittVector p m T) :=
  isAdicComplete_of_pow_smul_eq_bot (k := m) (by
    rw [Ideal.span_singleton_pow, truncatedWittVector_natCast_pow hT]; simp)

end Ring

theorem isPadicLift_wittConst : IsPadicLift (wittConst.{u} p) p where
  surjective _ := WittVector.constantCoeff_surjective p
  dvd Y _ h := dvd_of_coeff_zero_eq_zero (T := Y.unop.obj) Y.unop.natCast_eq_zero h
  natCast_eq_zero Y := Y.unop.natCast_eq_zero
  isAdicComplete Y := isAdicComplete_wittVector (T := Y.unop.obj) Y.unop.natCast_eq_zero
  dvd_of_pow_mul k := .inr fun Y _ _ h ↦ wittVector_dvd (T := Y.unop.obj) (k := k)
    Y.unop.natCast_eq_zero h

theorem isPadicLift_truncatedWittConst (m : ℕ) [NeZero m] :
    IsPadicLift (truncatedWittConst.{u} p m) p where
  surjective _ := TruncatedWittVector.constantCoeff_surjective
  dvd Y _ h := truncatedWittVector_dvd_of_constantCoeff (T := Y.unop.obj)
    Y.unop.natCast_eq_zero h
  natCast_eq_zero Y := Y.unop.natCast_eq_zero
  isAdicComplete Y := isAdicComplete_truncatedWittVector (T := Y.unop.obj)
    Y.unop.natCast_eq_zero m
  dvd_of_pow_mul k := by
    rcases lt_or_ge k m with hk | hk
    · exact .inr fun Y _ _ h ↦ truncatedWittVector_dvd (T := Y.unop.obj)
        Y.unop.natCast_eq_zero hk h
    · exact .inl fun Y ↦ pow_eq_zero_of_le hk
        (truncatedWittVector_natCast_pow (T := Y.unop.obj) Y.unop.natCast_eq_zero m)

end TauCeti.vect
