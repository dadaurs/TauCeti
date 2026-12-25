import TauCeti.RingTheory.Perfect.PointModule.VCover
import TauCeti.RingTheory.Perfect.PointModule.Pow
set_option autoImplicit false
open CategoryTheory Opposite TensorProduct MonoidalCategory TauCeti
universe u
namespace Tst
variable {p : ℕ} [Fact p.Prime] {F G H K : PerfAlg.{u} p ⥤ Type u}

example (j : F ≅ G) (e : G ≅ H) (ι : G ⟶ K) (L : PointModule H) (D : PointModule K)
    (h : Nonempty ((PointModule.pullback e.hom).obj L ≅ (PointModule.pullback ι).obj D)) :
    Nonempty ((PointModule.pullback (j ≪≫ e).hom).obj L ≅ (PointModule.pullback (j.hom ≫ ι)).obj D) :=
  PointModule.nonempty_pullback_comp_iso _ h

example {M : PointModule F} {r : ℕ} (hM : M.IsVectorBundle r) {A : PerfAlg.{u} p} (x : F.obj A)
    (s t : M.value x)
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K),
      M.restrict φ (rfl : F.map φ x = _) s = M.restrict φ rfl t) : s = t :=
  have := hM.projective x
  hM.isCartesian.eq_of_forall_isField h

example {M : PointModule F} {r : ℕ} (hM : M.IsVectorBundle r) {A : PerfAlg.{u} p} (x : F.obj A)
    {κ : Type} [_root_.Finite κ] {B : κ → PerfAlg.{u} p} (f : ∀ k, A ⟶ B k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (s : ∀ k, M.value (F.map (f k) x))
    (hs : ∀ k l (C : PerfAlg.{u} p) (g₁ : B k ⟶ C) (g₂ : B l ⟶ C) (h : f k ≫ g₁ = f l ≫ g₂),
      M.restrict (y := F.map (f k ≫ g₁) x) g₁ (by simp) (s k) =
        M.restrict (y := F.map (f k ≫ g₁) x) g₂ (by rw [h]; simp) (s l)) :
    ∃! t : M.value x, ∀ k, M.restrict (f k) rfl t = s k :=
  have := hM.projective x
  hM.isCartesian.existsUnique_restrict_eq x f hf s hs

example {M : PointModule F} (s : M.sections) (m k : ℕ) {A : PerfAlg.{u} p} (x : F.obj A) :
  PointModule.eval (PointModule.mapSection (tensorPowMulIso M m k).hom
    (PointModule.sectionPow (PointModule.sectionPow s m) k)) x = PointModule.pow (PointModule.eval s x) (m*k) := by
  rw [PointModule.eval_mapSection, PointModule.eval_sectionPow, PointModule.eval_sectionPow,
    PointModule.appAt_tensorPowMulIso_hom_pow]

theorem pow_tmul_ne {M : PointModule F} {N : PointModule G}
    (hM : M.IsVectorBundle 1) (hN : N.IsVectorBundle 1) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {x : F.obj K} {y : G.obj K} {a b : M.value x} {a' b' : N.value y}
    (h : (a ⊗ₜ[K.obj] b' : M.value x ⊗[K.obj] N.value y) ≠ b ⊗ₜ a') (e : ℕ) :
    (PointModule.pow a (p ^ e) ⊗ₜ[K.obj] PointModule.pow b' (p ^ e) :
      (tensorPow M (p ^ e) : PointModule F).value x ⊗[K.obj]
        (tensorPow N (p ^ e) : PointModule G).value y) ≠
      PointModule.pow b (p ^ e) ⊗ₜ PointModule.pow a' (p ^ e) := by
  obtain ⟨g, hg, H⟩ := hM.exists_generator hK x
  obtain ⟨g', hg', H'⟩ := hN.exists_generator hK y
  obtain ⟨r, rfl⟩ := H a
  obtain ⟨s, rfl⟩ := H b
  obtain ⟨r', rfl⟩ := H' a'
  obtain ⟨s', rfl⟩ := H' b'
  intro h'
  simp only [PointModule.smul_pow, smul_tmul_smul, ← mul_pow] at h h'
  have := PointModule.smul_tmul_injective hK (PointModule.pow_ne_zero hK hg (p ^ e))
    (PointModule.pow_ne_zero hK hg' (p ^ e)) h'
  have hinj : Function.Injective fun x : K.obj ↦ x ^ p ^ e := by
    have h := (PerfectRing.bijective_frobenius (R := K.obj) (p := p)).injective.iterate e
    rwa [show (fun x : K.obj ↦ x ^ p)^[e] = _ from pow_iterate p e] at h
  exact h (congrArg (· • _) (hinj this))

example (η : F ⟶ G) (θ : G ⟶ H) (M : PointModule H) {A : PerfAlg.{u} p} (x : F.obj A) (s : M.sections) :
  PointModule.appAt ((PointModule.pullbackComp η θ).hom.app M) x
    (PointModule.eval (PointModule.pullbackSection (η ≫ θ) s) x) =
   PointModule.eval (PointModule.pullbackSection η (PointModule.pullbackSection θ s)) x := by
  rw [PointModule.appAt_pullbackComp_hom_app]
  simp
end Tst
