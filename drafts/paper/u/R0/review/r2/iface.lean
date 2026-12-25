import TauCeti.RingTheory.Perfect.PointModule.Pow
import TauCeti.RingTheory.Perfect.PointModule.VCover
open CategoryTheory MonoidalCategory TensorProduct Opposite TauCeti
universe u
variable {p : ℕ} [Fact p.Prime] {F G H K : PerfAlg.{u} p ⥤ Type u}

example (j : F ≅ G) (e : G ≅ H)
    (ι : G ⟶ K) (L : PointModule H) (D : PointModule K)
    (h : Nonempty ((PointModule.pullback e.hom).obj L ≅ (PointModule.pullback ι).obj D)) :
    Nonempty ((PointModule.pullback (j ≪≫ e).hom).obj L ≅ (PointModule.pullback (j.hom ≫ ι)).obj D) :=
  PointModule.nonempty_pullback_comp_iso j.hom h

example {M : PointModule F} {A : PerfAlg.{u} p}
    {x : F.obj A} (r : A.obj) (a : M.value x) (m : ℕ) :
    PointModule.pow (r • a) m = r ^ m • PointModule.pow a m := PointModule.smul_pow r a m
example {M : PointModule F}
    (hM : M.IsVectorBundle 1) (m : ℕ) :
    PointModule.IsVectorBundle (F := F) (TauCeti.tensorPow M m) 1 := hM.tensorPow_of_rank_one m
example {M : PointModule F}
    (hM : M.IsVectorBundle 1) {K : PerfAlg.{u} p} (hK : IsField K.obj) (x : F.obj K) :
    ∃ g : M.value x, g ≠ 0 ∧ ∀ a : M.value x, ∃ r : K.obj, a = r • g := hM.exists_generator hK x
example {M : PointModule F}
    {N : PointModule G} {K : PerfAlg.{u} p} (hK : IsField K.obj) {x : F.obj K} {y : G.obj K}
    {a : M.value x} {b : N.value y}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective fun r : K.obj ↦ (r • (a ⊗ₜ b) : M.value x ⊗[K.obj] N.value y) :=
  PointModule.smul_tmul_injective hK ha hb
example {M : PointModule F} {K : PerfAlg.{u} p} (hK : IsField K.obj) {x : F.obj K}
    {a : M.value x} (ha : a ≠ 0) (m : ℕ) : PointModule.pow a m ≠ 0 := PointModule.pow_ne_zero hK ha m
example {M : PointModule F} {r : ℕ} (hM : M.IsVectorBundle r) {A : PerfAlg.{u} p} (x : F.obj A)
    (s t : M.value x)
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K),
      M.restrict φ (rfl : F.map φ x = _) s = M.restrict φ rfl t) : s = t :=
  have := hM.projective x; hM.isCartesian.eq_of_forall_isField h
example {M : PointModule F} {r : ℕ} (hM : M.IsVectorBundle r) {A : PerfAlg.{u} p} (x : F.obj A)
    {κ : Type} [_root_.Finite κ] {B : κ → PerfAlg.{u} p} (f : ∀ k, A ⟶ B k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (s : ∀ k, M.value (F.map (f k) x))
    (hs : ∀ k l (C : PerfAlg.{u} p) (g₁ : B k ⟶ C) (g₂ : B l ⟶ C) (h : f k ≫ g₁ = f l ≫ g₂),
      M.restrict (y := F.map (f k ≫ g₁) x) g₁ (by simp) (s k) =
        M.restrict (y := F.map (f k ≫ g₁) x) g₂ (by rw [h]; simp) (s l)) :
    ∃! t : M.value x, ∀ k, M.restrict (f k) rfl t = s k :=
  have := hM.projective x; hM.isCartesian.existsUnique_restrict_eq x f hf s hs
example (η : F ⟶ G) (M : PointModule G) (m : ℕ)
    {A : PerfAlg.{u} p} (x : F.obj A) (a : M.value (η.app A x)) :
    PointModule.appAt (PointModule.pullbackTensorPowIso η M m).hom x (PointModule.pow (M := M) (x := η.app A x) a m) =
      PointModule.pow (M := (PointModule.pullback η).obj M) (x := x) a m := by simp
example (M : PointModule F) (m k : ℕ) {A : PerfAlg.{u} p}
    (x : F.obj A) (a : M.value x) :
    PointModule.appAt (tensorPowMulIso M m k).hom x (PointModule.pow (PointModule.pow a m) k) = PointModule.pow a (m * k) := by simp
