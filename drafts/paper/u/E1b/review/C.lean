import TauCeti.RingTheory.Perfect.PointModule.VCover
open CategoryTheory TensorProduct TauCeti
universe u
variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {A B C : PerfAlg.{u} p}
theorem e (hM : M.IsCartesian) (f : A ⟶ B) {x : F.obj A}
    {y : F.obj B} (h : F.map f x = y) [Algebra A.obj B.obj]
    (hf : algebraMap A.obj B.obj = f.hom.hom) :
    ∃ e : B.obj ⊗[A.obj] M.value x ≃ₗ[B.obj] M.value y, ∀ (b : B.obj) (a : M.value x),
      e (b ⊗ₜ a) = b • (show M.value y from M.restrict f h a) := by
  let := Module.compHom (M.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) :=
    .of_algebraMap_smul fun r a ↦ congr($hf r • a)
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  have hl : IsBaseChange B.obj l := hM.isBaseChange f h hf fun _ ↦ rfl
  exact ⟨hl.equiv, fun b a ↦ hl.equiv_tmul b a⟩
theorem r {f : A ⟶ B} {f' : A ⟶ C} [Algebra A.obj B.obj]
    [Algebra A.obj C.obj] {g : B ⟶ C} (hg : f ≫ g = f') {g₁ : B.obj →ₐ[A.obj] C.obj}
    (hg₁ : ∀ x, g₁ x = g.hom.hom x)
    {x₀ : F.obj A} {y : F.obj B} {z : F.obj C}
    {h : F.map f x₀ = y} {h' : F.map f' x₀ = z} (h'' : F.map g y = z)
    {e : B.obj ⊗[A.obj] M.value x₀ ≃ₗ[B.obj] M.value y}
    (he : ∀ b a, e (b ⊗ₜ a) = b • (show M.value y from M.restrict f h a))
    {e' : C.obj ⊗[A.obj] M.value x₀ ≃ₗ[C.obj] M.value z}
    (he' : ∀ b a, e' (b ⊗ₜ a) = b • (show M.value z from M.restrict f' h' a))
    (x : B.obj ⊗[A.obj] M.value x₀) :
    M.restrict g h'' (e x) = e' (g₁.toLinearMap.rTensor _ x) := by
  subst hg
  induction x using TensorProduct.inductionOn with
  | tmul b a =>
    rw [LinearMap.rTensor_tmul, he, he']
    refine (M.restrict_smul g h'' b _).trans ?_
    rw [M.restrict_restrict f g h h'' a, ← hg₁]
    rfl
  | add x y hx hy =>
    refine (congrArg _ (map_add e x y)).trans
      ((map_add (M.restrict g h'').hom _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans ?_))
    exact ((congrArg e' (map_add _ x y)).trans (map_add e' _ _)).symm
