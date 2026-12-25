module

public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import TauCeti.RingTheory.RingHom.VCover

/-! STUB of unit R2 (shape of the draft of R2, paper/u/R2/ok). -/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u}

/-- A *descent datum* on a module `M` on `F`, relative to a map of functors `η : F ⟶ G`. -/
structure DescentDatum (η : F ⟶ G) (M : PointModule F) where
  /-- The map `M_y ⟶ M_{y'}` for two points with the same image in `G`. -/
  hom {A : PerfAlg.{u} p} (y y' : F.obj A) (h : η.app A y = η.app A y') : M.value y ⟶ M.value y'
  /-- The maps commute with the transition maps of `M`. -/
  restrict_hom {A B : PerfAlg.{u} p} (f : A ⟶ B) (y y' : F.obj A) (h : η.app A y = η.app A y')
    (h' : η.app B (F.map f y) = η.app B (F.map f y')) (m : M.value y) :
    M.restrict f rfl (hom y y' h m) = hom (F.map f y) (F.map f y') h' (M.restrict f rfl m)
  /-- The map from `M_y` to itself is the identity. -/
  hom_self {A : PerfAlg.{u} p} (y : F.obj A) (m : M.value y) : hom y y rfl m = m
  /-- The cocycle condition. -/
  hom_hom {A : PerfAlg.{u} p} (y₁ y₂ y₃ : F.obj A) (h : η.app A y₁ = η.app A y₂)
    (h' : η.app A y₂ = η.app A y₃) (m : M.value y₁) :
    hom y₂ y₃ h' (hom y₁ y₂ h m) = hom y₁ y₃ (h.trans h') m

theorem exists_descent [Fact p.Prime] {η : F ⟶ G}
    (hη : ∀ (A : PerfAlg.{u} p) (x : G.obj A), ∃ (κ : Type) (_ : _root_.Finite κ)
      (B : κ → PerfAlg.{u} p) (f : ∀ k, A ⟶ B k), (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
        ∀ k, ∃ y : F.obj (B k), η.app (B k) y = G.map (f k) x) {M : PointModule F}
    (D : DescentDatum η M) {r : ℕ} (hM : M.IsVectorBundle r) :
    ∃ (N : PointModule G) (_ : N.IsVectorBundle r) (θ : (PointModule.pullback η).obj N ≅ M),
      ∀ {A : PerfAlg.{u} p} (y y' : F.obj A) (h : η.app A y = η.app A y')
        (h' : G.map (𝟙 A) (η.app A y) = η.app A y') (m : N.value (η.app A y)),
        appAt θ.hom y' (N.restrict (𝟙 A) h' m) = D.hom y y' h (appAt θ.hom y m) := sorry

end TauCeti.PointModule
