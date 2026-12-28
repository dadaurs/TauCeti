/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExteriorPower.FiltrationGraded
public import TauCeti.Algebra.Category.ModuleCat.ExteriorPower.Mul
public import TauCeti.AlgebraicTopology.SimplicialObject.Shuffle
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Multiplication on exterior filtrations

The wedge product maps `Fⁱ ⋀ⁿ L ⊗ Fᵏ ⋀ᵐ L` to `Fⁱ⁺ᵏ ⋀ⁿ⁺ᵐ L` naturally in a diagram of
modules. For simplicial modules the signed shuffle induces a filtered product on alternating
chains. On graded pieces the order of the factors contributes the sign `(-1)^(j*k)` when
multiplying classes of bidegrees `(i,j)` and `(k,l)`. This is the product of
DerivedModuleAlgebra §0.17.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped TensorProduct

universe u

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (N : Submodule R M)

/-- Restriction of exterior multiplication to the extension filtration. -/
def exteriorPowerFiltrationMul (n m i k : ℕ) :
    N.exteriorPowerFiltration n i ⊗[R] N.exteriorPowerFiltration m k →ₗ[R]
      N.exteriorPowerFiltration (n + m) (i + k) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun x y ↦ ⟨exteriorPower.wedge R M n m x.val y.val,
      wedge_mem_exteriorPowerFiltration x.property y.property⟩)
    (fun x x' y ↦ Subtype.ext (by simp))
    (fun r x y ↦ Subtype.ext (by simp))
    (fun x y y' ↦ Subtype.ext (map_add _ _ _))
    (fun r x y ↦ Subtype.ext (by simp)))

@[simp]
lemma coe_exteriorPowerFiltrationMul_tmul {n m i k : ℕ} (x : N.exteriorPowerFiltration n i)
    (y : N.exteriorPowerFiltration m k) :
    (N.exteriorPowerFiltrationMul n m i k (x ⊗ₜ[R] y) : ⋀[R]^(n + m) M) =
      exteriorPower.wedge R M n m x.val y.val :=
  rfl

end Submodule

namespace ModuleCat.exteriorPower

variable {R : Type u} [CommRing R] {J : Type*} [Category* J] {K L : J ⥤ ModuleCat.{u} R}
  (f : K ⟶ L)

/-- Wedge products of filtered sections, for arbitrary diagrams. -/
def filtrationMul (n m i k : ℕ) :
    filtration f n i ⊗ filtration f m k ⟶ filtration f (n + m) (i + k) where
  app a := ofHom ((f.app a).hom.range.exteriorPowerFiltrationMul n m i k)
  naturality a b u := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ Subtype.ext ?_)
    exact _root_.exteriorPower.wedge_map_apply (L.map u).hom x.val y.val

/-- The filtered product is the ordinary wedge under the inclusions. -/
@[reassoc]
lemma filtrationMul_ι (n m i k : ℕ) (a : J) :
    (filtrationMul f n m i k).app a ≫ (filtrationι f (n + m) (i + k)).app a =
      ((filtrationι f n i).app a ⊗ₘ (filtrationι f m k).app a) ≫ mul (L.obj a) n m := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun x y ↦ Subtype.ext ?_)
  exact (coe_mul_tmul (L.obj a) (i := n) (j := m) x.val y.val).symm

/-- Multiplication on alternating chains of filtered exterior powers. -/
def filtrationShuffleMul {X Y : SimplicialObject (ModuleCat.{u} R)} (g : X ⟶ Y)
    (n m i k : ℕ) :
    (alternatingFaceMapComplex _).obj (filtration g n i) ⊗
      (alternatingFaceMapComplex _).obj (filtration g m k) ⟶
    (alternatingFaceMapComplex _).obj (filtration g (n + m) (i + k)) :=
  SimplicialObject.shuffle _ _ ≫ (alternatingFaceMapComplex _).map (filtrationMul g n m i k)

/-- The unfiltered wedge product on a diagram. -/
def diagramMul (L : J ⥤ ModuleCat.{u} R) (n m : ℕ) :
    (L ⋙ functor R n) ⊗ (L ⋙ functor R m) ⟶ L ⋙ functor R (n + m) where
  app a := mul (L.obj a) n m
  naturality _ _ u := mul_naturality (L.map u) n m

@[reassoc]
lemma filtrationMul_comp_ι (n m i k : ℕ) :
    filtrationMul f n m i k ≫ filtrationι f (n + m) (i + k) =
      (filtrationι f n i ⊗ₘ filtrationι f m k) ≫ diagramMul L n m :=
  NatTrans.ext (funext (filtrationMul_ι f n m i k))

/-- Multiplication is natural in squares, including the maps of short exact sequences. -/
@[reassoc]
lemma filtrationMul_naturality {K' L' : J ⥤ ModuleCat.{u} R} {f' : K' ⟶ L'}
    {α : K ⟶ K'} {β : L ⟶ L'} (h : f ≫ β = α ≫ f') (n m i k : ℕ) :
    (filtrationMap h n i ⊗ₘ filtrationMap h m k) ≫ filtrationMul f' n m i k =
      filtrationMul f n m i k ≫ filtrationMap h (n + m) (i + k) := by
  refine NatTrans.ext (funext fun a ↦ ModuleCat.hom_ext
    (TensorProduct.ext' fun x y ↦ Subtype.ext ?_))
  exact _root_.exteriorPower.wedge_map_apply (β.app a).hom x.val y.val

variable {X Y X' Y' : SimplicialObject (ModuleCat.{u} R)} (g : X ⟶ Y)

/-- The shuffle product on alternating chains of exterior powers. -/
def shuffleMul (Y : SimplicialObject (ModuleCat.{u} R)) (n m : ℕ) :
    (alternatingFaceMapComplex _).obj (Y ⋙ functor R n) ⊗
      (alternatingFaceMapComplex _).obj (Y ⋙ functor R m) ⟶
    (alternatingFaceMapComplex _).obj (Y ⋙ functor R (n + m)) :=
  SimplicialObject.shuffle _ _ ≫ (alternatingFaceMapComplex _).map (diagramMul Y n m)

/-- The shuffle product on alternating chains takes filtration steps `i` and `k` to step
`i + k`. -/
@[reassoc]
lemma filtrationShuffleMul_comp_ι (n m i k : ℕ) :
    filtrationShuffleMul g n m i k ≫
      (alternatingFaceMapComplex _).map (filtrationι g (n + m) (i + k)) =
    ((alternatingFaceMapComplex _).map (filtrationι g n i) ⊗ₘ
      (alternatingFaceMapComplex _).map (filtrationι g m k)) ≫ shuffleMul Y n m := by
  rw [filtrationShuffleMul, shuffleMul, Category.assoc, ← Functor.map_comp,
    filtrationMul_comp_ι, Functor.map_comp, ← Category.assoc,
    ← SimplicialObject.shuffle_naturality, Category.assoc]

/-- The filtered shuffle product commutes with morphisms of simplicial extensions. -/
@[reassoc]
lemma filtrationShuffleMul_naturality {g' : X' ⟶ Y'} {α : X ⟶ X'} {β : Y ⟶ Y'}
    (h : g ≫ β = α ≫ g') (n m i k : ℕ) :
    ((alternatingFaceMapComplex _).map (filtrationMap h n i) ⊗ₘ
      (alternatingFaceMapComplex _).map (filtrationMap h m k)) ≫ filtrationShuffleMul g' n m i k =
    filtrationShuffleMul g n m i k ≫
      (alternatingFaceMapComplex _).map (filtrationMap h (n + m) (i + k)) := by
  rw [filtrationShuffleMul, filtrationShuffleMul, ← Category.assoc,
    SimplicialObject.shuffle_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, filtrationMul_naturality]

end ModuleCat.exteriorPower

namespace Function.Exact

variable {R K L M : Type*} [CommRing R] [AddCommGroup K] [Module R K]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [Module.Projective R M]
  {f : K →ₗ[R] L} {g : L →ₗ[R] M}

/-- The product of two lifted tensors has the expected cross sign on the graded piece.
The equation in the exterior algebra avoids casts between `(i+j)+(k+l)` and `(i+k)+(j+l)`. -/
lemma exteriorPowerGradedComponent_mul_wedges (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) {i j k l : ℕ}
    (a : ⋀[R]^i K) (b : ⋀[R]^j L) (c : ⋀[R]^k K) (d : ⋀[R]^l L)
    (z : f.range.exteriorPowerFiltration (i + k + (j + l)) (i + k))
    (hz : (z.val : ExteriorAlgebra R L) =
      (f.exteriorPowerWedge i j (a ⊗ₜ[R] b) : ExteriorAlgebra R L) *
      (f.exteriorPowerWedge k l (c ⊗ₜ[R] d) : ExteriorAlgebra R L)) :
    hfg.exteriorPowerGradedComponent hf hg (i + k) (j + l) z =
      (-1 : R) ^ (j * k) • (exteriorPower.wedge R K i k a c ⊗ₜ[R]
        exteriorPower.wedge R M j l (exteriorPower.map j g b) (exteriorPower.map l g d)) := by
  rw [hfg.exteriorPowerGradedComponent_eq_iff hf hg, exteriorPower.wedge_map_apply, map_smul,
    hfg.exteriorPowerGradedMap_tmul_map, ← Submodule.Quotient.mk_smul]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp only [hz, Submodule.coe_smul_of_tower, LinearMap.coe_exteriorPowerWedge_tmul,
    exteriorPower.coe_wedge, map_mul]
  have h := TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem b.property
    (f.exteriorAlgebra_map_mem_exteriorPower c.property)
  rw [Nat.mul_comm k j] at h
  rw [mul_assoc, mul_assoc, ← mul_assoc (b : ExteriorAlgebra R L), h, smul_mul_assoc,
    mul_smul_comm, mul_assoc]

end Function.Exact
