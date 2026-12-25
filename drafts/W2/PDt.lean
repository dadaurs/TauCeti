module

public import PC

public section

open CategoryTheory ModuleCat Bicategory Opposite
open scoped ChangeOfRings TensorProduct Pseudofunctor.StrongTrans

universe u v w t
set_option profiler true
set_option profiler.threshold 1000

namespace TauCeti.vect

variable {C : Type w} [Category.{v} C]

section Cocycles

variable {ι : Type t} {S : C} {X : ι → C} 

/-- Additive cocycles are coboundaries. -/
def SplitsCocycles (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S) : Prop :=
  ∀ y : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j → R.obj (op Y),
    (∀ ⦃Y Z : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (h : u ≫ f i = v ≫ f j) (g : Z ⟶ Y),
      y (g ≫ u) (g ≫ v) (by simp [h]) = (R.map g.op).hom (y u v h)) →
    (∀ ⦃Y : C⦄ ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k) (h : u ≫ f i = v ≫ f j)
      (h' : v ≫ f j = w ≫ f k), y u w (h.trans h') = y u v h + y v w h') →
    ∃ z : ∀ i, R.obj (op (X i)), ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j)
      (h : u ≫ f i = v ≫ f j), y u v h = (R.map v.op).hom (z j) - (R.map u.op).hom (z i)

variable {R : Cᵒᵖ ⥤ CommRingCat.{u}} {f : ∀ i, X i ⟶ S}

private theorem eq_sub_of_coordinates {A A' B M M' N κ : Type*} [CommRing A] [CommRing A']
    [CommRing B] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [Module A M] [Module A' M']
    [Module B N] [Fintype κ] {σ : A →+* B} {σ' : A' →+* B} (φ : M →ₛₗ[σ] N) (φ' : M' →ₛₗ[σ'] N)
    {c : κ → A} {c' : κ → A'} {d : κ → B} {m : κ → M} {m' : κ → M'} {n : κ → N} {y : N}
    {x : M} {x' : M'} (hx : x = ∑ a, c a • m a) (hx' : x' = ∑ a, c' a • m' a)
    (hy : ∑ a, d a • n a = y) (hd : ∀ a, d a = σ' (c' a) - σ (c a)) (h : ∀ a, φ (m a) = n a)
    (h' : ∀ a, φ' (m' a) = n a) : y = φ' x' - φ x := by
  subst hx hx'
  simp only [map_sum, LinearMap.map_smulₛₗ, h, h', ← hy, hd, sub_smul, Finset.sum_sub_distrib]

theorem SplitsCocycles.exists_eq_sub (h : SplitsCocycles R f) (N : (vect R).obj (.mk (op S)))
    (y : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = q → v ≫ f j = q →
      mod (((vect R).map q.op.toLoc).toFunctor.obj N))
    (hnat : ∀ ⦃Y Z : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q) (g : Z ⟶ Y), y (g ≫ q) (g ≫ u) (g ≫ v) (by simp [hu]) (by simp [hv]) =
        rs q g (g ≫ q) rfl N (y q u v hu hv))
    (hadd : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q) (hw : w ≫ f k = q),
      y q u w hu hw = y q u v hu hv + y q v w hv hw) :
    ∃ z : ∀ i, mod (((vect R).map (f i).op.toLoc).toFunctor.obj N), ∀ ⦃Y : C⦄ (q : Y ⟶ S)
      ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q),
      y q u v hu hv = rs (f j) v q hv N (z j) - rs (f i) u q hu N (z i) := by
  obtain ⟨n, e, l, -, hl⟩ := exists_dualBasis N
  have hq (a : Fin n) {Y : C} {q q' : Y ⟶ S} (h : q = q') {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
      fnl q (l a) (y q u v hu hv) = fnl q' (l a) (y q' u v (hu.trans h) (hv.trans h)) := by
    subst h
    rfl
  -- The coordinates of `y` are additive cocycles.
  have hz (a : Fin n) := h (fun Y i j u v h ↦ fnl (u ≫ f i) (l a) (y _ u v rfl h.symm))
    (fun Y Z i j u v h g ↦ by
      rw [← fnl_rs (u ≫ f i) g (g ≫ u ≫ f i) rfl, ← hnat]
      exact hq a (Category.assoc _ _ _) _ _ _ _)
    (fun Y i j k u v w h h' ↦ by
      rw [hadd _ u v w rfl h.symm (h.trans h').symm, map_add]
      exact congrArg _ (hq a h _ _ _ _))
  choose z hz using hz
  choose z' hz' using fun i ↦ (⟨_, rfl⟩ : ∃ m, m = ∑ a, z a i • pl (f i) N (e a))
  refine ⟨z', fun Y q i j u v hu hv ↦ ?_⟩
  subst hu
  have := eq_sub_of_coordinates (rs (f i) u _ rfl N) (rs (f j) v _ hv N) (hz' i) (hz' j) (hl _ (y (u ≫ f i) u v rfl hv)) (fun a ↦ hz a u v hv.symm) (fun a ↦ rs_pl _ _ _ _ _ _)
    fun a ↦ rs_pl _ _ _ _ _ _
  sorry

end Cocycles

end TauCeti.vect
