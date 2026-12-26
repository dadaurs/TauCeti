/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Algebra.Category.Ring.Pushout.Perfect
import TauCeti.RingTheory.Flat.Amitsur.VCover
import TauCeti.RingTheory.Perfect.PointModule.BaseChange
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.Perfect.PointModule.VCover

/-!
# Cocycles of v-covers with values in modules on functors of perfect rings

Let `M` be a Cartesian module on a functor `F` of perfect rings, for instance a vector bundle, and
let `x ∈ F(A)` be a point at which the value of `M` is a flat `A`-module. Let `f : A ⟶ B` be a
v-cover, and let `P = B ⊗[A] B` be the pushout of two copies of `B` over `A`. The elements of `M_x`
are the elements over `B` whose two images over `P` agree. In the next degree, an element `w` over
`P` which satisfies the cocycle condition is the difference of the two images of an element `u` over
`B`.

The cocycle condition is stated without tensor products. For every perfect ring `C` and all maps
`b₀ b₁ b₂ : B ⟶ C` which agree on `A`, the images of `w` over `C` along the maps `P ⟶ C` given by
the pairs `(b₀, b₁)`, `(b₁, b₂)` and `(b₀, b₂)` satisfy `w₀₂ = w₀₁ + w₁₂`. For
`C = B ⊗[A] B ⊗[A] B` this says that `w` is a cocycle of the Amitsur complex.

The results are used to lift elements modulo `p` to Witt vectors by successive approximation, in the
descent of Witt vector lattices along v-covers.

## Main results

* `TauCeti.PointModule.IsCartesian.exists_restrict_eq_restrict_add`: cocycles are coboundaries.
* `TauCeti.PointModule.IsCartesian.existsUnique_restrict_eq_of_isVCover`: descent of elements along
  a v-cover, the case of one ring of `TauCeti.PointModule.IsCartesian.existsUnique_restrict_eq`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degrees zero and one.
-/

public section

open CategoryTheory TensorProduct TauCeti.Amitsur TauCeti.PerfAlg

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {A B C : PerfAlg.{u} p}

/-- The transition map along `g : B ⟶ C` on multiples of elements which come from `A`. -/
private theorem restrict_smul_restrict {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ C} (hfg : f ≫ g = f')
    {x : F.obj A} {y : F.obj B} {z : F.obj C} (h : F.map f x = y) (h' : F.map g y = z)
    (h'' : F.map f' x = z) (b : B.obj) (m : M.value x) :
    (M.restrict g h' (b • (show M.value y from M.restrict f h m)) : M.value z) =
      g.hom.hom b • (show M.value z from M.restrict f' h'' m) := by
  subst hfg
  refine (M.restrict_smul g h' b _).trans ?_
  rw [M.restrict_restrict f g h h' m]

variable [Fact p.Prime]

/-- Let `A → B` be such that the Amitsur complex of `B` with coefficients in `X` is exact in degree
one, and let the first three terms of this complex be identified with `Y`, `Z` and `W` in such a way
that insertions of `1` in the tensor products become maps `r₁, r₂ : Y → Z` and
`r₀₁, r₁₂, r₀₂ : Z → W`. Then cocycles in `Z` are coboundaries. -/
private theorem exists_eq_add_of_exact_differential {A B X Y Z W : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup X] [Module A X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
    (h : Function.Exact (differential (R := A) B X 0) (differential (R := A) B X 1))
    (e₀ : B ⊗[A] X ≃+ Y) (e₁ : B ⊗[A] (B ⊗[A] X) ≃+ Z) (e₂ : B ⊗[A] (B ⊗[A] (B ⊗[A] X)) ≃+ W)
    {r₁ r₂ : Y →+ Z} (h₁ : ∀ b x, r₁ (e₀ (b ⊗ₜ x)) = e₁ (b ⊗ₜ (1 ⊗ₜ x)))
    (h₂ : ∀ b x, r₂ (e₀ (b ⊗ₜ x)) = e₁ (1 ⊗ₜ (b ⊗ₜ x))) {r₀₁ r₁₂ r₀₂ : Z →+ W}
    (h₀₁ : ∀ b b' x, r₀₁ (e₁ (b ⊗ₜ (b' ⊗ₜ x))) = e₂ (b ⊗ₜ (b' ⊗ₜ (1 ⊗ₜ x))))
    (h₁₂ : ∀ b b' x, r₁₂ (e₁ (b ⊗ₜ (b' ⊗ₜ x))) = e₂ (1 ⊗ₜ (b ⊗ₜ (b' ⊗ₜ x))))
    (h₀₂ : ∀ b b' x, r₀₂ (e₁ (b ⊗ₜ (b' ⊗ₜ x))) = e₂ (b ⊗ₜ (1 ⊗ₜ (b' ⊗ₜ x)))) {w : Z}
    (hw : r₀₂ w = r₀₁ w + r₁₂ w) : ∃ u, r₂ u = r₁ u + w := by
  -- the differentials in terms of the maps `r`
  have hd₀ (t : B ⊗[A] X) :
      e₁ (differential (R := A) B X 0 t) = r₂ (e₀ t) - r₁ (e₀ t) := by
    induction t with
    | tmul b x => simp [h₁, h₂]
    | add s t hs ht => simp only [map_add, hs, ht]; abel
  have hd₁ (t : B ⊗[A] (B ⊗[A] X)) :
      e₂ (differential (R := A) B X 1 t) = r₁₂ (e₁ t) - r₀₂ (e₁ t) + r₀₁ (e₁ t) := by
    induction t with
    | tmul b t =>
      induction t with
      | tmul b' x =>
        rw [h₀₁, h₁₂, h₀₂, differential_succ_tmul]
        simp [tmul_sub]
        abel
      | add s t hs ht => simp only [tmul_add, map_add, hs, ht]; abel
    | add s t hs ht => simp only [map_add, hs, ht]; abel
  obtain ⟨t, ht⟩ := (h (e₁.symm w)).mp <| e₂.injective <| by
    rw [hd₁, e₁.apply_symm_apply, hw, map_zero]
    abel
  exact ⟨e₀ t, by rw [← sub_eq_iff_eq_add', ← hd₀, ht, e₁.apply_symm_apply]⟩

section TensorProduct

variable [Algebra A.obj B.obj]

/-- The case of `TauCeti.PointModule.IsCartesian.exists_restrict_eq_restrict_add` for the pushout
`B ⊗[A] B`. The cocycle condition is stated in the ring `B ⊗[A] B ⊗[A] B`. -/
private theorem exists_restrict_eq_restrict_add_tensorObj (hM : M.IsCartesian) {f : A ⟶ B}
    (hAB : algebraMap A.obj B.obj = f.hom.hom) (hf : f.hom.hom.IsVCover) {x : F.obj A}
    [Module.Flat A.obj (M.value x)] {y : F.obj B} (hy : F.map f x = y) {z : F.obj (tensorObj A B B)}
    (h₁ : F.map (tensorInl A B B) y = z) (h₂ : F.map (tensorInr A B B) y = z)
    {k₀₁ k₁₂ k₀₂ : tensorObj A B B ⟶ tensorObj A B (tensorObj A B B)}
    (hk₀₁ : ∀ b b' : B.obj, k₀₁.hom.hom (b ⊗ₜ b') = b ⊗ₜ (b' ⊗ₜ 1))
    (hk₁₂ : ∀ b b' : B.obj, k₁₂.hom.hom (b ⊗ₜ b') = 1 ⊗ₜ (b ⊗ₜ b'))
    (hk₀₂ : ∀ b b' : B.obj, k₀₂.hom.hom (b ⊗ₜ b') = b ⊗ₜ (1 ⊗ₜ b'))
    {c : F.obj (tensorObj A B (tensorObj A B B))} (e₀₁ : F.map k₀₁ z = c) (e₁₂ : F.map k₁₂ z = c)
    (e₀₂ : F.map k₀₂ z = c) {w : M.value z}
    (hw : M.restrict k₀₂ e₀₂ w = (show M.value c from M.restrict k₀₁ e₀₁ w) +
      (show M.value c from M.restrict k₁₂ e₁₂ w)) :
    ∃ u : M.value y, M.restrict (tensorInr A B B) h₂ u =
      (show M.value z from M.restrict (tensorInl A B B) h₁ u) + w := by
  -- the structure maps from `A` to the two tensor products
  let q : A ⟶ tensorObj A B B := f ≫ tensorInl A B B
  let q' : A ⟶ tensorObj A B (tensorObj A B B) := f ≫ tensorInl A B (tensorObj A B B)
  have halg : algebraMap A.obj (tensorObj A B B).obj = q.hom.hom :=
    RingHom.ext fun a ↦ congrArg (· ⊗ₜ 1) (RingHom.congr_fun hAB a)
  have halg' : algebraMap A.obj (tensorObj A B (tensorObj A B B)).obj = q'.hom.hom :=
    RingHom.ext fun a ↦ congrArg (· ⊗ₜ 1) (RingHom.congr_fun hAB a)
  have hq₂ : f ≫ tensorInr A B B = q := (isPushout_tensorObj hAB hAB).w.symm
  have hq₀₁ : q ≫ k₀₁ = q' := by
    ext a
    exact hk₀₁ _ _
  have hq₀₂ : q ≫ k₀₂ = q' := by
    ext a
    exact hk₀₂ _ _
  have hq₁₂ : q ≫ k₁₂ = q' := by
    refine .trans ?_ (isPushout_tensorObj hAB halg).w.symm
    ext a
    exact hk₁₂ _ _
  have hq : F.map q x = z := by simp [q, hy, h₁]
  have hq' : F.map q' x = c := by simp [← hq₀₁, hq, e₀₁]
  -- the values of `M` at the points
  let e₀ := hM.baseChangeEquiv f hy hAB
  have he₀ := hM.baseChangeEquiv_tmul f hy hAB
  let e₁ := hM.baseChangeEquiv q hq halg
  have he₁ := hM.baseChangeEquiv_tmul q hq halg
  let e₂ := hM.baseChangeEquiv q' hq' halg'
  have he₂ := hM.baseChangeEquiv_tmul q' hq' halg'
  have h := exact_differential_of_isVCover (M.value x) p (hAB ▸ hf) A.natCast_eq_zero 0
  refine exists_eq_add_of_exact_differential h e₀.toAddEquiv
    ((TensorProduct.assoc A.obj B.obj B.obj _).symm.toAddEquiv.trans e₁.toAddEquiv)
    (((TensorProduct.assoc A.obj B.obj B.obj _).symm.lTensor B.obj ≪≫ₗ
      (TensorProduct.assoc A.obj B.obj (B.obj ⊗[A.obj] B.obj) _).symm).toAddEquiv.trans
        e₂.toAddEquiv)
    (r₁ := (M.restrict (tensorInl A B B) h₁).hom.toAddMonoidHom)
    (r₂ := (M.restrict (tensorInr A B B) h₂).hom.toAddMonoidHom)
    (r₀₁ := (M.restrict k₀₁ e₀₁).hom.toAddMonoidHom)
    (r₁₂ := (M.restrict k₁₂ e₁₂).hom.toAddMonoidHom)
    (r₀₂ := (M.restrict k₀₂ e₀₂).hom.toAddMonoidHom) (fun b m ↦ ?_) (fun b m ↦ ?_)
    (fun b b' m ↦ ?_) (fun b b' m ↦ ?_) (fun b b' m ↦ ?_) hw
  · exact (congrArg _ (he₀ b m)).trans ((restrict_smul_restrict rfl hy h₁ hq b m).trans
      (he₁ _ m).symm)
  · exact (congrArg _ (he₀ b m)).trans ((restrict_smul_restrict hq₂ hy h₂ hq b m).trans
      (he₁ _ m).symm)
  · exact (congrArg _ (he₁ _ m)).trans ((restrict_smul_restrict hq₀₁ hq e₀₁ hq' _ m).trans
      ((congrArg (· • _) (hk₀₁ b b')).trans (he₂ _ m).symm))
  · exact (congrArg _ (he₁ _ m)).trans ((restrict_smul_restrict hq₁₂ hq e₁₂ hq' _ m).trans
      ((congrArg (· • _) (hk₁₂ b b')).trans (he₂ _ m).symm))
  · exact (congrArg _ (he₁ _ m)).trans ((restrict_smul_restrict hq₀₂ hq e₀₂ hq' _ m).trans
      ((congrArg (· • _) (hk₀₂ b b')).trans (he₂ _ m).symm))

end TensorProduct

/-- **Cocycles of a v-cover are coboundaries.** Let `M` be a Cartesian module on `F` whose value at
`x ∈ F(A)` is flat, let `f : A ⟶ B` be a v-cover, and let `P` be the pushout of two copies of `B`
over `A`. An element `w` of the value of `M` over `P` satisfies the cocycle condition if, for all
maps `b₀ b₁ b₂ : B ⟶ C` which agree on `A`, the image of `w` along `(b₀, b₂) : P ⟶ C` is the sum of
its images along `(b₀, b₁)` and `(b₁, b₂)`. Then `w` is the difference of the two images over `P` of
an element over `B`. -/
theorem IsCartesian.exists_restrict_eq_restrict_add (hM : M.IsCartesian) {f : A ⟶ B}
    (hf : f.hom.hom.IsVCover) {x : F.obj A} [Module.Flat A.obj (M.value x)] {P : PerfAlg.{u} p}
    {i₁ i₂ : B ⟶ P} (hP : IsPushout f f i₁ i₂) {y : F.obj B} (hy : F.map f x = y) {z : F.obj P}
    (h₁ : F.map i₁ y = z) (h₂ : F.map i₂ y = z) (w : M.value z)
    (hw : ∀ (C : PerfAlg.{u} p) (b₀ b₁ b₂ : B ⟶ C) (h₀₁ : f ≫ b₀ = f ≫ b₁)
      (h₁₂ : f ≫ b₁ = f ≫ b₂) (c : F.obj C) (e₀₁ : F.map (hP.desc b₀ b₁ h₀₁) z = c)
      (e₁₂ : F.map (hP.desc b₁ b₂ h₁₂) z = c)
      (e₀₂ : F.map (hP.desc b₀ b₂ (h₀₁.trans h₁₂)) z = c),
      M.restrict (hP.desc b₀ b₂ (h₀₁.trans h₁₂)) e₀₂ w =
        (show M.value c from M.restrict (hP.desc b₀ b₁ h₀₁) e₀₁ w) +
          (show M.value c from M.restrict (hP.desc b₁ b₂ h₁₂) e₁₂ w)) :
    ∃ u : M.value y, M.restrict i₂ h₂ u = (show M.value z from M.restrict i₁ h₁ u) + w := by
  let := f.hom.hom.toAlgebra
  let b₀ := tensorInl A B (tensorObj A B B)
  let i := tensorInr A B (tensorObj A B B)
  -- `P` is isomorphic to `B ⊗ B`.
  have hT := isPushout_tensorObj (f := f) (g := f) rfl rfl
  have h₀₁ : f ≫ b₀ = f ≫ tensorInl A B B ≫ i := by
    rw [← Category.assoc]
    exact (isPushout_tensorObj (f := f) (g := f ≫ tensorInl A B B) rfl rfl).w
  have h₁₂ : f ≫ tensorInl A B B ≫ i = f ≫ tensorInr A B B ≫ i := hT.w_assoc i
  let e : P ⟶ tensorObj A B B := hP.desc _ _ hT.w
  let e' : tensorObj A B B ⟶ P := hT.desc _ _ hP.w
  have he : e ≫ e' = 𝟙 P := hP.hom_ext (by simp [e, e']) (by simp [e, e'])
  have hx (b : B ⟶ tensorObj A B (tensorObj A B B)) (h : f ≫ b₀ = f ≫ b) :
      F.map b y = F.map b₀ y := by
    rw [← hy, ← F.map_comp_apply, ← F.map_comp_apply, h]
  -- the maps `B ⊗ B → B ⊗ B ⊗ B` are induced by maps from `P`
  have hc {b b' : B ⟶ tensorObj A B (tensorObj A B B)} (h : f ≫ b = f ≫ b') :
      e ≫ hT.desc b b' h = hP.desc b b' h := hP.hom_ext (by simp [e]) (by simp [e])
  have hz {b b' : B ⟶ tensorObj A B (tensorObj A B B)} (h : f ≫ b = f ≫ b')
      (h₀ : f ≫ b₀ = f ≫ b) : F.map (hP.desc b b' h) z = F.map b₀ y := by
    rw [← h₁, ← F.map_comp_apply, hP.inl_desc, hx b h₀]
  have hz' {b b' : B ⟶ tensorObj A B (tensorObj A B B)} (h : f ≫ b = f ≫ b')
      (h₀ : f ≫ b₀ = f ≫ b) : F.map (hT.desc b b' h) (F.map e z) = F.map b₀ y := by
    rw [← F.map_comp_apply, hc, hz h h₀]
  have hr {b b' : B ⟶ tensorObj A B (tensorObj A B B)} (h : f ≫ b = f ≫ b')
      (h₀ : f ≫ b₀ = f ≫ b) :=
    M.restrict_restrict_of_comp_eq (hc h) rfl (hz' h h₀) (hz h h₀) w
  obtain ⟨u, hu⟩ := exists_restrict_eq_restrict_add_tensorObj hM rfl hf hy (z := F.map e z)
    (by simp [← h₁, e, ← F.map_comp_apply]) (by simp [← h₂, e, ← F.map_comp_apply])
    (k₀₁ := hT.desc _ _ h₀₁) (k₁₂ := hT.desc _ _ h₁₂) (k₀₂ := hT.desc _ _ (h₀₁.trans h₁₂))
    (fun b b' ↦ (desc_tmul hT _ _ _ b b').trans (by simp [b₀, i]))
    (fun b b' ↦ (desc_tmul hT _ _ _ b b').trans (by simp [i]))
    (fun b b' ↦ (desc_tmul hT _ _ _ b b').trans (by simp [b₀, i]))
    (hz' h₀₁ rfl) (hz' h₁₂ h₀₁) (hz' _ rfl) (w := M.restrict e rfl w)
    ((hr _ rfl).trans ((hw _ _ _ _ h₀₁ h₁₂ _ (hz _ rfl) (hz _ h₀₁) (hz _ rfl)).trans
      (congrArg₂ _ (hr h₀₁ rfl) (hr h₁₂ h₀₁)).symm))
  have he' : F.map e' (F.map e z) = z := by rw [← F.map_comp_apply, he, F.map_id_apply]
  refine ⟨u, (M.restrict_restrict_of_comp_eq (hT.inr_desc _ _ hP.w) _ he' h₂ u).symm.trans
    ((congrArg _ hu).trans ((map_add (M.restrict e' he').hom _ _).trans (congrArg₂ _ ?_ ?_)))⟩
  · exact M.restrict_restrict_of_comp_eq (hT.inl_desc _ _ hP.w) _ he' h₁ u
  · exact (M.restrict_restrict_of_comp_eq he rfl he' (by simp) w).trans (M.restrict_id z _ w)

/-- **Descent of elements along a v-cover.** Let `M` be a Cartesian module on `F` whose value at
`x ∈ F(A)` is flat, and let `f : A ⟶ B` be a v-cover. An element over `B` whose images along any two
maps `B ⟶ C` which agree on `A` are equal comes from a unique element of `M_x`. This is the case of
one ring of `TauCeti.PointModule.IsCartesian.existsUnique_restrict_eq`. -/
theorem IsCartesian.existsUnique_restrict_eq_of_isVCover (hM : M.IsCartesian) {f : A ⟶ B}
    (hf : f.hom.hom.IsVCover) {x : F.obj A} [Module.Flat A.obj (M.value x)] {y : F.obj B}
    (hy : F.map f x = y) {s : M.value y}
    (hs : ∀ (C : PerfAlg.{u} p) (g₁ g₂ : B ⟶ C), f ≫ g₁ = f ≫ g₂ → ∀ (z : F.obj C)
      (h₁ : F.map g₁ y = z) (h₂ : F.map g₂ y = z), M.restrict g₁ h₁ s = M.restrict g₂ h₂ s) :
    ∃! t : M.value x, M.restrict f hy t = s := by
  subst hy
  simpa using hM.existsUnique_restrict_eq x (κ := Unit) (fun _ ↦ f)
    (.of_comp (g := Pi.evalRingHom _ ()) hf) (fun _ ↦ s) fun _ _ C g₁ g₂ h ↦ hs C g₁ g₂ h _ _ _

end TauCeti.PointModule
