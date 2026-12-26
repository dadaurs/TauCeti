/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.DeterminantLine.Basic
public import TauCeti.RingTheory.Perfect.PointModule.Pow
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.NaturalFunction
import TauCeti.RingTheory.Perfect.PointModule.Dual
import TauCeti.RingTheory.Perfect.PointModule.SectionGluing
import TauCeti.RingTheory.Perfect.PointModule.Transport
import TauCeti.RingTheory.Perfect.PointModule.VCover

/-!
# Gluing sections over unions of Schubert bounds

Let `p` be a prime, `S` a set of types `Fin n → ℕ` and `μ` a type. Let `M` be a Cartesian module
with flat values, for instance a vector bundle, on a functor of Witt vector lattices which contains
the union `Gr_{S ∪ {μ}}` of Schubert bounds in the Witt vector affine Grassmannian of `GL_n`. This
file shows that a section of `M` over `Gr_{S ∪ {μ}}` is the same as a section `s` over the Demazure
resolution of `Gr_{≤μ}` and a section `t` over `Gr_S`, such that `s c = t Λ` whenever the chain `c`
ends at a lattice `Λ` of `Gr_S`. For the powers of the determinant line this is used to extend
sections from `Gr_S` to `Gr_{S ∪ {μ}}` and to separate the points of the latter, and so to show that
Schubert varieties are perfections of projective schemes.

For the proof, let `Λ` be a point of `Gr_{S ∪ {μ}}` over a perfect ring `A`. Locally for the
v-topology `Λ` is the last lattice of a Demazure chain of type `μ`, or it lies in `Gr_S`. So the
value at `Λ` is found by v-descent. It does not depend on the chain, because a section over the
resolution is constant along the fibres of the resolution: its values are given by natural functions
on the fibre, which are constant by `TauCeti.AffineGrassmannian.apply_eq_of_isDemazureChain`.

The value of `s` at `c` and that of `t` at `Λ` belong to the values of `M` at two points which are
equal, but not by definition. They are compared by the transition map of `M` along the identity.

## Main definitions

* `TauCeti.AffineGrassmannian.resolutionDetPow p μ m`: the `m`-th power of the determinant line on
  the Demazure resolution of type `μ`.
* `TauCeti.AffineGrassmannian.schubertDetPow p n S m`: the `m`-th power of the determinant line on
  the union `Gr_S` of Schubert bounds.

## Main results

* `TauCeti.AffineGrassmannian.restrict_eval_eq_restrict_eval_of_demazureResolution`: a section over
  the Demazure resolution of a module which comes from the lattices is constant along the fibres.
* `TauCeti.AffineGrassmannian.existsUnique_section_wittTypeSubfunctor_insert`: gluing of sections
  over `Gr_S` and the resolution of `Gr_{≤μ}` to a section over `Gr_{S ∪ {μ}}`.
* `TauCeti.AffineGrassmannian.existsUnique_section_insert`: the case of the powers of the
  determinant line.

## References

* [BS17] B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent.
  Math. 209 (2017), Lemma 7.13 and Remark 8.5 (functions on the Demazure resolution) in degree zero,
  and Theorem 8.8 (the determinant line and its pullback to the resolution).
-/

public section

open CategoryTheory Finset

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice PointModule

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B : PerfAlg.{u} p} {μ : Fin n → ℕ}

local notation "𝕎" => WittVector p

/-! ### Sections over the resolution -/

/-- A natural function on the fibre of the Demazure resolution over a lattice `Λ` over `A` is
constant. This is `TauCeti.AffineGrassmannian.apply_eq_of_isDemazureChain` for functions which are
defined on the points of the fibre only. -/
private theorem apply_eq_of_demazureResolutionEnd_eq {Λ : WittLattice n A}
    {f : ∀ (T : PerfAlg.{u} p) (φ : A ⟶ T) (c : (demazureResolution p n μ).obj T),
      (demazureResolutionEnd μ).app T c = (perfectWittLatticeFunctor p n).map φ Λ → T.obj}
    (hf : ∀ (T T' : PerfAlg.{u} p) (φ : A ⟶ T) (g : T ⟶ T') (c : (demazureResolution p n μ).obj T)
      (h : (demazureResolutionEnd μ).app T c = (perfectWittLatticeFunctor p n).map φ Λ)
      (h' : (demazureResolutionEnd μ).app T' ((demazureResolution p n μ).map g c) =
        (perfectWittLatticeFunctor p n).map (φ ≫ g) Λ),
        f T' (φ ≫ g) ((demazureResolution p n μ).map g c) h' = g.hom.hom (f T φ c h))
    {T : PerfAlg.{u} p} (φ : A ⟶ T) {c c' : (demazureResolution p n μ).obj T}
    (h : (demazureResolutionEnd μ).app T c = (perfectWittLatticeFunctor p n).map φ Λ)
    (h' : (demazureResolutionEnd μ).app T c' = (perfectWittLatticeFunctor p n).map φ Λ) :
    f T φ c h = f T φ c' h' := by
  classical
  -- Extend `f` by zero to all sequences of lattices.
  let s (T : PerfAlg.{u} p) (φ : A ⟶ T) (d : ℕ → WittLattice n T) : T.obj :=
    if hd : ∃ h : d 0 = standard _ _ _ ∧ IsDemazureChain (p : 𝕎 T.obj) μ d,
      (demazureResolutionEnd μ).app T ⟨d, h⟩ = (perfectWittLatticeFunctor p n).map φ Λ then
    f T φ ⟨d, hd.1⟩ hd.2 else 0
  have hs {T : PerfAlg.{u} p} (φ : A ⟶ T) (c : (demazureResolution p n μ).obj T)
      (h : (demazureResolutionEnd μ).app T c = (perfectWittLatticeFunctor p n).map φ Λ) :
      s T φ c.val = f T φ c h := dite_eq_left ⟨c.property, h⟩
  have hstd {T : PerfAlg.{u} p} (φ : A ⟶ T) : (perfectWittLatticeFunctor p n).map φ
      (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) = standard _ _ _ :=
    (perfectWittLatticeFunctor_map_apply φ _).trans (awayNatCastBaseChange_standard _)
  have hend {T : PerfAlg.{u} p} (c : (demazureResolution p n μ).obj T) :
      (demazureResolutionEnd μ).app T c = c.val (univ.sup μ) :=
    demazureResolutionStep_app_apply _ _ _
  rw [← hs φ c h, ← hs φ c' h']
  refine apply_eq_of_isDemazureChain (Λ₀ := standard _ _ _) (Λ := Λ)
    (fun T T' φ g d h₀ hd h₁ ↦ ?_) φ
    (c.property.1.trans (hstd φ).symm) c.property.2 ((hend c).symm.trans h)
    (c'.property.1.trans (hstd φ).symm) c'.property.2 ((hend c').symm.trans h')
  let d' : (demazureResolution p n μ).obj T := ⟨d, h₀.trans (hstd φ), hd⟩
  have h : (demazureResolutionEnd μ).app T d' = (perfectWittLatticeFunctor p n).map φ Λ :=
    (hend d').trans h₁
  have h' : (demazureResolutionEnd μ).app T' ((demazureResolution p n μ).map g d') =
      (perfectWittLatticeFunctor p n).map (φ ≫ g) Λ := by
    rw [NatTrans.naturality_apply, h, Functor.map_comp_apply]
  exact (hs _ _ h').trans ((hf T T' φ g d' h h').trans (congrArg _ (hs φ d' h).symm))

variable {G : Subfunctor (perfectWittLatticeFunctor.{u} p n)} {M : PointModule G.toFunctor}
  {π : demazureResolution p n μ ⟶ G.toFunctor}

/-- The case of projective values of
`TauCeti.AffineGrassmannian.restrict_eval_eq_restrict_eval_of_demazureResolution`. -/
private theorem restrict_eval_eq_restrict_eval_of_projective
    (hπ : π ≫ G.ι = demazureResolutionEnd μ) (hM : M.IsCartesian)
    (s : ((pullback π).obj M).sections) {c c' : (demazureResolution p n μ).obj A}
    {x : G.toFunctor.obj A} [Module.Projective A.obj (M.value x)]
    (h : G.toFunctor.map (𝟙 A) (π.app A c) = x) (h' : G.toFunctor.map (𝟙 A) (π.app A c') = x) :
    M.restrict (𝟙 A) h (eval s c) = M.restrict (𝟙 A) h' (eval s c') := by
  -- It suffices to compare the values of linear functionals `l`, and these are natural functions.
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff A.obj (V := M.value x) _).mp
    fun l ↦ ?_)
  obtain ⟨L, hL, hL'⟩ := hM.exists_natural_dual l
  have hend {T : PerfAlg.{u} p} {φ : A ⟶ T} {d : (demazureResolution p n μ).obj T} :
      (demazureResolutionEnd μ).app T d = (perfectWittLatticeFunctor p n).map φ x.val ↔
        G.toFunctor.map (𝟙 T) (π.app T d) = G.toFunctor.map φ x := by
    rw [Functor.map_id_apply, ← hπ]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hid (d : (demazureResolution p n μ).obj A) (h : G.toFunctor.map (𝟙 A) (π.app A d) = x)
      (h' : G.toFunctor.map (𝟙 A) (π.app A d) = G.toFunctor.map (𝟙 A) x) :
      L A (𝟙 A) (M.restrict (𝟙 A) h' (eval s d)) = l (M.restrict (𝟙 A) h (eval s d)) :=
    (congrArg _ (M.restrict_restrict_of_comp_eq (Category.comp_id _) h rfl h' _).symm).trans
      (hL A (𝟙 A) (M.restrict (𝟙 A) h (eval s d)))
  have hx : G.toFunctor.map (𝟙 A) x = x := Functor.map_id_apply _ _ _
  have := apply_eq_of_demazureResolutionEnd_eq (Λ := x.val)
    (f := fun T φ d hd ↦ L T φ (M.restrict (𝟙 T) (hend.mp hd) (eval s d)))
    (fun T T' φ g d hd hd' ↦ ?_) (𝟙 A) (hend.mpr (h.trans hx.symm)) (hend.mpr (h'.trans hx.symm))
  · exact (map_sub l _ _).trans (sub_eq_zero.mpr
      ((hid c h _).symm.trans (this.trans (hid c' h' _))))
  · refine (congrArg _ (restrict_restrict_id_eval s g d (hend.mp hd) ?_ _).symm).trans
      (hL' T T' φ g _)
    exact (Functor.map_comp_apply _ _ _ _).symm

/-- **Sections over the Demazure resolution are constant along its fibres.** Let `M` be a Cartesian
module on a functor `G` of lattices to which the Demazure resolution maps by the last lattice, and
let `s` be a section over the resolution of the pullback of `M`. If the chains `c` and `c'` have the
same last lattice `x`, then `s c` and `s c'` are the same element of the value `M_x`, provided that
this is a flat module. -/
theorem restrict_eval_eq_restrict_eval_of_demazureResolution
    (hπ : π ≫ G.ι = demazureResolutionEnd μ) (hM : M.IsCartesian)
    (s : ((pullback π).obj M).sections) {c c' : (demazureResolution p n μ).obj A}
    {x : G.toFunctor.obj A} [Module.Flat A.obj (M.value x)]
    (h : G.toFunctor.map (𝟙 A) (π.app A c) = x) (h' : G.toFunctor.map (𝟙 A) (π.app A c') = x) :
    M.restrict (𝟙 A) h (eval s c) = M.restrict (𝟙 A) h' (eval s c') := by
  refine hM.eq_of_forall_isField fun K hK φ ↦ ?_
  let := hK.toField
  have : Module.Projective K.obj (M.value (G.toFunctor.map φ x)) :=
    Module.Projective.of_free (R := K.obj)
  have hφ {d : (demazureResolution p n μ).obj A} (hd : G.toFunctor.map (𝟙 A) (π.app A d) = x) :
      G.toFunctor.map (𝟙 K) (π.app K ((demazureResolution p n μ).map φ d)) =
        G.toFunctor.map φ x := by
    rw [Functor.map_id_apply, π.naturality_apply, ← hd, Functor.map_id_apply]
  exact (restrict_restrict_id_eval s φ c h rfl (hφ h)).trans <|
    (restrict_eval_eq_restrict_eval_of_projective hπ hM s _ _).trans
      (restrict_restrict_id_eval s φ c' h' rfl (hφ h')).symm

/-! ### Gluing -/

variable {S : Set (Fin n → ℕ)}

/-- Every point `Λ` of `Gr_{S ∪ {μ}}` has a v-cover with two members, such that `Λ` is the last
lattice of a Demazure chain of type `μ` over one of them, and lies in `Gr_S` over the other. -/
private theorem exists_isVCover_bool {Λ : WittLattice n A}
    (h : Λ ∈ (wittTypeSubfunctor p n (insert μ S)).obj A) :
    ∃ (B : Bool → PerfAlg.{u} p) (f : ∀ b, A ⟶ B b), (RingHom.pi fun b ↦ (f b).hom.hom).IsVCover ∧
      (∃ c : (demazureResolution p n μ).obj (B true),
        (demazureResolutionEnd μ).app _ c = (perfectWittLatticeFunctor p n).map (f true) Λ) ∧
        (perfectWittLatticeFunctor p n).map (f false) Λ ∈
          (wittTypeSubfunctor p n S).obj (B false) := by
  obtain ⟨B, f, hf, hc⟩ := exists_isVCover_and_demazureResolutionEnd_eq h
  -- The product of the members over which `Λ` has a chain with type in `S`.
  let C : PerfAlg.{u} p := ⟨.of (∀ ν : {ν : ↥(insert μ S) // ν.val ∈ S}, (B ν).obj),
    isPerfectFpAlgebra_pi fun ν ↦ (B ν).property⟩
  let g : A ⟶ C := ObjectProperty.homMk (CommRingCat.ofHom (RingHom.pi fun ν ↦ (f ν.val).hom.hom))
  let μ' : ↥(insert μ S) := ⟨μ, Set.mem_insert μ S⟩
  let D (b : Bool) : PerfAlg.{u} p := b.rec C (B μ')
  let d (b : Bool) : A ⟶ D b := b.rec g (f μ')
  have hd (ν : ↥(insert μ S)) : ∃ q : (∀ b, (D b).obj) →+* (B ν).obj,
      q.comp (RingHom.pi fun b ↦ (d b).hom.hom) = (f ν).hom.hom := by
    obtain rfl | hν := eq_or_ne ν μ'
    · exact ⟨Pi.evalRingHom (fun b ↦ (D b).obj) true, rfl⟩
    · exact ⟨(Pi.evalRingHom (fun ν : {ν : ↥(insert μ S) // ν.val ∈ S} ↦ (B ν).obj)
        ⟨ν, ν.property.resolve_left fun h ↦ hν (Subtype.ext h)⟩).comp
          (Pi.evalRingHom (fun b ↦ (D b).obj) false), rfl⟩
  choose q hq using hd
  refine ⟨D, d, .of_comp (g := RingHom.pi q) ?_, hc μ', ?_⟩
  · convert hf using 1
    exact RingHom.ext fun a ↦ funext fun ν ↦ congr($(hq ν) a)
  · refine mem_wittTypeSubfunctor_of_injective (fun ν : {ν : ↥(insert μ S) // ν.val ∈ S} ↦
      (ObjectProperty.homMk (CommRingCat.ofHom (Pi.evalRingHom _ ν)) : C ⟶ B ν))
      (fun a b hab ↦ hab) fun ν ↦ ?_
    obtain ⟨c, hc⟩ := hc ν.val
    have := wittTypeSubfunctor_mono (Set.singleton_subset_iff.mpr ν.property) _
      (demazureResolutionEnd_mem c)
    rw [hc] at this
    exact (Functor.map_comp_apply (perfectWittLatticeFunctor p n) g _ Λ).symm ▸ this

variable (μ S) in
/-- The points of `Gr_{S ∪ {μ}}` along which sections are glued: the last lattices of all Demazure
chains of type `μ`, and all points of `Gr_S`. -/
private noncomputable def gluePoint :
    ∀ k : (Σ A : PerfAlg.{u} p, (demazureResolution p n μ).obj A) ⊕
        (Σ A : PerfAlg.{u} p, (wittTypeSubfunctor p n S).toFunctor.obj A),
      (wittTypeSubfunctor.{u} p n (insert μ S)).toFunctor.obj (k.elim Sigma.fst Sigma.fst)
  | .inl c => ⟨(demazureResolutionEnd μ).app c.1 c.2, wittTypeSubfunctor_mono
      (Set.singleton_subset_iff.mpr (Set.mem_insert μ S)) _ (demazureResolutionEnd_mem c.2)⟩
  | .inr Λ => ⟨Λ.2.val, wittTypeSubfunctor_mono (Set.subset_insert μ S) _ Λ.2.property⟩

/-- The points along which sections are glued cover `Gr_{S ∪ {μ}}` for the v-topology. -/
private theorem isVCovering_gluePoint : IsVCovering (gluePoint.{u} (p := p) μ S) := by
  refine isVCovering_iff.mpr fun B Λ ↦ ?_
  obtain ⟨C, f, hf, ⟨c, hc⟩, hΛ⟩ := exists_isVCover_bool Λ.property
  refine ⟨Bool, inferInstance, C, f, hf, Bool.rec ?_ ?_⟩
  · refine ⟨.inr ⟨C false, _, hΛ⟩, 𝟙 _, ?_⟩
    exact Functor.map_id_apply _ _ _
  · refine ⟨.inl ⟨C true, c⟩, 𝟙 _, ?_⟩
    exact (Functor.map_id_apply _ _ _).trans (Subtype.ext hc)

variable {i : (wittTypeSubfunctor p n S).toFunctor ⟶ G.toFunctor}
  {j : (wittTypeSubfunctor p n (insert μ S)).toFunctor ⟶ G.toFunctor}

/-- The element `m` of `M_x` is the value of `s` at a chain with last lattice `x`, or the value of
`t` at `x`. -/
private def IsValue (s : ((pullback π).obj M).sections) (t : ((pullback i).obj M).sections)
    {x : G.toFunctor.obj A} (m : M.value x) : Prop :=
  (∃ (c : (demazureResolution p n μ).obj A) (h : G.toFunctor.map (𝟙 A) (π.app A c) = x),
    M.restrict (𝟙 A) h (eval s c) = m) ∨
  ∃ (Λ : (wittTypeSubfunctor p n S).toFunctor.obj A)
    (h : G.toFunctor.map (𝟙 A) (i.app A Λ) = x), M.restrict (𝟙 A) h (eval t Λ) = m

variable {s : ((pullback π).obj M).sections} {t : ((pullback i).obj M).sections}

/-- Transition maps carry values of the sections to values. -/
private theorem IsValue.restrict {Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A}
    {m : M.value (j.app A Λ)} (h : IsValue s t m) (g : A ⟶ B)
    {Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj B}
    (hΛ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.map g Λ = Λ') :
    IsValue (x := j.app B Λ') s t (((pullback j).obj M).restrict g hΛ' m) := by
  have hy : G.toFunctor.map g (j.app A Λ) = j.app B Λ' := by rw [← hΛ', j.naturality_apply]
  obtain ⟨c, hc, rfl⟩ | ⟨Λ₀, h₀, rfl⟩ := h
  · exact .inl ⟨_, _, ((restrict_pullback j M g hΛ' _).trans (restrict_restrict_id_eval s g c hc hy
      (by rw [Functor.map_id_apply, π.naturality_apply, ← hy, ← hc, Functor.map_id_apply]))).symm⟩
  · exact .inr ⟨_, _, ((restrict_pullback j M g hΛ' _).trans (restrict_restrict_id_eval t g Λ₀ h₀ hy
      (by rw [Functor.map_id_apply, i.naturality_apply, ← hy, ← h₀, Functor.map_id_apply]))).symm⟩

/-- There is at most one value at a point, if `s` and `t` agree where both are defined. -/
private theorem IsValue.eq (hπ : π ≫ G.ι = demazureResolutionEnd μ) (hi : i ≫ G.ι = Subfunctor.ι _)
    (hM : M.IsCartesian) {x : G.toFunctor.obj A} [Module.Flat A.obj (M.value x)]
    (hst : ∀ (c : (demazureResolution p n μ).obj A) (Λ : (wittTypeSubfunctor p n S).toFunctor.obj A)
      (h : G.toFunctor.map (𝟙 A) (π.app A c) = i.app A Λ),
      M.restrict (𝟙 A) h (eval s c) = eval t Λ)
    {m m' : M.value x} (h : IsValue s t m) (h' : IsValue s t m') : m = m' := by
  have key (c : (demazureResolution p n μ).obj A) (Λ : (wittTypeSubfunctor p n S).toFunctor.obj A)
      (hc : G.toFunctor.map (𝟙 A) (π.app A c) = x) (hΛ : G.toFunctor.map (𝟙 A) (i.app A Λ) = x) :
      M.restrict (𝟙 A) hc (eval s c) = M.restrict (𝟙 A) hΛ (eval t Λ) := by
    obtain rfl : i.app A Λ = x := (Functor.map_id_apply _ _ _).symm.trans hΛ
    exact (hst c Λ hc).trans (M.restrict_id _ _ _).symm
  obtain ⟨c, hc, rfl⟩ | ⟨Λ, hΛ, rfl⟩ := h <;> obtain ⟨c', hc', rfl⟩ | ⟨Λ', hΛ', rfl⟩ := h'
  · exact restrict_eval_eq_restrict_eval_of_demazureResolution hπ hM s hc hc'
  · exact key c Λ' hc hΛ'
  · exact (key c' Λ hc' hΛ).symm
  · have hinj (Λ : (wittTypeSubfunctor p n S).toFunctor.obj A) : (i.app A Λ).val = Λ.val :=
      congr(($hi).app A Λ)
    obtain rfl : Λ = Λ' := Subtype.ext <| by
      rw [← hinj, ← hinj, ← G.toFunctor.map_id_apply _ (i.app A Λ), hΛ, ← hΛ',
        Functor.map_id_apply]
    rfl

/-- **Gluing of sections over `Gr_S` and over the resolution of `Gr_{≤μ}`.** Let `M` be a Cartesian
module with flat values, for instance a vector bundle, on a functor `G` of Witt vector lattices
which contains `Gr_{S ∪ {μ}}`. Let `s` be a section of `M` over the Demazure resolution of type `μ`
and `t` a section of `M` over `Gr_S`, such that over perfect fields `s c = t Λ` for every chain `c`
whose last lattice is a point `Λ` of `Gr_S`. Then there is a unique section `w` of `M` over
`Gr_{S ∪ {μ}}` with `w Λ = s c` for every chain `c` with last lattice `Λ`, and `w Λ = t Λ` for every
point `Λ` of `Gr_S`. The maps `π`, `i` and `j` are the last lattice of a chain and the
inclusions, as maps to `G`. -/
theorem existsUnique_section_wittTypeSubfunctor_insert (hπ : π ≫ G.ι = demazureResolutionEnd μ)
    (hi : i ≫ G.ι = Subfunctor.ι _) (hj : j ≫ G.ι = Subfunctor.ι _) (hM : M.IsCartesian)
    [hflat : ∀ (A : PerfAlg.{u} p) (x : G.toFunctor.obj A), Module.Flat A.obj (M.value x)]
    (s : ((pullback π).obj M).sections) (t : ((pullback i).obj M).sections)
    (hst : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (c : (demazureResolution p n μ).obj K)
      (Λ : (wittTypeSubfunctor p n S).toFunctor.obj K)
      (h : G.toFunctor.map (𝟙 K) (π.app K c) = i.app K Λ),
      M.restrict (𝟙 K) h (eval s c) = eval t Λ) :
    ∃! w : ((pullback j).obj M).sections,
      (∀ (A : PerfAlg.{u} p) (c : (demazureResolution p n μ).obj A)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (h : G.toFunctor.map (𝟙 A) (π.app A c) = j.app A Λ),
        M.restrict (𝟙 A) h (eval s c) = eval w Λ) ∧
      ∀ (A : PerfAlg.{u} p) (Λ₀ : (wittTypeSubfunctor p n S).toFunctor.obj A)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (h : G.toFunctor.map (𝟙 A) (i.app A Λ₀) = j.app A Λ),
        M.restrict (𝟙 A) h (eval t Λ₀) = eval w Λ := by
  -- The maps to `G` do not change the lattices.
  have hπ' {A : PerfAlg.{u} p} (c : (demazureResolution p n μ).obj A) :
      (G.toFunctor.map (𝟙 A) (π.app A c)).val = (demazureResolutionEnd μ).app A c := by
    rw [Functor.map_id_apply]
    exact congr(($hπ).app A c)
  have hi' {A : PerfAlg.{u} p} (Λ : (wittTypeSubfunctor p n S).toFunctor.obj A) :
      (G.toFunctor.map (𝟙 A) (i.app A Λ)).val = Λ.val := by
    rw [Functor.map_id_apply]
    exact congr(($hi).app A Λ)
  have hj' {A : PerfAlg.{u} p} (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A) :
      (j.app A Λ).val = Λ.val := congr(($hj).app A Λ)
  have hc (c : Σ A : PerfAlg.{u} p, (demazureResolution p n μ).obj A) :
      G.toFunctor.map (𝟙 c.1) (π.app c.1 c.2) = j.app c.1 (gluePoint μ S (.inl c)) :=
    Subtype.ext ((hπ' c.2).trans (hj' (gluePoint μ S (.inl c))).symm)
  have hΛ (Λ : Σ A : PerfAlg.{u} p, (wittTypeSubfunctor p n S).toFunctor.obj A) :
      G.toFunctor.map (𝟙 Λ.1) (i.app Λ.1 Λ.2) = j.app Λ.1 (gluePoint μ S (.inr Λ)) :=
    Subtype.ext ((hi' Λ.2).trans (hj' (gluePoint μ S (.inr Λ))).symm)
  let m : ∀ k, ((pullback j).obj M).value (gluePoint μ S k)
    | .inl c => M.restrict (𝟙 c.1) (hc c) (eval s c.2)
    | .inr Λ => M.restrict (𝟙 Λ.1) (hΛ Λ) (eval t Λ.2)
  have hm : ∀ k, IsValue (x := j.app _ (gluePoint μ S k)) s t (m k)
    | .inl c => .inl ⟨c.2, hc c, rfl⟩
    | .inr Λ => .inr ⟨Λ.2, hΛ Λ, rfl⟩
  have (A : PerfAlg.{u} p) (x : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A) :
      Module.Flat A.obj (((pullback j).obj M).value x) := hflat A _
  have h := (hM.pullback j).existsUnique_section_of_isVCovering isVCovering_gluePoint m
    fun k l K hK a b z ha hb ↦ IsValue.eq (x := j.app K z) hπ hi hM (hst K hK)
      ((hm k).restrict a ha) ((hm l).restrict b hb)
  refine (existsUnique_congr fun w ↦ ⟨fun h ↦ ⟨fun A c Λ hc ↦ ?_, fun A Λ₀ Λ hΛ ↦ ?_⟩, fun h ↦
    Sum.rec (fun c ↦ (h.1 _ _ _ _).symm) fun Λ ↦ (h.2 _ _ _ _).symm⟩).mp h
  · obtain rfl : gluePoint μ S (.inl ⟨A, c⟩) = Λ := Subtype.ext <|
      (hπ' c).symm.trans ((congrArg Subtype.val hc).trans (hj' Λ))
    exact (h (.inl ⟨A, c⟩)).symm
  · obtain rfl : gluePoint μ S (.inr ⟨A, Λ₀⟩) = Λ := Subtype.ext <|
      (hi' Λ₀).symm.trans ((congrArg Subtype.val hΛ).trans (hj' Λ))
    exact (h (.inr ⟨A, Λ₀⟩)).symm

/-! ### Powers of the determinant line -/

/-- The `m`-th power of the determinant line on the Demazure resolution of type `μ`: its value at a
chain with last lattice `Λ` is the `m`-th power of the line `det (W(A)ⁿ ⧸ Λ)`. -/
noncomputable abbrev resolutionDetPow (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) (m : ℕ) :
    PointModule (demazureResolution.{u} p n μ) :=
  (pullback (demazureResolutionToEffective μ)).obj (tensorPow (wittDetLine p n) m)

/-- The `m`-th power of the determinant line on the union `Gr_S` of the Schubert bounds `Gr_{≤μ}`,
`μ ∈ S`: its value at `Λ` is the `m`-th power of the line `det (W(A)ⁿ ⧸ Λ)`. -/
noncomputable abbrev schubertDetPow (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) (m : ℕ) :
    PointModule (wittTypeSubfunctor.{u} p n S).toFunctor :=
  (pullback (wittTypeι p n S)).obj (tensorPow (wittDetLine p n) m)

/-- **Gluing of sections of powers of the determinant line.** Let `s` be a section of the `m`-th
power of the determinant line over the Demazure resolution of `Gr_{≤μ}` and `t` a section over
`Gr_S`, such that `s c = t Λ` for every chain `c` over a perfect field whose last lattice is a point
`Λ` of `Gr_S`. Then there is a unique section over `Gr_{S ∪ {μ}}` whose pullback to the resolution
is `s` and whose restriction to `Gr_S` is `t`. -/
theorem existsUnique_section_insert {m : ℕ} (s : (resolutionDetPow.{u} p μ m).sections)
    (t : (schubertDetPow.{u} p n S m).sections)
    (hst : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (c : (demazureResolution p n μ).obj K)
      (Λ : (wittTypeSubfunctor p n S).toFunctor.obj K)
      (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 K)
        ((demazureResolutionToEffective μ).app K c) = (wittTypeι p n S).app K Λ),
      (tensorPow (wittDetLine p n) m).restrict (𝟙 K) h (eval s c) = eval t Λ) :
    ∃! w : (schubertDetPow.{u} p n (insert μ S) m).sections,
      (∀ (A : PerfAlg.{u} p) (c : (demazureResolution p n μ).obj A)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
          ((demazureResolutionToEffective μ).app A c) = (wittTypeι p n _).app A Λ),
        (tensorPow (wittDetLine p n) m).restrict (𝟙 A) h (eval s c) = eval w Λ) ∧
      ∀ (A : PerfAlg.{u} p) (Λ₀ : (wittTypeSubfunctor p n S).toFunctor.obj A)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
          ((wittTypeι p n S).app A Λ₀) = (wittTypeι p n _).app A Λ),
        (tensorPow (wittDetLine p n) m).restrict (𝟙 A) h (eval t Λ₀) = eval w Λ :=
  have hD := (isVectorBundle_wittDetLine.{u} (p := p) (n := n)).tensorPow_of_rank_one m
  have (A : PerfAlg.{u} p) (x : (effectiveWittLatticeSubfunctor p n).toFunctor.obj A) :=
    hD.projective x
  existsUnique_section_wittTypeSubfunctor_insert (demazureResolutionToEffective_ι μ)
    (Subfunctor.homOfLe_ι _) (Subfunctor.homOfLe_ι _) hD.isCartesian s t hst

end TauCeti.AffineGrassmannian
