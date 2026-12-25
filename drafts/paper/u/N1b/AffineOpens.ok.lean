/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Points
public import TauCeti.RingTheory.Perfect.PointModule.HomGluing

import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Morphisms of modules on the points of a perfect scheme from the affine opens
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace TauCeti

/-- A quasi-compact scheme has a finite cover by affine opens which a given morphism to `Y` maps into
affine opens of `Y`. -/
private theorem exists_finite_affineOpens_cover {X Y : Scheme.{u}} [CompactSpace X] (y : X ⟶ Y) :
    ∃ (n : ℕ) (W : Fin n → X.affineOpens), ⨆ k, (W k).val = ⊤ ∧
      ∀ k, ∃ V : Y.affineOpens, (W k).val ≤ y ⁻¹ᵁ V.val := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun V : {V : X.affineOpens // ∃ U : Y.affineOpens, V.val ≤ y ⁻¹ᵁ U.val} ↦
      (V.val.val : Set X)) (fun V ↦ V.val.val.isOpen)
    (by rw [← Opens.coe_iSup, y.iSup_affineOpens_le_preimage_eq_top]; exact subset_rfl)
  refine ⟨t.card, fun k ↦ (t.equivFin.symm k).val.val, top_le_iff.mp fun z _ ↦ ?_,
    fun k ↦ (t.equivFin.symm k).val.property⟩
  obtain ⟨V, hV, hz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
  exact Opens.mem_iSup.mpr ⟨t.equivFin ⟨V, hV⟩, by simpa using hz⟩

variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p] {A : PerfAlg.{u} p}

/-- A finite cover of `Spec A` by affine opens is a v-cover on rings, because every morphism from the
spectrum of a local ring factors through a member. -/
private theorem isVCover_pi_of_iSup_eq_top {n : ℕ} {W : Fin n → (Spec A.obj).affineOpens}
    (hW : ⨆ k, (W k).val = ⊤) (f : ∀ k, A ⟶ perfectSections p (Spec A.obj) (W k))
    (hf : ∀ k, Spec.map (f k).hom = (W k).property.fromSpec) :
    (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover := by
  refine RingHom.IsVCover.of_forall_exists_comp_eq fun V _ _ _ φ ↦ ?_
  let g : Spec (.of V) ⟶ Spec A.obj := Spec.map (CommRingCat.ofHom φ)
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hW.ge (Set.mem_univ (g (IsLocalRing.closedPoint V))))
  have hg : Set.range g ⊆ Set.range (W k).property.fromSpec := by
    rw [(W k).property.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map g.continuous).mem_open (W k).val.isOpen hk
  have := (W k).property.isOpenImmersion_fromSpec
  let ψ : Γ(Spec A.obj, W k) ⟶ CommRingCat.of V :=
    Spec.preimage (IsOpenImmersion.lift (W k).property.fromSpec g hg)
  refine ⟨ψ.hom.comp (Pi.evalRingHom _ k), ?_⟩
  have h : (f k).hom ≫ ψ = CommRingCat.ofHom φ := Spec.map_injective <| by
    rw [Spec.map_comp, Spec.map_preimage, hf, IsOpenImmersion.lift_fac]
  exact congr(($h).hom)

variable (p Y) in
/-- The affine opens of a perfect scheme are a v-covering family of its points on perfect rings. -/
theorem isVCovering_fromSpec : PointModule.IsVCovering (F := perfectPoints p Y)
    (A := fun V : Y.affineOpens ↦ perfectSections p Y V) fun V ↦ V.property.fromSpec := by
  refine PointModule.isVCovering_iff.mpr fun B y ↦ ?_
  obtain ⟨n, W, hW, hWV⟩ := exists_finite_affineOpens_cover (X := Spec B.obj) y
  choose f hf using fun k ↦ (W k).property.exists_specMap_eq_fromSpec
  refine ⟨Fin n, inferInstance, _, f, isVCover_pi_of_iSup_eq_top hW f hf, fun k ↦ ?_⟩
  obtain ⟨V, hV⟩ := hWV k
  obtain ⟨a, ha⟩ := V.property.exists_specMap_comp_fromSpec_eq
    (A := perfectSections p (Spec B.obj) (W k)) ((W k).property.fromSpec ≫ y) (by
      rw [Scheme.Hom.comp_preimage, ← (W k).property.fromSpec_preimage_self]
      exact (W k).property.fromSpec.preimage_mono hV)
  exact ⟨V, a, ha.trans congr($((hf k).symm) ≫ y)⟩

/-- The restriction of sections of a perfect scheme from an affine open to a smaller one, as a map of
perfect rings. -/
noncomputable abbrev perfectSectionsMap (p : ℕ) [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p]
    {U V : Y.Opens} (h : V ≤ U) : perfectSections p Y U ⟶ perfectSections p Y V :=
  ObjectProperty.homMk (Y.presheaf.map (homOfLE h).op)

/-- The points given by the affine opens are compatible with restriction. -/
theorem map_perfectSectionsMap_fromSpec {V W : Y.affineOpens} (h : W ≤ V) :
    (perfectPoints p Y).map (perfectSectionsMap p h) V.property.fromSpec = W.property.fromSpec :=
  V.property.map_fromSpec W.property (homOfLE h).op

namespace PointModule.IsCartesian

variable {N M : PointModule (perfectPoints p Y)}
  {θ : ∀ V : Y.affineOpens, N.value (A := perfectSections p Y V) V.property.fromSpec →ₗ[Γ(Y, V)]
    M.value (A := perfectSections p Y V) V.property.fromSpec}
  (hθ : ∀ (V W : Y.affineOpens) (h : W ≤ V) (n),
    θ W (N.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) n) =
      M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) (θ V n))

include hθ in
/-- For `W ≤ V`, the base change of `θ W` along a point landing in `W` is that of `θ V`. -/
private theorem map_restrict_of_le (hN : N.IsCartesian) {V W : Y.affineOpens} (h : W ≤ V)
    (a : perfectSections p Y V ⟶ A) (b : perfectSections p Y W ⟶ A)
    {z : Spec A.obj ⟶ Y} (ha : (perfectPoints p Y).map a V.property.fromSpec = z)
    (hb : (perfectPoints p Y).map b W.property.fromSpec = z) (φ : N.value z →ₗ[A.obj] M.value z) :
    (∀ v, φ (N.restrict a ha v) = M.restrict a ha (θ V v)) ↔
      ∀ v, φ (N.restrict b hb v) = M.restrict b hb (θ W v) := by
  have : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
  obtain rfl : a = perfectSectionsMap p h ≫ b := by
    ext1
    refine Spec.map_injective ((cancel_mono V.property.fromSpec).mp (ha.trans (hb.symm.trans ?_)))
    exact (congrArg (Spec.map b.hom ≫ ·) (map_perfectSectionsMap_fromSpec h).symm).trans
      ((perfectPoints p Y).map_comp_apply _ _ _).symm
  have H {φ : N.value z →ₗ[A.obj] M.value z}
      (hφ : ∀ v, φ (N.restrict b hb v) = M.restrict b hb (θ W v)) (v) :
      φ (N.restrict _ ha v) = M.restrict _ ha (θ V v) :=
    (congrArg φ (N.restrict_restrict _ b (map_perfectSectionsMap_fromSpec h) hb v)).symm.trans <|
      (hφ _).trans <| (congrArg (M.restrict b hb) (hθ V W h v)).trans
        (M.restrict_restrict _ b (map_perfectSectionsMap_fromSpec h) hb _)
  refine ⟨fun hφ ↦ ?_, H⟩
  obtain ⟨φ', hφ', -⟩ := hN.existsUnique_linearMap_restrict b hb (θ W)
  obtain rfl := (hN.existsUnique_linearMap_restrict _ ha (θ V)).unique hφ (H hφ')
  exact hφ'

omit [Y.IsPerfect p] [Fact p.Prime] in
/-- A point of `Y` over a perfect field lying in two affine opens lies in an affine open contained
in both. -/
private theorem exists_affineOpens_le_inf {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {z : Spec K.obj ⟶ Y} {V V' : Y.affineOpens} (hV : ⊤ ≤ z ⁻¹ᵁ V.val) (hV' : ⊤ ≤ z ⁻¹ᵁ V'.val) :
    ∃ W : Y.affineOpens, W ≤ V ∧ W ≤ V' ∧ ⊤ ≤ z ⁻¹ᵁ W.val := by
  let := hK.toField
  let t : PrimeSpectrum K.obj := default
  obtain ⟨_, ⟨W, hW, rfl⟩, htW, hle⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show z t ∈ V.val ⊓ V'.val from ⟨hV (Set.mem_univ t), hV' (Set.mem_univ t)⟩)
    (V.val ⊓ V'.val).isOpen
  refine ⟨⟨W, hW⟩, fun _ h ↦ (hle h).1, fun _ h ↦ (hle h).2, fun t' _ ↦ ?_⟩
  obtain rfl : t = t' := Subsingleton.elim (α := PrimeSpectrum K.obj) _ _
  exact htW

omit [Fact p.Prime] [Y.IsPerfect p] in
/-- A point which factors through the chart of an affine open lands in this open. -/
private theorem top_le_preimage_of_comp_fromSpec_eq {V : Y.Opens} (hV : IsAffineOpen V)
    {g : Spec A.obj ⟶ Spec Γ(Y, V)} {z : Spec A.obj ⟶ Y} (h : g ≫ hV.fromSpec = z) :
    ⊤ ≤ z ⁻¹ᵁ V := by
  rw [← h, Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]
  exact le_rfl

include hθ in
/-- **Morphisms of Cartesian modules over a perfect scheme are determined on the affine opens.** Let
`N` and `M` be Cartesian modules on the functor of points of a perfect scheme `Y`, such that the
values of `M` are flat. A family of linear maps between the values at the affine opens which is
compatible with restriction comes from a unique morphism `N ⟶ M`. -/
theorem existsUnique_hom_of_affineOpens
    [hflat : ∀ (A : PerfAlg.{u} p) (x : (perfectPoints p Y).obj A), Module.Flat A.obj (M.value x)]
    (hN : N.IsCartesian) (hM : M.IsCartesian) :
    ∃! φ : N ⟶ M, ∀ (V : Y.affineOpens) (v),
      appAt (A := perfectSections p Y V) φ V.property.fromSpec v = θ V v := by
  refine hN.existsUnique_hom_of_isVCovering (isVCovering_fromSpec p Y) hM θ
    fun V V' K hK a b z ha hb φ hφ ↦ ?_
  obtain ⟨W, hWV, hWV', hz⟩ := exists_affineOpens_le_inf hK
    (top_le_preimage_of_comp_fromSpec_eq V.property ha)
    (top_le_preimage_of_comp_fromSpec_eq V'.property hb)
  obtain ⟨c, hc⟩ := W.property.exists_specMap_comp_fromSpec_eq (p := p) z hz
  exact (map_restrict_of_le hθ hN hWV' b c hb hc φ).mpr
    ((map_restrict_of_le hθ hN hWV a c ha hc φ).mp hφ)

/-- Cartesian modules with flat values on the functor of points of a perfect scheme are isomorphic
if their values at the affine opens are, compatibly with restriction. -/
theorem exists_iso_of_affineOpens
    [∀ (A : PerfAlg.{u} p) (x : (perfectPoints p Y).obj A), Module.Flat A.obj (N.value x)]
    [∀ (A : PerfAlg.{u} p) (x : (perfectPoints p Y).obj A), Module.Flat A.obj (M.value x)]
    (hN : N.IsCartesian) (hM : M.IsCartesian)
    (e : ∀ V : Y.affineOpens, N.value (A := perfectSections p Y V) V.property.fromSpec ≃ₗ[Γ(Y, V)]
      M.value (A := perfectSections p Y V) V.property.fromSpec)
    (he : ∀ (V W : Y.affineOpens) (h : W ≤ V) (n),
      e W (N.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) n) =
        M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) (e V n)) :
    ∃ i : N ≅ M, ∀ (V : Y.affineOpens) (v),
      appAt (A := perfectSections p Y V) i.hom V.property.fromSpec v = e V v := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom_of_affineOpens (θ := fun V ↦ (e V).toLinearMap) he hN hM
  obtain ⟨ψ, hψ, -⟩ := existsUnique_hom_of_affineOpens (θ := fun V ↦ (e V).symm.toLinearMap)
    (fun V W h m ↦ (e W).symm_apply_eq.mpr <| by
      simpa using (he V W h ((e V).symm m)).symm) hM hN
  refine ⟨⟨φ, ψ, hN.hom_ext_of_isVCovering (isVCovering_fromSpec p Y) hN fun V v ↦ ?_,
    hM.hom_ext_of_isVCovering (isVCovering_fromSpec p Y) hM fun V v ↦ ?_⟩, hφ⟩
  · exact (congrArg _ (hφ V v)).trans ((hψ V _).trans ((e V).symm_apply_apply v))
  · exact (congrArg _ (hψ V v)).trans ((hφ V _).trans ((e V).apply_symm_apply v))

end PointModule.IsCartesian

end TauCeti
