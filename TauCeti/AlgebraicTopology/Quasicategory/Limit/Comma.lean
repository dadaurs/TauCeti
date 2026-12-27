/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout

/-!
# Limits in comma quasicategories

Let `i : A ⟶ B` be a functor and `b` a vertex of `B`. A cone in the comma simplicial set
`A ×_B B_{b/}` is a limit cone as soon as its images in `A` and in `B` are limit cones
(`SSet.comma.isLimit_of_isLimit_map`), and every limit cone in `A` over the image of a diagram of
the comma simplicial set which is preserved by `i` lifts to a limit cone
(`SSet.comma.exists_isLimit`). Hence `A ×_B B_{b/}` has all limits of size `w` when `A` does and
`i` preserves them (`SSet.comma.hasLimitsOfSize`). When `B` is a quasicategory the projection to `A`
is a left fibration, and a limit cone in `A` preserved by `i` also lifts to a limit cone with any
prescribed apex over its apex (`SSet.comma.exists_isLimit_of_π_app_eq`).

A family of cones in the comma simplicial set is a family of cones in `A` together with a family of
cones over cones in `B`, which by associativity of the join is again a family of cones in `B`, now
indexed by a larger simplicial set. So both extension problems are solved by the lifting property
of limit cones in `A` and in `B`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.13.8 and Lemma 5.4.5.5.
-/

public section

universe w u

open CategoryTheory MorphismProperty Simplicial

namespace SSet

variable {A B K : SSet.{u}}

/-- Families of cones over a limit cone `v : Δ[0] ⋆ K ⟶ A` over `p` extend along a monomorphism
with prescribed restriction to cones over `p`. -/
private lemma slice.IsLimit.exists_lift {p : K ⟶ A} {c : (slice p) _⦋0⦌} (hc : IsLimit p c)
    {v : join Δ[0] K ⟶ A} (hv : (objEquiv c).val = v) (hp : join.inr _ _ ≫ v ≫ 𝟙 A = p)
    {M N : SSet.{u}} (j : M ⟶ N) [Mono j] (F : M ⟶ slice v) (G : N ⟶ slice p)
    (h : F ≫ slice.map (join.inr _ _) (𝟙 A) hp = j ≫ G) :
    ∃ e : N ⟶ slice v, j ≫ e = F ∧ e ≫ slice.map (join.inr _ _) (𝟙 A) hp = G := by
  subst hv
  have := (isLimit_iff_rlp_map_inr c).1 hc j (monomorphisms.infer_property j)
  have sq : CommSq F j (slice.map (join.inr _ _) (𝟙 A) hp) G := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A limit cone `v : Δ[0] ⋆ K ⟶ A` over `p` solves extension problems for families of cones: a
family `f` of cones over `v` indexed by `M` extends to `N ⊇ M` with prescribed restriction `g` to
cones over `p`. -/
private lemma slice.IsLimit.exists_extension {p : K ⟶ A} {c : (slice p) _⦋0⦌} (hc : IsLimit p c)
    {v : join Δ[0] K ⟶ A} (hv : (objEquiv c).val = v) {M N : SSet.{u}} (j : M ⟶ N) [Mono j]
    (f : join M (join Δ[0] K) ⟶ A) (hf : join.inr _ _ ≫ f = v)
    (g : join N K ⟶ A) (hg : join.inr _ _ ≫ g = p)
    (h : join.map (𝟙 M) (join.inr _ _) ≫ f = join.map j (𝟙 K) ≫ g) :
    ∃ e : join N (join Δ[0] K) ⟶ A, join.map j (𝟙 _) ≫ e = f ∧
      join.map (𝟙 N) (join.inr _ _) ≫ e = g := by
  have hp : join.inr _ _ ≫ v ≫ 𝟙 A = p := by
    rw [Category.comp_id, ← hv, (objEquiv c).property]
  obtain ⟨e, he, he'⟩ := hc.exists_lift hv hp j (homEquiv.symm ⟨f, hf⟩)
    (homEquiv.symm ⟨g, hg⟩) (hom_ext (by
      rw [homEquiv_comp_map_coe, homEquiv_comp_coe, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, Category.comp_id, h]))
  refine ⟨(homEquiv e).val, ?_, ?_⟩
  · rw [← homEquiv_comp_coe, he, Equiv.apply_symm_apply]
  · rw [← Category.comp_id (homEquiv e).val, ← homEquiv_comp_map_coe _ _ _ hp, he',
      Equiv.apply_symm_apply]

/-- A cone with the extension property for families of cones indexed by the inclusions
`∂Δ[n] ⟶ Δ[n]` is a limit cone. -/
private lemma slice.isLimit_of_exists_extension {p : K ⟶ A} (c : (slice p) _⦋0⦌)
    (h : ∀ (n : ℕ) (f : join ∂Δ[n] (join Δ[0] K) ⟶ A), join.inr _ _ ≫ f = (objEquiv c).val →
      ∀ g : join Δ[n] K ⟶ A, join.inr _ _ ≫ g = p →
        join.map (𝟙 _) (join.inr _ _) ≫ f = join.map ∂Δ[n].ι (𝟙 K) ≫ g →
        ∃ e : join Δ[n] (join Δ[0] K) ⟶ A, join.map ∂Δ[n].ι (𝟙 _) ≫ e = f ∧
          join.map (𝟙 _) (join.inr _ _) ≫ e = g) : IsLimit p c := by
  rw [isLimit_iff_rlp_map_inr, SSet.rlp_monomorphisms]
  refine fun _ _ _ ⟨n⟩ ↦ ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := h n (homEquiv a).val (homEquiv a).property (homEquiv b).val
    (homEquiv b).property (by
      have := congrArg (fun F ↦ (homEquiv F).val) sq.w
      rwa [homEquiv_comp_map_coe, homEquiv_comp_coe, Category.comp_id] at this)
  have hv : join.inr _ _ ≫ e = (objEquiv c).val := by
    rw [← (homEquiv a).property, ← he, join.inr_map_assoc, Category.id_comp]
  refine ⟨⟨⟨homEquiv.symm ⟨e, hv⟩, ?_, ?_⟩⟩⟩
  · apply homEquiv.injective
    apply Subtype.ext
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, he]
  · apply homEquiv.injective
    apply Subtype.ext
    rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply]
    simpa using he'

namespace comma

variable {i : A ⟶ B} {b : B _⦋0⦌}

open slice in
/-- **A cone in a comma simplicial set whose images in `A` and `B` are limit cones is a limit
cone.** -/
theorem isLimit_of_isLimit_map {p : K ⟶ comma i b} (c : (slice p) _⦋0⦌)
    (hA : IsLimit (p ≫ π i b) ((slice.map (𝟙 K) (π i b) (Category.id_comp _)).app _ c))
    (hB : IsLimit (p ≫ π i b ≫ i)
      ((slice.map (𝟙 K) (π i b ≫ i) (Category.id_comp _)).app _ c)) : IsLimit p c := by
  refine isLimit_of_exists_extension c fun n f hf g hg h ↦ ?_
  let v := (objEquiv c).val
  obtain ⟨α, hα, hα'⟩ := hA.exists_extension (v := v ≫ π i b)
    (by rw [objEquiv_map_app_coe, join.map_id, Category.id_comp]) ∂Δ[n].ι
    (f ≫ π i b) (by rw [reassoc_of% hf]) (g ≫ π i b) (by rw [reassoc_of% hg])
    (by rw [reassoc_of% h])
  have hαv : join.inr _ _ ≫ α = v ≫ π i b := by
    rw [← reassoc_of% hf, ← hα, join.inr_map_assoc, Category.id_comp]
  -- The families of cones over cones in `B`, reassociated.
  let w := v ≫ π i b ≫ i
  let α' : Δ[n] ⟶ slice w := homEquiv.symm ⟨α ≫ i, by rw [reassoc_of% hαv]⟩
  let F : join Δ[0] ∂Δ[n] ⟶ slice w := homEquiv.symm
    ⟨(join.associator _ _ _).hom ≫ join.map (𝟙 _) f ≫ coneMap i b, by
      rw [join.inr_associator_hom_assoc, join.inr_map_assoc, inr_coneMap, reassoc_of% hf]⟩
  let G : join Δ[0] Δ[n] ⟶ slice (p ≫ π i b ≫ i) := homEquiv.symm
    ⟨(join.associator _ _ _).hom ≫ join.map (𝟙 _) g ≫ coneMap i b, by
      rw [join.inr_associator_hom_assoc, join.inr_map_assoc, inr_coneMap, reassoc_of% hg]⟩
  have hw : join.inr _ _ ≫ w ≫ 𝟙 B = p ≫ π i b ≫ i := by
    rw [Category.comp_id, reassoc_of% (objEquiv c).property]
  have hinr {L : SSet.{u}} : IsIso (join.inr (∂Δ[0] : SSet.{u}) L) :=
    join.isIso_inr not_nonempty_boundary_zero
  have hF : join.inr _ _ ≫ F = ∂Δ[n].ι ≫ α' := by
    apply slice.hom_ext
    rw [homEquiv_comp_coe, homEquiv_comp_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      reassoc_of% hα, ← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc, join.inr_map_assoc,
      inr_coneMap]
  have hG : join.inr _ _ ≫ G = α' ≫ slice.map (join.inr _ _) (𝟙 B) hw := by
    apply slice.hom_ext
    rw [homEquiv_comp_coe, homEquiv_comp_map_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.comp_id, reassoc_of% hα', ← join.inr_associator_inv_assoc, Iso.inv_hom_id_assoc,
      join.inr_map_assoc, inr_coneMap]
  -- Glue `F` with the image of `α` on `∂Δ[0] ⋆ Δ[n] ≅ Δ[n]`.
  let sq := Subcomplex.unionJoin.isPushout (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[n]
  let U := Subcomplex.unionJoin (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) ∂Δ[n]
  let D : (U : SSet.{u}) ⟶ slice w := sq.desc (inv (join.inr _ _) ≫ α') F (by
    rw [← cancel_epi (join.inr _ _), join.inr_map_assoc, IsIso.hom_inv_id_assoc,
      join.inr_map_assoc, Category.id_comp, hF])
  obtain ⟨e, he, he'⟩ := hB.exists_lift (v := w)
    (by rw [objEquiv_map_app_coe, join.map_id, Category.id_comp]) hw U.ι D G (by
      apply sq.hom_ext
      · rw [sq.inl_desc_assoc, Subcomplex.unionJoin.ι₁_ι_assoc, ← cancel_epi (join.inr _ _),
          Category.assoc, IsIso.hom_inv_id_assoc, join.inr_map_assoc, Category.id_comp, hG]
      · rw [sq.inr_desc_assoc, Subcomplex.unionJoin.ι₂_ι_assoc]
        apply slice.hom_ext
        rw [homEquiv_comp_map_coe, homEquiv_comp_coe, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, Category.comp_id, ← join.map_id, join.map_associator_hom_assoc,
          join.map_associator_hom_assoc, ← join.map_comp_assoc, ← join.map_comp_assoc, h])
  have he₁ : join.inr _ _ ≫ e = α' := by
    have : join.inr Δ[0] Δ[n] = join.inr ∂Δ[0] Δ[n] ≫ Subcomplex.unionJoin.ι₁ _ _ ≫ U.ι := by
      rw [Subcomplex.unionJoin.ι₁_ι, join.inr_map, Category.id_comp]
    rw [this, Category.assoc, Category.assoc, he, sq.inl_desc, IsIso.hom_inv_id_assoc]
  have he₂ : join.map (𝟙 _) ∂Δ[n].ι ≫ e = F := by
    rw [← Subcomplex.unionJoin.ι₂_ι, Category.assoc, he, sq.inr_desc]
  let β := (join.associator _ _ _).inv ≫ (homEquiv e).val
  have hβF : join.map (𝟙 _) (join.map ∂Δ[n].ι (𝟙 _)) ≫ β = join.map (𝟙 _) f ≫ coneMap i b := by
    have := congrArg (fun F ↦ (homEquiv F).val) he₂
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply] at this
    rw [join.map_associator_inv_assoc, this, Iso.inv_hom_id_assoc]
  have hβG : join.map (𝟙 _) (join.map (𝟙 _) (join.inr _ _)) ≫ β =
      join.map (𝟙 _) g ≫ coneMap i b := by
    have := congrArg (fun F ↦ (homEquiv F).val) he'
    rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id] at this
    rw [join.map_associator_inv_assoc, join.map_id, this, Iso.inv_hom_id_assoc]
  have hβ₀ : join.inl _ _ ≫ β = const b := by
    have := congrArg (join.inl _ _ ≫ ·) hβF
    simpa only [join.inl_map_assoc, Category.id_comp, inl_coneMap] using this
  have hβ₁ : join.inr _ _ ≫ β = α ≫ i := by
    have := congrArg (fun F ↦ (homEquiv F).val) he₁
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply] at this
    rw [join.inr_associator_inv_assoc, this]
  refine ⟨comma.lift α β hβ₀ hβ₁, comma.hom_ext ?_ ?_, comma.hom_ext ?_ ?_⟩
  · rw [Category.assoc, lift_π, hα]
  · rw [← Category.id_comp (𝟙 Δ[0]), join.map_comp_assoc, map_lift_coneMap, hβF]
    simp
  · rw [Category.assoc, lift_π, hα']
  · rw [← Category.id_comp (𝟙 Δ[0]), join.map_comp_assoc, map_lift_coneMap, hβG]
    simp

open slice in
/-- **Lifting limit cones to a comma simplicial set.** A limit cone in `A` over the image of a
diagram of `A ×_B B_{b/}` whose image in `B` is a limit cone is the image of a limit cone. -/
theorem exists_isLimit (p : K ⟶ comma i b) (c : (slice (p ≫ π i b)) _⦋0⦌)
    (hA : IsLimit (p ≫ π i b) c)
    (hB : IsLimit (p ≫ π i b ≫ i)
      ((slice.map (𝟙 K) i (by rw [Category.id_comp, Category.assoc])).app _ c)) :
    ∃ c' : (slice p) _⦋0⦌, IsLimit p c' ∧
      (slice.map (𝟙 K) (π i b) (Category.id_comp _)).app _ c' = c := by
  let v := (objEquiv c).val
  have hv : join.inr _ _ ≫ v = p ≫ π i b := (objEquiv c).property
  have hinr {L : SSet.{u}} : IsIso (join.inr (∂Δ[0] : SSet.{u}) L) :=
    join.isIso_inr not_nonempty_boundary_zero
  -- Extend the cone with apex `b` over `p` to a cone over the limit cone.
  obtain ⟨β, hβ, hβ'⟩ := hB.exists_extension (v := v ≫ i)
    (by rw [objEquiv_map_app_coe, join.map_id, Category.id_comp]) (∂Δ[0] : Δ[0].Subcomplex).ι
    (inv (join.inr _ _) ≫ v ≫ i) (IsIso.hom_inv_id_assoc _ _) (join.map (𝟙 _) p ≫ coneMap i b)
    (by rw [join.inr_map_assoc, inr_coneMap]) (by
      rw [← cancel_epi (join.inr _ _), join.inr_map_assoc, IsIso.hom_inv_id_assoc,
        join.inr_map_assoc, Category.id_comp, join.inr_map_assoc, inr_coneMap, reassoc_of% hv])
  have hβ₀ : join.inl _ _ ≫ β = const b := by
    have := congrArg (join.inl _ _ ≫ ·) hβ'
    simpa only [join.inl_map_assoc, Category.id_comp, inl_coneMap] using this
  have hβ₁ : join.inr _ _ ≫ β = v ≫ i := by
    have := congrArg (join.inr _ _ ≫ ·) hβ
    simpa only [join.inr_map_assoc, Category.id_comp, IsIso.hom_inv_id_assoc] using this
  let c' : (slice p) _⦋0⦌ := objEquiv.symm ⟨comma.lift v β hβ₀ hβ₁, by
    apply comma.hom_ext
    · rw [Category.assoc, lift_π, hv]
    · rw [← Category.id_comp (𝟙 Δ[0]), join.map_comp_assoc, map_lift_coneMap, hβ']
      simp⟩
  have hc' : (slice.map (𝟙 K) (π i b) (Category.id_comp _)).app _ c' = c := by
    apply objEquiv.injective
    apply Subtype.ext
    rw [objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp, lift_π]
  refine ⟨c', isLimit_of_isLimit_map c' (hc' ▸ hA) ?_, hc'⟩
  refine (isLimit_iff_of_val_eq ?_).1 hB
  rw [← hc', objEquiv_map_app_coe, objEquiv_map_app_coe, objEquiv_map_app_coe]
  simp

open slice in
/-- **Lifting limit cones with prescribed apex.** Let `B` be a quasicategory and let `c` be a limit
cone in `A` whose image in `B` is a limit cone. Every vertex of `A ×_B B_{b/}` over the apex of `c`
is the apex of a limit cone over a lift of the diagram. -/
theorem exists_isLimit_of_π_app_eq [B.Quasicategory] {q : K ⟶ A} {r : K ⟶ B} (h : 𝟙 K ≫ q ≫ i = r)
    {c : (slice q) _⦋0⦌} (hA : IsLimit q c) (hB : IsLimit r ((slice.map (𝟙 K) i h).app _ c))
    (x : (comma i b) _⦋0⦌) (hx : (π i b).app _ x = (slice.π q).app _ c) :
    ∃ (p : K ⟶ comma i b) (c' : (slice p) _⦋0⦌), p ≫ π i b = q ∧ IsLimit p c' ∧
      (slice.π p).app _ c' = x := by
  have := (join.leftAnodyneExtensions_inl K).hasLiftingProperty (π i b)
  have sq : CommSq (const x) (join.inl Δ[0] K) (π i b) (objEquiv c).val := ⟨by
    apply yonedaEquiv.injective
    rw [const_comp, hx, yonedaEquiv_const, slice.π_app]⟩
  let c' : (slice (join.inr _ _ ≫ sq.lift)) _⦋0⦌ := objEquiv.symm ⟨sq.lift, rfl⟩
  refine ⟨_, c', by rw [Category.assoc, sq.fac_right, (objEquiv c).property],
    isLimit_of_isLimit_map c' ?_ ?_, ?_⟩
  · refine (isLimit_iff_of_val_eq ?_).1 hA
    rw [objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp, sq.fac_right]
  · refine (isLimit_iff_of_val_eq ?_).1 hB
    rw [objEquiv_map_app_coe, objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id,
      Category.id_comp, Category.id_comp, sq.fac_right_assoc]
  · rw [slice.π_app, Equiv.apply_symm_apply, sq.fac_left, yonedaEquiv_const]

/-- The comma simplicial set `A ×_B B_{b/}` has all limits of size `w` if `A` does and `i` preserves
them. -/
theorem hasLimitsOfSize {A B : SSet.{max w u}} (i : A ⟶ B) (b : B _⦋0⦌) [HasLimitsOfSize.{w, u} A]
    [PreservesLimitsOfSize.{w, u} i] : HasLimitsOfSize.{w, u} (comma i b) where
  exists_isLimit _ p := by
    obtain ⟨c, hc⟩ := HasLimitsOfSize.exists_isLimit (p ≫ π i b)
    obtain ⟨c', hc', -⟩ := exists_isLimit p c hc (PreservesLimitsOfSize.isLimit_map _ hc)
    exact ⟨c', hc'⟩

end comma

end SSet
