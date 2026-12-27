/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice

/-!
# Colimit cocones along categorical fibrations

Let `p : X ⟶ S` be a map of quasicategories. We prove two lifting statements for colimit cocones
that `p` preserves.

* If `p` is an inner fibration and `φ : K ⋆ Δ[0] ⟶ X` is a colimit cocone whose image in `S` is a
  colimit cocone, then `φ` is a relative colimit: cocones under `φ` extend cocones under its
  base, with given image in `S` (`SSet.IsColimitCocone.hasLift`).
* If `p` is a categorical fibration and the diagram `f : K ⟶ X` has a colimit cocone that `p`
  preserves, then every colimit cocone of `f ≫ p` lifts to a colimit cocone of `f`
  (`SSet.exists_isColimitCocone_lift`).

We say that a map `φ : K ⋆ Δ[0] ⟶ X` is a colimit cocone (`SSet.IsColimitCocone`) if it is one of
its restriction to `K`.

## References

* J. Lurie, *Higher Topos Theory*, §§4.3.1 and 5.3.6.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet

variable {K X S : SSet.{u}}

/-- A map `φ : K ⋆ Δ[0] ⟶ X` is a *colimit cocone* if it is a colimit cocone of its restriction to
`K`. -/
@[expose] def IsColimitCocone (φ : join K Δ[0] ⟶ X) : Prop :=
  coslice.IsColimit (join.inl K Δ[0] ≫ φ) (coslice.objEquiv.symm ⟨φ, rfl⟩)

/-- The cocones of a diagram that are colimit cocones. -/
lemma isColimitCocone_iff {f : K ⟶ X} (c : (coslice f) _⦋0⦌) :
    IsColimitCocone (coslice.objEquiv c).val ↔ coslice.IsColimit f c :=
  coslice.isColimit_iff_of_val_eq (by rw [Equiv.apply_symm_apply])

lemma isColimitCocone_iff_of_eq {f : K ⟶ X} {φ : join K Δ[0] ⟶ X} (h : join.inl K Δ[0] ≫ φ = f) :
    IsColimitCocone φ ↔ coslice.IsColimit f (coslice.objEquiv.symm ⟨φ, h⟩) := by
  subst h
  rfl

/-- A cocone is a colimit cocone if and only if restriction of cocones along its base is a trivial
fibration. -/
lemma isColimitCocone_iff_rlp (φ : join K Δ[0] ⟶ X) :
    IsColimitCocone φ ↔ (monomorphisms SSet.{u}).rlp (coslice.map (p := φ)
      (q := join.inl K Δ[0] ≫ φ) (join.inl K Δ[0]) (𝟙 X) (by simp)) := by
  rw [IsColimitCocone, coslice.isColimit_iff_rlp_map_inl]
  exact coslice.rlp_map_iff_of_eq _ _ (congrArg Subtype.val (Equiv.apply_symm_apply _ _)) _ _

variable {p : X ⟶ S}

/-- The relative restriction of cocones along the base of a colimit cocone that `p` preserves is a
trivial fibration. -/
theorem IsColimitCocone.rlp_restrictionMap [InnerFibration p] {φ : join K Δ[0] ⟶ X}
    (hφ : IsColimitCocone φ) (hφp : IsColimitCocone (φ ≫ p)) :
    (monomorphisms SSet.{u}).rlp (coslice.restrictionMap (join.inl K Δ[0]) p φ) := by
  rw [isColimitCocone_iff_rlp] at hφ hφp
  refine LeftFibration.rlp_monomorphisms_of_comp _ (pullback.fst _ _) ?_ ?_
  · rwa [coslice.restrictionMap_fst]
  · exact (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback _ _).flip hφp

/-- **Colimit cocones are relative colimits along inner fibrations that preserve them.** Let `P` be
the pushout-join of `K ⟶ K ⋆ Δ[0]` and `j : A ⟶ B`. A lifting problem of `P ⟶ (K ⋆ Δ[0]) ⋆ B`
against an inner fibration `p` has a solution if it restricts to a colimit cocone that `p`
preserves. -/
theorem IsColimitCocone.hasLift [InnerFibration p] {A B P : SSet.{u}} {j : A ⟶ B} [Mono j]
    {f : join (join K Δ[0]) A ⟶ P} {g : join K B ⟶ P}
    (h : IsPushout (join.map (join.inl K Δ[0]) (𝟙 A)) (join.map (𝟙 K) j) f g)
    {u : P ⟶ join (join K Δ[0]) B} (hf : f ≫ u = join.map (𝟙 _) j)
    (hg : g ≫ u = join.map (join.inl K Δ[0]) (𝟙 B)) {t : P ⟶ X} {b : join (join K Δ[0]) B ⟶ S}
    (sq : CommSq t u p b) (hφ : IsColimitCocone (join.inl _ _ ≫ f ≫ t))
    (hφp : IsColimitCocone (join.inl _ _ ≫ b)) : sq.HasLift := by
  let φ := join.inl _ _ ≫ f ≫ t
  have hβ : join.inl K B ≫ g ≫ t = join.inl K Δ[0] ≫ φ :=
    calc join.inl K B ≫ g ≫ t = join.inl K A ≫ join.map (𝟙 K) j ≫ g ≫ t := by
          rw [join.inl_map_assoc, Category.id_comp]
      _ = join.inl K Δ[0] ≫ φ := by rw [← h.w_assoc, join.inl_map_assoc]
  have hγ : join.inl _ _ ≫ b = φ ≫ p := by
    rw [Category.assoc, Category.assoc, sq.w, reassoc_of% hf, join.inl_map_assoc,
      Category.id_comp]
  have H := hφ.rlp_restrictionMap (hγ ▸ hφp) j (monomorphisms.infer_property j)
  have sq' : CommSq (coslice.homEquiv.symm ⟨f ≫ t, rfl⟩) j
      (coslice.restrictionMap (join.inl K Δ[0]) p φ)
      (pullback.lift (coslice.homEquiv.symm ⟨g ≫ t, hβ⟩) (coslice.homEquiv.symm ⟨b, hγ⟩)
        (coslice.hom_ext (by simp [sq.w, reassoc_of% hg]))) :=
    ⟨pullback.hom_ext (coslice.hom_ext (by simp [h.w_assoc]))
      (coslice.hom_ext (by simp [sq.w, reassoc_of% hf]))⟩
  have hl₁ := congrArg (fun F ↦ (coslice.homEquiv F).val) sq'.fac_left
  have hl₂ := congrArg (fun F ↦ (coslice.homEquiv F).val) (sq'.fac_right =≫ pullback.fst _ _)
  have hl₃ := congrArg (fun F ↦ (coslice.homEquiv F).val) (sq'.fac_right =≫ pullback.snd _ _)
  simp only [Category.assoc, coslice.restrictionMap_fst, coslice.restrictionMap_snd,
    coslice.homEquiv_comp_map_coe, pullback.lift_fst, pullback.lift_snd,
    Equiv.apply_symm_apply, join.map_id, Category.id_comp, Category.comp_id] at hl₂ hl₃
  simp only [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply] at hl₁
  exact ⟨⟨⟨(coslice.homEquiv sq'.lift).val, h.hom_ext (by rw [reassoc_of% hf, hl₁])
    (by rw [reassoc_of% hg, hl₂]), hl₃⟩⟩⟩

/-- **Colimit cocones by extensions.** A cocone `φ : K ⋆ Δ[0] ⟶ X` is a colimit cocone if every map
from the pushout-join of `K ⟶ K ⋆ Δ[0]` and `∂Δ[n] ⟶ Δ[n]` that restricts to `φ` extends to
`(K ⋆ Δ[0]) ⋆ Δ[n]`. -/
theorem isColimitCocone_of_exists_extension {φ : join K Δ[0] ⟶ X}
    (H : ∀ (n : ℕ) (a : join (join K Δ[0]) ∂Δ[n] ⟶ X) (b : join K Δ[n] ⟶ X),
      join.inl _ _ ≫ a = φ →
      join.map (join.inl K Δ[0]) (𝟙 _) ≫ a = join.map (𝟙 K) ∂Δ[n].ι ≫ b →
      ∃ l : join (join K Δ[0]) Δ[n] ⟶ X, join.map (𝟙 _) ∂Δ[n].ι ≫ l = a ∧
        join.map (join.inl K Δ[0]) (𝟙 _) ≫ l = b) :
    IsColimitCocone φ := by
  rw [isColimitCocone_iff_rlp, rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hw := congrArg (fun F ↦ (coslice.homEquiv F).val) sq.w
  rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Category.comp_id] at hw
  obtain ⟨l, hl₁, hl₂⟩ := H n _ _ (coslice.homEquiv a).property hw
  have hl : join.inl _ _ ≫ l = φ := by
    rw [← (coslice.homEquiv a).property, ← hl₁, join.inl_map_assoc, Category.id_comp]
  exact ⟨⟨coslice.homEquiv.symm ⟨l, hl⟩, coslice.hom_ext (by simp [hl₁]),
    coslice.hom_ext (by simp [hl₂])⟩⟩

/-- **Comparison of a cocone with a colimit cocone.** Let `φ` be a colimit cocone and `φ'` a cocone
of the same diagram. There is an edge between the cone points such that the image of `φ'` under a
map that preserves the colimit cocone `φ` is a colimit cocone if and only if the image of the edge
is an equivalence. -/
theorem IsColimitCocone.exists_isColimitCocone_comp_iff [Quasicategory X] {φ φ' : join K Δ[0] ⟶ X}
    (hφ : IsColimitCocone φ) (h : join.inl K Δ[0] ≫ φ = join.inl K Δ[0] ≫ φ') :
    ∃ s : X _⦋1⦌, ∀ ⦃S : SSet.{u}⦄ [Quasicategory S] (p : X ⟶ S), IsColimitCocone (φ ≫ p) →
      (IsColimitCocone (φ' ≫ p) ↔ (Edge.mk' (p.app _ s)).IsEquivalence) := by
  let f := join.inl K Δ[0] ≫ φ'
  let c : (coslice f) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, h⟩
  let c' : (coslice f) _⦋0⦌ := coslice.objEquiv.symm ⟨φ', rfl⟩
  have hc : coslice.IsColimit f c := (isColimitCocone_iff_of_eq h).1 hφ
  obtain ⟨e⟩ := hc.nonempty_edge c'
  refine ⟨(e.map (coslice.π f)).edge, fun S _ p hφp ↦ ?_⟩
  let P := coslice.map (q := f ≫ p) (𝟙 K) p (Category.id_comp _)
  have key (d : (coslice f) _⦋0⦌) : (coslice.objEquiv (P.app _ d)).val =
      (coslice.objEquiv d).val ≫ p := by
    rw [coslice.objEquiv_map_app_coe]
    simp
  have hPc : coslice.IsColimit (f ≫ p) (P.app _ c) := by
    rw [← isColimitCocone_iff, key, Equiv.apply_symm_apply]
    exact hφp
  have h₁ : IsColimitCocone (φ' ≫ p) ↔ coslice.IsColimit (f ≫ p) (P.app _ c') := by
    rw [← isColimitCocone_iff, key, Equiv.apply_symm_apply]
  refine h₁.trans ((hPc.isColimit_iff_isEquivalence_map_π (e.map P)).trans
    (Edge.isEquivalence_iff_of_edge_eq ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (coslice.map_π (𝟙 K) p
    (Category.id_comp (f ≫ p))) _) e.edge

/-- A map of quasicategories that preserves one colimit cocone of a diagram preserves all of
them. -/
theorem IsColimitCocone.comp_of_comp [Quasicategory X] [Quasicategory S] {φ φ' : join K Δ[0] ⟶ X}
    (hφ : IsColimitCocone φ) (hφ' : IsColimitCocone φ')
    (h : join.inl K Δ[0] ≫ φ = join.inl K Δ[0] ≫ φ') (hφp : IsColimitCocone (φ ≫ p)) :
    IsColimitCocone (φ' ≫ p) := by
  obtain ⟨s, hs⟩ := hφ.exists_isColimitCocone_comp_iff h
  refine (hs p hφp).2 (((hs (𝟙 X) (by rwa [Category.comp_id])).1 ?_).mk'_app p)
  rwa [Category.comp_id]

/-- **Lifting colimit cocones along categorical fibrations.** Let `p` be a categorical fibration of
quasicategories and `f : K ⟶ X` a diagram that has a colimit cocone preserved by `p`. Every colimit
cocone of `f ≫ p` is the image of a colimit cocone of `f`. -/
theorem exists_isColimitCocone_lift [Quasicategory X] [Quasicategory S] [CategoricalFibration p]
    {f : K ⟶ X} {φ : join K Δ[0] ⟶ X}
    (hf : join.inl K Δ[0] ≫ φ = f) (hφ : IsColimitCocone φ) (hφp : IsColimitCocone (φ ≫ p))
    {ψ : join K Δ[0] ⟶ S} (hψ : IsColimitCocone ψ) (h : join.inl K Δ[0] ≫ ψ = f ≫ p) :
    ∃ l : join K Δ[0] ⟶ X, IsColimitCocone l ∧ join.inl K Δ[0] ≫ l = f ∧ l ≫ p = ψ := by
  let P := pullback p (coslice.π (f ≫ p))
  let L : coslice f ⟶ P := pullback.lift (coslice.π f)
    (coslice.map (𝟙 K) p (Category.id_comp _)) (coslice.map_π _ _ _).symm
  have : LeftFibration L := coslice.leftFibration_lift p f
  let c : (coslice f) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, hf⟩
  let d : (coslice (f ≫ p)) _⦋0⦌ := coslice.objEquiv.symm ⟨ψ, h⟩
  let c' := (coslice.map (q := f ≫ p) (𝟙 K) p (Category.id_comp _)).app _ c
  have hc : coslice.IsColimit f c := (isColimitCocone_iff_of_eq hf).1 hφ
  have hc' : coslice.IsColimit (f ≫ p) c' := by
    rw [← isColimitCocone_iff]
    convert hφp using 1
    rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply]
    simp
  have hd : coslice.IsColimit (f ≫ p) d := (isColimitCocone_iff_of_eq h).1 hψ
  obtain ⟨e⟩ := hc'.nonempty_edge d
  have he : (e.map (coslice.π _)).IsEquivalence := (hc'.isColimit_iff_isEquivalence_map_π e).1 hd
  have hx : (coslice.π _).app _ c' = p.app _ ((coslice.π f).app _ c) := by
    rw [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply]
  obtain ⟨x, e', he', hee⟩ := CategoricalFibration.exists_isEquivalence_lift (p := p) _
    ((e.map (coslice.π _)).ofEq hx rfl) ((Edge.isEquivalence_ofEq_iff _ _).2 he)
  -- Lift the edge `(e', e)` of the fibre product to the cocones of `f`.
  have hδ : leftAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 2)) := by
    rw [CosimplicialObject.δ, SimplexCategory.δ_one_eq_const]
    exact leftAnodyneExtensions_zero.{u} 0
  have := hδ.hasLiftingProperty L
  have hw : yonedaEquiv.symm e'.edge ≫ p = yonedaEquiv.symm e.edge ≫ coslice.π _ := by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hee]
    rfl
  have sq : CommSq (yonedaEquiv.symm c) (stdSimplex.{u}.δ (1 : Fin 2)) L
      (pullback.lift (yonedaEquiv.symm e'.edge) (yonedaEquiv.symm e.edge) hw) := by
    refine ⟨pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, e'.src_eq]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  obtain ⟨g, hg⟩ := yonedaEquiv.symm.surjective sq.lift
  have h₁ : (coslice f).δ 1 g = c := yonedaEquiv.symm.injective (by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hg, sq.fac_left])
  have h₂ := sq.fac_right =≫ pullback.fst _ _
  have h₃ := sq.fac_right =≫ pullback.snd _ _
  rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← hg, yonedaEquiv_symm_comp] at h₂
  rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← hg, yonedaEquiv_symm_comp] at h₃
  replace h₂ := yonedaEquiv.symm.injective h₂
  replace h₃ := yonedaEquiv.symm.injective h₃
  let ε : Edge c ((coslice f).δ 0 g) := .mk g h₁ rfl
  refine ⟨(coslice.objEquiv ((coslice f).δ 0 g)).val, ?_, (coslice.objEquiv _).property, ?_⟩
  · rw [isColimitCocone_iff, hc.isColimit_iff_isEquivalence_map_π ε]
    exact (Edge.isEquivalence_iff_of_edge_eq (e := ε.map (coslice.π f)) (e' := e') h₂).2 he'
  · have h₄ : (coslice.map (q := f ≫ p) (𝟙 K) p (Category.id_comp _)).app _
        ((coslice f).δ 0 g) = d := by
      rw [← e.tgt_eq, ← h₃]
      exact (δ_naturality_apply (coslice.map (q := f ≫ p) (𝟙 K) p (Category.id_comp _)) 0 g)
    have := congrArg (fun z ↦ (coslice.objEquiv z).val) h₄
    rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply] at this
    simpa using this

end SSet
