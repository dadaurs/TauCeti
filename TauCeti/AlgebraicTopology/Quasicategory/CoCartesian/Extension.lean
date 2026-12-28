/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Span
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.VerticalPaths
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.ExtendFibration
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Extension
import TauCeti.CategoryTheory.Adhesive.PullbackHom
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Extending coCartesian fibrations along monomorphisms

Let `K ⟶ L` be a monomorphism, `W ⟶ L` a coCartesian fibration, and `X ⟶ K` a coCartesian fibration
with a map `X ⟶ W ×_L K` over `K` which preserves coCartesian edges and is a categorical equivalence
on fibres. Then `X` is the base change to `K` of a coCartesian fibration over `L`
(`SSet.CoCartesianFibration.exists_extension`). This is the analogue for coCartesian fibrations of
the extension of equivalences in the simplicial model of univalent foundations.

The map `X ⟶ W ×_L K` is a section of a trivial fibration `P ⟶ X` followed by a trivial fibration
`P ⟶ W ×_L K`. The second one extends to a trivial fibration `F ⟶ W`. By the first one, `X` is a
deformation retract of `P` over `K`, and the deformation extends to one of `F` over `L`, whose end
is the coCartesian fibration we want.

## References

* C. Kapulkin and P. LeFanu Lumsdaine, *The simplicial model of univalent foundations (after
  Voevodsky)*, Theorem 3.4.1.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Section 5.2.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

namespace CoCartesianFibration

variable {X P K F L W : SSet.{u}}

/-- A subcomplex of a coCartesian fibration which is the end of a vertical deformation, constant on
the subcomplex, is a coCartesian fibration. -/
private lemma of_verticalHomotopy (f : F ⟶ L) [CoCartesianFibration f] (G : F.Subcomplex)
    {H : F ⊗ Δ[1] ⟶ F} (hH : IsVerticalHomotopy f H) (h₀ : ι₀ ≫ H = 𝟙 F) (ρ : F ⟶ G)
    (hρ : ι₁ ≫ H = ρ ≫ G.ι) (hG : G.ι ≫ ρ = 𝟙 _) : CoCartesianFibration (G.ι ≫ f) := by
  have hρf : ρ ≫ G.ι ≫ f = f := by
    rw [← reassoc_of% hρ, hH.ι₁_comp, reassoc_of% h₀]
  have hc {x y : (G : SSet.{u}) _⦋0⦌} (e : Edge x y) (he : (e.map G.ι).IsCoCartesian f) :
      e.IsCoCartesian (G.ι ≫ f) := by
    refine Edge.isCoCartesian_of_hornFilling_zero _ _ fun n σ₀ τ hσ₀ hτ ↦ ?_
    obtain ⟨σ, hσ, hστ⟩ := he.exists_lift_horn_zero (σ₀ ≫ G.ι)
      (by rw [NatTrans.comp_app_apply, hσ₀, Edge.map_edge]) τ (by rw [Category.assoc, hτ])
    exact ⟨σ ≫ ρ, by rw [reassoc_of% hσ, hG, Category.comp_id], by rw [Category.assoc, hρf, hστ]⟩
  have : InnerFibration (G.ι ≫ f) := ⟨innerFibrations.of_retract (Y := L) (g := f)
    { i := Arrow.homMk G.ι (𝟙 L) (by simp)
      r := Arrow.homMk ρ (𝟙 L) (by simpa using hρf)
      retract := by ext1 <;> simp [hG] } (mem_innerFibrations f)⟩
  refine { exists_isCoCartesian_lift := fun {x t} e ↦ ?_ }
  obtain ⟨y, e', he', hee'⟩ := exists_isCoCartesian_lift (p := f) (x := x.val) e
  have hx : ρ.app _ x.val = x := congr($(hG).app _ x)
  have he₁ : (e'.map (ι₁ ≫ H)).IsCoCartesian f :=
    hH.isCoCartesian_map e' (he'.of_edge_eq (by rw [h₀]; rfl))
  refine ⟨ρ.app _ y, Edge.mk (e'.map ρ).edge ((e'.map ρ).src_eq.trans hx) (e'.map ρ).tgt_eq,
      hc _ (he₁.of_edge_eq ?_), ?_⟩
  · rw [hρ]
    rfl
  · exact congr($(hρf).app _ e'.edge).trans hee'

/-- Let `r : P ⟶ X` be a trivial fibration over `K`, with section `s`, and let `P` be the
base change along a monomorphism `k : K ⟶ L` of a coCartesian fibration over `L`. Then so is `X`. -/
theorem exists_extension_of_retract {f : F ⟶ L} [CoCartesianFibration f] {e : P ⟶ F} {p : P ⟶ K}
    {k : K ⟶ L} [Mono k] (sq : IsPullback e p f k) {r : P ⟶ X} {s : X ⟶ P} {q : X ⟶ K}
    [CoCartesianFibration q] (hr : (monomorphisms SSet.{u}).rlp r) (hs : s ≫ r = 𝟙 X)
    (hq : r ≫ q = p) :
    ∃ (G : F.Subcomplex) (x : X ⟶ G), CoCartesianFibration (G.ι ≫ f) ∧ x ≫ G.ι = s ≫ e ∧
      IsPullback x q (G.ι ≫ f) k := by
  have : Mono s := mono_of_mono_fac hs
  have : Mono e := sq.mono_fst_of_mono
  -- The deformation of `P` onto `X`.
  obtain ⟨H₀, h₀r, hs₀⟩ := exists_homotopy_rel_of_rlp_pullbackObjObjπ
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom s r)
    (Functor.PullbackObjObj.rlp_monomorphisms _ hr) (𝟙 P) (r ≫ s)
    (by rw [Category.comp_id, reassoc_of% hs]) (by rw [Category.assoc, hs, Category.id_comp,
      Category.comp_id])
  rw [Category.id_comp] at h₀r
  rw [Category.comp_id] at hs₀
  have hrc := (leftFibration_iff_coCartesianFibration_and_forall_isCoCartesian r).1
    (have := (rlp_monomorphisms_iff.1 hr).1; inferInstance)
  have hv : IsVerticalHomotopy p H₀.h := by
    refine ⟨by rw [H₀.h₀_assoc, Category.id_comp, ← hq, reassoc_of% h₀r], fun z ↦ ?_⟩
    rw [← hq]
    refine (hrc.2 _).comp ((Edge.isCoCartesian_id (p := q) (r.app _ z)).of_edge_eq ?_)
    rw [Edge.map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, Category.assoc, h₀r, lift_fst_assoc,
      const_comp]
    refine (const_app_one (W := Δ[1]) _ (yonedaEquiv (𝟙 Δ[1]))).symm.trans ?_
    rw [← yonedaEquiv_comp, Category.id_comp]
  let D := Subcomplex.range e
  let E := Subcomplex.range (s ≫ e)
  have hED : E ≤ D := by
    rintro n _ ⟨x, rfl⟩
    exact ⟨s.app n x, rfl⟩
  let G := Subcomplex.relativeCore D E
  have hDG : D ⊓ G = E := by rw [inf_comm]; exact Subcomplex.relativeCore_inf_eq hED
  -- Glue the deformation with the constant homotopy of `G`, and extend to `F`.
  let H₁ : (D : SSet.{u}) ⊗ Δ[1] ⟶ F := inv (Subcomplex.toRange e) ▷ _ ≫ H₀.h ≫ e
  have hH₁ : ι₀ ≫ H₁ = D.ι := by
    rw [ι₀_comp_assoc, H₀.h₀_assoc, Category.id_comp, IsIso.inv_comp_eq]
    exact (Subcomplex.toRange_ι e).symm
  have po₀ := Subcomplex.BicartSq.isPushout (A₁ := D ⊓ G) (A₂ := D) (A₃ := G) (A₄ := D ⊔ G)
    ⟨rfl, rfl⟩
  have po : IsPushout (Subcomplex.homOfLE (inf_le_left : D ⊓ G ≤ D) ▷ Δ[1])
      (Subcomplex.homOfLE (inf_le_right : D ⊓ G ≤ G) ▷ Δ[1])
      (Subcomplex.homOfLE (le_sup_left : D ≤ D ⊔ G) ▷ Δ[1])
      (Subcomplex.homOfLE (le_sup_right : G ≤ D ⊔ G) ▷ Δ[1]) := po₀.map (tensorRight Δ[1])
  have h₁ : inv (Subcomplex.toRange (s ≫ e)) ≫ s ≫ e = E.ι := by
    rw [IsIso.inv_comp_eq]
    exact (Subcomplex.toRange_ι _).symm
  let H₂ : ((D ⊔ G : F.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ F := po.desc H₁ (fst _ _ ≫ G.ι) (by
    have e₁ : Subcomplex.homOfLE (inf_le_left : D ⊓ G ≤ D) =
        Subcomplex.homOfLE hDG.le ≫ inv (Subcomplex.toRange (s ≫ e)) ≫ s ≫
          Subcomplex.toRange e := by
      rw [← cancel_mono D.ι]
      simp only [Category.assoc, Subcomplex.homOfLE_ι, D, Subcomplex.toRange_ι]
      exact (congrArg (Subcomplex.homOfLE hDG.le ≫ ·) h₁).symm
    rw [e₁]
    simp only [comp_whiskerRight, Category.assoc, H₁]
    rw [← comp_whiskerRight_assoc (Subcomplex.toRange e), IsIso.hom_inv_id, id_whiskerRight,
      Category.id_comp, reassoc_of% hs₀, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
      whiskerRight_fst_assoc]
    congr 1
    rw [h₁]
    rfl)
  have hH₂D : Subcomplex.homOfLE le_sup_left ▷ Δ[1] ≫ H₂ = H₁ := po.inl_desc _ _ _
  have hH₂G : Subcomplex.homOfLE le_sup_right ▷ Δ[1] ≫ H₂ = fst _ _ ≫ G.ι := po.inr_desc _ _ _
  have hv₁ (z : (D : SSet.{u}) _⦋0⦌) :
      (Edge.mk' (yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ H₁))).IsCoCartesian f := by
    refine ((Edge.isCoCartesian_map_iff_of_isPullback sq _).2
      (hv.isCoCartesian ((inv (Subcomplex.toRange e)).app _ z))).of_edge_eq ?_
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← yonedaEquiv_comp, lift_whiskerRight_assoc,
      const_comp, Category.assoc]
  obtain ⟨H, hH, hH₀, hHf, hHc⟩ := exists_lift_homotopy_extension f (D ⊔ G).ι (𝟙 F) (fst _ _ ≫ f)
    (by rw [reassoc_of% ι₀_fst, Category.id_comp]) H₂ (po₀.hom_ext
      (by rw [← ι₀_comp_assoc, hH₂D, hH₁]; simp) (by rw [← ι₀_comp_assoc, hH₂G]; simp))
    (po.hom_ext
      (by
        rw [reassoc_of% hH₂D, ← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι,
          whiskerRight_fst_assoc]
        simp only [H₁, Category.assoc]
        rw [sq.w, ← hq, Category.assoc, reassoc_of% h₀r, reassoc_of% hq, ← sq.w,
          whiskerRight_fst_assoc]
        congr 1
        rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι_assoc])
      (by
        rw [reassoc_of% hH₂G, ← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι,
          whiskerRight_fst_assoc]))
    (by
      rintro ⟨z, hz | hz⟩
      · refine (hv₁ ⟨z, hz⟩).of_edge_eq ?_
        rw [Edge.mk'_edge, Edge.mk'_edge, ← hH₂D, lift_whiskerRight_assoc, const_comp]
        rfl
      · refine ((IsVerticalHomotopy.const (p := f) G.ι).isCoCartesian ⟨z, hz⟩).of_edge_eq ?_
        rw [Edge.mk'_edge, Edge.mk'_edge, ← hH₂G, lift_whiskerRight_assoc, const_comp]
        rfl)
  have hHv : IsVerticalHomotopy f H := ⟨by rw [hHf, reassoc_of% ι₀_fst], hHc⟩
  have hHD : D.ι ▷ Δ[1] ≫ H = H₁ := by
    rw [← hH₂D, ← hH, ← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι]
  have hHG : G.ι ▷ Δ[1] ≫ H = fst _ _ ≫ G.ι := by
    rw [← hH₂G, ← hH, ← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι]
  -- The end of the deformation takes values in `G`.
  have heρ : e ≫ ι₁ ≫ H = r ≫ s ≫ e := by
    have : e = Subcomplex.toRange e ≫ D.ι := (Subcomplex.toRange_ι e).symm
    conv_lhs => rw [this]
    rw [Category.assoc, ← ι₁_comp_assoc, hHD, ι₁_comp_assoc, H₀.h₁_assoc, IsIso.hom_inv_id_assoc,
      Category.assoc]
  have hρf : (ι₁ ≫ H) ≫ f = f := by rw [Category.assoc, hHf, reassoc_of% ι₁_fst]
  have hDk (n) (y : F.obj n) : y ∈ D.obj n ↔ f.app n y ∈ (Subcomplex.range k).obj n := by
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨p.app n z, congr($(sq.w.symm).app n z)⟩
    · rintro ⟨a, ha⟩
      obtain ⟨z, hz, -⟩ := ((Limits.Types.isPullback_iff _ _ _ _).1
        (sq.map ((CategoryTheory.evaluation _ _).obj n))).2.2 y a ha.symm
      exact ⟨z, hz⟩
  have hρ : Subcomplex.range (ι₁ ≫ H) ≤ G := by
    rintro n _ ⟨y, rfl⟩
    refine (Subcomplex.mem_relativeCore_iff _ _ _).2 fun m g hg ↦ ?_
    rw [← NatTrans.naturality_apply] at hg ⊢
    have h₁ : F.map g y ∈ D.obj m := by
      rw [hDk] at hg ⊢
      have : f.app m ((ι₁ ≫ H).app m (F.map g y)) = f.app m (F.map g y) :=
        congr($(hρf).app m _)
      rwa [this] at hg
    obtain ⟨z, hz⟩ := h₁
    rw [← hz]
    exact ⟨r.app m z, congr($(heρ.symm).app m z)⟩
  have hGc := of_verticalHomotopy f G hHv hH₀ (Subcomplex.lift _ hρ)
    (Subcomplex.lift_ι _ _).symm (by
      rw [← cancel_mono G.ι, Category.assoc, Subcomplex.lift_ι, ← ι₁_comp_assoc, hHG]
      simp)
  -- The part of `G` over `K` is `X`.
  let x : X ⟶ G := Subcomplex.lift (s ≫ e) (Subcomplex.le_relativeCore _ _)
  have hx : x ≫ G.ι = s ≫ e := Subcomplex.lift_ι _ _
  have : Mono x := mono_of_mono_fac hx
  have hsq : s ≫ p = q := by rw [← hq, reassoc_of% hs]
  refine ⟨G, x, hGc, hx, .flip (NatTrans.isPullback_of_preimage_range _ _ _ _
    (by rw [reassoc_of% hx, sq.w, reassoc_of% hsq]) ?_)⟩
  ext n y
  constructor
  · intro hy
    obtain ⟨z, hz⟩ := Subcomplex.relativeCore_inf_le D E _ ⟨y.property, (hDk _ _).2 hy⟩
    exact ⟨z, Subtype.ext hz⟩
  · rintro ⟨z, rfl⟩
    exact (hDk _ _).1 (hED _ ⟨z, rfl⟩)

/-- **Extension of coCartesian fibrations.** Let `k : K ⟶ L` be a monomorphism, let `p : W ⟶ L` be a
coCartesian fibration with base change `p' : W' ⟶ K`, and let `g : X ⟶ W'` be a map of coCartesian
fibrations over `K` which preserves coCartesian edges and is a categorical equivalence on fibres.
Then `X` is the base change along `k` of a coCartesian fibration over `L`, and `g` extends to it. -/
theorem exists_extension {W' : SSet.{u}} {p : W ⟶ L} [CoCartesianFibration p] {k : K ⟶ L} [Mono k]
    {w : W' ⟶ W} {p' : W' ⟶ K} (sq : IsPullback w p' p k) [CoCartesianFibration p']
    {q : X ⟶ K} [CoCartesianFibration q] {g : X ⟶ W'} (hg : g ≫ p' = q)
    (hgc : ∀ {x y : X _⦋0⦌} (e : Edge x y), e.IsCoCartesian q → (e.map g).IsCoCartesian p')
    (hgf : ∀ s, QCat.IsCategoricalEquivalence (X := ⟨fiber q s, inferInstance⟩)
      (Y := ⟨fiber p' s, inferInstance⟩) (ObjectProperty.homMk (fiber.map g hg s))) :
    ∃ (G : SSet.{u}) (π : G ⟶ L) (x : X ⟶ G) (γ : G ⟶ W), CoCartesianFibration π ∧
      IsPullback x q π k ∧ γ ≫ p = π ∧ x ≫ γ = g ≫ w := by
  obtain ⟨P, r, t, s, hr, ht, hsr, hst, hrt⟩ := exists_trivialFibration_span hg hgc hgf
  have : Mono w := sq.mono_fst_of_mono
  obtain ⟨F, e, u, hu, sq'⟩ := exists_rlp_monomorphisms_isPullback ht w
  have := of_rlp_monomorphisms hu
  obtain ⟨G, x, hG, hx, sq''⟩ := exists_extension_of_retract (sq'.paste_vert sq) hr hsr hrt
  exact ⟨G, _, x, G.ι ≫ u, hG, sq'', Category.assoc _ _ _, by
    rw [reassoc_of% hx, sq'.w, reassoc_of% hst]⟩

end CoCartesianFibration

end SSet
