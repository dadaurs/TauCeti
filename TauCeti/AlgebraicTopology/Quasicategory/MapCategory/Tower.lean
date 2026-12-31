/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MapCategory.Lifting
import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Maps into the limit of a tower and out of the colimit of a sequence

Let `X` be the limit of a tower of categorical fibrations of quasicategories. A natural
transformation between maps `f, g : K ⟶ X` can be constructed from natural transformations between
the projections of `f` and `g`, provided that these are compatible in the homotopy categories of
maps: they can be represented successively by homotopies which are strictly compatible. If the
given transformations are invertible, then so is the resulting one.

Dually, let `A` be the colimit of a sequence of monomorphisms. A sequence of maps to a quasicategory
which are compatible up to specified natural equivalences comes from a map out of `A`, and
compatible natural transformations between restrictions come from a natural transformation.

## Main results

* `SSet.MapCategory.exists_iso_of_isLimit`: maps into the limit of a tower.
* `SSet.MapCategory.exists_iso_of_isColimit`: natural equivalences out of the colimit of a sequence.
* `SSet.MapCategory.exists_desc_of_isColimit`: maps out of the colimit of a sequence.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits

namespace SSet.MapCategory

open HomotopyCategory

private lemma exists_sequence {S : ℕ → Type*} (r : ∀ n, S n → S (n + 1) → Prop)
    (h₀ : Nonempty (S 0)) (h : ∀ n s, ∃ s', r n s s') : ∃ s : ∀ n, S n, ∀ n, r n (s n) (s (n + 1)) := by
  choose next hnext using h
  exact ⟨fun n ↦ Nat.rec h₀.some next n, fun n ↦ hnext n _⟩

private lemma eqToHom_comp_cls_comp_eqToHom {X Y : SSet.{u}} {f g f' g' : X ⟶ Y} (hf : f' = f)
    (hg : g = g') {H : Homotopy f g} {H' : Homotopy f' g'} (h : H.h = H'.h)
    {t : of f ⟶ of g} (ht : cls H = t) :
    eqToHom (congrArg of hf) ≫ t ≫ eqToHom (congrArg of hg) = cls H' := by
  subst hf hg ht
  simpa using cls_congr h

section Limit

variable {G : ℕᵒᵖ ⥤ SSet.{u}} {c : Cone G}

private lemma exists_lift_of_isLimit (hc : IsLimit c) {T : SSet.{u}}
    (t : ∀ n, T ⟶ G.obj (op n)) (ht : ∀ n, t (n + 1) ≫ G.map (homOfLE n.le_succ).op = t n) :
    ∃ l : T ⟶ c.pt, ∀ n, l ≫ c.π.app (op n) = t n := by
  let s : Cone G := ⟨T, NatTrans.ofOpSequence t fun n ↦ by
    exact (Category.id_comp _).trans (ht n).symm⟩
  exact ⟨hc.lift s, fun n ↦ hc.fac s (op n)⟩

variable [∀ n, Quasicategory (G.obj (op n))]
  [∀ n : ℕ, CategoricalFibration (G.map (homOfLE n.le_succ).op)]

/-- An edge of the limit of a tower of categorical fibrations of quasicategories is an equivalence
if its projections are equivalences. -/
theorem _root_.SSet.Edge.isEquivalence_of_isLimit (hc : IsLimit c) {x y : c.pt _⦋0⦌}
    (e : Edge x y) (he : ∀ n, (e.map (c.π.app (op n))).IsEquivalence) : e.IsEquivalence := by
  have he' (n : ℕ) : (Edge.mk' (yonedaEquiv
      (yonedaEquiv.symm e.edge ≫ c.π.app (op n)))).IsEquivalence := by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (Edge.isEquivalence_mk'_edge_iff (e.map (c.π.app (op n)))).2 (he n)
  obtain ⟨s, hs⟩ := exists_sequence
    (S := fun n ↦ {l : coherentIso ⟶ G.obj (op n) //
      coherentIso.edgeInclusion ≫ l = yonedaEquiv.symm e.edge ≫ c.π.app (op n)})
    (fun n s s' ↦ s'.val ≫ G.map (homOfLE n.le_succ).op = s.val)
    (by
      obtain ⟨g, hg⟩ := (exists_extension_coherentIso_iff _).2 (he' 0)
      exact ⟨g, hg⟩)
    (fun n s ↦ by
      obtain ⟨l, hl, hl'⟩ := CategoricalFibration.exists_lift_coherentIso
        (G.map (homOfLE n.le_succ).op) (yonedaEquiv.symm e.edge ≫ c.π.app (op (n + 1))) s.val
        (by rw [Category.assoc, c.w, s.property]) (he' (n + 1))
      exact ⟨⟨l, hl⟩, hl'⟩)
  obtain ⟨l, hl⟩ := exists_lift_of_isLimit hc (fun n ↦ (s n).val) hs
  have := isEquivalence_of_extension_coherentIso (f := yonedaEquiv.symm e.edge) (g := l)
    (hc.hom_ext fun ⟨n⟩ ↦ by rw [Category.assoc, hl, (s n).property])
  rw [Equiv.apply_symm_apply] at this
  exact (Edge.isEquivalence_mk'_edge_iff e).1 this

/-- **Maps into the limit of a tower.** Let `c` be the limit of a tower of categorical fibrations of
quasicategories, and let `f` and `g` be maps to the limit. Natural equivalences between the
projections of `f` and `g` which are compatible in the homotopy categories of maps come from a
natural equivalence between `f` and `g`. -/
theorem exists_iso_of_isLimit [Quasicategory c.pt] (hc : IsLimit c) {K : SSet.{u}} {f g : K ⟶ c.pt}
    (θ : ∀ n : ℕ, of (f ≫ c.π.app (op n)) ≅ of (g ≫ c.π.app (op n)))
    (hθ : ∀ n : ℕ, (post K (G.map (homOfLE n.le_succ).op)).map (θ (n + 1)).hom =
      eqToHom (congrArg of (by simp)) ≫ (θ n).hom ≫ eqToHom (congrArg of (by simp))) :
    ∃ φ : of f ≅ of g, ∀ n : ℕ, (post K (c.π.app (op n))).map φ.hom = (θ n).hom := by
  have hw (f : K ⟶ c.pt) (n : ℕ) : (f ≫ c.π.app (op (n + 1))) ≫ G.map (homOfLE n.le_succ).op =
      f ≫ c.π.app (op n) := by simp
  obtain ⟨H, hH⟩ := exists_sequence
    (S := fun n ↦ {H : Homotopy (f ≫ c.π.app (op n)) (g ≫ c.π.app (op n)) // cls H = (θ n).hom})
    (fun n s s' ↦ s'.val.h ≫ G.map (homOfLE n.le_succ).op = s.val.h)
    (let ⟨H, hH⟩ := cls_surjective (θ 0).hom; ⟨H, hH⟩)
    (fun n s ↦ by
      obtain ⟨L, hL, hL'⟩ := exists_postcomp_eq (G.map (homOfLE n.le_succ).op) (θ (n + 1)).hom
        (.mk' s.val.h (s.val.h₀.trans (hw f n).symm) (s.val.h₁.trans (hw g n).symm)) (by
          rw [hθ]
          exact eqToHom_comp_cls_comp_eqToHom (hw f n) (hw g n).symm rfl s.property)
      exact ⟨⟨L, hL⟩, hL'⟩)
  obtain ⟨h, hh⟩ := exists_lift_of_isLimit hc (fun n ↦ (H n).val.h) hH
  let L : Homotopy f g := .mk' h
    (hc.hom_ext fun ⟨n⟩ ↦ by rw [Category.assoc, hh, (H n).val.h₀])
    (hc.hom_ext fun ⟨n⟩ ↦ by rw [Category.assoc, hh, (H n).val.h₁])
  have hL (n : ℕ) : (post K (c.π.app (op n))).map (cls L) = (θ n).hom := by
    rw [post_map_cls, ← (H n).property]
    exact cls_congr (by rw [Homotopy.postcomp_h, ← hh]; rfl)
  have : IsIso (cls L) := by
    refine (isIso_cls_iff L).2 fun x ↦ Edge.isEquivalence_of_isLimit hc _ fun n ↦ ?_
    have h' : IsIso (cls (L.postcomp (c.π.app (op n)))) := by
      rw [← post_map_cls, hL]
      infer_instance
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((isIso_cls_iff _).1 h' x)
    rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, Homotopy.postcomp_h,
      ← Category.assoc, yonedaEquiv_comp]
  exact ⟨asIso (cls L), hL⟩

end Limit

section Colimit

variable {F : ℕ ⥤ SSet.{u}} {c : Cocone F}

private lemma exists_desc_of_isColimit' (hc : IsColimit c) {T : SSet.{u}}
    (t : ∀ n, F.obj n ⟶ T) (ht : ∀ n, F.map (homOfLE n.le_succ) ≫ t (n + 1) = t n) :
    ∃ l : c.pt ⟶ T, ∀ n, c.ι.app n ≫ l = t n := by
  let s : Cocone F := ⟨T, NatTrans.ofSequence t fun n ↦ (ht n).trans (Category.comp_id _).symm⟩
  exact ⟨hc.desc s, fun n ↦ hc.fac s n⟩

variable [∀ n : ℕ, Mono (F.map (homOfLE n.le_succ))] {Y : SSet.{u}} [Quasicategory Y]

/-- **Maps out of the colimit of a sequence.** Let `c` be the colimit of a sequence of
monomorphisms. Maps to a quasicategory which are compatible up to specified natural equivalences
are equivalent, compatibly, to the restrictions of a map out of the colimit. -/
theorem exists_desc_of_isColimit (hc : IsColimit c) (f : ∀ n, F.obj n ⟶ Y)
    (α : ∀ n, of (F.map (homOfLE n.le_succ) ≫ f (n + 1)) ≅ of (f n)) :
    ∃ (g : c.pt ⟶ Y) (γ : ∀ n, of (f n) ≅ of (c.ι.app n ≫ g)),
      ∀ n, (pre (F.map (homOfLE n.le_succ)) Y).map (γ (n + 1)).hom ≫
        eqToHom (congrArg of (by simp)) = (α n).hom ≫ (γ n).hom := by
  obtain ⟨s, hs⟩ := exists_sequence (S := fun n ↦ Σ g : F.obj n ⟶ Y, of (f n) ≅ of g)
    (fun n s s' ↦ ∃ h : F.map (homOfLE n.le_succ) ≫ s'.1 = s.1,
      (pre (F.map (homOfLE n.le_succ)) Y).map s'.2.hom ≫ eqToHom (congrArg of h) =
        (α n).hom ≫ s.2.hom) ⟨⟨f 0, Iso.refl _⟩⟩ (fun n s ↦ by
      obtain ⟨g', h, γ, hγ⟩ := exists_pre_map_eq (F.map (homOfLE n.le_succ)) (α n ≪≫ s.2)
      exact ⟨⟨g', γ⟩, h, hγ⟩)
  choose h hs using hs
  obtain ⟨g, hg⟩ := exists_desc_of_isColimit' hc (fun n ↦ (s n).1) h
  refine ⟨g, fun n ↦ (s n).2 ≪≫ eqToIso (congrArg of (hg n).symm), fun n ↦ ?_⟩
  have key {m : F.obj n ⟶ F.obj (n + 1)} {g₁ g₁' : F.obj (n + 1) ⟶ Y} (e : g₁ = g₁')
      (x : of (f (n + 1)) ⟶ of g₁) {k : F.obj n ⟶ Y} (e' : m ≫ g₁' = k) :
      (pre m Y).map (x ≫ eqToHom (congrArg of e)) ≫ eqToHom (congrArg of e') =
        (pre m Y).map x ≫ eqToHom (congrArg of ((congrArg (m ≫ ·) e).trans e')) := by
    subst e e'
    simp
  refine (key (hg (n + 1)).symm _ (by simp)).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ eqToHom (congrArg of (hg n).symm)) (hs n)).trans
    (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm

/-- **Natural equivalences out of the colimit of a sequence.** Let `c` be the colimit of a sequence
of monomorphisms, and let `f` and `g` be maps from the colimit to a quasicategory. Natural
equivalences between the restrictions of `f` and `g` which are compatible in the homotopy categories
of maps come from a natural equivalence between `f` and `g`. -/
theorem exists_iso_of_isColimit (hc : IsColimit c) {f g : c.pt ⟶ Y}
    (θ : ∀ n, of (c.ι.app n ≫ f) ≅ of (c.ι.app n ≫ g))
    (hθ : ∀ n : ℕ, (pre (F.map (homOfLE n.le_succ)) Y).map (θ (n + 1)).hom =
      eqToHom (congrArg of (by simp)) ≫ (θ n).hom ≫ eqToHom (congrArg of (by simp))) :
    ∃ φ : of f ≅ of g, ∀ n : ℕ, (pre (c.ι.app n) Y).map φ.hom = (θ n).hom := by
  have hw (f : c.pt ⟶ Y) (n : ℕ) : F.map (homOfLE n.le_succ) ≫ c.ι.app (n + 1) ≫ f =
      c.ι.app n ≫ f := by simp
  obtain ⟨H, hH⟩ := exists_sequence
    (S := fun n ↦ {H : Homotopy (c.ι.app n ≫ f) (c.ι.app n ≫ g) // cls H = (θ n).hom})
    (fun n s s' ↦ F.map (homOfLE n.le_succ) ▷ _ ≫ s'.val.h = s.val.h)
    (let ⟨H, hH⟩ := cls_surjective (θ 0).hom; ⟨H, hH⟩)
    (fun n s ↦ by
      obtain ⟨L, hL, hL'⟩ := exists_precomp_eq (F.map (homOfLE n.le_succ)) (θ (n + 1)).hom
        (.mk' s.val.h (s.val.h₀.trans (hw f n).symm) (s.val.h₁.trans (hw g n).symm)) (by
          rw [hθ]
          exact eqToHom_comp_cls_comp_eqToHom (hw f n) (hw g n).symm rfl s.property)
      exact ⟨⟨L, hL⟩, hL'⟩)
  obtain ⟨h, hh⟩ := exists_desc_of_isColimit' (isColimitOfPreserves (tensorRight Δ[1]) hc)
    (fun n ↦ (H n).val.h) hH
  have hι (i : ∀ X : SSet.{u}, X ⟶ X ⊗ Δ[1]) (hi : ∀ {X Y : SSet.{u}} (f : X ⟶ Y),
      f ≫ i Y = i X ≫ f ▷ _) (n : ℕ) : c.ι.app n ≫ i _ ≫ h = i _ ≫ (H n).val.h := by
    rw [reassoc_of% hi]
    exact congrArg (i _ ≫ ·) (hh n)
  let L : Homotopy f g := .mk' h
    (hc.hom_ext fun n ↦ (hι (fun X ↦ ι₀) (fun f ↦ by simp) n).trans (H n).val.h₀)
    (hc.hom_ext fun n ↦ (hι (fun X ↦ ι₁) (fun f ↦ by simp) n).trans (H n).val.h₁)
  have hL (n : ℕ) : (pre (c.ι.app n) Y).map (cls L) = (θ n).hom := by
    rw [pre_map_cls, ← (H n).property]
    exact cls_congr (by rw [Homotopy.precomp_h, ← hh]; rfl)
  have : IsIso (cls L) := by
    refine (isIso_cls_iff L).2 fun x ↦ ?_
    obtain ⟨n, x, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) hc) x
    have h' : IsIso (cls (L.precomp (c.ι.app n))) := by
      rw [← pre_map_cls, hL]
      infer_instance
    have h'' := (isIso_cls_iff _).1 h' x
    rwa [Homotopy.component_precomp] at h''
  exact ⟨asIso (cls L), hL⟩

end Colimit

end SSet.MapCategory

end
