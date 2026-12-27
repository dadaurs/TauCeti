/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Comma.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom

/-!
# Functors that reflect compact objects

Let `i : X ⟶ Y` and `r : Y ⟶ X` be functors of quasicategories such that `i ≫ r` is fully faithful.
If `i` preserves `κ`-filtered colimits, then `i` reflects `κ`-compact objects: the maps
`Hom_X(x, -)` are natural retracts of the maps `Hom_Y(i x, i -)`.

## Main results

* `SSet.IsWeakHomotopyEquivalence.of_retract_comp`: a map is a weak homotopy equivalence if it is a
  retract of one up to weak homotopy equivalences.
* `SSet.IsCardinalCompact.of_isFullyFaithful_comp`.
-/

public section

open CategoryTheory Limits Simplicial

universe w u

namespace SSet

/-- A map `f` of simplicial sets is a weak homotopy equivalence if there are maps `f ⟶ g ⟶ h` of
arrows whose composite is a weak homotopy equivalence on sources and targets, and `g` is a weak
homotopy equivalence. -/
theorem IsWeakHomotopyEquivalence.of_retract_comp {U U' U'' V V' V'' : SSet.{u}} {f : U ⟶ V}
    {g : U' ⟶ V'} {h : U'' ⟶ V''} {a : U ⟶ U'} {a' : V ⟶ V'} {b : U' ⟶ U''} {b' : V' ⟶ V''}
    (ha : f ≫ a' = a ≫ g) (hb : g ≫ b' = b ≫ h) [IsWeakHomotopyEquivalence g]
    [IsWeakHomotopyEquivalence (a ≫ b)] [IsWeakHomotopyEquivalence (a' ≫ b')] :
    IsWeakHomotopyEquivalence f := by
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  refine fun Z _ ↦ ⟨fun φ ↦ ?_, fun φ φ' ⟨H⟩ ↦ ?_⟩
  · obtain ⟨φ₂, ⟨H⟩⟩ := exists_homotopy (a ≫ b) φ
    obtain ⟨φ₁, ⟨H'⟩⟩ := exists_homotopy g (b ≫ φ₂)
    have H'' := H'.precomp a
    rw [← Category.assoc, ← ha] at H''
    rw [Category.assoc] at H H''
    exact ⟨a' ≫ φ₁, H''.nonempty_trans H⟩
  · obtain ⟨ψ, ⟨K⟩⟩ := exists_homotopy (a' ≫ b') φ
    obtain ⟨ψ', ⟨K'⟩⟩ := exists_homotopy (a' ≫ b') φ'
    have hf (χ : V'' ⟶ Z) : f ≫ (a' ≫ b') ≫ χ = (a ≫ b) ≫ h ≫ χ := by
      rw [Category.assoc, reassoc_of% ha, reassoc_of% hb, Category.assoc]
    obtain ⟨L⟩ := (K.precomp f).nonempty_trans H
    obtain ⟨M⟩ := (K'.precomp f).nonempty_symm
    obtain ⟨L⟩ := L.nonempty_trans M
    rw [hf, hf] at L
    obtain ⟨L⟩ := nonempty_homotopy (a ≫ b) ⟨L⟩
    have L := L.precomp b
    rw [← reassoc_of% hb, ← reassoc_of% hb] at L
    obtain ⟨L⟩ := nonempty_homotopy g ⟨L⟩
    have L := L.precomp a'
    rw [← Category.assoc, ← Category.assoc] at L
    obtain ⟨K⟩ := K.nonempty_symm
    obtain ⟨L⟩ := K.nonempty_trans L
    exact L.nonempty_trans K'

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

omit [Y.Quasicategory] in
/-- **Reflection of compact objects.** Let `i : X ⟶ Y` and `r : Y ⟶ X` be functors of
quasicategories such that `i ≫ r` is fully faithful. If `i` preserves `κ`-filtered colimits and
`i x` is `κ`-compact, then so is `x`. -/
theorem IsCardinalCompact.of_isFullyFaithful_comp {κ : Cardinal.{w}}
    [X.HasCardinalFilteredColimits κ] (i : X ⟶ Y) (r : Y ⟶ X)
    [PreservesCardinalFilteredColimits i κ]
    (h : ∀ y z : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map y z (i ≫ r)))
    (x : X _⦋0⦌)
    [IsCardinalCompact (i.app _ x) κ] : IsCardinalCompact x κ where
  hasCardinalFilteredColimits := inferInstance
  isWeakHomotopyEquivalence_map K _ _ p c hc := by
    have hw {L : SSet.{u}} (q : L ⟶ X) :
        IsWeakHomotopyEquivalence (comma.postcomp q i x ≫ comma.postcomp (q ≫ i) r _) := by
      have h' : comma.postcomp q i x ≫ comma.postcomp (q ≫ i) r _ =
          comma.postcomp q (i ≫ r) x := by
        apply (comma.isPullback (q ≫ i ≫ r) ((i ≫ r).app _ x)).hom_ext
        · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (comma.postcomp_π _ _ _)).trans
            ((comma.postcomp_π _ _ _).trans (comma.postcomp_π _ _ _).symm))
        · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (comma.postcomp_toCoslice _ _ _)).trans ?_)
          refine (comma.postcomp_toCoslice_assoc _ _ _ _).trans
            (.trans ?_ (comma.postcomp_toCoslice q (i ≫ r) x).symm)
          refine congrArg (comma.toCoslice q x ≫ ·) ((coslice.map_comp _ _ _ _ _ _).trans ?_)
          rfl
      rw [h']
      exact comma.isWeakHomotopyEquivalence_postcomp q (i ≫ r) x fun k ↦ h _ _
    have hn {L L' Z W : SSet.{u}} {q : L ⟶ Z} {q' : L' ⟶ Z} (a : L' ⟶ L) (ha : a ≫ q = q')
        (j : Z ⟶ W) (z : Z _⦋0⦌) : comma.map a ha ≫ comma.postcomp q j z =
          comma.postcomp q' j z ≫ comma.map a (by rw [← Category.assoc, ha]) := by
      apply (comma.isPullback _ _).hom_ext
      · simp
      · simp
    have := IsCardinalCompact.isWeakHomotopyEquivalence_map (x := i.app _ x) κ
      (PreservesCardinalFilteredColimits.isColimit_map (f := i) κ (Category.id_comp _) hc)
    have hq : (coslice.objEquiv ((coslice.map (𝟙 K) i (Category.id_comp _)).app _ c)).val =
        (coslice.objEquiv c).val ≫ i := by
      rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp]
    have := comma.isWeakHomotopyEquivalence_map_of_eq _
      (by rw [← Category.assoc, (coslice.objEquiv c).property]) hq this
    have := hw p
    have := hw (coslice.objEquiv c).val
    exact .of_retract_comp (hn _ (coslice.objEquiv c).property i x) (hn _ _ r (i.app _ x))

end SSet
