/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
public import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex.FillerClosed
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SmallModel

/-!
# Small models of locally small quasicategories

A locally small quasicategory `C` with a small set of vertices is categorically equivalent to a
quasicategory with a small set of simplices, which can be chosen as a subcomplex `K` of `C`
(`SSet.exists_small_isCategoricalEquivalence_ι`), and hence to a quasicategory in the smaller
universe (`SSet.exists_isCategoricalEquivalence_uliftFunctor_obj`). The subcomplex contains all the
vertices of `C`,
is closed under fillers, and contains representatives of the homotopy classes of the right mapping
spaces at its edges. Then `K ⟶ C` induces weak homotopy equivalences of right mapping spaces by
Whitehead's theorem, so it is a categorical equivalence, being the identity on vertices.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.4.1.2.
-/

public section

open CategoryTheory Simplicial Opposite

universe w u

namespace SSet

variable {C : SSet.{u}}

/-- A simplex of `Hom^R_C(x, y)` lying in a subcomplex `K` containing `x` and `y` is the image of a
simplex of `Hom^R_K(x, y)`. -/
lemma rightMappingSpace.mem_range_map_ι_app_iff {K : C.Subcomplex} (x y : (K : SSet.{u}) _⦋0⦌)
    {n : ℕ} (s : (C.rightMappingSpace x.val y.val : SSet.{u}) _⦋n⦌) :
    s ∈ Set.range ((map x y K.ι).app (op ⦋n⦌)) ↔ (s.val : C _⦋n + 1⦌) ∈ K.obj (op ⦋n + 1⦌) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨t, rfl⟩
    rw [map_app_coe]
    exact Subtype.property (p := (· ∈ K.obj (op ⦋n + 1⦌))) t.val
  · obtain ⟨h₁, h₂⟩ := (mem_rightMappingSpace_iff _).1 s.property
    exact ⟨⟨⟨s.val, h⟩, (mem_rightMappingSpace_iff _).2 ⟨Subtype.ext h₁, Subtype.ext h₂⟩⟩,
      Subtype.ext (map_app_coe K.ι _)⟩

/-- Fillers of boundaries in right mapping spaces of a filler closed subcomplex. -/
private lemma exists_filler_rightMappingSpace {K : C.Subcomplex} (hK : K.IsFillerClosed)
    (x y : (K : SSet.{u}) _⦋0⦌) {n : ℕ}
    (σ : (C.rightMappingSpace x.val y.val : SSet.{u}) _⦋n + 1⦌)
    (hσ : ∀ j, (C.rightMappingSpace x.val y.val : SSet.{u}).δ j σ ∈
      Set.range ((rightMappingSpace.map x y K.ι).app (op ⦋n⦌))) :
    ∃ τ : ((K : SSet.{u}).rightMappingSpace x y : SSet.{u}) _⦋n + 1⦌, ∀ j,
      (rightMappingSpace.map x y K.ι).app _
        (((K : SSet.{u}).rightMappingSpace x y : SSet.{u}).δ j τ) =
      (C.rightMappingSpace x.val y.val : SSet.{u}).δ j σ := by
  obtain ⟨h₁, h₂⟩ := (mem_rightMappingSpace_iff _).1 σ.property
  obtain ⟨τ, hτ, h⟩ := hK.exists_filler .univ (σ.val : C _⦋n + 2⦌) fun j _ ↦ by
    induction j using Fin.lastCases with
    | last =>
      rw [h₁]
      exact K.map _ x.property
    | cast j =>
      rw [← rightMappingSpace.coe_δ]
      exact (rightMappingSpace.mem_range_map_ι_app_iff x y _).1 (hσ j)
  have hτ' : τ ∈ (C.rightMappingSpace x.val y.val).obj (op ⦋n + 1⦌) := by
    refine (mem_rightMappingSpace_iff _).2 ⟨(h _ trivial).trans h₁, ?_⟩
    have hl (ρ : C _⦋n + 2⦌) : C.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ (Fin.last _)).op ρ =
        C.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op (C.δ 0 ρ) := by
      rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
      congr 3
    exact (hl _).trans ((congrArg _ (h 0 trivial)).trans ((hl _).symm.trans h₂))
  obtain ⟨t, ht⟩ := (rightMappingSpace.mem_range_map_ι_app_iff x y ⟨τ, hτ'⟩).2 hτ
  refine ⟨t, fun j ↦ Subtype.ext ?_⟩
  have hn := NatTrans.naturality_apply (rightMappingSpace.map x y K.ι) (SimplexCategory.δ j).op t
  rw [ht] at hn
  refine (congrArg Subtype.val hn).trans ?_
  exact (rightMappingSpace.coe_δ j ⟨τ, hτ'⟩).trans
    ((h _ trivial).trans (rightMappingSpace.coe_δ j σ).symm)

/-- **A criterion for small models.** For a locally small quasicategory `C` with a small set of
vertices there are a small set `S` of simplices, which contains all vertices, and small sets `R s`
of simplices for each simplex `s`, such that the inclusion of a filler closed subcomplex is a
categorical equivalence as soon as the subcomplex contains `S` and contains `R s` for each of its
simplices `s`. The simplices represent the homotopy classes of the right mapping spaces. -/
theorem exists_small_isCategoricalEquivalence_ι_of_isFillerClosed (C : SSet.{u}) [C.Quasicategory]
    [IsLocallySmall.{w} C] [Small.{w} (C _⦋0⦌)] :
    ∃ (S : Set (Σ n : ℕ, C _⦋n⦌)) (R : (Σ n : ℕ, C _⦋n⦌) → Set (Σ n : ℕ, C _⦋n⦌)),
      Small.{w} S ∧ (∀ s, Small.{w} (R s)) ∧ (∀ x : C _⦋0⦌, ⟨0, x⟩ ∈ S) ∧
      ∀ (K : C.Subcomplex) (hK : K.IsFillerClosed), (∀ s ∈ S, s.2 ∈ K.obj (op ⦋s.1⦌)) →
        (∀ ⦃n : ℕ⦄, ∀ x ∈ K.obj (op ⦋n⦌), ∀ s ∈ R ⟨n, x⟩, s.2 ∈ K.obj (op ⦋s.1⦌)) →
        QCat.IsCategoricalEquivalence (X := ⟨K, hK.quasicategory⟩) (Y := ⟨C, inferInstance⟩)
          (ObjectProperty.homMk K.ι) := by
  have hS (x y : C _⦋0⦌) := IsLocallySmall.hasSmallSpaceModel.{w} x y
  have hπ₀ (x y : C _⦋0⦌) := (hS x y).small_π₀
  have hπ (x y : C _⦋0⦌) (n : ℕ) (v) := (hS x y).small_π n v
  -- Representatives of homotopy classes of right mapping spaces, as simplices of `C`.
  let ρ {n : ℕ} {x y : C _⦋0⦌} {v : (C.rightMappingSpace x y : SSet.{u}) _⦋0⦌}
      (a : KanComplex.π n (C.rightMappingSpace x y : SSet.{u}) v) :=
    (KanComplex.π.mk_surjective a).choose
  let V (s : Σ n : ℕ, C _⦋n⦌) := Σ (x : C _⦋0⦌) (y : C _⦋0⦌),
    {v : (C.rightMappingSpace x y : SSet.{u}) _⦋0⦌ // (⟨1, v.val⟩ : Σ n : ℕ, C _⦋n⦌) = s}
  have hV (s) : Small.{w} (V s) := by
    have (x y : C _⦋0⦌) : Subsingleton {v : (C.rightMappingSpace x y : SSet.{u}) _⦋0⦌ //
        (⟨1, v.val⟩ : Σ n : ℕ, C _⦋n⦌) = s} :=
      ⟨fun ⟨v, hv⟩ ⟨v', hv'⟩ ↦ Subtype.ext (Subtype.ext
        (eq_of_heq (Sigma.mk.inj_iff.1 (hv.trans hv'.symm)).2))⟩
    infer_instance
  refine ⟨Set.range (fun x : C _⦋0⦌ ↦ ⟨0, x⟩) ∪
      Set.range fun d : Σ (x : C _⦋0⦌) (y : C _⦋0⦌), π₀ (C.rightMappingSpace x y : SSet.{u}) ↦
        ⟨1, (π₀.mk_surjective d.2.2).choose.val⟩,
    fun s ↦ Set.range fun d : Σ (v : V s) (n : ℕ),
        KanComplex.π (n + 1) (C.rightMappingSpace v.1 v.2.1 : SSet.{u}) v.2.2.val ↦
      ⟨d.2.1 + 2, (yonedaEquiv (ρ d.2.2).map).val⟩, inferInstance, fun _ ↦ inferInstance,
    fun x ↦ .inl ⟨x, rfl⟩, fun K hK hK₀ hK₁ ↦ ?_⟩
  have := hK.quasicategory
  have key (x y : (K : SSet.{u}) _⦋0⦌) :
      IsWeakHomotopyEquivalence (rightMappingSpace.map x y K.ι) := by
    refine isWeakHomotopyEquivalence_of_forall_exists_filler _
      (fun n σ hσ ↦ exists_filler_rightMappingSpace hK x y σ hσ) (fun a ↦ ?_) fun v n a ↦ ?_
    · obtain ⟨t, ht⟩ := (rightMappingSpace.mem_range_map_ι_app_iff x y _).2
        (hK₀ _ (.inr ⟨⟨x.val, y.val, a⟩, rfl⟩))
      exact ⟨π₀.mk t, (congrArg π₀.mk ht).trans (π₀.mk_surjective a).choose_spec⟩
    · let v' := (rightMappingSpace.map x y K.ι).app _ v
      have h := hK₁ (v'.val : C _⦋1⦌) ((rightMappingSpace.mem_range_map_ι_app_iff x y _).1 ⟨v, rfl⟩)
        _ ⟨⟨⟨x.val, y.val, v', rfl⟩, n, a⟩, rfl⟩
      have h' := KanComplex.π.mk_mem_range_map_of_mem_range (rightMappingSpace.map x y K.ι) (ρ a)
        ((rightMappingSpace.mem_range_map_ι_app_iff x y _).2 h)
      rwa [(KanComplex.π.mk_surjective a).choose_spec] at h'
  exact (QCat.isCategoricalEquivalence_iff _).2 ⟨key, fun x ↦
    ⟨⟨x, hK₀ _ (.inl ⟨x, rfl⟩)⟩, .id x, Edge.isEquivalence_id x⟩⟩

/-- **Small models of locally small quasicategories.** A locally small quasicategory with a small
set of vertices has a subcomplex with a small set of simplices which is a quasicategory, contains
all vertices, and whose inclusion is a categorical equivalence. -/
theorem exists_small_isCategoricalEquivalence_ι (C : SSet.{u}) [C.Quasicategory]
    [IsLocallySmall.{w} C] [Small.{w} (C _⦋0⦌)] :
    ∃ (K : C.Subcomplex) (_ : Quasicategory (K : SSet.{u})),
      Small.{w} (Σ n : ℕ, (K : SSet.{u}) _⦋n⦌) ∧
      QCat.IsCategoricalEquivalence (X := ⟨K, inferInstance⟩) (Y := ⟨C, inferInstance⟩)
        (ObjectProperty.homMk K.ι) := by
  obtain ⟨S, R, _, hR, -, h⟩ := exists_small_isCategoricalEquivalence_ι_of_isFillerClosed.{w} C
  obtain ⟨K, hs, hK, hK₀, hK₁⟩ := Subcomplex.exists_small_isFillerClosed.{w} hR S
  exact ⟨K, hK.quasicategory, hs, h K hK hK₀ hK₁⟩

/-- A locally `w`-small quasicategory with a `w`-small set of vertices is categorically equivalent
to the universe lift of a quasicategory in the universe `w`. -/
theorem exists_isCategoricalEquivalence_uliftFunctor_obj (C : SSet.{max w u}) [C.Quasicategory]
    [IsLocallySmall.{w} C] [Small.{w} (C _⦋0⦌)] :
    ∃ (L : SSet.{w}) (_ : Quasicategory L) (f : uliftFunctor.{u}.obj L ⟶ C),
      QCat.IsCategoricalEquivalence (X := ⟨uliftFunctor.{u}.obj L, inferInstance⟩)
        (Y := ⟨C, inferInstance⟩) (ObjectProperty.homMk f) := by
  obtain ⟨K, _, hs, hK⟩ := exists_small_isCategoricalEquivalence_ι.{w} C
  obtain ⟨L, ⟨e⟩⟩ := exists_iso_uliftFunctor_obj.{w, u} (K : SSet.{max w u})
  have : Quasicategory (uliftFunctor.{u}.obj L) := quasicategory_of_iso e
  have : Quasicategory L := (quasicategory_uliftFunctor_obj_iff L).1 inferInstance
  refine ⟨L, this, e.hom ≫ K.ι, ?_⟩
  exact (QCat.IsCategoricalEquivalence.iff_of_comm_iso (X' := ⟨K, inferInstance⟩)
    (Y' := ⟨C, inferInstance⟩) e (Iso.refl C) (Category.comp_id _)).2 hK

end SSet
