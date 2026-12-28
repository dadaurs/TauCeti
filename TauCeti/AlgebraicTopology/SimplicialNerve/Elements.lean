/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialCategory.CollageLimit
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialNerve.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialNerve.InnerFibration
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.AlgebraicTopology.SimplicialNerve.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Slice.ConeBoundary
import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model

/-!
# The left fibration of a simplicial copresheaf

Let `C` be a simplicial category and `M` a simplicial copresheaf on `C`. The *elements* of `M` are
the simplicial set over the simplicial nerve `N(C)` whose simplices are the simplices of the nerve
of the collage of `M` whose first vertex is the cone point and whose other vertices are in `C`. In
other words, it is the fibre product of `N(C)` with the coslice of the nerve of the collage under
the cone point.

If `C` and `M` take values in Kan complexes, then the projection of the elements of `M` to `N(C)` is
a left fibration. We show that a pointwise trivial fibration of copresheaves induces a trivial
fibration of elements, that a pointwise Kan fibration induces a left fibration of elements, that the
elements of a corepresentable copresheaf have an initial vertex, and that the elements of a strict
fibre product are the fibre product of the elements.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.elements M`,
  `CategoryTheory.SimplicialCopresheaf.elementsπ M`:
  the elements of `M` and their projection to the simplicial nerve.
* `CategoryTheory.SimplicialCopresheaf.Hom.elementsMap φ`: functoriality.

## Main results

* `CategoryTheory.SimplicialCopresheaf.leftFibration_elementsπ`.
* `CategoryTheory.SimplicialCopresheaf.Hom.rlp_elementsMap`,
  `CategoryTheory.SimplicialCopresheaf.Hom.leftFibration_elementsMap`.
* `CategoryTheory.SimplicialCopresheaf.IsWidePullback.existsUnique_elements`.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.1.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory Simplicial Opposite SimplicialNerve
  MorphismProperty

universe w v u

namespace CategoryTheory.SimplicialCopresheaf

open SSet

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

private lemma mem_lift_map (W : MorphismProperty SSet.{u}) {X Y : SSet.{u}} {p : X ⟶ Y}
    {a : Δ[0] ⟶ X} {b : Δ[0] ⟶ Y} (hb : 𝟙 _ ≫ a ≫ p = b)
    (h : W (pullback.lift (coslice.π a) (coslice.map (q := a ≫ p) (𝟙 _) p (Category.id_comp _))
      (coslice.map_π _ _ _).symm)) :
    W (pullback.lift (coslice.π a) (coslice.map (𝟙 _) p hb) (coslice.map_π _ _ _).symm) := by
  rw [Category.id_comp] at hb
  subst hb
  exact h

/-- The cone point, as a vertex of the simplicial nerve of the collage. -/
noncomputable def coneMap (M : SimplicialCopresheaf C) :
    (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve (Collage M) :=
  SSet.yonedaEquiv.symm ((vertexEquiv (Collage M)).symm (Collage.conePt M))

lemma coneMap_eq (M : SimplicialCopresheaf C) :
    M.coneMap = SSet.yonedaEquiv.symm ((vertexEquiv (Collage M)).symm (Collage.conePt M)) :=
  (rfl)

/-- The *elements* of a simplicial copresheaf `M` on `C`: the simplicial set over the simplicial
nerve of `C` of the simplices of the nerve of the collage whose first vertex is the cone point and
whose other vertices are in `C`. -/
noncomputable def elements (M : SimplicialCopresheaf C) : SSet.{max u v} :=
  pullback (coslice.π M.coneMap) (simplicialNerveMap M.collageι)

/-- The projection of the elements of a simplicial copresheaf to the simplicial nerve. -/
noncomputable def elementsπ (M : SimplicialCopresheaf C) : M.elements ⟶ SimplicialNerve C :=
  pullback.snd _ _

/-- The inclusion of the elements of a simplicial copresheaf into the coslice of the simplicial
nerve of the collage. -/
noncomputable def elementsι (M : SimplicialCopresheaf C) : M.elements ⟶ coslice M.coneMap :=
  pullback.fst _ _

lemma isPullback_elements (M : SimplicialCopresheaf C) :
    IsPullback M.elementsι M.elementsπ (coslice.π M.coneMap) (simplicialNerveMap M.collageι) :=
  .of_hasPullback _ _

/-- **The elements of a Kan-valued copresheaf form a left fibration.** -/
theorem leftFibration_elementsπ (M : SimplicialCopresheaf C)
    [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)] (hM : ∀ X, SSet.KanComplex (M.obj X)) :
    LeftFibration M.elementsπ := by
  have := Collage.kanComplex_sHom hM
  have : LeftFibration (coslice.π M.coneMap) := inferInstance
  exact this.of_isPullback M.isPullback_elements

namespace Hom

variable {M N : SimplicialCopresheaf C} (φ : Hom M N)

lemma coneMap_comp : M.coneMap ≫ simplicialNerveMap φ.collageMap = N.coneMap := by
  rw [coneMap, SSet.yonedaEquiv_symm_comp, simplicialNerveMap_app_vertexEquiv_symm,
    collageMap_obj]
  rfl

/-- The map of coslices given by a morphism of copresheaves. -/
noncomputable def cosliceMap : coslice M.coneMap ⟶ coslice N.coneMap :=
  coslice.map (𝟙 _) (simplicialNerveMap φ.collageMap) (by rw [Category.id_comp, coneMap_comp])

lemma cosliceMap_eq : φ.cosliceMap = coslice.map (𝟙 _) (simplicialNerveMap φ.collageMap)
    (by rw [Category.id_comp, coneMap_comp]) :=
  (rfl)

lemma cosliceMap_π :
    φ.cosliceMap ≫ coslice.π _ = coslice.π _ ≫ simplicialNerveMap φ.collageMap :=
  coslice.map_π _ _ _

lemma homEquiv_comp_cosliceMap {T : SSet.{max u v}} (k : T ⟶ coslice M.coneMap) :
    (coslice.homEquiv (k ≫ φ.cosliceMap)).val =
      (coslice.homEquiv k).val ≫ simplicialNerveMap φ.collageMap := by
  rw [cosliceMap, coslice.homEquiv_comp_map_coe, join.map_id, Category.id_comp]

lemma collageι_comp_nerveMap :
    simplicialNerveMap M.collageι ≫ simplicialNerveMap φ.collageMap =
      simplicialNerveMap N.collageι := by
  rw [← simplicialNerveMap_comp, collageι_comp_collageMap]

/-- A morphism of simplicial copresheaves induces a map between their elements. -/
noncomputable def elementsMap : M.elements ⟶ N.elements :=
  N.isPullback_elements.lift (M.elementsι ≫ φ.cosliceMap) M.elementsπ (by
    rw [Category.assoc, cosliceMap_π, M.isPullback_elements.w_assoc, collageι_comp_nerveMap])

@[reassoc (attr := simp)]
lemma elementsMap_ι : φ.elementsMap ≫ N.elementsι = M.elementsι ≫ φ.cosliceMap :=
  N.isPullback_elements.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma elementsMap_π : φ.elementsMap ≫ N.elementsπ = M.elementsπ :=
  N.isPullback_elements.lift_snd _ _ _

/-- The map of elements is a base change of the relative coslice map. -/
private lemma isPullback_elementsMap :
    IsPullback φ.elementsMap M.elementsι
      (pullback.lift (N.elementsπ ≫ simplicialNerveMap M.collageι) N.elementsι (by
        rw [Category.assoc, collageι_comp_nerveMap, N.isPullback_elements.w]))
      (pullback.lift (f := simplicialNerveMap φ.collageMap) (coslice.π _) φ.cosliceMap
        φ.cosliceMap_π.symm) := by
  refine ⟨⟨pullback.hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ M.isPullback_elements.lift s.snd (s.fst ≫ N.elementsπ) ?_) ?_ ?_ ?_⟩⟩
  · simp [M.isPullback_elements.w]
  · simp
  · simpa using (congrArg (· ≫ pullback.fst _ _) s.condition).symm
  · intro s
    refine N.isPullback_elements.hom_ext ?_ (by simp)
    simpa using (congrArg (· ≫ pullback.snd _ _) s.condition).symm
  · intro s
    simp
  · intro s m h₁ h₂
    refine M.isPullback_elements.hom_ext (by simpa using h₂) ?_
    simp [← h₁]

/-- **A pointwise trivial fibration of copresheaves induces a trivial fibration of elements.** -/
theorem rlp_elementsMap (h : ∀ X, (monomorphisms SSet).rlp (φ.app X)) :
    (monomorphisms SSet).rlp φ.elementsMap := by
  refine (monomorphisms SSet).rlp.of_isPullback φ.isPullback_elementsMap.flip
    (mem_lift_map _ _ (coslice.rlp_monomorphisms_lift ?_ _))
  exact rlp_simplicialNerveMap _ (φ.mem_collageMap_map _ h) fun x ↦ ⟨x, rfl⟩

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- **A pointwise Kan fibration of copresheaves induces a left fibration of elements.** -/
theorem leftFibration_elementsMap (h : ∀ X, Fibration (φ.app X)) :
    LeftFibration φ.elementsMap := by
  have : InnerFibration (simplicialNerveMap φ.collageMap) :=
    innerFibration_simplicialNerveMap _ fun x y ↦
      ⟨φ.mem_collageMap_map (fibrations SSet) (fun X ↦ (h X).mem) x y⟩
  have := (mem_lift_map leftFibrations (p := simplicialNerveMap φ.collageMap)
    (by rw [Category.id_comp, coneMap_comp])
    (coslice.leftFibration_lift (simplicialNerveMap φ.collageMap) M.coneMap).mem)
  exact ⟨leftFibrations.of_isPullback φ.isPullback_elementsMap.flip this⟩

end Hom

/-! ### Elements of fibre products -/

namespace IsWidePullback

variable {I : Type w} {M P : SimplicialCopresheaf C} {N : I → SimplicialCopresheaf C}
  {ω : Hom M P} {φ : ∀ i, Hom M (N i)} {ψ : ∀ i, Hom (N i) P}

private lemma hom_ext (h : IsWidePullback ω φ ψ) {T : SSet.{max u v}}
    {f g : T ⟶ SimplicialNerve (Collage M)}
    (hφ : ∀ i, f ≫ simplicialNerveMap (φ i).collageMap = g ≫ simplicialNerveMap (φ i).collageMap)
    (hω : f ≫ simplicialNerveMap ω.collageMap = g ≫ simplicialNerveMap ω.collageMap) : f = g :=
  (h.existsUnique_hom (g ≫ simplicialNerveMap ω.collageMap)
    (fun i ↦ g ≫ simplicialNerveMap (φ i).collageMap) fun i ↦ by
      rw [Category.assoc, ← simplicialNerveMap_comp, h.collageMap_comp]).unique
    ⟨hφ, hω⟩ ⟨fun _ ↦ rfl, rfl⟩

lemma elementsMap_comp (h : IsWidePullback ω φ ψ) (i : I) :
    (φ i).elementsMap ≫ (ψ i).elementsMap = ω.elementsMap := by
  refine P.isPullback_elements.hom_ext (coslice.hom_ext ?_) (by simp)
  rw [Category.assoc, Hom.elementsMap_ι, Hom.elementsMap_ι, Hom.elementsMap_ι_assoc,
    Hom.homEquiv_comp_cosliceMap, ← Category.assoc, Hom.homEquiv_comp_cosliceMap,
    Hom.homEquiv_comp_cosliceMap, Category.assoc, ← simplicialNerveMap_comp, h.collageMap_comp]

/-- **The elements of a fibre product of copresheaves** are the fibre product of the elements. -/
theorem existsUnique_elements (h : IsWidePullback ω φ ψ) {T : SSet.{max u v}} (g : T ⟶ P.elements)
    (f : ∀ i, T ⟶ (N i).elements) (hf : ∀ i, f i ≫ (ψ i).elementsMap = g) :
    ∃! l : T ⟶ M.elements, (∀ i, l ≫ (φ i).elementsMap = f i) ∧ l ≫ ω.elementsMap = g := by
  have hπ (i : I) : f i ≫ (N i).elementsπ = g ≫ P.elementsπ := by
    rw [← hf i, Category.assoc, Hom.elementsMap_π]
  have hinr {A : SimplicialCopresheaf C} {T' : SSet.{max u v}} (k : T' ⟶ A.elements) :
      join.inr _ _ ≫ (coslice.homEquiv (k ≫ A.elementsι)).val =
        k ≫ A.elementsπ ≫ simplicialNerveMap A.collageι := by
    rw [← coslice.comp_π, Category.assoc, A.isPullback_elements.w]
  obtain ⟨l, ⟨hl, hlω⟩, hl'⟩ := h.existsUnique_hom (coslice.homEquiv (g ≫ P.elementsι)).val
    (fun i ↦ (coslice.homEquiv (f i ≫ (N i).elementsι)).val) fun i ↦ by
      rw [← Hom.homEquiv_comp_cosliceMap, Category.assoc, ← Hom.elementsMap_ι, reassoc_of% hf i]
  have h₁ : join.inl _ _ ≫ l = M.coneMap := h.hom_ext
    (fun i ↦ by rw [Category.assoc, hl, Hom.coneMap_comp, (coslice.homEquiv _).property])
    (by rw [Category.assoc, hlω, Hom.coneMap_comp, (coslice.homEquiv _).property])
  have h₂ : join.inr _ _ ≫ l = g ≫ P.elementsπ ≫ simplicialNerveMap M.collageι := h.hom_ext
    (fun i ↦ by
      rw [Category.assoc, hl, hinr, reassoc_of% hπ i, Category.assoc, Category.assoc,
        Hom.collageι_comp_nerveMap])
    (by rw [Category.assoc, hlω, hinr, Category.assoc, Category.assoc,
      Hom.collageι_comp_nerveMap])
  refine ⟨M.isPullback_elements.lift (coslice.homEquiv.symm ⟨l, h₁⟩) (g ≫ P.elementsπ) ?_,
    ⟨fun i ↦ ?_, ?_⟩, fun l' hl'' ↦ ?_⟩
  · rw [coslice.comp_π, Equiv.apply_symm_apply, h₂, Category.assoc]
  · refine (N i).isPullback_elements.hom_ext (coslice.hom_ext ?_) ?_
    · rw [Category.assoc, Hom.elementsMap_ι, IsPullback.lift_fst_assoc,
        Hom.homEquiv_comp_cosliceMap, Equiv.apply_symm_apply, hl]
    · rw [Category.assoc, Hom.elementsMap_π, IsPullback.lift_snd, hπ]
  · refine P.isPullback_elements.hom_ext (coslice.hom_ext ?_) ?_
    · rw [Category.assoc, Hom.elementsMap_ι, IsPullback.lift_fst_assoc,
        Hom.homEquiv_comp_cosliceMap, Equiv.apply_symm_apply, hlω]
    · rw [Category.assoc, Hom.elementsMap_π, IsPullback.lift_snd]
  · refine M.isPullback_elements.hom_ext (coslice.hom_ext ?_) ?_
    · rw [IsPullback.lift_fst, Equiv.apply_symm_apply]
      refine hl' _ ⟨fun i ↦ ?_, ?_⟩
      · rw [← Hom.homEquiv_comp_cosliceMap, Category.assoc, ← Hom.elementsMap_ι,
          reassoc_of% hl''.1 i]
      · rw [← Hom.homEquiv_comp_cosliceMap, Category.assoc, ← Hom.elementsMap_ι, reassoc_of% hl''.2]
    · rw [IsPullback.lift_snd, ← hl''.2, Category.assoc, Hom.elementsMap_π]

/-- **The elements of a fibre product of two copresheaves**: the case of a family indexed by
`Bool`. -/
theorem isPullback_elements {N : Bool → SimplicialCopresheaf C} {φ : ∀ i, Hom M (N i)}
    {ψ : ∀ i, Hom (N i) P} (h : IsWidePullback ω φ ψ) :
    IsPullback (φ true).elementsMap (φ false).elementsMap (ψ true).elementsMap
      (ψ false).elementsMap := by
  have key {T : SSet.{max u v}} (a : T ⟶ (N true).elements) (b : T ⟶ (N false).elements)
      (hab : a ≫ (ψ true).elementsMap = b ≫ (ψ false).elementsMap) :=
    h.existsUnique_elements (a ≫ (ψ true).elementsMap)
      (fun i ↦ match i with
        | true => a
        | false => b) fun i ↦ by
        cases i
        · exact hab.symm
        · rfl
  refine ⟨⟨by rw [h.elementsMap_comp, h.elementsMap_comp]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (key s.fst s.snd s.condition).choose)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.1.1 true)
    (fun s ↦ (key s.fst s.snd s.condition).choose_spec.1.1 false) fun s m h₁ h₂ ↦ ?_⟩⟩
  refine (key s.fst s.snd s.condition).choose_spec.2 m ⟨fun i ↦ ?_, ?_⟩
  · cases i
    · exact h₂
    · exact h₁
  · rw [← h.elementsMap_comp true, reassoc_of% h₁]

end IsWidePullback

end CategoryTheory.SimplicialCopresheaf
