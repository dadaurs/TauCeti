/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.NerveMap
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Adjunction
public import TauCeti.Condensed.Light.SolidSpectra.NullSequences

/-!
# The image of null sequences under an exact functor

Let `G : C ⟶ C'` be a right adjoint between stable quasicategories, and let `M` and `M'` be functors
from light profinite sets to `C` and `C'`. Suppose that `G` takes the convergent sequences in `M`
over `T` to the convergent sequences in `M'` over `T'`. Then `G` takes null sequences to null
sequences, and `1 - σ*` to `1 - σ*`.

## Main results

* `LightProfinite.nonempty_iso_map_nullSequencesShift`
* `LightProfinite.nonempty_iso_map_nullSequencesShift_of_comp`
* `LightProfinite.nonempty_iso_map_nullSequencesShift_of_tensorLeft`
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet
  TauCeti

namespace LightProfinite

open HomotopyCategory

variable {C C' : QCat.{u + 1}} [C.obj.IsStable] [C'.obj.IsStable] {F : C' ⟶ C} {G : C ⟶ C'}

/-- **Null sequences and exact functors.** Let `G` be a right adjoint between stable
quasicategories. Suppose given isomorphisms `α : G(M(C × T)) ≅ M'(C × T')` and
`β : G(M(T)) ≅ M'(T')` in the homotopy category which are compatible with restriction to the limit
point and with the shift. Then `G` takes the endomorphism `1 - σ*` of the null sequences in `M` over
`T` to the endomorphism `1 - σ*` of the null sequences in `M'` over `T'`. -/
theorem nonempty_iso_map_nullSequencesShift (adj : Bicategory.Adjunction F G)
    {M : nerve LightProfinite.{u}ᵒᵖ ⟶ C.obj} {M' : nerve LightProfinite.{u}ᵒᵖ ⟶ C'.obj}
    {T T' : LightProfinite.{u}}
    (α : (mapHomotopyCategory G.hom).obj ((ofNerveMap M).obj (op (liftedSequence ⊗ T))) ≅
      (ofNerveMap M').obj (op (liftedSequence ⊗ T')))
    (β : (mapHomotopyCategory G.hom).obj ((ofNerveMap M).obj (op T)) ≅
      (ofNerveMap M').obj (op T'))
    (h : (mapHomotopyCategory G.hom).map ((ofNerveMap M).map (sequenceLimit T).op) ≫ β.hom =
      α.hom ≫ (ofNerveMap M').map (sequenceLimit T').op)
    (h' : (mapHomotopyCategory G.hom).map ((ofNerveMap M).map (natShift ▷ T).op) ≫ α.hom =
      α.hom ≫ (ofNerveMap M').map (natShift ▷ T').op) :
    Nonempty (Arrow.mk ((mapHomotopyCategory G.hom).map (𝟙 _ - nullSequencesShift M T)) ≅
      Arrow.mk (𝟙 _ - nullSequencesShift M' T')) := by
  let H := mapHomotopyCategory G.hom
  have : H.Additive := adj.additive_mapHomotopyCategory_rightAdjoint
  have := adj.mapHomotopyCategory.rightAdjoint_preservesLimits
  have : Mono (H.map (nullSequencesι M T)) := inferInstance
  obtain ⟨O, t, z, -, hN⟩ := exists_isBicartesian_nullSequencesι M T
  obtain ⟨O', t', z', -, hN'⟩ := exists_isBicartesian_nullSequencesι M' T'
  obtain ⟨φ, hφ, -⟩ := hN'.exists_lift (p := H.map (nullSequencesι M T) ≫ α.hom) (q := 0) (by
    rw [Category.assoc, ← h, ← Functor.map_comp_assoc, nullSequencesι_comp_map_sequenceLimit,
      Functor.map_zero, zero_comp, zero_comp])
  obtain ⟨ψ, hψ, -⟩ := (adj.rightAdjoint_isBicartesian_map hN).exists_lift
    (p := nullSequencesι M' T' ≫ α.inv) (q := 0) (by
      rw [← cancel_mono β.hom, Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc,
        nullSequencesι_comp_map_sequenceLimit, zero_comp, zero_comp])
  have h₁ : φ ≫ ψ = 𝟙 _ := by
    rw [← cancel_mono (H.map (nullSequencesι M T)), Category.assoc, hψ, reassoc_of% hφ,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  have h₂ : ψ ≫ φ = 𝟙 _ := by
    rw [← cancel_mono (nullSequencesι M' T'), Category.assoc, hφ, reassoc_of% hψ,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  have h₃ : H.map (nullSequencesShift M T) ≫ φ = φ ≫ nullSequencesShift M' T' := by
    rw [← cancel_mono (nullSequencesι M' T'), Category.assoc, hφ, Category.assoc,
      nullSequencesShift_ι, reassoc_of% hφ, ← h', ← Functor.map_comp_assoc, nullSequencesShift_ι,
      Functor.map_comp_assoc]
  have : IsIso φ := ⟨ψ, h₁, h₂⟩
  have h₄ : H.map (𝟙 _ - nullSequencesShift M T) ≫ φ = φ ≫ (𝟙 _ - nullSequencesShift M' T') := by
    rw [Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp, Preadditive.comp_sub,
      h₃, Category.id_comp, Category.comp_id]
  exact ⟨Arrow.isoMk (asIso φ) (asIso φ) h₄.symm⟩

/-- If `M ≫ G` and `M'` are equivalent, then `G` takes the endomorphism `1 - σ*` of null sequences
in `M` over `T` to the one of null sequences in `M'` over `T`. -/
theorem nonempty_iso_map_nullSequencesShift_of_comp (adj : Bicategory.Adjunction F G)
    {M : nerve LightProfinite.{u}ᵒᵖ ⟶ C.obj} {M' : nerve LightProfinite.{u}ᵒᵖ ⟶ C'.obj}
    (h : EquivalentFunctors (M ≫ G.hom) M') (T : LightProfinite.{u}) :
    Nonempty (Arrow.mk ((mapHomotopyCategory G.hom).map (𝟙 _ - nullSequencesShift M T)) ≅
      Arrow.mk (𝟙 _ - nullSequencesShift M' T)) := by
  obtain ⟨γ⟩ := h.nonempty_iso_ofNerveMap
  have hγ {X Y : LightProfinite.{u}ᵒᵖ} (f : X ⟶ Y) :
      (mapHomotopyCategory G.hom).map ((ofNerveMap M).map f) ≫ γ.hom.app Y =
        γ.hom.app X ≫ (ofNerveMap M').map f := by
    rw [mapHomotopyCategory_map_ofNerveMap_map]
    exact γ.hom.naturality f
  exact nonempty_iso_map_nullSequencesShift adj (γ.app _) (γ.app _) (hγ _) (hγ _)

/-- If `G(M(S))` and `M'(T × S)` are naturally equivalent, then `G` takes the endomorphism `1 - σ*`
of null sequences in `M` over the point to the one of null sequences in `M'` over `T`. -/
theorem nonempty_iso_map_nullSequencesShift_of_tensorLeft (adj : Bicategory.Adjunction F G)
    {M : nerve LightProfinite.{u}ᵒᵖ ⟶ C.obj} {M' : nerve LightProfinite.{u}ᵒᵖ ⟶ C'.obj}
    {T : LightProfinite.{u}}
    (h : EquivalentFunctors (M ≫ G.hom) (nerveMap (tensorLeft T).op ≫ M')) :
    Nonempty (Arrow.mk ((mapHomotopyCategory G.hom).map
        (𝟙 _ - nullSequencesShift M (𝟙_ LightProfinite.{u}))) ≅
      Arrow.mk (𝟙 _ - nullSequencesShift M' T)) := by
  obtain ⟨γ'⟩ := h.nonempty_iso_ofNerveMap
  let γ : ofNerveMap M ⋙ mapHomotopyCategory G.hom ≅ (tensorLeft T).op ⋙ ofNerveMap M' :=
    eqToIso (ofNerveMap_comp M G.hom).symm ≪≫ γ' ≪≫ ofNerveMapNerveMapCompIso _ _
  have hγ {X Y : LightProfinite.{u}ᵒᵖ} (f : X ⟶ Y) :
      (mapHomotopyCategory G.hom).map ((ofNerveMap M).map f) ≫ γ.hom.app Y =
        γ.hom.app X ≫ (ofNerveMap M').map ((tensorLeft T).op.map f) := γ.hom.naturality f
  -- The isomorphisms `X × T ≅ T × (X × pt)` and `T ≅ T × pt`.
  let c (X : LightProfinite.{u}) : X ⊗ T ≅ T ⊗ (X ⊗ 𝟙_ _) :=
    { hom := lift (snd _ _) (lift (fst _ _) (toUnit _))
      inv := lift (snd _ _ ≫ fst _ _) (fst _ _)
      hom_inv_id := by ext : 1 <;> simp
      inv_hom_id := by
        ext : 1
        · simp
        · ext : 1
          · simp
          · exact toUnit_unique _ _ }
  let a (X : LightProfinite.{u}) : (mapHomotopyCategory G.hom).obj
      ((ofNerveMap M).obj (op (X ⊗ 𝟙_ _))) ≅ (ofNerveMap M').obj (op (X ⊗ T)) :=
    γ.app (op (X ⊗ 𝟙_ _)) ≪≫ (ofNerveMap M').mapIso (c X).op
  let b : (mapHomotopyCategory G.hom).obj ((ofNerveMap M).obj (op (𝟙_ _))) ≅
      (ofNerveMap M').obj (op T) :=
    γ.app (op (𝟙_ _)) ≪≫ (ofNerveMap M').mapIso (ρ_ T).symm.op
  -- Morphisms compatible with the isomorphisms `c` and `ρ` have the same images.
  have key {X Y Z : LightProfinite.{u}} {f : X ⟶ Y} {g : Z ⟶ T ⊗ Y} {g' : Z ⟶ T ⊗ X}
      (hf : g = g' ≫ T ◁ f) : (mapHomotopyCategory G.hom).map ((ofNerveMap M).map f.op) ≫
        γ.hom.app (op X) ≫ (ofNerveMap M').map g'.op =
          γ.hom.app (op Y) ≫ (ofNerveMap M').map g.op := by
    rw [reassoc_of% hγ, ← Functor.map_comp, hf]
    rfl
  refine nonempty_iso_map_nullSequencesShift adj (a _) b ?_ ?_
  · refine (key (g := sequenceLimit T ≫ (c _).hom) (g' := (ρ_ T).inv) ?_).trans ?_
    · ext : 1
      · simp [c]
      · ext : 1
        · simp only [Category.assoc, lift_snd, lift_fst, whiskerLeft_snd, c]
          rw [rightUnitor_inv_snd_assoc]
          exact sequenceLimit_fst_eq_comp T (toUnit T)
        · exact toUnit_unique _ _
    · refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (γ.hom.app _ ≫ ·) ((ofNerveMap M').map_comp (c _).hom.op _)
  · refine (key (g := natShift ▷ T ≫ (c _).hom) (g' := (c _).hom) ?_).trans ?_
    · ext : 1
      · simp [c]
      · ext : 1
        · simp [c]
        · exact toUnit_unique _ _
    · refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (γ.hom.app _ ≫ ·) ((ofNerveMap M').map_comp (c _).hom.op _)

end LightProfinite

end
