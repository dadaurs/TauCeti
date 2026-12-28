/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.CoCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Fiber
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
public import TauCeti.AlgebraicTopology.SimplicialNerve.Transformation

/-!
# The Segal condition for the simplicial category of multilinear functors

We show that the projection from the simplicial nerve of `MultilinearOperators K P` to the nerve of
the category of finite pointed sets satisfies the Segal condition.

The transport along the inert projection `ρ i : ⟨m⟩ ⟶ ⟨1⟩` is given by the simplicial natural
transformation whose value on `A₁, …, Aₘ` is the identity of `A i`, regarded as a morphism from
`A₁, …, Aₘ` to `A i` over `ρ i`.

## Main results

* `SSet.MultilinearOperators.isSegal`.
* `SSet.MultilinearOperators.underlyingIso`: the fiber over `⟨1⟩`.

## References

* J. Lurie, *Higher Algebra*, Proposition 4.8.1.3.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve Limits

namespace SSet.MultilinearOperators

variable {ι : Type w'} {K : ι → SSet.{u}} {P : SSet.{u} → Prop}
  {PQ : ObjectProperty QCat.{u}} {W : QCat.FunctorProperty.{u}} [W.IsMultiplicative]
  [hL : IsLinearPart K P PQ W]

instance {m : FinPointed.{u}} (i : Fin m.len) (l : Fin (FinPointed.mk.{u} 1).len) :
    Subsingleton (FinPointed.Hom.Over (FinPointed.ρ i) l) := by
  have key (j : FinPointed.Hom.Over (FinPointed.ρ i) l) : j.val = i := by
    by_contra h
    have h' := j.property
    rw [FinPointed.ρ_toFun, ite_eq_right fun h' ↦ h (Fin.succ_injective _ h')] at h'
    exact (Fin.succ_ne_zero l) h'.symm
  exact ⟨fun j k ↦ Subtype.ext ((key j).trans (key k).symm)⟩

/-- The element over the element of `⟨1⟩` other than the base point. -/
abbrev overρ {m : FinPointed.{u}} (i : Fin m.len) (l : Fin (FinPointed.mk.{u} 1).len) :
    FinPointed.Hom.Over (FinPointed.ρ i) l :=
  ⟨i, (FinPointed.ρ_toFun_self i).trans (congrArg Fin.succ (Subsingleton.elim (0 : Fin 1) l))⟩

/-- The projection to a term of a sequence. -/
@[expose]
def inertMk (m : FinPointed.{u}) (A : Power (Fin m.len) (Linear PQ W)) (i : Fin m.len) :
    ofPower (K := K) (P := P) m A ⟶ ofPower (.mk 1) ⟨fun _ ↦ A.obj i⟩ :=
  ⟨FinPointed.ρ i, fun l ↦
    ⟨projSimplex (fun j : FinPointed.Hom.Over (FinPointed.ρ i) l ↦ (A.obj j.val).toSSet)
      (overρ i l) _, projSimplex_mem
        (fun j : FinPointed.Hom.Over (FinPointed.ρ i) l ↦ (A.obj j.val).toSSet) (overρ i l) _⟩⟩

lemma isUniversal_inertMk (m : FinPointed.{u}) (A : Power (Fin m.len) (Linear PQ W))
    (i : Fin m.len) : IsUniversal (inertMk (K := K) (P := P) m A i) := by
  intro l
  refine (congrArg (ColimitSketch.IsLocalEquivalence
    (X := .pi fun j : FinPointed.Hom.Over (FinPointed.ρ i) l ↦ .ofSSet K (A.obj j.val).toSSet)
    (Y := .ofSSet K (A.obj i).toSSet)) ?_).mpr (isLocalEquivalence_proj
      (fun j : FinPointed.Hom.Over (FinPointed.ρ i) l ↦ (A.obj j.val).toSSet) (overρ i l) K)
  exact ihomObj₀Equiv_projSimplex _ (overρ i l)

/-- The projections to a term form a simplicial natural transformation. -/
noncomputable def inertTransformation (m : FinPointed.{u}) (i : Fin m.len) :
    SimplicialTransformation (embedding (K := K) (P := P) (PQ := PQ) (W := W) m)
      ((Power.lift fun _ ↦ Power.eval i).comp SSet (embedding (.mk 1))) where
  app A := inertMk m A i
  naturality A B := by
    ext n x
    refine congrArg (Sigma.mk (FinPointed.ρ i)) (funext fun l ↦ Subtype.ext ?_)
    rfl

variable (K P) in
/-- The projection of the simplicial nerve. -/
noncomputable abbrev proj : SimplicialNerve (MultilinearOperators K P) ⟶ nerve FinPointed.{u + 1} :=
  projection (toFinPointed K P)

variable (K P PQ W) in
/-- The fiber over `⟨n⟩` is a power. -/
noncomputable def fiberIso (n : FinPointed.{u + 1}) :
    SimplicialNerve (Power (Fin n.len) (Linear PQ W)) ≅ fiber (proj K P) n.vertex :=
  (exists_iso_fiber (.mk n.len)).choose

lemma fiberIso_hom_ι (n : FinPointed.{u + 1}) :
    (fiberIso K P PQ W n).hom ≫ (fiber (proj K P) n.vertex).ι =
      simplicialNerveMap (embedding (.mk n.len)) :=
  (exists_iso_fiber (.mk n.len)).choose_spec

lemma fiberIso_inv_nerveMap (n : FinPointed.{u + 1}) :
    (fiberIso K P PQ W n).inv ≫ simplicialNerveMap (embedding (.mk n.len)) =
      (fiber (proj K P) n.vertex).ι := by
  rw [Iso.inv_comp_eq, fiberIso_hom_ι]

variable [IsColimitClass K P]

variable (K P PQ W) in
/-- The transport along an inert projection. -/
@[expose]
noncomputable def transport (n : FinPointed.{u + 1}) (i : Fin n.len) :
    CoCartesianTransport (proj K P) (nerve.edgeMk (FinPointed.ρ i)) where
  functor := (fiberIso K P PQ W n).inv ≫
    simplicialNerveMap (Power.lift fun _ ↦ Power.eval i) ≫ (fiberIso K P PQ W (.mk 1)).hom
  homotopy := (fiberIso K P PQ W n).inv ▷ Δ[1] ≫ (inertTransformation (.mk n.len) i).homotopy
  ι₀_homotopy := by
    refine (ι₀_comp_assoc _ _).trans ?_
    refine (congrArg (_ ≫ ·) (SimplicialTransformation.ι₀_homotopy _)).trans ?_
    exact fiberIso_inv_nerveMap n
  ι₁_homotopy := by
    refine (ι₁_comp_assoc _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((SimplicialTransformation.ι₁_homotopy _).trans
      (simplicialNerveMap_comp _ _))).trans ?_
    refine Eq.trans ?_ (congrArg (fun k ↦ (fiberIso K P PQ W n).inv ≫
      simplicialNerveMap (Power.lift fun _ ↦ Power.eval i) ≫ k) (fiberIso_hom_ι (.mk 1))).symm
    rfl
  homotopy_comp := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((inertTransformation (.mk n.len) i).homotopy_projection
      (toFinPointed K P) (b := n) (b' := .mk 1) (FinPointed.ρ i) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun A B y ↦ ?_) (fun A B y ↦ ?_) fun A ↦ ?_)).trans ?_
    · rw [homEquiv'_symm_apply]
      rfl
    · rw [homEquiv'_symm_apply]
      rfl
    · refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact FinPointed.Hom.ext (funext fun j ↦
        (FinPointed.ρ_toFun (n := .mk n.len) i j).trans (FinPointed.ρ_toFun i j).symm)
    · exact whiskerRight_snd_assoc _ _ _
  isCoCartesian x := by
    obtain ⟨A, hA⟩ := (vertexEquiv _).symm.surjective ((fiberIso K P PQ W n).inv.app _ x)
    have h : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (const x) (𝟙 Δ[1]) ≫
        (fiberIso K P PQ W n).inv ▷ Δ[1] ≫ (inertTransformation (.mk n.len) i).homotopy) =
          (SimplicialNerve.edgeMk (inertMk (K := K) (P := P) (.mk n.len) A i)).edge := by
      rw [lift_whiskerRight_assoc, const_comp, ← hA]
      exact (inertTransformation (.mk n.len) i).homotopy_edge A
    exact (isCoCartesian_edgeMk _ (isUniversal_inertMk (.mk n.len) A i)).of_edge_eq h.symm

lemma transport_functor (n : FinPointed.{u + 1}) (i : Fin n.len) :
    (transport K P PQ W n i).functor = (fiberIso K P PQ W n).inv ≫
      simplicialNerveMap (Power.lift fun _ ↦ Power.eval i) ≫ (fiberIso K P PQ W (.mk 1)).hom :=
  rfl

variable (PQ W) in
/-- The evaluation of families with one member. -/
instance isIso_eval : IsIso (simplicialNerveMap (Power.eval (C := Linear PQ W) (0 : Fin 1))) := by
  let A : Fin 1 → SSet.{u + 1} := fun _ ↦ SimplicialNerve (Linear PQ W)
  have : IsIso (piObj.proj A 0) :=
    ⟨piObj.unarySection A 0, piObj.proj_unarySection A 0, piObj.unarySection_proj A 0⟩
  exact inferInstanceAs (IsIso ((Power.nerveIso (Fin 1) (Linear PQ W)).hom ≫ piObj.proj A 0))

variable (K P PQ W) in
omit [IsColimitClass K P] in
/-- **The underlying quasicategory.** The fiber over `⟨1⟩` is the simplicial nerve of the simplicial
category of quasicategories with colimits and functors preserving them. -/
noncomputable def underlyingIso :
    SimplicialNerve (Linear PQ W) ≅ fiber (proj K P) (FinPointed.mk 1).vertex :=
  (asIso (simplicialNerveMap (Power.eval (C := Linear PQ W) (0 : Fin 1)))).symm ≪≫
    fiberIso K P PQ W (.mk 1)

omit [IsColimitClass K P] in
/-- A functor to the underlying quasicategory as a functor to the fiber over `⟨1⟩`. -/
lemma simplicialNerveMap_underlyingIso_hom {D : Type (u + 1)} [Category.{u} D]
    [SimplicialCategory D] (F : EnrichedFunctor SSet.{u} D (Linear PQ W)) :
    simplicialNerveMap F ≫ (underlyingIso K P PQ W).hom =
      simplicialNerveMap (Power.lift fun _ : Fin 1 ↦ F) ≫ (fiberIso K P PQ W (.mk 1)).hom := by
  have h : simplicialNerveMap (Power.lift fun _ : Fin 1 ↦ F) ≫
      simplicialNerveMap (Power.eval (0 : Fin 1)) = simplicialNerveMap F :=
    (simplicialNerveMap_comp _ _).symm
  rw [← h, Category.assoc]
  exact congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc
    (simplicialNerveMap (Power.eval (C := Linear PQ W) (0 : Fin 1))) _)

/-- The Segal map is an isomorphism. -/
lemma isIso_piFunctor (n : FinPointed.{u + 1}) :
    IsIso (CoCartesianTransport.piFunctor (transport K P PQ W n)) := by
  let θ : (fiber (proj K P) (FinPointed.mk 1).vertex : SSet) ⟶ SimplicialNerve (Linear PQ W) :=
    (fiberIso K P PQ W (.mk 1)).inv ≫ simplicialNerveMap (Power.eval (0 : Fin 1))
  let A : Fin n.len → SSet.{u + 1} := fun _ ↦ SimplicialNerve (Linear PQ W)
  let hA : IsLimit (Fan.mk (piObj A) (piObj.proj A)) := Fan.IsLimit.mk _
    (fun s ↦ piObj.lift s.proj) (fun _ _ ↦ rfl) fun _ _ h ↦ piObj.hom_ext h
  let c : piObj A ≅ ∏ᶜ A := hA.conePointUniqueUpToIso (limit.isLimit _)
  have hc (i) : c.hom ≫ Pi.π A i = piObj.proj A i :=
    hA.conePointUniqueUpToIso_hom_comp (limit.isLimit _) ⟨i⟩
  have h : CoCartesianTransport.piFunctor (transport K P PQ W n) ≫ Limits.Pi.map (fun _ ↦ θ) =
      (fiberIso K P PQ W n).inv ≫ (Power.nerveIso _ _).hom ≫ c.hom := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    have h₁ : (transport K P PQ W n i).functor ≫ θ =
        (fiberIso K P PQ W n).inv ≫ (Power.nerveIso _ _).hom ≫ piObj.proj A i := by
      have h₂ : simplicialNerveMap (Power.lift fun _ : Fin 1 ↦ Power.eval (C := Linear PQ W) i) ≫
          simplicialNerveMap (Power.eval 0) = simplicialNerveMap (Power.eval i) :=
        (simplicialNerveMap_comp _ _).symm
      rw [transport_functor, Category.assoc, Category.assoc]
      refine (congrArg (fun k ↦ _ ≫ _ ≫ k) (Iso.hom_inv_id_assoc _ _)).trans ?_
      rw [h₂]
      rfl
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (Limits.Pi.map_π _ _)).trans ?_
    refine (CoCartesianTransport.piFunctor_π_assoc _ _ _).trans (h₁.trans ?_)
    refine .trans ?_ (Category.assoc _ _ _).symm
    refine .trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm
    rw [hc]
  have : IsIso (CoCartesianTransport.piFunctor (transport K P PQ W n) ≫
      Limits.Pi.map (fun _ ↦ θ)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Limits.Pi.map (fun _ ↦ θ))

variable (K P PQ W) in
include hL in
/-- **The Segal condition.** -/
theorem isSegal : IsSegal (proj K P) :=
  (isSegal_iff _).2 fun n ↦ ⟨transport K P PQ W n, by
    have := isIso_piFunctor (K := K) (P := P) (PQ := PQ) (W := W) n
    exact @QCat.IsCategoricalEquivalence.of_isIso ⟨_, inferInstance⟩ ⟨_, inferInstance⟩ _
      ⟨ObjectProperty.homMk (inv (CoCartesianTransport.piFunctor (transport K P PQ W n))),
        ObjectProperty.hom_ext _
          (IsIso.hom_inv_id (CoCartesianTransport.piFunctor (transport K P PQ W n))),
        ObjectProperty.hom_ext _
          (IsIso.inv_hom_id (CoCartesianTransport.piFunctor (transport K P PQ W n)))⟩⟩

end SSet.MultilinearOperators

end
