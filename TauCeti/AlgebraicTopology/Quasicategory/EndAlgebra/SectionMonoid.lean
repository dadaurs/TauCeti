/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalMarkedFamily
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Weighted
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalComposition
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SegalUnstraightening

/-!
# The symmetric monoidal quasicategory of sections of a family

Let `X` be a strict family of symmetric monoidal quasicategories `D_t`, indexed by a category `T`.
The coCartesian sections `t ↦ d_t` of the family form a symmetric monoidal quasicategory, the limit
of the family, with the pointwise tensor product. We construct it as a family of functors to the
unstraightening of `X` over `N(Fin_* × T)`, and show that it has geometric realizations, computed
pointwise, if the unstraightening has them.

## Main definitions and results

* `SSet.markedFamily.symmetricMonoidal`: the general criterion.
* `SSet.sectionMonoid X` with projection `SSet.sectionMonoid.π X`: the symmetric monoidal
  quasicategory of coCartesian sections of `X`.

## References

* J. Lurie, *Higher Algebra*, §§2.1.3 and 3.3.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  Functor

open scoped Prod

namespace SSet

open InfinityOperad

/-- The Segal condition for a base change of a coCartesian fibration implies the Segal condition
for the fibration along the images of the edges. -/
theorem IsSegalAlong.map_of_isPullback {X' S' X S : SSet.{u}} {ι : Type u} {t : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {b : S' ⟶ S} [CoCartesianFibration p] [InnerFibration p']
    (sq : IsPullback t p' p b) {s : S' _⦋0⦌} {r : ι → S' _⦋0⦌} {e : ∀ i, Edge s (r i)}
    (h : IsSegalAlong p' e) : IsSegalAlong p fun i ↦ (e i).map b := by
  have T (i) : CoCartesianTransport p ((e i).map b) :=
    (CoCartesianFibration.exists_transport p _).some
  exact (isSegalAlong_iff _ _).2 ⟨T,
    (CoCartesianTransport.isCategoricalEquivalence_piFunctor_baseChange_iff T sq).1
      (h.isCategoricalEquivalence_piFunctor _)⟩

/-- **Families of functors to a family of symmetric monoidal quasicategories are symmetric
monoidal.** -/
theorem markedFamily.symmetricMonoidal {X B K : SSet.{u}} [B.Quasicategory] [K.Quasicategory]
    {q : X ⟶ B} [CoCartesianFibration q] {f : K ⊗ nerve FinPointed.{u} ⟶ B} {M : Set (K _⦋1⦌)}
    (h : ∀ (k : K _⦋0⦌) (n : FinPointed.{u}), IsSegalAlong q fun i : ULift.{u} (Fin n.len) ↦
      ((Edge.id k).tensor (nerve.edgeMk (FinPointed.ρ i.down))).map f) :
    SymmetricMonoidal (ι q f M ≫ ihomFamily.π q f) where
  isSegal := (isSegal_iff_isSegalAlong _).2 fun n ↦
    IsSegalAlong.reindex (isSegalAlong_π (M := M) (fun i : ULift.{u} (Fin n.len) ↦
      FinPointed.ρ i.down) fun k ↦ h k n) Equiv.ulift.symm

section Sections

variable {T : Type u} [SmallCategory T] (X : FinPointed.{u} × T ⥤ SSet.{u})

variable (T) in
/-- The exchange of the factors of `Fin_* × T`, on nerves. -/
noncomputable def sectionBase : nerve T ⊗ nerve FinPointed.{u} ⟶ nerve (FinPointed.{u} × T) :=
  (β_ _ _).hom ≫ (nerve.prodIso _ _).inv

variable (T) in
lemma sectionBase_def : sectionBase T = (β_ _ _).hom ≫ (nerve.prodIso FinPointed.{u} T).inv := (rfl)

/-- The edge of `Fin_* × T` at a morphism of `Fin_*` and an object of `T`. -/
lemma sectionBase_app_edge (t : T) {m n : FinPointed.{u}} (g : m ⟶ n) :
    (((Edge.id (nerveEquiv.symm t : (nerve T) _⦋0⦌)).tensor (nerve.edgeMk g)).map
      (sectionBase T)).edge =
      ((nerve.edgeMk g).map (nerveMap (CategoryTheory.Prod.sectL _ t))).edge := by
  have h : (nerve.prodIso FinPointed.{u} T).hom.app _ ((nerve.edgeMk g).map
      (nerveMap (CategoryTheory.Prod.sectL _ t))).edge =
        ((nerve.edgeMk g).edge, (Edge.id (nerveEquiv.symm t : (nerve T) _⦋0⦌)).edge) := by
    refine (congrArg ((nerve.prodIso FinPointed.{u} T).hom.app (op ⦋1⦌))
      (congrArg Edge.edge (nerve.edgeMk_map_nerveMap _ g))).trans ?_
    refine Eq.trans ?_ ((nerve.prodIso_hom_app_edgeMk_edge g (𝟙 t)).trans ?_)
    · rfl
    · rw [nerve.edgeMk_id]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (nerve.prodIso FinPointed.{u} T).hom_inv_id _) _)
  exact (congrArg ((nerve.prodIso FinPointed.{u} T).inv.app (op ⦋1⦌)) h).symm

/-- The value of `sectionBase` on vertices. -/
lemma sectionBase_app_vertex (t : T) (n : FinPointed.{u}) :
    (sectionBase T).app (op ⦋0⦌) ((nerveEquiv.symm t : (nerve T) _⦋0⦌), n.vertex) =
      (nerveMap (CategoryTheory.Prod.sectL _ t)).app (op ⦋0⦌) n.vertex :=
  (Edge.src_eq _).symm.trans ((congrArg ((nerve _).δ 1) (sectionBase_app_edge t (𝟙 n))).trans
    (Edge.src_eq _))

/-- The symmetric monoidal quasicategory of coCartesian sections of a family of symmetric
monoidal quasicategories. -/
noncomputable abbrev sectionMonoid : SSet.{u} :=
  markedFamily (weightedNerve.π X) (sectionBase T) Set.univ

/-- The projection of the symmetric monoidal quasicategory of coCartesian sections. -/
noncomputable abbrev sectionMonoid.π : sectionMonoid X ⟶ nerve FinPointed.{u} :=
  markedFamily.ι (weightedNerve.π X) (sectionBase T) Set.univ ≫ ihomFamily.π _ _

variable [∀ l, Quasicategory (X.obj l)] {X}

/-- **Coherent sections of a family of symmetric monoidal quasicategories** form a symmetric
monoidal quasicategory. -/
theorem sectionMonoid.symmetricMonoidal
    (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X)) :
    SymmetricMonoidal (sectionMonoid.π X) := by
  refine markedFamily.symmetricMonoidal fun k n ↦ ?_
  obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective k
  have (m : FinPointed.{u}) : Quasicategory ((CategoryTheory.Prod.sectL _ t ⋙ X).obj m) :=
    inferInstanceAs (Quasicategory (X.obj (m, t)))
  have := (hX t).symmetricMonoidal_π
  have h₁ := (isSegal_iff_isSegalAlong _).1 (SymmetricMonoidal.isSegal
    (p := weightedNerve.π (CategoryTheory.Prod.sectL _ t ⋙ X))) n
  have h₂ := IsSegalAlong.map_of_isPullback
    (weightedNerve.isPullback_baseChange X (CategoryTheory.Prod.sectL _ t)) (h₁.reindex Equiv.ulift)
  refine h₂.congr (sectionBase_app_vertex t n).symm fun i ↦ ?_
  exact (sectionBase_app_edge t (FinPointed.ρ i.down)).symm

omit [∀ l, Quasicategory (X.obj l)] in
/-- Coherent sections have geometric realizations if the family has them; they are computed
pointwise. -/
theorem sectionMonoid.hasFiberwiseRealizations [CoCartesianFibration (weightedNerve.π X)]
    (hX : HasFiberwiseRealizations (weightedNerve.π X)) :
    HasFiberwiseRealizations (sectionMonoid.π X) := by
  refine hasFiberwiseColimits_iff.2 fun z d hd ↦ ?_
  obtain ⟨ψ, h₁, h₂, h₃, -⟩ := markedFamily.exists_isColimitCocone_evalAt hX d hd
  exact ⟨ψ, h₁, h₂, h₃⟩

end Sections

end SSet

end
