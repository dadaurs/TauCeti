/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyPostcomposition
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Commutative algebras as sections

Let `q : C^⊗ ⟶ N(Fin_*)` be a map of simplicial sets. A commutative algebra is a section of `q`
which sends inert maps to coCartesian edges, and a map of commutative algebras is a homotopy of
sections over `N(Fin_*)`. We also show that a homotopy between two sections lies over `N(Fin_*)` as
soon as its component at `⟨1⟩` is an equivalence, since the identity functor of `Fin_*` has no
nontrivial automorphisms.

## Main definitions

* `SSet.algebraFunctors.toSection`: the section given by a commutative algebra.

## Main results

* `SSet.algebraFunctors.exists_toSection_eq`: the sections which are commutative algebras.
* `SSet.algebraFunctors.exists_edge`: maps of commutative algebras from homotopies.
* `SSet.homotopy_h_eq_fst`: homotopies from the identity of `N(Fin_*)` to itself.
* `SSet.homotopy_h_eq_fst_fst`: homotopies from a projection to `N(Fin_*)` to itself.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.FinPointed

namespace SSet

/-- A homotopy between equal maps to a strict Segal simplicial set is constant if its components are
degenerate. -/
theorem Homotopy.h_eq_of_component {W S : SSet.{u}} [IsStrictSegal S] {p : W ⟶ S}
    (H : Homotopy p p) (hk : ∀ w, (H.component w).edge = (Edge.id (p.app _ w)).edge) :
    H.h = fst _ _ ≫ p := by
  let φ : Edge (X := (Δ[1] : SSet.{u})) _ _ := .mk' (yonedaEquiv (𝟙 Δ[1]))
  have hc (k : W _⦋0⦌) : (((Edge.id k).tensor φ).map H.h).edge = (H.component k).edge := by
    rw [Homotopy.component_edge, yonedaEquiv_comp, Edge.map_edge]
    exact congrArg (H.h.app _) (Prod.ext (yonedaEquiv_const_one k).symm rfl)
  have h₀ (e : W _⦋1⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌) (ht : ∀ i, t i = 0) :
      H.h.app _ ((e, t) : (W ⊗ Δ[1] : SSet.{u}) _⦋1⦌) = p.app _ e :=
    (congrArg (H.h.app _) (Prod.ext (ι₀_app_fst _).symm (stdSimplex.ext _ _ fun i ↦ by
      rw [ι₀_app_snd_apply]; exact ht i))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ _) e)
  have h₁ (e : W _⦋1⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌) (ht : ∀ i, t i = 1) :
      H.h.app _ ((e, t) : (W ⊗ Δ[1] : SSet.{u}) _⦋1⦌) = p.app _ e :=
    (congrArg (H.h.app _) (Prod.ext (ι₁_app_fst _).symm (stdSimplex.ext _ _ fun i ↦ by
      rw [ι₁_app_snd_apply]; exact ht i))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ _) e)
  have hφ₁ (i) : (Edge.id ((Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[1])))).edge i = 1 := by
    fin_cases i <;> rfl
  refine IsStrictSegal.hom_ext fun ⟨e, t⟩ ↦ ?_
  by_cases ht₀ : t 1 = 0
  · exact h₀ e t fun i ↦ le_antisymm
      (((stdSimplex.asOrderHom t).monotone (Fin.le_last i)).trans ht₀.le) (Fin.zero_le _)
  by_cases ht₁ : t 0 = 1
  · exact h₁ e t fun i ↦ le_antisymm (Fin.le_last _)
      (ht₁.ge.trans ((stdSimplex.asOrderHom t).monotone (Fin.zero_le i)))
  obtain rfl : t = φ.edge := stdSimplex.ext _ _ fun i ↦ by
    fin_cases i
    · exact by_contra fun h ↦ ht₁ (Fin.eq_one_of_ne_zero _ h)
    · exact Fin.eq_one_of_ne_zero _ ht₀
  have T₁ := ((Edge.CompStruct.idComp (.mk' e)).tensor (.compId φ)).map H.h
  refine T₁.edge_eq_of_isStrictSegal (Edge.CompStruct.idComp ((Edge.mk' e).map p)) ?_
    ((h₁ _ _ hφ₁).trans (Edge.map_edge _ _).symm)
  exact (hc _).trans (hk _)

/-- A homotopy from the identity of `N(Fin_*)` to itself is constant if its component at `⟨1⟩` is
an equivalence. -/
theorem homotopy_h_eq_fst (H : Homotopy (𝟙 (nerve FinPointed.{u})) (𝟙 _))
    (h : (H.component (FinPointed.mk 1).vertex).IsEquivalence) : H.h = fst _ _ := by
  let φ : Edge (X := (Δ[1] : SSet.{u})) _ _ := .mk' (yonedaEquiv (𝟙 Δ[1]))
  have hc (k : (nerve FinPointed.{u}) _⦋0⦌) :
      (((Edge.id k).tensor φ).map H.h).edge = (H.component k).edge := by
    rw [Homotopy.component_edge, yonedaEquiv_comp, Edge.map_edge]
    exact congrArg (H.h.app _) (Prod.ext (yonedaEquiv_const_one k).symm rfl)
  have h₀ (e : (nerve FinPointed.{u}) _⦋1⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌) (ht : ∀ i, t i = 0) :
      H.h.app _ ((e, t) : (nerve FinPointed.{u} ⊗ Δ[1] : SSet.{u}) _⦋1⦌) = e :=
    (congrArg (H.h.app _) (Prod.ext (ι₀_app_fst _).symm (stdSimplex.ext _ _ fun i ↦ by
      rw [ι₀_app_snd_apply]; exact ht i))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ _) e)
  have h₁ (e : (nerve FinPointed.{u}) _⦋1⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌) (ht : ∀ i, t i = 1) :
      H.h.app _ ((e, t) : (nerve FinPointed.{u} ⊗ Δ[1] : SSet.{u}) _⦋1⦌) = e :=
    (congrArg (H.h.app _) (Prod.ext (ι₁_app_fst _).symm (stdSimplex.ext _ _ fun i ↦ by
      rw [ι₁_app_snd_apply]; exact ht i))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ _) e)
  have hφ₀ (i) : (Edge.id ((Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 Δ[1])))).edge i = 0 := by
    fin_cases i <;> rfl
  have hφ₁ (i) : (Edge.id ((Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[1])))).edge i = 1 := by
    fin_cases i <;> rfl
  choose β hβ using fun n : FinPointed.{u} ↦ nerve.edgeMk_surjective
    (H.component n.vertex : Edge n.vertex n.vertex)
  have hinj {n m : FinPointed.{u}} {f g : n ⟶ m}
      (h : (nerve.edgeMk f).edge = (nerve.edgeMk g).edge) : f = g := by
    rw [← nerve.homEquiv_edgeMk f, Edge.ext h, nerve.homEquiv_edgeMk]
  -- The components of `H` are natural.
  have hn {n m : FinPointed.{u}} (f : n ⟶ m) : β n ≫ f = f ≫ β m := by
    have T₁ := ((Edge.CompStruct.idComp (nerve.edgeMk f)).tensor (.compId φ)).map H.h
    have T₂ := ((Edge.CompStruct.compId (nerve.edgeMk f)).tensor (.idComp φ)).map H.h
    obtain ⟨S₁⟩ := (nerve.nonempty_compStruct_iff (β n) f _).2 rfl
    obtain ⟨S₂⟩ := (nerve.nonempty_compStruct_iff f (β m) _).2 rfl
    refine hinj ((S₁.edge_eq_of_isStrictSegal T₁ ?_ ?_).trans
      (T₂.edge_eq_of_isStrictSegal S₂ ?_ ?_))
    · exact (congrArg Edge.edge (hβ n)).trans (hc _).symm
    · exact (h₁ _ _ hφ₁).symm
    · exact h₀ _ _ hφ₀
    · exact (hc _).trans (congrArg Edge.edge (hβ m)).symm
  have hone : β (FinPointed.mk 1) = 𝟙 _ := by
    have : IsIso (β (FinPointed.mk 1)) := (nerve.isEquivalence_edgeMk_iff _).1 (by rwa [hβ])
    have h' := congrArg (fun f : FinPointed.mk 1 ⟶ FinPointed.mk 1 ↦ f.toFun 1)
      (IsIso.hom_inv_id (β (FinPointed.mk 1)))
    refine FinPointed.hom_ext fun i ↦ ?_
    fin_cases i
    · exact Hom.map_zero _
    · refine (Fin.eq_one_of_ne_zero _ fun h₀ ↦ ?_)
      change (inv (β (FinPointed.mk 1))).toFun ((β (FinPointed.mk 1)).toFun 1) = 1 at h'
      have h₀' : (β (FinPointed.mk 1)).toFun 1 = 0 := h₀
      rw [h₀', Hom.map_zero] at h'
      exact zero_ne_one h'
  have hid (n : FinPointed.{u}) : β n = 𝟙 _ := by
    refine FinPointed.hom_ext fun i ↦ ?_
    obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
    · exact Hom.map_zero _
    · have h' := congrArg (fun f : n ⟶ FinPointed.mk 1 ↦ f.toFun j.succ) (hn (ρ j))
      change (ρ j).toFun ((β n).toFun j.succ) = (β (FinPointed.mk 1)).toFun ((ρ j).toFun j.succ)
        at h'
      rw [hone, ρ_toFun_self, ρ_toFun] at h'
      rw [id_toFun] at h' ⊢
      simpa using h'
  have hk (n : FinPointed.{u}) : (H.component n.vertex).edge = (Edge.id n.vertex).edge := by
    have := congrArg Edge.edge (hβ n)
    rw [hid, nerve.edgeMk_id] at this
    exact this.symm
  refine (H.h_eq_of_component fun n ↦ ?_).trans (Category.comp_id _)
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective n
  exact hk n

/-- A homotopy from the projection `N(Fin_*) × Z ⟶ N(Fin_*)` to itself is constant if its components
over `⟨1⟩` are equivalences. -/
theorem homotopy_h_eq_fst_fst {Z : SSet.{u}} (H : Homotopy (fst (nerve FinPointed.{u}) Z) (fst _ Z))
    (h : ∀ z : Z _⦋0⦌, (H.component ((FinPointed.mk 1).vertex, z)).IsEquivalence) :
    H.h = fst _ _ ≫ fst _ _ := by
  refine H.h_eq_of_component fun ⟨n, z⟩ ↦ ?_
  let j : nerve FinPointed.{u} ⟶ nerve FinPointed.{u} ⊗ Z := lift (𝟙 _) (const z)
  have hj : j ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  let H' : Homotopy (𝟙 (nerve FinPointed.{u})) (𝟙 _) :=
    .mk' (j ▷ Δ[1] ≫ H.h) (by rw [← hj, ← (H.precomp j).h₀, Homotopy.precomp_h])
      (by rw [← hj, ← (H.precomp j).h₁, Homotopy.precomp_h])
  have hH (m) : (H'.component m).edge = (H.component (m, z)).edge := by
    rw [Homotopy.component_edge, Homotopy.component_edge, Homotopy.mk'_h, ← Category.assoc]
    refine congrArg (fun k ↦ yonedaEquiv (k ≫ H.h)) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, comp_lift]
      rfl
    · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  have h' := homotopy_h_eq_fst H' ((Edge.isEquivalence_iff_of_edge_eq (hH _)).2 (h z))
  exact (hH n).symm.trans (congrArg Edge.edge (H'.component_eq_id
    (h'.trans (Category.comp_id _).symm) n))

namespace algebraFunctors

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

/-- The section of `q` given by a commutative algebra. -/
noncomputable def toSection (A : (algebraFunctors q) _⦋0⦌) : nerve FinPointed.{u} ⟶ X :=
  lift (𝟙 _) (const A) ≫ _ ◁ markedFamily.ι q _ _ ≫ ihomFamily.ev q algebraShape

lemma toSection_def (A : (algebraFunctors q) _⦋0⦌) : toSection A =
    lift (𝟙 _) (const A) ≫ _ ◁ markedFamily.ι q _ _ ≫ ihomFamily.ev q algebraShape := (rfl)

@[reassoc (attr := simp)]
lemma toSection_comp (A : (algebraFunctors q) _⦋0⦌) : toSection A ≫ q = 𝟙 _ := by
  rw [toSection, Category.assoc, Category.assoc, ihomFamily.ev_comp]
  change _ ≫ _ ≫ _ ≫ fst _ _ = _
  simp

lemma toSection_app (A : (algebraFunctors q) _⦋0⦌) (k : (nerve FinPointed.{u}) _⦋0⦌) :
    (toSection A).app _ k = (eval q k).app _ A := by
  rw [toSection, NatTrans.comp_app_apply, NatTrans.comp_app_apply, NatTrans.comp_app_apply,
    ← ihomFamily.ev_app_mk]
  exact congrArg (fun a ↦ (ihomFamily.ev q algebraShape).app _
    ((_ ◁ markedFamily.ι q algebraShape algebraInertEdges).app _ a)) (lift_id_const_app_zero A k)

lemma isCoCartesian_map_toSection (A : (algebraFunctors q) _⦋0⦌) {k l : (nerve FinPointed.{u}) _⦋0⦌}
    (e : Edge k l) (he : e.edge ∈ algebraInertEdges) : (e.map (toSection A)).IsCoCartesian q := by
  have := markedFamily.isCoCartesian_of_app (𝟙 (algebraFunctors q)) A e he
  rwa [Category.id_comp] at this

private lemma toSection_lift_app {W : SSet.{u}} (z : W ⟶ Δ[0]) (g : nerve FinPointed.{u} ⊗ W ⟶ X)
    (h : g ≫ q = _ ◁ z ≫ algebraShape) (hg) (w : W _⦋0⦌) :
    toSection ((markedFamily.lift (M := algebraInertEdges) z g h hg).app _ w) =
      lift (𝟙 _) (const w) ≫ g := by
  have hw : lift (𝟙 (nerve FinPointed.{u})) (const ((markedFamily.lift z g h hg).app _ w)) =
      lift (𝟙 _) (const w) ≫ _ ◁ markedFamily.lift z g h hg := by
    rw [lift_whiskerLeft, const_comp]
  rw [toSection, hw, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    markedFamily.lift_ι, ihomFamily.whiskerLeft_lift_ev]

/-- A commutative algebra is determined by its section. -/
lemma toSection_injective : Function.Injective (toSection (q := q)) := by
  intro A B h
  have key (A : (algebraFunctors q) _⦋0⦌) : _ ◁ (yonedaEquiv.symm A ≫ markedFamily.ι q _ _) ≫
      ihomFamily.ev q algebraShape = fst _ _ ≫ toSection A := by
    rw [toSection, ← Category.assoc (fst _ _), comp_lift, Category.comp_id, comp_const,
      MonoidalCategory.whiskerLeft_comp_assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [whiskerLeft_fst, lift_fst]
    · rw [whiskerLeft_snd, lift_snd, yonedaEquiv_symm_zero, comp_const]
  refine yonedaEquiv.symm.injective ((cancel_mono (markedFamily.ι q _ _)).1
    (ihomFamily.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
  rw [key, key, h]

/-- Sections which send inert maps to coCartesian edges are commutative algebras. -/
theorem exists_toSection_eq (s : nerve FinPointed.{u} ⟶ X) (hs : s ≫ q = 𝟙 _)
    (h : ∀ ⦃k l : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge k l), e.edge ∈ algebraInertEdges →
      (e.map s).IsCoCartesian q) : ∃ A : (algebraFunctors q) _⦋0⦌, toSection A = s := by
  have hw (w : (Δ[0] : SSet.{u}) _⦋0⦌) :
      lift (𝟙 (nerve FinPointed.{u})) (const w) ≫ fst _ (Δ[0] : SSet.{u}) ≫ s = s := by
    rw [lift_fst_assoc, Category.id_comp]
  refine ⟨(markedFamily.lift (𝟙 _) (fst _ _ ≫ s) ?_ fun w k k' e he ↦ ?_).app _
    (yonedaEquiv (𝟙 _)), (toSection_lift_app _ _ _ _ _).trans (hw _)⟩
  · rw [Category.assoc, hs, algebraShape]
    simp
  · rw [hw]
    exact h e he

/-- The section of an algebra under postcomposition. -/
lemma toSection_postcomp {Y Y' : SSet.{u}} {p : Y ⟶ nerve FinPointed.{u}}
    {p' : Y' ⟶ nerve FinPointed.{u}} (t : Y ⟶ Y') (ht : t ≫ p' = p)
    (h : ∀ G : (ihomFamily p algebraShape) _⦋0⦌, ihomFamily.PreservesMarked algebraInertEdges G →
      ihomFamily.PreservesMarked algebraInertEdges
        ((ihomFamily.postcomp algebraShape t ht).app _ G)) (B : (algebraFunctors p) _⦋0⦌) :
    toSection ((markedFamily.postcomp algebraShape t ht h).app _ B) =
      toSection B ≫ t := by
  have hw : lift (𝟙 (nerve FinPointed.{u}))
      (const ((markedFamily.postcomp algebraShape t ht h).app _ B)) =
        lift (𝟙 _) (const B) ≫ _ ◁ markedFamily.postcomp algebraShape t ht h := by
    rw [lift_whiskerLeft, const_comp]
  rw [toSection, hw, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    fullEnhancedSubcategory.map_ι, MonoidalCategory.whiskerLeft_comp_assoc,
    ihomFamily.whiskerLeft_postcomp_ev, toSection, Category.assoc, Category.assoc]

/-- **Maps of commutative algebras from homotopies.** A homotopy over `N(Fin_*)` between the
sections given by two commutative algebras is a map of commutative algebras. -/
theorem exists_edge {A B : (algebraFunctors q) _⦋0⦌} (H : Homotopy (toSection A) (toSection B))
    (hH : H.h ≫ q = fst _ _) :
    ∃ e : Edge A B, ∀ k, (e.map (eval q k)).edge = (H.component k).edge := by
  have h₀ : lift (𝟙 (nerve FinPointed.{u})) (const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫ H.h =
      toSection A := H.h₀
  have h₁ : lift (𝟙 (nerve FinPointed.{u})) (const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫ H.h =
      toSection B := H.h₁
  have hq : H.h ≫ q = _ ◁ stdSimplex.isTerminalObj₀.from _ ≫ algebraShape := by
    rw [hH, algebraShape, whiskerLeft_fst]
  have hg (w : (Δ[1] : SSet.{u}) _⦋0⦌) ⦃k l : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge k l)
      (he : e.edge ∈ algebraInertEdges) :
      (e.map (lift (𝟙 _) (const w) ≫ H.h)).IsCoCartesian q := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    fin_cases i
    · refine cast (congrArg (fun f ↦ (e.map f).IsCoCartesian q) h₀.symm)
        (isCoCartesian_map_toSection A e he)
    · refine cast (congrArg (fun f ↦ (e.map f).IsCoCartesian q) h₁.symm)
        (isCoCartesian_map_toSection B e he)
  let g : Δ[1] ⟶ algebraFunctors q := markedFamily.lift _ H.h hq hg
  have hs : g.app _ (stdSimplex.obj₀Equiv.symm 0) = A :=
    toSection_injective ((toSection_lift_app _ _ _ _ _).trans h₀)
  have ht : g.app _ (stdSimplex.obj₀Equiv.symm 1) = B :=
    toSection_injective ((toSection_lift_app _ _ _ _ _).trans h₁)
  have hv₀ : (Δ[1] : SSet.{u}).δ 1 (yonedaEquiv (𝟙 _)) = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
  have hv₁ : (Δ[1] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 _)) = stdSimplex.obj₀Equiv.symm 1 :=
    stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
  refine ⟨.mk (yonedaEquiv g)
    ((δ_naturality_apply g 1 (yonedaEquiv (𝟙 _))).symm.trans ((congrArg _ hv₀).trans hs))
    ((δ_naturality_apply g 0 (yonedaEquiv (𝟙 _))).symm.trans ((congrArg _ hv₁).trans ht)),
    fun k ↦ ?_⟩
  rw [Edge.map_edge, Homotopy.component_edge]
  change (eval q k).app _ (yonedaEquiv g) = _
  rw [← yonedaEquiv_comp]
  have hk : lift (const k) (g ≫ markedFamily.ι q _ _) =
      lift (const k) (𝟙 _) ≫ _ ◁ (g ≫ markedFamily.ι q _ _) := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [← Category.assoc, ihomFamily.comp_evalAt, hk, Category.assoc, markedFamily.lift_ι,
    ihomFamily.whiskerLeft_lift_ev]

end algebraFunctors

end SSet
