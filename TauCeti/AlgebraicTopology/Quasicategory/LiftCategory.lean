/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.OverMap
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge

/-!
# The homotopy category of lifts

Let `p : X ⟶ B` be an inner fibration of simplicial sets and let `r : K ⟶ B` be a map. The maps
`K ⟶ X` over `B` are the vertices of the quasicategory `Fun_B(K, X)`. We define its homotopy
category `SSet.LiftCategory p r` with the maps `a : K ⟶ X` over `B` as objects. A homotopy between
two such maps which is constant over `B` has a class, and every morphism is such a class. This
category is functorial in `X`, and a homotopy over `B` gives a natural transformation.

## Main definitions and results

* `SSet.LiftCategory p r`: the homotopy category of `Fun_B(K, X)`.
* `SSet.LiftCategory.homClass`: the class of a homotopy over `B`.
* `SSet.LiftCategory.functorOfMap`: maps of simplicial sets of lifts give functors.
* `SSet.LiftCategory.push`: the functor given by a map over `B`.
* `SSet.LiftCategory.pushHomotopy`: the natural transformation given by a homotopy over `B`.
* `SSet.LiftCategory.precomp`: restriction along a map `K' ⟶ K`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.3 and Proposition 1.2.7.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

open HomotopyCategory

/-- The homotopy category of the simplicial set of lifts of `r : K ⟶ B` along `p : X ⟶ B`, with the
lifts as objects. -/
abbrev LiftCategory {X B K : SSet.{u}} (p : X ⟶ B) (r : K ⟶ B) :=
  InducedCategory (HomotopyCategory (ihomOver p r : SSet))
    fun a : {a : K ⟶ X // a ≫ p = r} ↦ HomotopyCategory.mk (ihomOver.obj₀Equiv.symm a)

namespace LiftCategory

variable {X Y B K K' : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : K ⟶ B}

/-- A map `a : K ⟶ X` over `B`, as an object of the homotopy category of lifts. -/
abbrev of (a : K ⟶ X) (h : a ≫ p = r) : LiftCategory p r := ⟨a, h⟩

private lemma yonedaEquiv_homEquiv_symm_val (g : {g : K ⊗ Δ[1] ⟶ X // g ≫ p = fst _ _ ≫ r}) :
    (yonedaEquiv (ihomOver.homEquiv.symm g)).val = yonedaEquiv (curry g.val) :=
  (yonedaEquiv_comp _ (ihomOver p r).ι).symm.trans (by rw [ihomOver.homEquiv_symm_apply_ι])

/-- The edge of the simplicial set of lifts given by a homotopy over `B`. -/
noncomputable def homotopyEdge {a b : {a : K ⟶ X // a ≫ p = r}} (H : Homotopy a.val b.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) :
    Edge (X := (ihomOver p r : SSet)) (ihomOver.obj₀Equiv.symm a) (ihomOver.obj₀Equiv.symm b) :=
  .mk (yonedaEquiv (ihomOver.homEquiv.symm ⟨H.h, hH⟩))
    (Subtype.ext ((congrArg (((ihom K).obj X).δ 1)
      ((yonedaEquiv_homEquiv_symm_val _).trans (ihomEdgeEquiv_symm_apply_edge _ _ H).symm)).trans
        (((ihomEdgeEquiv _ _).symm H).src_eq.trans (ihomOver.obj₀Equiv_symm_apply_coe a).symm)))
    (Subtype.ext ((congrArg (((ihom K).obj X).δ 0)
      ((yonedaEquiv_homEquiv_symm_val _).trans (ihomEdgeEquiv_symm_apply_edge _ _ H).symm)).trans
        (((ihomEdgeEquiv _ _).symm H).tgt_eq.trans (ihomOver.obj₀Equiv_symm_apply_coe b).symm)))

lemma homotopyEdge_edge {a b : {a : K ⟶ X // a ≫ p = r}} (H : Homotopy a.val b.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) :
    (homotopyEdge H hH).edge = yonedaEquiv (ihomOver.homEquiv.symm ⟨H.h, hH⟩) := (rfl)

/-- Every edge of the simplicial set of lifts is given by a homotopy over `B`. -/
lemma exists_homotopyEdge_eq {a b : {a : K ⟶ X // a ≫ p = r}}
    (e : Edge (X := (ihomOver p r : SSet)) (ihomOver.obj₀Equiv.symm a)
      (ihomOver.obj₀Equiv.symm b)) :
    ∃ (H : Homotopy a.val b.val) (hH : H.h ≫ p = fst _ _ ≫ r), homotopyEdge H hH = e := by
  let g := ihomOver.homEquiv (yonedaEquiv.symm e.edge)
  have hg (x : (Δ[1] : SSet.{u}) _⦋0⦌) : CartesianMonoidalCategory.lift (𝟙 K) (const x) ≫ g.val =
      (ihomOver.obj₀Equiv ((yonedaEquiv.symm e.edge).app _ x)).val :=
    (ihomOver.obj₀Equiv_app_coe _ _).symm
  have h₀ : ι₀ ≫ g.val = a.val :=
    (hg _).trans (by rw [e.yonedaEquiv_symm_edge_app_zero, Equiv.apply_symm_apply])
  have h₁ : ι₁ ≫ g.val = b.val :=
    (hg _).trans (by rw [e.yonedaEquiv_symm_edge_app_one, Equiv.apply_symm_apply])
  refine ⟨.mk' g.val h₀ h₁, g.property, Edge.ext ((homotopyEdge_edge _ _).trans ?_)⟩
  exact (congrArg yonedaEquiv (ihomOver.homEquiv.symm_apply_apply _)).trans
    (yonedaEquiv.apply_symm_apply _)

/-- The class of a homotopy which is constant over `B`. -/
noncomputable def homClass {a b : LiftCategory p r} (H : Homotopy a.val b.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) : a ⟶ b :=
  InducedCategory.homMk (homMk (homotopyEdge H hH))

lemma homClass_hom {a b : LiftCategory p r} (H : Homotopy a.val b.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) : (homClass H hH).hom = homMk (homotopyEdge H hH) := (rfl)

/-- Every morphism is the class of a homotopy. -/
lemma exists_homClass_eq [InnerFibration p] {a b : LiftCategory p r} (φ : a ⟶ b) :
    ∃ (H : Homotopy a.val b.val) (hH : H.h ≫ p = fst _ _ ≫ r), homClass H hH = φ := by
  obtain ⟨e, he⟩ := homMk_surjective φ.hom
  obtain ⟨H, hH, rfl⟩ := exists_homotopyEdge_eq e
  exact ⟨H, hH, InducedCategory.hom_ext he⟩

/-- The class of a constant homotopy is the identity. -/
lemma homClass_eq_id {a : LiftCategory p r} (H : Homotopy a.val a.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) (h : H.h = fst _ _ ≫ a.val) : homClass H hH = 𝟙 a := by
  refine InducedCategory.hom_ext ((congrArg homMk (Edge.ext ?_)).trans (homMk_id _))
  rw [homotopyEdge_edge, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
  refine congrArg yonedaEquiv ((ihomOver.homEquiv.symm_apply_eq).2 (Subtype.ext ?_))
  exact h.trans (ihomOver.homEquiv_const_coe a).symm

private lemma isEquivalence_of_map_fiber_ι {Y S : SSet.{u}} [Quasicategory Y] [Quasicategory S]
    {A : Y.Subcomplex} {r : Y ⟶ S} [InnerFibration r] {t : S _⦋0⦌} (hA : A = fiber r t)
    {x y : (A : SSet) _⦋0⦌} (e : Edge x y) (h : (e.map A.ι).IsEquivalence) : e.IsEquivalence := by
  subst hA
  exact (h.isCoCartesian r).isEquivalence_of_map_fiber_ι

/-- Two homotopies with the same underlying map have the same class. -/
lemma homClass_congr {a b : LiftCategory p r} {H H' : Homotopy a.val b.val} (h : H.h = H'.h)
    (hH : H.h ≫ p = fst _ _ ≫ r) : homClass H hH = homClass H' (h ▸ hH) := by
  refine InducedCategory.hom_ext (congrArg homMk (Edge.ext ?_))
  rw [homotopyEdge_edge, homotopyEdge_edge]
  exact congrArg (fun g ↦ yonedaEquiv (ihomOver.homEquiv.symm g)) (Subtype.ext h)

/-- The class of a constant homotopy between equal maps. -/
lemma homClass_eq_eqToHom {a b : LiftCategory p r} (h : a = b) (H : Homotopy a.val b.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) (hc : H.h = fst _ _ ≫ a.val) : homClass H hH = eqToHom h := by
  subst h
  exact homClass_eq_id H hH hc

/-- The class of a homotopy does not depend on the presentation of its ends. -/
lemma homClass_eq_eqToHom_comp {a b a' b' : LiftCategory p r} (ha : a = a') (hb : b' = b)
    {H : Homotopy a.val b.val} {H' : Homotopy a'.val b'.val} (h : H.h = H'.h)
    (hH : H.h ≫ p = fst _ _ ≫ r) :
    homClass H hH = eqToHom ha ≫ homClass H' (h ▸ hH) ≫ eqToHom hb := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact homClass_congr h hH

/-- **Composition of homotopies**: a map `K ⊗ Δ[2] ⟶ X` over `B` gives a commutative triangle. -/
lemma homClass_comp_homClass {a b c : LiftCategory p r} {H₀₁ : Homotopy a.val b.val}
    {H₁₂ : Homotopy b.val c.val} {H₀₂ : Homotopy a.val c.val} (h₀₁ : H₀₁.h ≫ p = fst _ _ ≫ r)
    (h₁₂ : H₁₂.h ≫ p = fst _ _ ≫ r) (h₀₂ : H₀₂.h ≫ p = fst _ _ ≫ r) (σ : K ⊗ Δ[2] ⟶ X)
    (hσ : σ ≫ p = fst _ _ ≫ r) (h₂ : K ◁ stdSimplex.δ 2 ≫ σ = H₀₁.h)
    (h₀ : K ◁ stdSimplex.δ 0 ≫ σ = H₁₂.h) (h₁ : K ◁ stdSimplex.δ 1 ≫ σ = H₀₂.h) :
    homClass H₀₁ h₀₁ ≫ homClass H₁₂ h₁₂ = homClass H₀₂ h₀₂ := by
  have key (i : Fin 3) {g : K ⊗ Δ[1] ⟶ X} (hg : g ≫ p = fst _ _ ≫ r)
      (h : K ◁ stdSimplex.δ i ≫ σ = g) :
      (ihomOver p r : SSet).δ i (yonedaEquiv (ihomOver.homEquiv.symm ⟨σ, hσ⟩)) =
        yonedaEquiv (ihomOver.homEquiv.symm ⟨g, hg⟩) := by
    subst h
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg yonedaEquiv (ihomOver.hom_ext ?_)
    rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine InducedCategory.hom_ext ?_
  exact homMk_comp_homMk (.mk _ (key 2 h₀₁ h₂) (key 0 h₁₂ h₀)
    (key 1 h₀₂ h₁))

private lemma map_ι_map_evalAt_edge {a b : {a : K ⟶ X // a ≫ p = r}} (H : Homotopy a.val b.val)
    (hH : H.h ≫ p = fst _ _ ≫ r) (k : K _⦋0⦌) :
    (((homotopyEdge H hH).map (ihomOver p r).ι).map (evalAt k X)).edge =
      (H.component k).edge := by
  rw [Homotopy.component_edge, Edge.map_edge, Edge.map_edge, homotopyEdge_edge]
  refine .trans (congrArg ((evalAt k X).app _) (yonedaEquiv_homEquiv_symm_val _)) ?_
  rw [← yonedaEquiv_comp, curry_evalAt]

/-- The components of a composite are composites of components. -/
lemma homMk_component_comp_homMk_component {a b c : LiftCategory p r} {H₀₁ : Homotopy a.val b.val}
    {H₁₂ : Homotopy b.val c.val} {H₀₂ : Homotopy a.val c.val} {h₀₁ : H₀₁.h ≫ p = fst _ _ ≫ r}
    {h₁₂ : H₁₂.h ≫ p = fst _ _ ≫ r} {h₀₂ : H₀₂.h ≫ p = fst _ _ ≫ r}
    (h : homClass H₀₁ h₀₁ ≫ homClass H₁₂ h₁₂ = homClass H₀₂ h₀₂) (k : K _⦋0⦌) :
    homMk (H₀₁.component k) ≫ homMk (H₁₂.component k) = homMk (H₀₂.component k) := by
  have h' := congrArg (mapHomotopyCategory ((ihomOver p r).ι ≫ evalAt k X)).map
    (congrArg InducedCategory.Hom.hom h)
  refine homMk_comp_homMk_eq_of_edge_eq (map_ι_map_evalAt_edge H₀₁ h₀₁ k)
    (map_ι_map_evalAt_edge H₁₂ h₁₂ k) (map_ι_map_evalAt_edge H₀₂ h₀₂ k) ?_
  exact (Functor.map_comp _ _ _).symm.trans h'

/-- A homotopy whose components are equivalences gives an isomorphism. -/
lemma isIso_homClass [InnerFibration p] [B.Quasicategory] {a b : LiftCategory p r}
    (H : Homotopy a.val b.val) (hH : H.h ≫ p = fst _ _ ≫ r)
    (h : ∀ k, (H.component k).IsEquivalence) :
    IsIso (homClass H hH) := by
  have := quasicategory_of_innerFibration p
  have he : (homotopyEdge H hH).IsEquivalence := by
    refine isEquivalence_of_map_fiber_ι (ihomOver_eq_fiber _ _) _
      ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun k ↦ ?_)
    exact (Edge.isEquivalence_iff_of_edge_eq (map_ι_map_evalAt_edge H hH k).symm).1 (h k)
  have : IsIso (homMk (homotopyEdge H hH)) :=
    (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 he
  exact ⟨InducedCategory.homMk (inv (homMk (homotopyEdge H hH))),
    InducedCategory.hom_ext (IsIso.hom_inv_id (homMk (homotopyEdge H hH))),
    InducedCategory.hom_ext (IsIso.inv_hom_id (homMk (homotopyEdge H hH)))⟩

/-- The components of a homotopy whose class is an isomorphism are equivalences. -/
lemma isEquivalence_component_of_isIso [InnerFibration p] [B.Quasicategory] {a b : LiftCategory p r}
    {H : Homotopy a.val b.val} {hH : H.h ≫ p = fst _ _ ≫ r} (h : IsIso (homClass H hH))
    (k : K _⦋0⦌) : (H.component k).IsEquivalence := by
  have := quasicategory_of_innerFibration p
  have key (a : LiftCategory p r) :
      ∃ (J : Homotopy a.val a.val) (hJ : J.h ≫ p = fst _ _ ≫ r), homClass J hJ = 𝟙 a ∧
        ∀ k, homMk (J.component k) = 𝟙 _ := by
    have hc : fst K Δ[1] ≫ a.val ≫ p = fst _ _ ≫ r := by rw [a.property]
    let J : Homotopy a.val a.val := .mk' (fst _ _ ≫ a.val) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    exact ⟨J, hc, homClass_eq_id J _ rfl, fun k ↦ (congrArg homMk (J.component_eq_id rfl k)).trans
      (homMk_id _)⟩
  obtain ⟨J, hJ, hJ'⟩ := exists_homClass_eq (inv (homClass H hH))
  obtain ⟨J₁, hJ₁, h₁, h₁'⟩ := key a
  obtain ⟨J₂, hJ₂, h₂, h₂'⟩ := key b
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  refine ⟨homMk (J.component k), ?_, ?_⟩
  · refine (homMk_component_comp_homMk_component
      (h₀₁ := hH) (h₁₂ := hJ) (h₀₂ := hJ₁) ?_ k).trans (h₁' k)
    rw [hJ', h₁, IsIso.hom_inv_id]
  · refine (homMk_component_comp_homMk_component
      (h₀₁ := hJ) (h₁₂ := hH) (h₀₂ := hJ₂) ?_ k).trans (h₂' k)
    rw [hJ', h₂, IsIso.inv_hom_id]

section Functor

private lemma homMk_eq_eqToHom_comp {V : SSet.{u}} {x y x' y' : V _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} (hx : x = x') (hy : y = y') (h : e.edge = e'.edge) :
    eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e ≫
      eqToHom (congrArg HomotopyCategory.mk hy) = homMk e' := by
  subst hx hy
  obtain rfl := Edge.ext h
  simp

private lemma mk_eq {V W : SSet.{u}} (F : V ⟶ W) {x : V _⦋0⦌} {y : W _⦋0⦌} (h : F.app _ x = y) :
    (mapHomotopyCategory F).obj (HomotopyCategory.mk x) = HomotopyCategory.mk y :=
  congrArg HomotopyCategory.mk h

private lemma conj_map_id {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {x : C} {x' : D}
    (hx : F.obj x = x') : eqToHom hx.symm ≫ F.map (𝟙 x) ≫ eqToHom hx = 𝟙 x' := by
  subst hx
  simp

private lemma conj_map_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {x y z : C}
    {x' y' z' : D} (hx : F.obj x = x') (hy : F.obj y = y') (hz : F.obj z = z') (f : x ⟶ y)
    (g : y ⟶ z) : eqToHom hx.symm ≫ F.map (f ≫ g) ≫ eqToHom hz =
      (eqToHom hx.symm ≫ F.map f ≫ eqToHom hy) ≫ eqToHom hy.symm ≫ F.map g ≫ eqToHom hz := by
  subst hx hy hz
  simp

/-- A map between simplicial sets of lifts gives a functor. The action on objects is part of the
data. -/
@[expose, simps obj]
noncomputable def functorOfMap {B' : SSet.{u}} {q : Y ⟶ B'} {r' : K' ⟶ B'}
    (Ξ : (ihomOver p r : SSet) ⟶ ihomOver q r')
    (o : LiftCategory p r → LiftCategory q r')
    (h : ∀ a, Ξ.app _ (ihomOver.obj₀Equiv.symm a) = ihomOver.obj₀Equiv.symm (o a)) :
    LiftCategory p r ⥤ LiftCategory q r' where
  obj := o
  map {a b} φ := InducedCategory.homMk (eqToHom (congrArg HomotopyCategory.mk (h a).symm) ≫
    (mapHomotopyCategory Ξ).map φ.hom ≫ eqToHom (congrArg HomotopyCategory.mk (h b)))
  map_id a := by
    exact InducedCategory.hom_ext (conj_map_id (mapHomotopyCategory Ξ) (mk_eq Ξ (h a)))
  map_comp {a b c} φ ψ := by
    exact InducedCategory.hom_ext (conj_map_comp (mapHomotopyCategory Ξ) (mk_eq Ξ (h a))
      (mk_eq Ξ (h b)) (mk_eq Ξ (h c)) φ.hom ψ.hom)

lemma functorOfMap_map_homClass {B' : SSet.{u}} {q : Y ⟶ B'} {r' : K' ⟶ B'}
    (Ξ : (ihomOver p r : SSet) ⟶ ihomOver q r') (o : LiftCategory p r → LiftCategory q r')
    (h : ∀ a, Ξ.app _ (ihomOver.obj₀Equiv.symm a) = ihomOver.obj₀Equiv.symm (o a))
    {a b : LiftCategory p r} (H : Homotopy a.val b.val) (hH : H.h ≫ p = fst _ _ ≫ r)
    (H' : Homotopy (o a).val (o b).val) (hH' : H'.h ≫ q = fst _ _ ≫ r')
    (hh : (ihomOver.homEquiv (ihomOver.homEquiv.symm ⟨H.h, hH⟩ ≫ Ξ)).val = H'.h) :
    (functorOfMap Ξ o h).map (homClass H hH) = homClass H' hH' := by
  refine InducedCategory.hom_ext ((congrArg (fun z ↦ eqToHom _ ≫ z ≫ eqToHom _)
    (mapHomotopyCategory_map_homMk Ξ _)).trans (homMk_eq_eqToHom_comp (h a) (h b) ?_))
  rw [Edge.map_edge, homotopyEdge_edge, homotopyEdge_edge, ← yonedaEquiv_comp]
  exact congrArg yonedaEquiv ((ihomOver.homEquiv.eq_symm_apply).2 (Subtype.ext hh))

/-- **Functoriality in the total space**: a map over `B` acts on lifts. -/
@[expose]
noncomputable def push (F : X ⟶ Y) (hF : F ≫ q = p) (r : K ⟶ B) :
    LiftCategory p r ⥤ LiftCategory q r :=
  functorOfMap (ihomOver.map F hF r)
    (fun a ↦ ⟨a.val ≫ F, by rw [Category.assoc, hF, a.property]⟩) fun a ↦
      ihomOver.obj₀Equiv.injective (Subtype.ext (by
        rw [ihomOver.obj₀Equiv_map_app_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))

@[simp]
lemma push_obj_val (F : X ⟶ Y) (hF : F ≫ q = p) (a : LiftCategory p r) :
    ((push F hF r).obj a).val = a.val ≫ F := (rfl)

lemma push_map_homClass (F : X ⟶ Y) (hF : F ≫ q = p) {a b : LiftCategory p r}
    (H : Homotopy a.val b.val) (hH : H.h ≫ p = fst _ _ ≫ r) :
    (push F hF r).map (homClass H hH) =
      homClass (a := (push F hF r).obj a) (b := (push F hF r).obj b) (H.postcomp F)
        (by rw [Homotopy.postcomp_h, Category.assoc, hF, hH]) := by
  refine functorOfMap_map_homClass _ (fun a : LiftCategory p r ↦
    (⟨a.val ≫ F, by rw [Category.assoc, hF, a.property]⟩ : LiftCategory q r)) _ H hH
      (H.postcomp F) _ ?_
  rw [ihomOver.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Homotopy.postcomp_h]

private lemma map_homotopyEdge_edge (F : X ⟶ Y) (hF : F ≫ q = p)
    {a b : {a : K ⟶ X // a ≫ p = r}} (H : Homotopy a.val b.val) (hH : H.h ≫ p = fst _ _ ≫ r) :
    ((homotopyEdge H hH).map (ihomOver.map F hF r)).edge =
      (homotopyEdge (p := q) (r := r) (a := ⟨a.val ≫ F, by rw [Category.assoc, hF, a.property]⟩)
        (b := ⟨b.val ≫ F, by rw [Category.assoc, hF, b.property]⟩) (H.postcomp F)
        (by rw [Homotopy.postcomp_h, Category.assoc, hF, hH])).edge := by
  rw [Edge.map_edge, homotopyEdge_edge, homotopyEdge_edge, ← yonedaEquiv_comp]
  refine congrArg yonedaEquiv (ihomOver.hom_ext ?_)
  rw [ihomOver.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (Homotopy.postcomp_h _ _).symm

/-- The natural transformation of simplicial sets of lifts given by a homotopy over `B`. -/
private noncomputable def mapHomotopy {F F' : X ⟶ Y} (hF : F ≫ q = p) (hF' : F' ≫ q = p)
    (H : Homotopy F F') (hH : H.h ≫ q = fst _ _ ≫ p) (r : K ⟶ B) :
    Homotopy (ihomOver.map F hF r) (ihomOver.map F' hF' r) :=
  .mk' (ihomOver.homEquiv.symm
      ⟨(α_ _ _ _).inv ≫ (ihomOver.homEquiv (𝟙 (ihomOver p r : SSet))).val ▷ _ ≫ H.h, by
        rw [Category.assoc, Category.assoc, hH, whiskerRight_fst_assoc,
          (ihomOver.homEquiv (𝟙 (ihomOver p r : SSet))).property, ← Category.assoc,
          ← Category.assoc, Category.assoc _ (fst _ _) (fst _ _), associator_inv_fst_fst]⟩)
    (ihomOver.hom_ext (by
      rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply,
        whiskerLeft_ι₀_associator_inv_assoc, ι₀_comp_assoc, H.h₀,
        ← Category.id_comp (ihomOver.map F hF r), ihomOver.homEquiv_comp_map_coe]))
    (ihomOver.hom_ext (by
      rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply,
        whiskerLeft_ι₁_associator_inv_assoc, ι₁_comp_assoc, H.h₁,
        ← Category.id_comp (ihomOver.map F' hF' r), ihomOver.homEquiv_comp_map_coe]))

private lemma mapHomotopy_component_edge {F F' : X ⟶ Y} (hF : F ≫ q = p) (hF' : F' ≫ q = p)
    (H : Homotopy F F') (hH : H.h ≫ q = fst _ _ ≫ p) (a : LiftCategory p r) :
    ((mapHomotopy hF hF' H hH r).component (ihomOver.obj₀Equiv.symm a)).edge =
      (homotopyEdge (p := q) (r := r) (a := ⟨a.val ≫ F, by rw [Category.assoc, hF, a.property]⟩)
        (b := ⟨a.val ≫ F', by rw [Category.assoc, hF', a.property]⟩) (H.precomp a.val)
        (by rw [Homotopy.precomp_h, Category.assoc, hH, whiskerRight_fst_assoc,
          a.property])).edge := by
  rw [Homotopy.component_edge, homotopyEdge_edge]
  refine congrArg yonedaEquiv (ihomOver.hom_ext ?_)
  rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply, mapHomotopy, Homotopy.mk'_h,
    Equiv.apply_symm_apply]
  refine Eq.trans ?_ (Homotopy.precomp_h _ _).symm
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ H.h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, whiskerRight_fst, whiskerRight_fst, ← Category.assoc]
    have h := ihomOver.homEquiv_const_coe (Z := Δ[1]) a
    rw [← Category.comp_id (const _), ihomOver.homEquiv_comp_coe] at h
    rw [← h]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp
  · simp

/-- The natural transformation given by a homotopy over `B`. -/
noncomputable def pushHomotopy {F F' : X ⟶ Y} (hF : F ≫ q = p) (hF' : F' ≫ q = p)
    (H : Homotopy F F') (hH : H.h ≫ q = fst _ _ ≫ p) [InnerFibration p] (r : K ⟶ B) :
    push F hF r ⟶ push F' hF' r where
  app a := homClass (a := (push F hF r).obj a) (b := (push F' hF' r).obj a) (H.precomp a.val)
    (by rw [Homotopy.precomp_h, Category.assoc, hH, whiskerRight_fst_assoc, a.property])
  naturality {a b} φ := by
    obtain ⟨J, hJ, rfl⟩ := exists_homClass_eq φ
    rw [push_map_homClass, push_map_homClass]
    refine InducedCategory.hom_ext ?_
    refine homMk_square_of_edge_eq ((mapHomotopy hF hF' H hH r).homMk_component_naturality
      (homotopyEdge J hJ)) (map_homotopyEdge_edge F hF J hJ)
        (mapHomotopy_component_edge hF hF' H hH b) (mapHomotopy_component_edge hF hF' H hH a)
         (map_homotopyEdge_edge F' hF' J hJ)

lemma pushHomotopy_app {F F' : X ⟶ Y} (hF : F ≫ q = p) (hF' : F' ≫ q = p)
    (H : Homotopy F F') (hH : H.h ≫ q = fst _ _ ≫ p) [InnerFibration p] (a : LiftCategory p r) :
    (pushHomotopy hF hF' H hH r).app a =
      homClass (a := (push F hF r).obj a) (b := (push F' hF' r).obj a) (H.precomp a.val)
        (by rw [Homotopy.precomp_h, Category.assoc, hH, whiskerRight_fst_assoc, a.property]) :=
  (rfl)

/-- The transformation given by an equivalence over `B` is an isomorphism. -/
lemma isIso_pushHomotopy_app [B.Quasicategory] {F F' : X ⟶ Y} (hF : F ≫ q = p)
    (hF' : F' ≫ q = p) (H : Homotopy F F') (hH : H.h ≫ q = fst _ _ ≫ p) [InnerFibration p]
    [InnerFibration q] (h : ∀ x, (H.component x).IsEquivalence) (a : LiftCategory p r) :
    IsIso ((pushHomotopy hF hF' H hH r).app a) := by
  rw [pushHomotopy_app]
  exact isIso_homClass _ _ fun k ↦ (Edge.isEquivalence_iff_of_edge_eq
    (congrArg Edge.edge (H.component_precomp a.val k)).symm).1 (h (a.val.app _ k))

/-- **Functoriality in the source**: restriction of lifts along a map `i : K' ⟶ K`. -/
@[expose]
noncomputable def precomp (i : K' ⟶ K) (p : X ⟶ B) {r : K ⟶ B} {r' : K' ⟶ B} (h : i ≫ r = r') :
    LiftCategory p r ⥤ LiftCategory p r' :=
  functorOfMap (h ▸ ihomOver.pre i)
    (fun a ↦ ⟨i ≫ a.val, by rw [Category.assoc, a.property, h]⟩) fun a ↦ by
      subst h
      exact ihomOver.obj₀Equiv.injective (Subtype.ext (by
        rw [ihomOver.obj₀Equiv_pre_app_coe, Equiv.apply_symm_apply, Equiv.apply_symm_apply]))

@[simp]
lemma precomp_obj_val (i : K' ⟶ K) {r' : K' ⟶ B} (h : i ≫ r = r') (a : LiftCategory p r) :
    ((precomp i p h).obj a).val = i ≫ a.val := (rfl)

lemma precomp_map_homClass (i : K' ⟶ K) {r' : K' ⟶ B} (h : i ≫ r = r') {a b : LiftCategory p r}
    (H : Homotopy a.val b.val) (hH : H.h ≫ p = fst _ _ ≫ r) :
    (precomp i p h).map (homClass H hH) =
      homClass (a := (precomp i p h).obj a) (b := (precomp i p h).obj b) (H.precomp i)
        (by rw [Homotopy.precomp_h, Category.assoc, hH, whiskerRight_fst_assoc, h]) := by
  subst h
  refine functorOfMap_map_homClass _ (fun a : LiftCategory p r ↦
    (⟨i ≫ a.val, by rw [Category.assoc, a.property]⟩ : LiftCategory p (i ≫ r))) _ H hH
      (H.precomp i) _ ?_
  rw [ihomOver.homEquiv_comp_pre_coe, Equiv.apply_symm_apply, Homotopy.precomp_h]

section Interchange

variable [InnerFibration p] {Z : SSet.{u}} {t : Z ⟶ B}

lemma push_map_push_map (F : X ⟶ Y) (hF : F ≫ q = p) (G : Y ⟶ Z) (hG : G ≫ t = q)
    {a b : LiftCategory p r} (φ : a ⟶ b) :
    (push G hG r).map ((push F hF r).map φ) =
      (push (F ≫ G) (by rw [Category.assoc, hG, hF]) r).map φ := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  refine ((congrArg (push G hG r).map (push_map_homClass F hF H hH)).trans
    (push_map_homClass (a := (push F hF r).obj a) (b := (push F hF r).obj b) G hG
      (H.postcomp F) _)).trans (.trans ?_ (push_map_homClass (F ≫ G) _ H hH).symm)
  refine homClass_congr ?_ _
  exact ((Homotopy.postcomp_h (H.postcomp F) G).trans ((congrArg (· ≫ G)
    (Homotopy.postcomp_h H F)).trans (Category.assoc _ _ _))).trans (Homotopy.postcomp_h H _).symm

lemma push_id_map {a b : LiftCategory p r} (φ : a ⟶ b) :
    (push (𝟙 X) (Category.id_comp p) r).map φ = φ := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  rw [push_map_homClass]
  refine homClass_congr ?_ _
  simp only [Homotopy.postcomp_h, Category.comp_id]

lemma precomp_id_map {a b : LiftCategory p r} (φ : a ⟶ b) :
    (precomp (𝟙 K) p (Category.id_comp r)).map φ = φ := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  rw [precomp_map_homClass]
  refine homClass_congr ?_ _
  simp only [Homotopy.precomp_h, id_whiskerRight, Category.id_comp]

lemma precomp_map_precomp_map {K'' : SSet.{u}} (i : K' ⟶ K) {r' : K' ⟶ B} (h : i ≫ r = r')
    (j : K'' ⟶ K') {r'' : K'' ⟶ B} (h' : j ≫ r' = r'') {a b : LiftCategory p r} (φ : a ⟶ b) :
    (precomp j p h').map ((precomp i p h).map φ) =
      (precomp (j ≫ i) p (by rw [Category.assoc, h, h'])).map φ := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  refine ((congrArg (precomp j p h').map (precomp_map_homClass i h H hH)).trans
    (precomp_map_homClass (a := (precomp i p h).obj a) (b := (precomp i p h).obj b) j h'
      (H.precomp i) _)).trans (.trans ?_ (precomp_map_homClass (j ≫ i) _ H hH).symm)
  refine homClass_congr ?_ _
  exact ((Homotopy.precomp_h (H.precomp i) j).trans ((congrArg (j ▷ _ ≫ ·)
    (Homotopy.precomp_h H i)).trans (comp_whiskerRight_assoc j i _ _).symm)).trans
      (Homotopy.precomp_h H _).symm

lemma push_map_precomp_map (F : X ⟶ Y) (hF : F ≫ q = p) (i : K' ⟶ K) {r' : K' ⟶ B}
    (h : i ≫ r = r') {a b : LiftCategory p r} (φ : a ⟶ b) :
    (push F hF r').map ((precomp i p h).map φ) =
      (precomp i q h).map ((push F hF r).map φ) := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq φ
  refine ((congrArg (push F hF r').map (precomp_map_homClass i h H hH)).trans
    (push_map_homClass (a := (precomp i p h).obj a) (b := (precomp i p h).obj b) F hF
      (H.precomp i) _)).trans (.trans ?_ ((congrArg (precomp i q h).map
        (push_map_homClass F hF H hH)).trans (precomp_map_homClass (a := (push F hF r).obj a)
          (b := (push F hF r).obj b) i h (H.postcomp F) _)).symm)
  refine homClass_congr ?_ _
  exact ((Homotopy.postcomp_h (H.precomp i) F).trans ((congrArg (· ≫ F)
    (Homotopy.precomp_h H i)).trans (Category.assoc _ _ _))).trans
      ((Homotopy.precomp_h (H.postcomp F) i).trans (congrArg (i ▷ _ ≫ ·)
        (Homotopy.postcomp_h H F))).symm

/-- **The interchange law**: a morphism `φ : a ⟶ b` of lifts to `X` and a morphism `γ : F ⟶ F'` of
maps `X ⟶ Y` over `B`. -/
lemma push_map_comp_precomp_map [InnerFibration q] {F F' : LiftCategory q p} (γ : F ⟶ F')
    {a b : LiftCategory p r} (φ : a ⟶ b) :
    (push F.val F.property r).map φ ≫ (precomp b.val q b.property).map γ =
      (precomp a.val q a.property).map γ ≫ (push F'.val F'.property r).map φ := by
  obtain ⟨H, hH, rfl⟩ := exists_homClass_eq γ
  rw [precomp_map_homClass, precomp_map_homClass]
  exact (pushHomotopy F.property F'.property H hH r).naturality φ

end Interchange

end Functor

end LiftCategory

end SSet
