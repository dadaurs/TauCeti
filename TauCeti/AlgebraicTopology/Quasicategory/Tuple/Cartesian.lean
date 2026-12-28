/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Pullback
public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.JoinCriterion
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Cartesian maps of tuples

Let `α : ⟨n⟩ ⟶ ⟨m⟩` be a map of finite pointed sets. A map of tuples `(Xᵢ) ⟶ (Yⱼ)` over `α` is
Cartesian for the projection to `N(Fin_*ᵒᵖ)` if for every `i` the maps `Xᵢ ⟶ Yⱼ` with `α(j) = i`
exhibit `Xᵢ` as a product (`SSet.tuple.isCartesian_proj_of_coordinate`). In particular, there are
Cartesian lifts of `α` if every element of `⟨m⟩` other than the basepoint has exactly one preimage
(`SSet.tuple.exists_isCartesian_lift_of_existsUnique`), and the projection is a categorical
fibration.

## References

* J. Lurie, *Higher Algebra*, Proposition 2.4.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

variable {X C : SSet.{u}}

/-- An edge as a cone over a point. -/
noncomputable def edgeCone (e : X _⦋1⦌) : join Δ[0] Δ[0] ⟶ X :=
  (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm e

lemma edgeCone_app_mixed (e : X _⦋1⦌) (p l : Δ[0] _⦋0⦌) :
    (edgeCone e).app _ (join.mixed p l) = e := by
  rw [join.mixed, ← yonedaEquiv_comp, edgeCone,
    stdSimplex.isTerminalObj₀.hom_ext (yonedaEquiv.symm p) (𝟙 _),
    stdSimplex.isTerminalObj₀.hom_ext (yonedaEquiv.symm l) (𝟙 _), join.map_id, Category.comp_id,
    Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

lemma edgeCone_comp {Y : SSet.{u}} (e : X _⦋1⦌) (p : X ⟶ Y) :
    edgeCone e ≫ p = edgeCone (p.app _ e) := by
  rw [edgeCone, Category.assoc, yonedaEquiv_symm_comp, edgeCone]

lemma eq_edgeCone (c : join Δ[0] Δ[0] ⟶ X) (p l : Δ[0] _⦋0⦌) :
    c = edgeCone (c.app _ (join.mixed p l)) := by
  rw [← edgeCone_comp]
  have : edgeCone (join.mixed p l) = 𝟙 _ := by
    rw [edgeCone, join.mixed, stdSimplex.isTerminalObj₀.hom_ext (yonedaEquiv.symm p) (𝟙 _),
      stdSimplex.isTerminalObj₀.hom_ext (yonedaEquiv.symm l) (𝟙 _), join.map_id, Category.comp_id,
      Equiv.symm_apply_apply, Iso.hom_inv_id]
  rw [this, Category.id_comp]

lemma edgeCone_app_inr {x y : X _⦋0⦌} (e : Edge x y) (l : Δ[0] _⦋0⦌) :
    (edgeCone e.edge).app _ ((join.inr _ _).app _ l) = y := by
  have := δ_naturality_apply (edgeCone e.edge) (n := 0) 0 (join.mixed conePoint l)
  rw [edgeCone_app_mixed, join.δ_zero_mixed, e.tgt_eq] at this
  exact this

lemma edgeCone_app_inl {x y : X _⦋0⦌} (e : Edge x y) (l : Δ[0] _⦋0⦌) :
    (edgeCone e.edge).app _ ((join.inl _ _).app _ l) = x := by
  have := δ_naturality_apply (edgeCone e.edge) (n := 0) 1 (join.mixed l conePoint)
  rw [edgeCone_app_mixed, join.δ_one_mixed, e.src_eq] at this
  exact this

lemma inr_edgeCone {x y : X _⦋0⦌} (e : Edge x y) :
    join.inr _ _ ≫ edgeCone e.edge = yonedaEquiv.symm y := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
  exact edgeCone_app_inr e _

/-- The edges which factor through a point are equivalences. -/
lemma isEquivalence_app_of_point (f : Δ[0] ⟶ C) (e : (Δ[0] : SSet.{u}) _⦋1⦌) :
    (Edge.mk' (f.app _ e)).IsEquivalence := by
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    ((Edge.isEquivalence_id (conePoint.{u})).map f)
  rw [Edge.map_edge, Edge.mk'_edge]
  exact congrArg (f.app _) (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)

/-- In the nerve of a category, a left inverse and a right inverse of a morphism agree. -/
lemma nerve.edge_eq_of_compStruct {B : Type*} [Category* B] {x y : (nerve B) _⦋0⦌}
    {e e' : (nerve B).Edge x y} {g : (nerve B).Edge y x} (h : Edge.CompStruct e g (.id x))
    (h' : Edge.CompStruct g e' (.id y)) : e = e' := by
  have h₁ := (nerve.homEquiv_comp h).trans (nerve.homEquiv_id x)
  have h₂ := (nerve.homEquiv_comp h').trans (nerve.homEquiv_id y)
  refine nerve.homEquiv.injective ?_
  rw [← Category.comp_id (nerve.homEquiv e), ← h₂, ← Category.assoc, h₁, Category.id_comp]

namespace tuple

open finPointedOp

/-- A map of tuples is Cartesian over the pointed sets if its coordinates are limit cones. -/
theorem isCartesian_proj_of_coordinate {x y : (tuple C) _⦋0⦌} (f : (tuple C).Edge x y)
    (S : ∀ x, IsElement (edgeCone f.edge ≫ proj C) x → Coordinate (edgeCone f.edge ≫ proj C) x)
    (hS : ∀ x hx, IsLimitCone ((S x hx).cone (edgeCone f.edge) rfl)) :
    f.IsCartesian (proj C) :=
  f.isCartesian_of_join _ fun _ g b hg hb ↦ exists_extension_of_coordinate g hg b hb S hS

private lemma isCartesian_proj_of_coordinate_of_eq {x y : (tuple C) _⦋0⦌} (f : (tuple C).Edge x y)
    {b : join Δ[0] Δ[0] ⟶ finPointedOp.{u}} (hb : edgeCone f.edge ≫ proj C = b)
    (S : ∀ x, IsElement b x → Coordinate b x)
    (hS : ∀ x hx, IsLimitCone ((S x hx).cone (edgeCone f.edge) hb)) :
    f.IsCartesian (proj C) := by
  subst hb
  exact isCartesian_proj_of_coordinate f S hS

/-- The edge given by a cone of tuples over a point is Cartesian over the pointed sets if the
coordinates of the cone are limit cones. -/
theorem isCartesian_proj_of_cone (c : join Δ[0] Δ[0] ⟶ tuple C)
    (S : ∀ x, IsElement (c ≫ proj C) x → Coordinate (c ≫ proj C) x)
    (hS : ∀ x hx, IsLimitCone ((S x hx).cone c rfl)) :
    (Edge.mk' (c.app _ (join.mixed conePoint conePoint))).IsCartesian (proj C) := by
  obtain ⟨f, rfl⟩ : ∃ f, c = edgeCone f := ⟨_, eq_edgeCone c conePoint conePoint⟩
  exact (isCartesian_proj_of_coordinate (.mk' f) S hS).of_edge_eq (edgeCone_app_mixed _ _ _).symm

/-- Cartesian lifts of maps of pointed sets are given by limit cones in `C`. A map `C ⟶ D` which
preserves these limit cones preserves the Cartesian lift. -/
theorem exists_isCartesian_lift {k : finPointedOp.{u} _⦋0⦌} (y : (tuple C) _⦋0⦌)
    (e : finPointedOp.Edge k ((proj C).app _ y))
    (hq : yonedaEquiv.symm y ≫ proj C = join.inr _ _ ≫ edgeCone e.edge)
    (S : ∀ x, IsElement (edgeCone e.edge) x → Coordinate (edgeCone e.edge) x)
    (γ : ∀ x hx, join Δ[0] (S x hx).shape ⟶ C)
    (hγ : ∀ x hx, join.inr _ _ ≫ γ x hx = (S x hx).diagram _ hq)
    (hγ' : ∀ x hx, IsLimitCone (γ x hx)) :
    ∃ (w : (tuple C) _⦋0⦌) (f : (tuple C).Edge w y), f.IsCartesian (proj C) ∧
      (proj C).app _ f.edge = e.edge ∧
      (∃ h, ∀ x hx, (S x hx).cone (edgeCone f.edge) h = γ x hx) ∧ ∀ {D : SSet.{u}} (φ : C ⟶ D),
        (∀ x hx, IsLimitCone (γ x hx ≫ φ)) → (f.map (map φ)).IsCartesian (proj D) := by
  generalize hb : edgeCone e.edge = b at *
  obtain ⟨c, hc, hcq, hcone⟩ := exists_cone _ hq S γ hγ
  have hf : (tuple C).δ 0 (c.app _ (join.mixed conePoint conePoint)) = y := by
    rw [← δ_naturality_apply, join.δ_zero_mixed, ← ConcreteCategory.comp_apply,
      ← NatTrans.comp_app, hcq]
    refine .trans ?_ (yonedaEquiv.apply_symm_apply y)
    exact congrArg ((yonedaEquiv.symm y).app _)
      (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  have hfe : (proj C).app _ (c.app _ (join.mixed conePoint conePoint)) = e.edge := by
    rw [← edgeCone_app_mixed e.edge conePoint conePoint, hb, ← hc]
    rfl
  subst hc
  have hc' : c = edgeCone (c.app _ (join.mixed conePoint conePoint)) := eq_edgeCone _ _ _
  refine ⟨_, .mk _ rfl hf, ?_, hfe, ⟨congrArg (· ≫ proj C) hc'.symm, fun x hx ↦ ?_⟩, fun φ hφ ↦ ?_⟩
  · refine (isCartesian_proj_of_cone c S fun x hx ↦ ?_).of_edge_eq rfl
    rw [hcone]
    exact hγ' x hx
  · refine .trans ?_ (hcone x hx)
    congr 1
    exact hc'.symm
  · refine (isCartesian_proj_of_cone (c ≫ map φ) S
      fun x (hx : IsElement (c ≫ proj C) x) ↦ ?_).of_edge_eq rfl
    exact (congrArg (fun γ ↦ IsLimitCone (γ ≫ φ)) (hcone x hx)).mpr (hφ x hx)

lemma isValid_of_isElement_edgeCone {k k' : finPointedOp.{u} _⦋0⦌} (e : finPointedOp.Edge k k')
    {x : ℕ} (hx : IsElement (edgeCone e.edge) x) : IsValid k x := by
  refine .trans (congrArg (edgeAct · x) ?_) hx.1
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  have h := congrArg (fun v ↦ finPointedOp.σ 0 v) (edgeCone_app_inl e conePoint)
  refine h.symm.trans ?_
  beta_reduce
  rw [← σ_naturality_apply, ← σ_naturality_apply]
  refine congrArg ((edgeCone e.edge).app _) (congrArg ((join.inl _ _).app _) ?_)
  exact stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- An element which is not sent to the basepoint is an element of the pointed set. -/
lemma isValid_of_edgeAct_ne_zero (e : finPointedOp.{u} _⦋1⦌) {a : ℕ} (h : edgeAct e a ≠ 0) :
    IsValid (finPointedOp.δ 0 e) a := by
  have key : edgeAct (finPointedOp.σ 0 (finPointedOp.δ 0 e)) a =
      TauCeti.FinPointed.Hom.act (𝟙 (e.obj 1).unop) a :=
    congrArg (fun f : e.obj 1 ⟶ e.obj 1 ↦ f.unop.act a) (e.map_id 1)
  refine key.trans (TauCeti.FinPointed.act_id_of_lt ?_)
  by_contra ha
  exact h (dite_eq_right ha)

/-- The coordinate of a map of pointed sets at an element `x` with only one preimage `a`. -/
noncomputable def coordinateOfPreimage {k k' : finPointedOp.{u} _⦋0⦌} (e : finPointedOp.Edge k k')
    {x a : ℕ} (hx : IsElement (edgeCone e.edge) x) (ha : edgeAct e.edge a = x)
    (ha' : ∀ b, IsValid k' b → edgeAct e.edge b = x → b = a) :
    Coordinate (edgeCone e.edge) x :=
  .ofMono (𝟙 Δ[0]) (fun _ s _ ↦ ⟨s, rfl⟩) (fun _ ↦ a) hx
    (fun p l ↦ by rw [edgeCone_app_mixed]; exact ha)
    (fun p l b hb hb' ↦ ⟨l, rfl, by
      rw [edgeCone_app_mixed] at hb'
      rw [edgeCone_app_inr] at hb
      exact (ha' b hb hb').symm⟩)

/-- A map of tuples whose components are equivalences is Cartesian over the pointed sets if every
element of the source other than the basepoint has exactly one preimage. -/
theorem isCartesian_proj_of_existsUnique [Quasicategory C] {x y : (tuple C) _⦋0⦌}
    (f : (tuple C).Edge x y)
    (hf : ∀ b, IsValid ((proj C).app _ x) b → b ≠ 0 →
      ∃! a, IsValid ((proj C).app _ y) a ∧ edgeAct ((proj C).app _ f.edge) a = b)
    (hc : ∀ a h, (Edge.mk' (component f.edge a h)).IsEquivalence) :
    f.IsCartesian (proj C) := by
  have h : edgeCone f.edge ≫ proj C = edgeCone (f.map (proj C)).edge := edgeCone_comp _ _
  choose a ha ha' using fun b (hx : IsElement (edgeCone (f.map (proj C)).edge) b) ↦
    hf b (isValid_of_isElement_edgeCone _ hx) hx.2
  let S (b : ℕ) (hx : IsElement (edgeCone (f.map (proj C)).edge) b) :=
    coordinateOfPreimage (f.map (proj C)) hx (ha b hx).2 fun c hc hc' ↦ ha' b hx c ⟨hc, hc'⟩
  have hS (b : ℕ) (hx) : IsLimitCone ((S b hx).cone (edgeCone f.edge) h) := by
    refine (isLimitCone_iff_of_point ((S b hx).cone (edgeCone f.edge) h) conePoint).2 ?_
    have e₀ : (edgeCone f.edge).app _ (join.mixed conePoint conePoint) = f.edge :=
      edgeCone_app_mixed _ _ _
    have hn : edgeAct ((proj C).app _ ((edgeCone f.edge).app _
        (join.mixed conePoint conePoint))) (a b hx) ≠ 0 := by
      rw [e₀]
      exact (ha b hx).2.trans_ne hx.2
    have := ((S b hx).cone_app_mixed (edgeCone f.edge) h conePoint conePoint hn).trans
      (component_congr e₀ rfl hn)
    exact (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := Edge.mk' _) this).2
      (hc (a b hx) ((ha b hx).2.trans_ne hx.2))
  exact isCartesian_proj_of_coordinate_of_eq f h S hS

/-- There are Cartesian lifts of the maps of pointed sets for which every element other than the
basepoint has exactly one preimage. The components of these lifts are
equivalences, and the lifts are preserved by all maps `C ⟶ D`. -/
theorem exists_isCartesian_lift_of_existsUnique [Quasicategory C] {k : finPointedOp.{u} _⦋0⦌}
    (y : (tuple C) _⦋0⦌) (e : finPointedOp.Edge k ((proj C).app _ y))
    (he : ∀ x, IsValid k x → x ≠ 0 →
      ∃! a, IsValid ((proj C).app _ y) a ∧ edgeAct e.edge a = x) :
    ∃ (w : (tuple C) _⦋0⦌) (f : (tuple C).Edge w y), f.IsCartesian (proj C) ∧
      (proj C).app _ f.edge = e.edge ∧
      (∀ a h, (Edge.mk' (component f.edge a h)).IsEquivalence) ∧
      ∀ {D : SSet.{u}} [Quasicategory D] (φ : C ⟶ D),
        (f.map (map φ)).IsCartesian (proj D) := by
  have hq : yonedaEquiv.symm y ≫ proj C = join.inr _ _ ≫ edgeCone e.edge := by
    rw [inr_edgeCone, yonedaEquiv_symm_comp]
  choose a ha ha' using fun x (hx : IsElement (edgeCone e.edge) x) ↦
    he x (isValid_of_isElement_edgeCone e hx) hx.2
  let S (x : ℕ) (hx : IsElement (edgeCone e.edge) x) : Coordinate (edgeCone e.edge) x :=
    coordinateOfPreimage e hx (ha x hx).2 fun b hb hb' ↦ ha' x hx b ⟨hb, hb'⟩
  let D (x : ℕ) (hx : IsElement (edgeCone e.edge) x) : Δ[0] ⟶ C := (S x hx).diagram _ hq
  have hD {B : SSet.{u}} [Quasicategory B] (g : Δ[0] ⟶ B) :
      IsLimitCone (stdSimplex.isTerminalObj₀.from _ ≫ g : join Δ[0] Δ[0] ⟶ B) :=
    (isLimitCone_iff_of_point _ conePoint).2 (isEquivalence_app_of_point g _)
  have hγ (x) (hx) : join.inr Δ[0] _ ≫ stdSimplex.isTerminalObj₀.from _ ≫ D x hx =
      (S x hx).diagram _ hq := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
      (Category.id_comp _)
  obtain ⟨w, f, hf, hfe, ⟨hb, hcone⟩, hf'⟩ := exists_isCartesian_lift y e hq S
    (fun x hx ↦ stdSimplex.isTerminalObj₀.from _ ≫ D x hx) hγ fun x hx ↦ hD (D x hx)
  refine ⟨w, f, hf, hfe, fun b h ↦ ?_, fun φ ↦ hf' φ fun x hx ↦ hD (D x hx ≫ φ)⟩
  have hbe : edgeAct e.edge b = edgeAct ((proj C).app _ f.edge) b := by rw [hfe]
  have hx : IsElement (edgeCone e.edge) (edgeAct e.edge b) := by
    refine ⟨?_, hbe.trans_ne h⟩
    have h₁ := isValid_edgeAct e.edge b
    refine .trans (congrArg (edgeAct · _) ?_) h₁
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    refine .trans ?_ (congrArg (fun v ↦ finPointedOp.σ 0 v) ((edgeCone_app_inl e conePoint).trans
      e.src_eq.symm))
    beta_reduce
    rw [← σ_naturality_apply, ← σ_naturality_apply]
    refine congrArg ((edgeCone e.edge).app _) (congrArg ((join.inl _ _).app _) ?_)
    exact stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
  have hab : a _ hx = b := by
    refine (ha' _ hx b ⟨?_, rfl⟩).symm
    rw [← e.tgt_eq]
    exact isValid_of_edgeAct_ne_zero _ (hbe.trans_ne h)
  have e₀ : (edgeCone f.edge).app _ (join.mixed conePoint conePoint) = f.edge :=
    edgeCone_app_mixed _ _ _
  have hn : edgeAct ((proj C).app _ ((edgeCone f.edge).app _
      (join.mixed conePoint conePoint))) (a _ hx) ≠ 0 := by
    rw [e₀, hab]
    exact h
  have := ((S _ hx).cone_app_mixed (edgeCone f.edge) hb conePoint conePoint hn).trans
    (component_congr e₀ hab hn)
  refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := Edge.mk' _) this).1 ?_
  rw [hcone]
  exact isEquivalence_app_of_point (D _ hx) _

/-- The projection from tuples to finite pointed sets is a categorical fibration. -/
instance categoricalFibration_proj [Quasicategory C] : CategoricalFibration (proj C) where
  mem := (inferInstance : InnerFibration (proj C)).mem
  exists_isEquivalence_lift x y e he := by
    let I := he.invStruct
    have hI : (Edge.mk' I.inv.edge).IsEquivalence :=
      (Edge.isEquivalence_mk'_edge_iff _).2 I.invStructInv.isEquivalence
    obtain ⟨w, f, hf, hfe, -, -⟩ := exists_isCartesian_lift_of_existsUnique x I.inv fun a ha _ ↦ by
      obtain ⟨b, hb, hb'⟩ := exists_isValid_edgeAct_eq hI (a := a) (by rwa [I.inv.src_eq])
      rw [I.inv.tgt_eq] at hb
      refine ⟨b, ⟨hb, hb'⟩, fun c hc ↦ eq_of_edgeAct_eq hI ?_ ?_ (hc.2.trans hb'.symm)⟩
      · rw [I.inv.tgt_eq]
        exact hc.1
      · rwa [I.inv.tgt_eq]
    obtain rfl : (proj C).app _ w = y := by
      rw [← f.src_eq, δ_naturality_apply, hfe, I.inv.src_eq]
    have hfI : f.map (proj C) = I.inv := Edge.ext hfe
    have hf' : f.IsEquivalence := by
      rw [Edge.isEquivalence_iff_isCartesian_and_isEquivalence_map f (proj C), hfI]
      exact ⟨hf, I.invStructInv.isEquivalence⟩
    let J := hf'.invStruct
    refine ⟨w, J.inv, J.invStructInv.isEquivalence, ?_⟩
    exact congrArg Edge.edge (nerve.edge_eq_of_compStruct (J.map (proj C)).invHomId
      (by rw [hfI]; exact I.invHomId))

end tuple

end SSet
