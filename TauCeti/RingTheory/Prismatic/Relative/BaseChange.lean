/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import TauCeti.RingTheory.Prismatic.Relative.Cech

/-!
# Base change of prismatic presentations

Let `P → Q` be a map of prisms, with underlying ring map `A → B`. Given a pushout
`S = B ⊗[A] R` of rings and a generating family of `R`, the prismatic presentation over
`Q` on the images of the same generators is a pushout of prisms. This applies to every
term of the Čech–Alexander diagram.

The conclusion is a universal property in the category of prisms. Identifying the underlying
ring with a completed tensor product requires a further comparison.
-/

public noncomputable section

open CategoryTheory Limits

universe u

namespace TauCeti.Prism.Relative

variable {p : ℕ} [Fact p.Prime] {A B R S σ : Type u} [CommRing A] [CommRing B]
  [CommRing R] [CommRing S] [DeltaRing p A] [DeltaRing p B] [Algebra A R] [Algebra B S]
  {P : Prism p A} {Q : Prism p B}

section Point

variable (X : Relative.{u, u, u} P R) {T : PrismCat.{u} p}

/-- Transport an affine point along a map of the underlying prisms. -/
@[expose] def pointAlong (g : X.D.prism.Hom T.prism) : R →+* T ⧸ T.prism.ideal :=
  (Ideal.quotientMap T.prism.ideal g.toRingHom
    (Ideal.map_le_iff_le_comap.mp g.map_ideal_le)).comp X.siteMap

theorem pointAlong_lift (g : X.D.prism.Hom T.prism) {r : R} {x : X.D}
    (hx : X.siteMap r = Ideal.Quotient.mk _ x) :
    X.pointAlong g r = Ideal.Quotient.mk _ (g x) := by
  rw [pointAlong, RingHom.comp_apply, hx]
  rfl

@[simp]
theorem pointAlong_base (g : X.D.prism.Hom T.prism) (a : A) :
    X.pointAlong g (algebraMap A R a) = Ideal.Quotient.mk _ (g (X.base a)) :=
  X.pointAlong_lift g (X.comm a)

/-- A prism map under the base which transports the given point defines a relative map. -/
@[expose] def homOfPoint {Y : Relative.{u, u, u} P R} (g : X.D.prism.Hom Y.D.prism)
    (hb : g.comp X.base = Y.base) (hj : X.pointAlong (T := Y.D) g = Y.siteMap) : X ⟶ Y :=
  ⟨g, hb, fun _ _ hx ↦ (DFunLike.congr_fun hj _).symm.trans (X.pointAlong_lift g hx)⟩

end Point

variable (f : P.Hom Q) (k : R →+* S)
  (hfk : ∀ a : A, k (algebraMap A R a) = algebraMap B S (f a))

/-- Regard a relative prism over `(Q,S)` as one over `(P,R)` by restriction of both maps. -/
@[expose] def restrictBase (Y : Relative.{u, u, u} Q S) : Relative.{u, u, u} P R where
  D := Y.D
  base := Y.base.comp f
  siteMap := Y.siteMap.comp k
  comm a := by rw [RingHom.comp_apply, hfk, Y.comm, Hom.comp_apply]

namespace Presentation

variable {s : σ → R} (X : Presentation P s) (Y : Presentation Q (k ∘ s))

/-- The map sending each generator to the corresponding generator after changing base. -/
@[expose] def baseChangeMap : X.obj ⟶ restrictBase f k hfk Y.obj :=
  X.desc fun i ↦ Y.gen i

/-- The underlying map between the two prismatic envelopes. -/
@[expose] def baseChangeHom : X.obj.D.prism.Hom Y.obj.D.prism :=
  hom (baseChangeMap f k hfk X Y)

/-- On underlying prisms, the change of base preserves the specified lifts. -/
theorem baseChangeMap_gen (i : σ) :
    baseChangeHom f k hfk X Y (X.gen i).val = (Y.gen i).val :=
  congrArg Subtype.val (X.mapLift_desc (Y := restrictBase f k hfk Y.obj) (fun j ↦ Y.gen j) i)

/-- An arbitrary map out of the new presentation transports the original affine point as
dictated by the base change map. -/
private theorem comp_pointAlong {T : PrismCat.{u} p}
    (m : Y.obj.D.prism.Hom T.prism) (r : R) :
    Y.obj.pointAlong m (k r) =
      X.obj.pointAlong (T := T) (m.comp (baseChangeHom f k hfk X Y)) r := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X.obj.siteMap r)
  have e : Y.obj.siteMap (k r) = Ideal.Quotient.mk _
      (baseChangeHom f k hfk X Y x) := (baseChangeMap f k hfk X Y).property.2 r x hx.symm
  rw [pointAlong_lift _ _ e, pointAlong_lift _ _ hx.symm, Hom.comp_apply]

variable (hp : IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom f.toRingHom)
    (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap B S)))

include hp in
private theorem exists_point {T : PrismCat.{u} p} (u : X.obj.D.prism.Hom T.prism)
    (v : Q.Hom T.prism) (huv : u.comp X.obj.base = v.comp f) :
    ∃! j : S →+* T ⧸ T.prism.ideal, (∀ r, j (k r) = X.obj.pointAlong u r) ∧
      ∀ b, j (algebraMap B S b) = Ideal.Quotient.mk _ (v b) := by
  let l := CommRingCat.ofHom (X.obj.pointAlong u)
  let r := CommRingCat.ofHom ((Ideal.Quotient.mk T.prism.ideal).comp v.toRingHom)
  have e : CommRingCat.ofHom (algebraMap A R) ≫ l = CommRingCat.ofHom f.toRingHom ≫ r := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change X.obj.pointAlong u (algebraMap A R a) = Ideal.Quotient.mk _ (v (f a))
    rw [pointAlong_base, ← Hom.comp_apply, huv, Hom.comp_apply]
  refine ⟨(hp.desc l r e).hom, ⟨fun x ↦ ?_, fun b ↦ ?_⟩, ?_⟩
  · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hp.inl_desc l r e)) x
  · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hp.inr_desc l r e)) b
  · rintro j ⟨hj, hj'⟩
    apply congrArg CommRingCat.Hom.hom
      (a₁ := CommRingCat.ofHom j) (a₂ := hp.desc l r e)
    apply hp.hom_ext
    · rw [hp.inl_desc]
      exact CommRingCat.hom_ext (RingHom.ext hj)
    · rw [hp.inr_desc]
      exact CommRingCat.hom_ext (RingHom.ext hj')

include hp in
private theorem existsUnique_desc {T : PrismCat.{u} p} (u : X.obj.D.prism.Hom T.prism)
    (v : Q.Hom T.prism) (huv : u.comp X.obj.base = v.comp f) :
    ∃! m : Y.obj.D.prism.Hom T.prism,
      m.comp (baseChangeHom f k hfk X Y) = u ∧ m.comp Y.obj.base = v := by
  obtain ⟨j, ⟨hjr, hjb⟩, uniq⟩ := exists_point f k X hp u v huv
  let Z : Relative Q S := ⟨T, v, j, hjb⟩
  let a : X.obj ⟶ restrictBase f k hfk Z :=
    X.obj.homOfPoint u huv (RingHom.ext fun r ↦ (hjr r).symm)
  let y : (i : σ) → Z.Lifts ((k ∘ s) i) := fun i ↦
    ⟨u (X.gen i).val, (hjr (s i)).trans (X.obj.pointAlong_lift u (X.gen i).property)⟩
  let d := Y.desc y
  have hd (i : σ) : hom d (Y.gen i).val = u (X.gen i).val :=
    congrArg Subtype.val (Y.mapLift_desc y i)
  refine ⟨hom d, ⟨?_, hom_comp_base d⟩, ?_⟩
  · let b : restrictBase f k hfk Y.obj ⟶ restrictBase f k hfk Z :=
      ⟨d.val, by
        change (hom d).comp (Y.obj.base.comp f) = (Z.base.comp f)
        rw [← Hom.comp_assoc, hom_comp_base], fun r ↦ d.property.2 (k r)⟩
    have e : baseChangeMap f k hfk X Y ≫ b = a := by
      apply X.hom_ext
      intro i
      rw [mapLift_comp]
      apply Subtype.ext
      change hom d (baseChangeHom f k hfk X Y (X.gen i).val) = u (X.gen i).val
      rw [baseChangeMap_gen, hd]
    exact (hom_comp (baseChangeMap f k hfk X Y) b).symm.trans (congrArg hom e)
  · rintro m ⟨hm, hm'⟩
    have hpoint : Y.obj.pointAlong m = j := by
      apply uniq
      constructor
      · intro r
        rw [comp_pointAlong f k hfk X Y, hm]
      · intro b
        rw [pointAlong_base, ← Hom.comp_apply, hm']
    let b : Y.obj ⟶ Z := Y.obj.homOfPoint m hm' hpoint
    have e : b = d := by
      apply Y.hom_ext
      intro i
      apply Subtype.ext
      change m (Y.gen i).val = hom d (Y.gen i).val
      rw [hd, ← baseChangeMap_gen f k hfk X Y i, ← Hom.comp_apply, hm]
    exact congrArg hom e

include hp in
/-- **Base change of presentations.** A pushout of coefficient rings gives a pushout of
the underlying prisms, with the same generators on the two sides. -/
theorem isPushout_baseChange :
    IsPushout (show PrismCat.of P ⟶ X.obj.D from X.obj.base)
      (show PrismCat.of P ⟶ PrismCat.of Q from f)
      (show X.obj.D ⟶ Y.obj.D from baseChangeHom f k hfk X Y)
      (show PrismCat.of Q ⟶ Y.obj.D from Y.obj.base) := by
  have e : (baseChangeHom f k hfk X Y).comp X.obj.base = Y.obj.base.comp f :=
    hom_comp_base (baseChangeMap f k hfk X Y)
  let c : PushoutCocone (show PrismCat.of P ⟶ X.obj.D from X.obj.base)
      (show PrismCat.of P ⟶ PrismCat.of Q from f) :=
    PushoutCocone.mk (show X.obj.D ⟶ Y.obj.D from baseChangeHom f k hfk X Y)
      (show PrismCat.of Q ⟶ Y.obj.D from Y.obj.base) e
  have h (a : PushoutCocone (show PrismCat.of P ⟶ X.obj.D from X.obj.base)
      (show PrismCat.of P ⟶ PrismCat.of Q from f)) :
      ∃! m : c.pt ⟶ a.pt, c.inl ≫ m = a.inl ∧ c.inr ≫ m = a.inr :=
    existsUnique_desc f k hfk X Y hp (T := a.pt) a.inl a.inr a.condition
  exact IsPushout.of_isColimit (c := c)
    (PushoutCocone.IsColimit.mk _ (fun a ↦ (h a).choose)
      (fun a ↦ (h a).choose_spec.1.1) (fun a ↦ (h a).choose_spec.1.2)
      (fun a m hl hr ↦ (h a).choose_spec.2 m ⟨hl, hr⟩))

end Presentation

namespace CechDiagram

variable {s : σ → R} (X : CechDiagram P s) (Y : CechDiagram Q (k ∘ s))

/-- The pushout comparison in every cosimplicial degree. -/
@[expose] def baseChangeMap :
    X.nerve.cosimplicial ⋙ forget P R ⟶ Y.nerve.cosimplicial ⋙ forget Q S where
  app n := Presentation.baseChangeHom f k hfk (X.term n.len) (Y.term n.len)
  naturality {m n} α := by
    let a := Presentation.baseChangeMap f k hfk (X.term m.len) (Y.term m.len)
    let b := Presentation.baseChangeMap f k hfk (X.term n.len) (Y.term n.len)
    let d := Y.nerve.cosimplicial.map α
    let d' : restrictBase f k hfk (Y.term m.len).obj ⟶ restrictBase f k hfk (Y.term n.len).obj :=
      ⟨d.val, by
        change (hom d).comp ((Y.term m.len).obj.base.comp f) = (Y.term n.len).obj.base.comp f
        exact (Hom.comp_assoc _ _ _).symm.trans
          (congrArg (fun g ↦ g.comp f) (hom_comp_base d)), fun r ↦ d.property.2 (k r)⟩
    have e : X.nerve.cosimplicial.map α ≫ b = a ≫ d' := by
      apply (X.term m.len).hom_ext
      rintro ⟨i, j⟩
      erw [mapLift_comp, mapLift_comp, mapLift_map]
      apply Subtype.ext
      change Presentation.baseChangeHom f k hfk (X.term n.len) (Y.term n.len)
        ((X.term n.len).gen (α.toOrderHom i, j)).val =
        hom d (Presentation.baseChangeHom f k hfk (X.term m.len) (Y.term m.len)
          ((X.term m.len).gen (i, j)).val)
      rw [Presentation.baseChangeMap_gen, Presentation.baseChangeMap_gen]
      exact congrArg Subtype.val (Y.mapLift_map α i j).symm
    exact (hom_comp _ _).symm.trans ((congrArg hom e).trans (hom_comp _ _))

/-- Termwise base change of the Čech–Alexander diagram in the category of prisms. -/
theorem isPushout_baseChange
    (hp : IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom f.toRingHom)
      (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap B S))) (n : SimplexCategory) :
    IsPushout (show PrismCat.of P ⟶ (X.term n.len).obj.D from (X.term n.len).obj.base)
      (show PrismCat.of P ⟶ PrismCat.of Q from f) ((baseChangeMap f k hfk X Y).app n)
      (show PrismCat.of Q ⟶ (Y.term n.len).obj.D from (Y.term n.len).obj.base) :=
  Presentation.isPushout_baseChange f k hfk (X.term n.len) (Y.term n.len) hp

end CechDiagram

end TauCeti.Prism.Relative
