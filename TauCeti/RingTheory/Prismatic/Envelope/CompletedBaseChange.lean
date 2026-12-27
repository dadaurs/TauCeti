/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Envelope.CompletedLinearization

/-!
# Completed base change to a termwise complete algebra diagram

A semilinear map into a complete diagram induces a linear map from the
completion of the scalar extension. Evaluation on tensors recovers the
original map, and finite pushout squares make the extension an isomorphism.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace CommAlgCat

universe u

variable {A B : Type u} [CommRing A] [CommRing B]
  {C : Type*} [Category* C] {X : C ⥤ CommAlgCat.{u} A} {Y : C ⥤ CommAlgCat.{u} B}
  (p : ℕ) (f : A →+* B) (a : X ⟶ Y ⋙ restrictScalars f)

local notation "J" => Ideal.span {(p : B)}
local notation "K" => adicCompletion B (J)
local notation "η" => adicCompletionOf B (J)
local notation "F" n:max T:max g:max =>
  Ideal.quotientMap (Ideal.span {((p ^ n : ℕ) : T)}) g Ideal.span_natCast_le_comap

variable (hc : ∀ i, IsAdicComplete (Ideal.span {(p : Y.obj i)}) (Y.obj i))

include hc in
theorem isIso_diagramCompletionOf : IsIso (Functor.whiskerLeft Y (η)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro i
  have : IsAdicComplete ((J).map (algebraMap B (Y.obj i))) (Y.obj i) := by
    rw [Ideal.map_span_natCast]
    exact hc i
  let g := (η).app (Y.obj i)
  have hg : Function.Bijective g.hom := by
    have he : ⇑g.hom = ⇑(AdicCompletion.ofAlgEquiv ((J).map (algebraMap B (Y.obj i)))) :=
      funext (adicCompletionOf_app_hom B (J) (Y.obj i))
    rw [he]
    exact (AdicCompletion.ofAlgEquiv ((J).map (algebraMap B (Y.obj i)))).bijective
  exact (isoMk (AlgEquiv.ofBijective g.hom hg)).isIso_hom

/-- Termwise ordinary completion of the scalar extension along a homomorphism. -/
@[expose] def completedExtension (X : C ⥤ CommAlgCat.{u} A) : C ⥤ CommAlgCat.{u} B :=
  letI := f.toAlgebra
  (X ⋙ extendScalars A B) ⋙ (K)

/-- The extension of a semilinear map to a termwise complete target. -/
@[expose] def completedBaseChange (hc : ∀ i, IsAdicComplete (Ideal.span {(p : Y.obj i)})
    (Y.obj i)) : completedExtension p f X ⟶ Y :=
  letI := f.toAlgebra
  letI := isIso_diagramCompletionOf p hc
  Functor.whiskerRight (diagramLinearization (A := A) (B := B) (X := X) (Y := Y) a) (K) ≫
    inv (Functor.whiskerLeft Y (η))

theorem completedBaseChange_of_tmul (i : C) (b : B) (x : X.obj i) :
    letI := f.toAlgebra
    ((completedBaseChange p f a hc).app i).hom
        (((η).app ((extendScalars A B).obj (X.obj i))).hom (b ⊗ₜ[A] x)) =
      b • (show Y.obj i from (a.app i).hom x) := by
  let := f.toAlgebra
  have := isIso_diagramCompletionOf p hc
  let t := diagramLinearization (A := A) (B := B) (X := X) (Y := Y) a
  have h : (η).app _ ≫ (completedBaseChange p f a hc).app i = t.app i := by
    change (η).app _ ≫ (K).map (t.app i) ≫ (inv (Functor.whiskerLeft Y (η))).app i = _
    rw [← Category.assoc, ← NatTrans.naturality, Category.assoc]
    exact (congrArg (t.app i ≫ ·) (NatTrans.congr_app
      (IsIso.hom_inv_id (Functor.whiskerLeft Y (η))) i)).trans (Category.comp_id _)
  exact (congrArg (fun g ↦ g.hom (b ⊗ₜ[A] x)) h).trans
    (diagramLinearization_tmul (A := A) (B := B) (X := X) (Y := Y) a i b x)

/-- The completed base change comparison is an isomorphism under the
finite pushout condition. -/
theorem isIso_completedBaseChange
    (h : ∀ (i : C) (n : ℕ), IsPushout (CommRingCat.ofHom (F n B(f)))
      (CommRingCat.ofHom (F n(X.obj i)(algebraMap A (X.obj i))))
      (CommRingCat.ofHom (F n(Y.obj i)(algebraMap B (Y.obj i))))
      (CommRingCat.ofHom (F n(Y.obj i)(a.app i).hom.toRingHom))) :
    IsIso (completedBaseChange p f a hc) := by
  let := f.toAlgebra
  have := isIso_diagramCompletionOf p hc
  have := isIso_completedLinearization (A := A) (B := B) (X := X) (Y := Y) p a h
  unfold completedBaseChange
  exact IsIso.comp_isIso (f := Functor.whiskerRight (diagramLinearization
    (A := A) (B := B) (X := X) (Y := Y) a) (K)) (h := inv (Functor.whiskerLeft Y (η)))

variable {Z : C ⥤ CommAlgCat.{u} A} {T : C ⥤ CommAlgCat.{u} B}

/-- The termwise completed extension of a map of diagrams. -/
@[expose] def completedExtensionMap (u : Z ⟶ X) :
    completedExtension p f Z ⟶ completedExtension p f X :=
  letI := f.toAlgebra
  Functor.whiskerRight (Functor.whiskerRight u (extendScalars A B)) (K)

/-- A commuting square over the base map induces a commuting square
after extending and completing the upper row. -/
theorem completedBaseChange_square (b : Z ⟶ T ⋙ restrictScalars f)
    (ht : ∀ i, IsAdicComplete (Ideal.span {(p : T.obj i)}) (T.obj i))
    (u : Z ⟶ X) (v : T ⟶ Y) (h : u ≫ a = b ≫ Functor.whiskerRight v (restrictScalars f)) :
    completedExtensionMap p f u ≫ completedBaseChange p f a hc =
      completedBaseChange p f b ht ≫ v := by
  let := f.toAlgebra
  have := isIso_diagramCompletionOf p hc
  have := isIso_diagramCompletionOf p ht
  let s := diagramLinearization (A := A) (B := B) (X := X) (Y := Y) a
  let t := diagramLinearization (A := A) (B := B) (X := Z) (Y := T) b
  have e : Functor.whiskerRight u (extendScalars A B) ≫ s = t ≫ v := by
    unfold s t
    rw [← diagramLinearization_precomp]
    exact (congrArg (fun g ↦ diagramLinearization (A := A) (B := B) (X := Z) (Y := Y) g)
      h).trans (diagramLinearization_postcomp (A := A) (B := B) (X := Z) (Y := T) b v)
  apply NatTrans.ext
  funext i
  have hu := congrArg (K).map (NatTrans.congr_app e i)
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Functor.map_comp] at hu
  have hv : (K).map (v.app i) ≫ (inv (Functor.whiskerLeft Y (η))).app i =
      (inv (Functor.whiskerLeft T (η))).app i ≫ v.app i := by
    apply (cancel_mono ((Functor.whiskerLeft Y (η)).app i)).mp
    rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, IsIso.inv_hom_id]
    change _ ≫ 𝟙 _ = _ ≫ v.app i ≫ (η).app _
    rw [← Functor.id_map (v.app i), NatTrans.naturality, ← Category.assoc]
    rw [← Functor.whiskerLeft_app, ← NatTrans.comp_app, IsIso.inv_hom_id]
    simp
  change (K).map _ ≫ (K).map (s.app i) ≫ _ = ((K).map (t.app i) ≫ _) ≫ v.app i
  rw [← Category.assoc, hu, Category.assoc, hv, Category.assoc]

end CommAlgCat
