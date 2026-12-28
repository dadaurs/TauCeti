/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.BaseChange
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Basic

/-!
# Base change for the Dold–Puppe construction

Given a square `P ⋙ G ≅ F ⋙ Q`, we obtain a corresponding square on connective chain
complexes, with `P` and `Q` replaced by their Dold–Puppe functors. Only the vertical
functors `F` and `G` need to be additive. This gives a strict comparison before passing
to the derived category or imposing projectivity on the input complex.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial

namespace CategoryTheory.Functor

variable {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
  [Preadditive D] [Preadditive H]
  {P : C ⥤ D} {Q : E ⥤ H} {F : C ⥤ E} {G : D ⥤ H} [G.Additive] (e : P ⋙ G ≅ F ⋙ Q)

/-- Apply the square levelwise, then pass to the alternating face map complexes.
This comparison also works for simplicial models given independently of Dold–Kan. -/
def alternatingFaceMapComplexBaseChangeIso :
    (SimplicialObject.whiskering C D).obj P ⋙ alternatingFaceMapComplex D ⋙
        G.mapHomologicalComplex _ ≅
      (SimplicialObject.whiskering C E).obj F ⋙
        (SimplicialObject.whiskering E H).obj Q ⋙ alternatingFaceMapComplex H :=
  isoWhiskerLeft _ (alternatingFaceMapComplexCompMapHomologicalComplexIso G) ≪≫
    isoWhiskerRight ((SimplicialObject.whiskering C H).mapIso e) (alternatingFaceMapComplex H)

/-- In degree `n` the simplicial comparison is the given comparison at the `n`-simplices. -/
@[simp]
lemma alternatingFaceMapComplexBaseChangeIso_hom_app_f (X : SimplicialObject C) (n : ℕ) :
    ((alternatingFaceMapComplexBaseChangeIso e).hom.app X).f n = e.hom.app (X _⦋n⦌) :=
  Category.id_comp _

variable [Preadditive C] [Preadditive E] [HasFiniteCoproducts C] [HasFiniteCoproducts E]
  [IsIdempotentComplete C] [IsIdempotentComplete E] [F.Additive]

/-- The natural isomorphism induced by a base change square on Dold–Puppe chain complexes. -/
def doldPuppeBaseChangeIso :
    P.doldPuppeFunctor ⋙ G.mapHomologicalComplex _ ≅
      F.mapHomologicalComplex _ ⋙ Q.doldPuppeFunctor :=
  isoWhiskerLeft Γ₀ (alternatingFaceMapComplexBaseChangeIso e) ≪≫
    isoWhiskerRight (Γ₀.baseChangeIso F)
      ((SimplicialObject.whiskering E H).obj Q ⋙ alternatingFaceMapComplex H)

/-- The comparison in each degree first compares the two functors on the denormalization
and then uses the compatibility of denormalization with scalar extension. -/
@[simp]
lemma doldPuppeBaseChangeIso_hom_app_f (K : ChainComplex C ℕ) (n : ℕ) :
    ((doldPuppeBaseChangeIso e).hom.app K).f n =
      e.hom.app ((Γ₀.obj K) _⦋n⦌) ≫ Q.map (((Γ₀.baseChangeIso F).hom.app K).app
        (Opposite.op ⦋n⦌)) := by
  change ((alternatingFaceMapComplexBaseChangeIso e).hom.app (Γ₀.obj K)).f n ≫ _ = _
  rw [alternatingFaceMapComplexBaseChangeIso_hom_app_f]
  rfl

end CategoryTheory.Functor
