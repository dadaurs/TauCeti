/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ClassifyUnder

/-!
# Classification of objects under a fixed member

Let `S` be the universal strict family of `κ`-presentable symmetric monoidal quasicategories over
`𝒮`, and let `V` be its member at an object `c`. A strict `κ`-presentable symmetric monoidal
quasicategory `M` with a functor `v : V ⟶ M` which preserves small colimits and `κ`-compact objects
is, up to equivalence under `V`, the member of the universal family at an object of `𝒮_{c/}`.

## Main results

* `SSet.UniversalPresentableFamily.exists_equivalentUnder`

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

open scoped Prod

namespace SSet

open QCat MultilinearOperators SimplexIndex

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ') {c : S.base _⦋0⦌}

private abbrev Pt : Type (w + 1) := Discrete PUnit.{w + 2}

private abbrev Em : Type (w + 1) := Discrete PEmpty.{w + 2}

private abbrev incl : Em.{w} ⥤ Pt.{w} := Functor.empty _

private lemma obj_injective : Function.Injective (WithInitial.map incl.{w}).obj := by
  rintro (a | _) (b | _) _
  · exact a.as.elim
  · exact a.as.elim
  · exact b.as.elim
  · rfl

/-- **Classification of objects under a fixed member.** -/
theorem exists_equivalentUnder {M : FinPointed.{w + 1} ⥤ SSet.{w + 1}}
    (hM : ∀ n, Quasicategory (M.obj n)) (hS : IsSegalDiagram M)
    (hP : PresentableTensor.objects.{w, w + 1} κ (M.obj (.mk 1)))
    (hm : IsMultilinearMonoid smallShape.{w, w + 1} M)
    (hMκ : MultilinearDiagram.PreservesCompactTuples.{w, w + 1} κ (monoidDiagram M))
    {v : S.member c ⟶ M}
    (hv : PreservesColimitsOfShapes smallShape.{w, w + 1} (v.app (.mk 1)))
    (hvκ : ∀ x : ((S.member c).obj (.mk 1)) _⦋0⦌, IsCardinalCompact x κ →
      IsCardinalCompact (C := M.obj (.mk 1)) ((v.app (.mk 1)).app _ x) κ) :
    ∃ (x : (cosliceModel S.base c : SSet.{w + 1}) _⦋0⦌)
      (m : S.member c ⟶ monoidFamily.member (coneFamily S.family.functor (cone c)) (vertex x)),
      (∀ n, m.app n = (coneMap S.family.functor (coneVertex c)).app (n, vertex x)) ∧
        EquivalentUnder m v := by
  have : Mono (nerveMap (WithInitial.map incl.{w})) := Functor.mono_nerveMap _ obj_injective
  let j : Em.{w} ⥤ SimplexIndex (cosliceModel S.base c : SSet.{w + 1}) := Functor.empty _
  let θ : coneFamily S.family.functor (j ⋙ cone c) ≅
      (𝟭 _).prod incl ⋙ CategoryTheory.Prod.fst _ Pt.{w} ⋙ M :=
    NatIso.ofComponents (fun l ↦ l.2.as.elim) fun {l _} _ ↦ l.2.as.elim
  have hid : PreservesColimitsOfShapes smallShape.{w, w + 1} (M.map (𝟙 (.mk 1))) :=
    (congrArg (PreservesColimitsOfShapes _) (M.map_id _)).mpr
      ((IsCategoricalEquivalence.id ⟨M.obj (.mk 1), hM _⟩).preservesColimitsOfShapes _)
  obtain ⟨r, -, h, -⟩ := S.exists_classifyUnder incl.{w} j
    (Z := CategoryTheory.Prod.fst _ Pt.{w} ⋙ M) (fun l ↦ hM l.1) (fun _ ↦ hS) (fun _ ↦ hP)
    ⟨fun _ ↦ hm, fun _ ↦ hid⟩ (fun l l' β x hx i ↦ hMκ β.1 x hx i)
    (v := (CategoryTheory.Prod.fst _ Pt.{w}).whiskerLeft v) (fun _ ↦ hv) (fun _ ↦ hvκ) (θ := θ)
    (by ext1; funext l; exact l.2.as.elim)
  let p : (nerve Pt.{w}) _⦋0⦌ := nerveEquiv.symm ⟨⟨⟩⟩
  let y := vertex p
  exact ⟨r.app _ p, (CategoryTheory.Prod.sectL _ y).whiskerLeft
      (coneMap S.family.functor (coneVertices (map r))), fun _ ↦ rfl,
        h.whiskerLeft (CategoryTheory.Prod.sectL _ y)⟩
end UniversalPresentableFamily

end SSet

end
