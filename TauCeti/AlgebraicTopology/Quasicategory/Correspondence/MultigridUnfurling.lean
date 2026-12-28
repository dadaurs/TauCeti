/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Multigrid
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.PushforwardHypotheses
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.UnfurlingFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardComposition
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ExceptionalPushforward
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.MultigridSquares

/-!
# Unfurling over the cartesian multinerve

Let `P` and `I` be classes of edges of a quasicategory `C`. Let `q : U ⟶ corr C I` be a coCartesian
fibration, viewed as a functor in which a span `x ⟵ z ⟶ y` with second leg `j` in `I` and first leg
`f` acts by `j_! f^*`. Suppose that `f^*` has a right adjoint `f_*` for `f` in `P`, that these right
adjoints satisfy base change, and that they commute with `j_!`
(`SSet.HasProperPushforward`). We prove that the unfurling of `q` along the map
`Tw(T) ⟶ corr C I` of `SSet.multigridTwistedArrow` is a coCartesian fibration over the cartesian
multinerve `T` of `C` (`SSet.HasProperPushforward.coCartesianFibration_proj`). In it an edge of `T`
acts by `f_*` in the direction of `P`, by `j_!` in the direction of `I`, and by `f^*` in the
reversed directions.

Together with `SSet.HasExceptionalPushforward.coCartesianFibration_unfurlProj` this is the coherent
passage to adjoints in the construction of functors out of correspondences
(`SSet.HasExceptionalPushforward.coCartesianFibration_multigrid`).

The proof verifies the conditions `SSet.IsUnfurlable`. The squares which occur there are composites
of a square which is contravariant in both directions and one which is covariant in the direction of
`I` and contravariant in the direction of `P`; these are the squares in the hypotheses on `q`.

## References

* Y. Liu, W. Zheng, *Enhanced six operations and base change theorem for higher Artin stacks*,
  arXiv:1211.5948, the section on partial adjoints.
* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.3.3.
-/

public section

universe u

open CategoryTheory Simplicial MonoidalCategory CategoryTheory.nerve TauCeti Opposite

namespace SSet

open corr

variable {C : SSet.{u}} {κ : Type u} {n : ℕ}

/-- The vertices of the image of a simplex under a map from the square to the nerve of a preorder. -/
private lemma square_app_obj {Q : Type u} [Preorder Q] (f : Δ[1] ⊗ Δ[1] ⟶ nerve Q)
    {m : SimplexCategory} (z : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op m)) (j : Fin (m.len + 1))
    {a b : Fin 2} (ha : z.1.down.toOrderHom j = a) (hb : z.2.down.toOrderHom j = b) :
    (f.app (op m) z).obj j = nerveEquiv (square.vertex f a b) := by
  subst ha hb
  refine (congrArg nerveEquiv
    (f.naturality_apply (SimplexCategory.const ⦋0⦌ m j).op z).symm).trans ?_
  rw [square.vertex_def, SSet.yonedaEquiv_comp]
  refine congrArg (fun v : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ ↦ nerveEquiv (f.app _ v)) ?_
  have (a b : Fin 2) : ((stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) :
      (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) = square.vertex (𝟙 _) a b := by
    rw [square.vertex_def]
    fin_cases a <;> fin_cases b <;>
      exact Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)
  refine Eq.trans ?_ ((this _ _).trans (by rw [square.vertex_def, Category.comp_id]))
  exact Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl) (stdSimplex.ext _ _ fun _ ↦ rfl)

/-- The multi-indices occurring in the squares of correspondences below: the first coordinate is
constant on the second factor, and the other ones move one after the other. -/
private def boxIndex (κ : Type u) (k : Fin 3) (l : Fin 2) : CorrIndex κ 3 := fun
  | none => ![3, 2] l
  | some none => ![0, 0, 1] k
  | some (some _) => ![0, 1, 1] k

private lemma boxIndex_mono {k k' : Fin 3} {l l' : Fin 2} (hk : k ≤ k') (hl : l ≤ l') :
    boxIndex κ k l ≤ boxIndex κ k' l' := by
  have h₁ : Antitone (![3, 2] : Fin 2 → Fin 4) := by decide
  have h₂ : Monotone (![0, 0, 1] : Fin 3 → Fin 4) := by decide
  have h₃ : Monotone (![0, 1, 1] : Fin 3 → Fin 4) := by decide
  rintro (_ | _ | j)
  · exact ⟨fun h ↦ (h rfl).elim, fun _ ↦ h₁ hl⟩
  · exact ⟨fun _ ↦ h₂ hk, fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ h₃ hk, fun h ↦ by simp at h⟩

/-- The rectangle of multi-indices `SSet.boxIndex`. -/
private noncomputable def boxDiagram (κ : Type u) :
    (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ nerve (CorrIndex κ 3) :=
  homOfVertex (fun v ↦ boxIndex κ (v.1 0) (v.2 0)) fun _ _ e ↦ boxIndex_mono
    (le_of_edge_stdSimplex (e.map (CartesianMonoidalCategory.fst Δ[2] Δ[1])))
    (le_of_edge_stdSimplex (e.map (CartesianMonoidalCategory.snd Δ[2] Δ[1])))

private lemma vertex_boxDiagram (i : Fin 3) (a b : Fin 2) :
    nerveEquiv (square.vertex (stdSimplex.δ i ▷ Δ[1] ≫ boxDiagram κ) a b) =
      boxIndex κ (i.succAbove a) b := by
  rw [square.vertex_comp, boxDiagram, nerveEquiv_homOfVertex_app, square.vertex_def]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> rfl

/-- The multi-index with given values in the first, the second and all other directions. -/
private def gridIndex (κ : Type u) (a b c : Fin (n + 1)) :
    MultiIndex (some '' (some '' (Set.univ : Set κ))) n := fun
  | none => a
  | some none => b
  | some (some _) => c

private lemma gridIndex_mono {a b c a' b' c' : Fin (n + 1)} (ha : a ≤ a') (hb : b ≤ b')
    (hc : c' ≤ c) : gridIndex κ a b c ≤ gridIndex κ a' b' c' := by
  rintro (_ | _ | j)
  · exact ⟨fun _ ↦ ha, fun h ↦ by simp at h⟩
  · exact ⟨fun _ ↦ hb, fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ hc⟩

variable [Quasicategory C] [Finite κ] {P I : Set (C _⦋1⦌)} {E : κ → Set (C _⦋1⦌)}
  {F : nerve (MultiIndex (some '' (some '' (Set.univ : Set κ))) n) ⟶ C}
  (hF : IsCartesianMultigrid (fun i : Option (Option κ) ↦ i.elim P fun j ↦ j.elim I E) F)

/-- A square of multi-indices with constant second coordinate gives a square of correspondences which
is contravariant in both directions. -/
lemma multigridCorr_contravariantSquare (hI : IsGeometricSetup C I)
    (p : Δ[1] ⊗ Δ[1] ⟶ nerve (CorrIndex κ n))
    (q : Δ[1] ⊗ Δ[1] ⟶ nerve (MultiIndex (some '' (some '' (Set.univ : Set κ))) n))
    (h₁ : ∀ a b, nerveEquiv (square.vertex p a b) none =
      nerveEquiv (square.vertex q a.rev b.rev) none)
    (h₂ : ∀ a b a' b', nerveEquiv (square.vertex p a b) (some none) =
      nerveEquiv (square.vertex q a' b') (some none))
    (h₃ : ∀ a b k, nerveEquiv (square.vertex p a b) (some (some k)) =
      nerveEquiv (square.vertex q a.rev b.rev) (some (some k))) :
    p ≫ multigridCorr F hF = contravariantSquare hI (q ≫ F) := by
  refine NatTrans.ext (funext fun ⟨m⟩ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
  let z' : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj (op m) := opObjEquiv (reverseSquare.app _ z)
  change corrIndexDiagram (p.app _ z) ≫ F = upper m ≫ yonedaEquiv.symm ((q ≫ F).app _ z')
  have : corrIndexDiagram (p.app _ z) = upper m ≫ yonedaEquiv.symm (q.app _ z') := by
    refine hom_ext_of_preorder fun J ↦ ?_
    obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective J
    obtain ⟨⟨⟨i, j⟩, hij⟩⟩ := J
    change _ = (q.app _ z').obj j.rev
    have h₁' : z'.1.down.toOrderHom j.rev = (z.1.down.toOrderHom j).rev :=
      congrArg (fun l ↦ (z.1.down.toOrderHom l).rev) (Fin.rev_rev j)
    have h₂' : z'.2.down.toOrderHom j.rev = (z.2.down.toOrderHom j).rev :=
      congrArg (fun l ↦ (z.2.down.toOrderHom l).rev) (Fin.rev_rev j)
    rw [square_app_obj q z' j.rev h₁' h₂']
    refine funext fun k ↦ ?_
    rcases k with _ | _ | k
    · exact (congrFun (square_app_obj p z j rfl rfl) _).trans (h₁ _ _)
    · exact (congrFun (square_app_obj p z i rfl rfl) _).trans (h₂ _ _ _ _)
    · exact (congrFun (square_app_obj p z j rfl rfl) _).trans (h₃ _ _ _)
  rw [this, Category.assoc, yonedaEquiv_symm_comp]
  rfl

/-- A square of multi-indices whose first direction changes the second coordinate and whose second
direction changes the first coordinate gives a square of correspondences which is covariant in the
first direction and contravariant in the second one. -/
lemma multigridCorr_mixedSquare (hI : IsGeometricSetup C I)
    (p : Δ[1] ⊗ Δ[1] ⟶ nerve (CorrIndex κ n))
    (q : Δ[1] ⊗ Δ[1] ⟶ nerve (MultiIndex (some '' (some '' (Set.univ : Set κ))) n))
    (hq : IsPullbackSquare (q ≫ F)) (hq' : (square.edgeFst (q ≫ F) 1).edge ∈ I)
    (h₁ : ∀ a b a', nerveEquiv (square.vertex p a b) none =
      nerveEquiv (square.vertex q a' b.rev) none)
    (h₂ : ∀ a b b', nerveEquiv (square.vertex p a b) (some none) =
      nerveEquiv (square.vertex q a b') (some none))
    (h₃ : ∀ a b a' b' k, nerveEquiv (square.vertex p a b) (some (some k)) =
      nerveEquiv (square.vertex q a' b') (some (some k))) :
    p ≫ multigridCorr F hF = mixedSquare hI hq hq' := by
  refine NatTrans.ext (funext fun ⟨m⟩ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
  let y' : (Δ[1] : SSet.{u}).obj (op m) := opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app _ z.2)
  let r : shape.obj m ⟶ Δ[1] ⊗ Δ[1] := CartesianMonoidalCategory.lift
    (lower m ≫ yonedaEquiv.symm z.1) (upper m ≫ yonedaEquiv.symm y')
  change corrIndexDiagram (p.app _ z) ≫ F = r ≫ q ≫ F
  have : corrIndexDiagram (p.app _ z) = r ≫ q := by
    refine hom_ext_of_preorder fun J ↦ ?_
    obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective J
    obtain ⟨⟨⟨i, j⟩, hij⟩⟩ := J
    let z' : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
      r.app _ (show (shape.obj m) _⦋0⦌ from nerveEquiv.symm (interval i j hij))
    have h₂' : z'.2.down.toOrderHom 0 = (z.2.down.toOrderHom j).rev :=
      congrArg (fun l ↦ (z.2.down.toOrderHom l).rev) (Fin.rev_rev j)
    change _ = (q.app _ z').obj 0
    rw [square_app_obj q z' 0 rfl h₂']
    refine funext fun k ↦ ?_
    rcases k with _ | _ | k
    · exact (congrFun (square_app_obj p z j rfl rfl) _).trans (h₁ _ _ _)
    · exact (congrFun (square_app_obj p z i rfl rfl) _).trans (h₂ _ _ _)
    · exact (congrFun (square_app_obj p z j rfl rfl) _).trans (h₃ _ _ _ _ _)
  rw [this, Category.assoc]

/-- Let `q : U ⟶ corr C I` be a coCartesian fibration such that the functors `f^*` for `f` in `P`
have right adjoints which are compatible with base change and with the functors `j_!` for `j` in
`I`. Then `q` satisfies the conditions `SSet.IsUnfurlable` with respect to the map from the twisted
arrows of the cartesian multinerve to correspondences. -/
theorem HasProperPushforward.isUnfurlable {U : SSet.{u}} {hI : IsGeometricSetup C I}
    {q : U ⟶ corr C I} [CoCartesianFibration q] (H : HasProperPushforward hI q P) :
    IsUnfurlable q (multigridTwistedArrow P I E) where
  exists_isCartesian_lift t y hy := by
    let F : nerve (MultiIndex (some '' (some '' (Set.univ : Set κ))) 2) ⟶ C := t.val
    let e := leEdge (gridIndex_mono (κ := κ) (n := 2) (a := 1) (a' := 2) (b := 0) (b' := 0)
      (c := 0) (c' := 0) (by decide) le_rfl le_rfl)
    let e' : C.op _⦋1⦌ := opObjEquiv.symm (F.app _ e.edge)
    have he : (diagram (multigridTwistedArrow P I E) t).app _ (corr.verticalEdge (n := ⦋2⦌)
        (i := 0) (j := 1) (l := 2) (by decide) (by decide)) = (contravariant hI).app _ e' := by
      rw [diagram_multigridTwistedArrow]
      refine Subtype.ext ?_
      let w : (nerve (CorrIndex κ 2)) _⦋1⦌ := (intervalCorrDiagram κ ⦋2⦌).app _
        (corr.verticalEdge (n := ⦋2⦌) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
      change corrIndexDiagram w ≫ F = upper ⦋1⦌ ≫ yonedaEquiv.symm (F.app _ e.edge)
      have : corrIndexDiagram w = upper ⦋1⦌ ≫ yonedaEquiv.symm e.edge := by
        refine hom_ext_of_preorder fun J ↦ ?_
        obtain ⟨J, rfl⟩ := nerveEquiv.symm.surjective J
        obtain ⟨⟨⟨i, j⟩, hij⟩⟩ := J
        change _ = e.edge.obj j.rev
        change Fin 2 at i j
        refine funext fun k ↦ ?_
        fin_cases i <;> fin_cases j <;> rcases k with _ | _ | k <;> rfl
      rw [this, Category.assoc, yonedaEquiv_symm_comp]
    rw [he] at hy ⊢
    obtain ⟨x, f, hf, hf'⟩ := H.exists_isCartesian_lift (Edge.mk' e') (by
      refine t.property.mem none _ ?_
      rintro (_ | _ | k) hk
      exacts [(hk rfl).elim, rfl, rfl]) y
      (hy.trans (δ_naturality_apply (contravariant hI) 0 e').symm)
    exact ⟨f.edge, f.tgt_eq, hf, hf'.of_edge_eq rfl⟩
  exists_isCoCartesian_lift t x hx := by
    obtain ⟨y, f, hf, he⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := q) (x := x)
      ((Edge.mk' _).ofEq hx.symm rfl)
    exact ⟨f.edge, f.src_eq, he, hf.of_edge_eq rfl⟩
  pushforward t := by
    have hF := t.property
    let F : nerve (MultiIndex (some '' (some '' (Set.univ : Set κ))) 3) ⟶ C := t.val
    have := corr.quasicategory hI
    have hbox : box (n := 3) (i := 0) (j := 1) (m := 2) (l := 3) (by decide) (by decide)
        (by decide) ≫ intervalCorrDiagram κ ⦋3⦌ = stdSimplex.δ 1 ▷ Δ[1] ≫ boxDiagram κ := by
      refine square_ext fun a b ↦ ?_
      rw [vertex_boxDiagram, square.vertex_def]
      fin_cases a <;> fin_cases b <;> exact funext fun k ↦ by rcases k with _ | _ | k <;> rfl
    rw [diagram_multigridTwistedArrow, ← Category.assoc, hbox, Category.assoc]
    refine PushforwardPreservesCartesian.comp _ ?_ ?_
    · -- The first square decreases the first coordinate and increases the coordinates in `κ`.
      have h (a b : Fin 4) (h : a ≤ b) (c : Fin 4) : gridIndex κ a 0 c ≤ gridIndex κ b 0 c :=
        gridIndex_mono h le_rfl le_rfl
      have h' (a : Fin 4) : gridIndex κ a 0 1 ≤ gridIndex κ a 0 0 :=
        gridIndex_mono le_rfl le_rfl (by decide)
      let σ := square (h' 2) (h 2 3 (by decide) 1) (h 2 3 (by decide) 0) (h' 3)
      have hσ : IsPullbackSquare (σ ≫ F) := by
        rw [isPullbackSquare_square_comm]
        refine hF.isPullbackSquare_of_eq (i := none) (by simp) _ _ _ _ ?_ ?_ rfl rfl <;>
          · rintro (_ | _ | k) hk
            exacts [(hk rfl).elim, rfl, rfl]
      rw [← Category.assoc, multigridCorr_contravariantSquare hF hI _ σ]
      · refine H.baseChange hσ ?_
        rw [square.edgeSnd_comp_edge, edgeSnd_square_one]
        refine hF.mem none _ ?_
        rintro (_ | _ | k) hk
        exacts [(hk rfl).elim, rfl, rfl]
      · intro a b
        rw [vertex_boxDiagram, nerveEquiv_vertex_square]
        fin_cases a <;> fin_cases b <;> rfl
      · intro a b a' b'
        rw [vertex_boxDiagram, nerveEquiv_vertex_square]
        fin_cases a <;> fin_cases a' <;> fin_cases b' <;> rfl
      · intro a b k
        rw [vertex_boxDiagram, nerveEquiv_vertex_square]
        fin_cases a <;> fin_cases b <;> rfl
    · -- The second square decreases the first coordinate and increases the second one.
      have h (a b : Fin 4) (h : a ≤ b) (c : Fin 4) : gridIndex κ a c 1 ≤ gridIndex κ b c 1 :=
        gridIndex_mono h le_rfl le_rfl
      have h' (a : Fin 4) : gridIndex κ a 0 1 ≤ gridIndex κ a 1 1 :=
        gridIndex_mono le_rfl (by decide) le_rfl
      let σ := square (h' 2) (h 2 3 (by decide) 0) (h 2 3 (by decide) 1) (h' 3)
      have hσ : IsPullbackSquare (σ ≫ F) := by
        refine hF.isPullbackSquare_of_eq (i := some none) (by simp) _ _ _ _ ?_ ?_ rfl rfl <;>
          · rintro (_ | _ | k) hk
            exacts [rfl, (hk rfl).elim, rfl]
      have hσI : (square.edgeFst (σ ≫ F) 1).edge ∈ I := by
        rw [square.edgeFst_comp_edge, edgeFst_square_one]
        refine hF.mem (some none) _ ?_
        rintro (_ | _ | k) hk
        exacts [rfl, (hk rfl).elim, rfl]
      rw [← Category.assoc, multigridCorr_mixedSquare hF hI _ σ hσ hσI]
      · refine H.comm hσ hσI ?_
        rw [square.edgeSnd_comp_edge, edgeSnd_square_one]
        refine hF.mem none _ ?_
        rintro (_ | _ | k) hk
        exacts [(hk rfl).elim, rfl, rfl]
      · intro a b a'
        rw [vertex_boxDiagram, nerveEquiv_vertex_square]
        fin_cases a' <;> fin_cases b <;> rfl
      · intro a b b'
        rw [vertex_boxDiagram, nerveEquiv_vertex_square]
        fin_cases a <;> fin_cases b' <;> rfl
      · intro a b a' b' k
        rw [vertex_boxDiagram, nerveEquiv_vertex_square]
        fin_cases a <;> fin_cases a' <;> fin_cases b' <;> rfl

/-- **Passage to right adjoints.** Let `q : U ⟶ corr C I` be a coCartesian fibration such that the
functors `f^*` for `f` in `P` have right adjoints which are compatible with base change and with the
functors `j_!` for `j` in `I`. Then the unfurling of `q` is a coCartesian fibration over the
cartesian multinerve of `C`. -/
theorem HasProperPushforward.coCartesianFibration_proj {U : SSet.{u}} {hI : IsGeometricSetup C I}
    {q : U ⟶ corr C I} [CoCartesianFibration q] (H : HasProperPushforward hI q P) :
    CoCartesianFibration (unfurling.proj q (multigridTwistedArrow P I E)) :=
  have := corr.quasicategory hI
  H.isUnfurlable.coCartesianFibration_proj

/-- **Coherent passage to adjoints.** Let `p : X ⟶ C` be a Cartesian fibration such that the pullback
functors along `I` have left adjoints and those along `P` have right adjoints, and suppose that the
former satisfy base change and that the latter satisfy base change and commute with the former. Then
the two unfurlings give a coCartesian fibration over the cartesian multinerve of `C`, in which `P`
acts by right adjoints, `I` by left adjoints, and the reversed directions by pullback. -/
theorem HasExceptionalPushforward.coCartesianFibration_multigrid {X : SSet.{u}} {p : X ⟶ C}
    [CartesianFibration p] (hI : IsGeometricSetup C I) (H : HasExceptionalPushforward p I)
    (H' : HasProperPushforward hI (unfurlProj p I) P) :
    CoCartesianFibration (unfurling.proj (unfurlProj p I) (multigridTwistedArrow P I E)) :=
  have := H.coCartesianFibration_unfurlProj
  H'.coCartesianFibration_proj

end SSet
