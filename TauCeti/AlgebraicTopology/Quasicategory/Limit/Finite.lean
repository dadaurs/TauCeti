/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ShapePushout
import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.SimplicialSet.CellAttachment

/-!
# Finite limits and colimits in quasicategories

A quasicategory with an initial vertex and pushouts of spans has colimits of all finite
simplicial diagrams. The proof attaches one nondegenerate simplex at a time, using the colimit
comparison for a pushout of shapes; the induction is `SSet.induction_of_finite`. By reversal, a
terminal vertex and pullbacks of cospans suffice for all finite limits. The empty diagram recovers
the initial or terminal vertex. A pushout under an initial vertex computes a binary coproduct, and a
pullback over a terminal vertex computes a binary product.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.4.2.4.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

variable {C K : SSet.{u}}

namespace coslice

private lemma exists_isColimit_point [C.Quasicategory] (p : Δ[0] ⟶ C) :
    ∃ c, IsColimit p c := by
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective p
  let e := cosliceModelIso x
  exact ⟨_, (isColimit_iff _).2 ((isInitialVertex_cosliceModelVertex x).map_iso e.symm)⟩

/-- Every diagram in a quasicategory indexed by a standard simplex has a colimit. -/
theorem exists_isColimit_stdSimplex [C.Quasicategory] {n : ℕ} (p : Δ[n] ⟶ C) :
    ∃ c, IsColimit p c := by
  cases n with
  | zero => exact exists_isColimit_point p
  | succ n =>
    let e := join.stdSimplexIso.{u} n 0
    let q := e.hom ≫ p
    let j := (⊥ : (Δ[n] : SSet.{u}).Subcomplex).ι
    have : IsIso (join.inr (⊥ : (Δ[n] : SSet.{u}).Subcomplex) Δ[0]) :=
      join.isIso_inr Subcomplex.not_nonempty_bot
    -- The last vertex inclusion is the join of the empty inclusion with the identity of a point.
    have hv : rightAnodyneExtensions (join.inr (Δ[n] : SSet.{u}) Δ[0]) := by
      rw [← Category.id_comp (join.inr (Δ[n] : SSet.{u}) Δ[0]), ← join.inr_map j (𝟙 _)]
      exact rightAnodyneExtensions.comp_mem _ _ (MorphismProperty.of_isIso _ _)
        (join.rightAnodyneExtensions_map_id_stdSimplex_zero j)
    have hr := rlp_map_of_rightAnodyneExtensions q hv
    obtain ⟨c, hc⟩ := exists_isColimit_point (join.inr _ _ ≫ q)
    obtain ⟨d, hd⟩ := exists_app_eq_of_rlp hr c
    refine (exists_isColimit_iff_of_isIso (p := p) e.hom (𝟙 C) (by simp [q])).1 ⟨d, ?_⟩
    exact (isColimit_iff _).2 ((isInitialVertex_app_iff_of_rlp_monomorphisms hr d).1
      (hd ▸ (isColimit_iff _).1 hc))

/-- A cocone on a span from an initial vertex is a pushout cocone exactly when its restriction to
the two targets is a binary coproduct cocone. -/
theorem isColimit_iff_isColimit_coprod_targets_of_isInitialVertex
    {s : (Λ[2, 0] : SSet.{u}) ⟶ C}
    (hs : C.IsInitialVertex (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s)))
    (c : (coslice s) _⦋0⦌) :
    IsColimit s c ↔ IsColimit (horn₂₀.ιTargets ≫ s)
      ((map (p := s) (q := horn₂₀.ιTargets ≫ s) horn₂₀.ιTargets (𝟙 C) (by simp)).app _ c) := by
  rw [isColimit_iff, isColimit_iff,
    isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_map_coprod_targets_of_isInitialVertex hs)]

/-- The cone point of a colimit cocone on a diagram indexed by a standard simplex is equivalent to
the last vertex of the diagram. -/
private lemma mem_apex_stdSimplex [C.Quasicategory] {P : C _⦋0⦌ → Prop}
    (hP : IsClosedUnderEquivalences P) {n : ℕ} {p : Δ[n] ⟶ C} {c : (coslice p) _⦋0⦌}
    (hc : IsColimit p c) (h : ∀ k, P (p.app _ k)) : P ((π p).app _ c) :=
  isClosedUnderEquivalences_iff.1 hP (coslice.edge c _)
    (((stdSimplex.isTerminalVertex_last n).isColimit_iff_isEquivalence_edge c).1 hc) (h _)

/-- Two cocones with a common restriction have the same cone point. -/
private lemma apex_eq_of_restrict {A B : SSet.{u}} {i : A ⟶ B} {p : B ⟶ C} {q : A ⟶ C}
    {h : i ≫ p ≫ 𝟙 C = q} {c : (coslice p) _⦋0⦌} {d : Δ[0] ⟶ coslice q}
    (hd : d = yonedaEquiv.symm c ≫ map i (𝟙 C) h) :
    (d ≫ π q).app _ (yonedaEquiv (𝟙 _)) = (π p).app _ c := by
  subst hd
  rw [Category.assoc, map_π, Category.comp_id, ← yonedaEquiv_comp, Category.id_comp,
    yonedaEquiv_comp, Equiv.apply_symm_apply]

variable [C.Quasicategory]

/-- Let `P` be a property of vertices of a quasicategory which is closed under equivalences, holds
for some initial vertex, and holds for the pushouts of spans with values in `P`, which are required
to exist. Then a finite simplicial diagram with values in `P` has a colimit, with cone point
in `P`. -/
theorem exists_isColimit_of_finite_of_mem {P : C _⦋0⦌ → Prop} (hP : IsClosedUnderEquivalences P)
    (hpush : ∀ q : (Λ[2, 0] : SSet.{u}) ⟶ C, (∀ k, P (q.app _ k)) →
      ∃ c, IsColimit q c ∧ P ((π q).app _ c))
    (hinitial : ∃ x, C.IsInitialVertex x ∧ P x) [K.Finite] (p : K ⟶ C)
    (hp : ∀ k, P (p.app _ k)) : ∃ c, IsColimit p c ∧ P ((π p).app _ c) := by
  induction K using induction_of_finite with
  | of_not_nonempty K hK =>
    obtain ⟨x, hx, hPx⟩ := hinitial
    obtain ⟨c, hc⟩ := (exists_isColimit_iff_exists_isInitialVertex p hK).2 ⟨x, hx⟩
    have hc' := (isColimit_iff_isInitialVertex_π p hK c).1 hc
    obtain ⟨e⟩ := hx.nonempty_edge ((π p).app _ c)
    exact ⟨c, hc, isClosedUnderEquivalences_iff.1 hP e
      (hx.nonempty_invStruct hc' e).some.isEquivalence hPx⟩
  | @of_isPushout n B K f r b sq hbdry hA =>
    obtain ⟨cB, hcB, hB⟩ := hA (r ≫ p) fun k ↦ hp _
    obtain ⟨cA, hcA, hA⟩ := hbdry (∂Δ[n].ι ≫ b ≫ p) fun k ↦ hp _
    obtain ⟨cΔ, hcΔ⟩ := exists_isColimit_stdSimplex (b ≫ p)
    have hΔ := mem_apex_stdSimplex hP hcΔ fun k ↦ hp _
    obtain ⟨F, rfl, rfl, rfl, -⟩ := exists_isColimit_iff_of_isPushout_boundary sq p hcB hcΔ hcA
    obtain ⟨d, hd, hPd⟩ := hpush F.pointSpan fun k ↦ by
        obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective k.val
        fin_cases i
        · have hk : k = (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁).app _ (yonedaEquiv (𝟙 _)) :=
            Subtype.ext (hi.symm.trans (by ext t; fin_cases t; rfl))
          exact hk ▸ hA
        · have hk : k = (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁).app _ (yonedaEquiv (𝟙 _)) :=
            Subtype.ext (hi.symm.trans (by ext t; fin_cases t; rfl))
          have h : F.pointSpan.app _ k = _ := (congrArg _ hk).trans (apex_eq_of_restrict F.span_one)
          exact h ▸ hB
        · have hk : k = (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂).app _ (yonedaEquiv (𝟙 _)) :=
            Subtype.ext (hi.symm.trans (by ext t; fin_cases t; rfl))
          have h : F.pointSpan.app _ k = _ := (congrArg _ hk).trans (apex_eq_of_restrict F.span_two)
          exact h ▸ hΔ
    obtain ⟨w, rfl⟩ := exists_app_eq_of_rlp F.rlp_toCoslicePointSpan d
    have h := congrArg (fun g ↦ g.app _ w) F.toCoslice_π
    exact ⟨_, (F.isColimit_toCoslice_iff hcB hcΔ hcA w).2 hd, h ▸ hPd⟩

/-- A quasicategory with an initial vertex and pushouts has colimits of all finite simplicial
diagrams. A pushout is the colimit of a span indexed by `Λ[2, 0]`. -/
theorem exists_isColimit_of_finite
    (hpush : ∀ q : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsColimit q c)
    (hinitial : ∃ x, C.IsInitialVertex x) [K.Finite] (p : K ⟶ C) :
    ∃ c, IsColimit p c :=
  let ⟨c, hc, _⟩ := exists_isColimit_of_finite_of_mem (P := fun _ ↦ True)
    (isClosedUnderEquivalences_iff.2 fun _ _ _ _ _ ↦ trivial)
    (fun q _ ↦ (hpush q).imp fun _ h ↦ ⟨h, trivial⟩) (hinitial.imp fun _ h ↦ ⟨h, trivial⟩) p
    fun _ ↦ trivial
  ⟨c, hc⟩

end coslice

namespace slice

/-- Every diagram in a quasicategory indexed by a standard simplex has a limit. -/
theorem exists_isLimit_stdSimplex [C.Quasicategory] {n : ℕ} (p : Δ[n] ⟶ C) :
    ∃ c, IsLimit p c := by
  let e := stdSimplex.opIso.{u} ⦋n⦌
  apply (exists_isLimit_iff_exists_isColimit_op p).2
  exact (coslice.exists_isColimit_iff_of_isIso e.inv (𝟙 C.op) (by simp)).1
    (coslice.exists_isColimit_stdSimplex (e.inv ≫ opFunctor.map p))

private lemma isLimit_op_iff_isLimit_op_coprod_targets_of_isTerminalVertex
    {s : (Λ[2, 0] : SSet.{u}) ⟶ C}
    (hs : C.op.IsTerminalVertex (opObjEquiv.symm
      (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s))))
    (c : (slice (opFunctor.map s)) _⦋0⦌) :
    IsLimit (opFunctor.map s) c ↔ IsLimit (opFunctor.map (horn₂₀.ιTargets ≫ s))
      ((map (opFunctor.map horn₂₀.ιTargets) (𝟙 C.op) (by simp)).app _ c) := by
  let d : (coslice s) _⦋0⦌ := (coslice.opSliceIso s).inv.app _
    ((slice (opFunctor.map s)).opObjEquiv.symm c)
  have hd : (slice (opFunctor.map s)).opObjEquiv ((coslice.opSliceIso s).hom.app _ d) = c := by
    simp [d]
  have h₁ := coslice.isColimit_iff_isLimit_op d
  have h₂ := coslice.isColimit_map_iff_isLimit_op (p := s) (q := horn₂₀.ιTargets ≫ s)
    horn₂₀.ιTargets (𝟙 C) (by simp) (i' := opFunctor.map horn₂₀.ιTargets) (g' := 𝟙 C.op) rfl
    (by simp) d
  rw [hd] at h₁ h₂
  exact h₁.symm.trans ((coslice.isColimit_iff_isColimit_coprod_targets_of_isInitialVertex
    ((isInitialVertex_iff_isTerminalVertex_op _).2 hs) d).trans h₂)

/-- If the apex `2` of the cospan `q` is a terminal vertex of `C`, then the apex `0` of the
corresponding span `s` in `Cᵒᵖ` is a terminal vertex of `Cᵒᵖᵒᵖ`. -/
private lemma isTerminalVertex_op_op_of_isTerminalVertex {q : (Λ[2, 2] : SSet.{u}) ⟶ C}
    {s : (Λ[2, 0] : SSet.{u}) ⟶ C.op}
    (hs : (horn.opIso 2 0).hom ≫ q ≫ (opFunctorCompOpFunctorIso.app C).inv = opFunctor.map s)
    (hq : C.IsTerminalVertex (yonedaEquiv (stdSimplex.δ 0 ≫ horn₂₂.ι₀₂ ≫ q))) :
    C.op.op.IsTerminalVertex
      (opObjEquiv.symm (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ s))) := by
  rw [← Category.assoc]
  let E : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  let v : Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) := stdSimplex.δ 1 ≫ horn₂₀.ι₀₁
  have hv : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map v =
      stdSimplex.δ 0 ≫ horn₂₂.ι₀₂ ≫ (horn.opIso 2 0).inv :=
    (horn.map_ι_comp_opIso_inv (i := 0) (SimplexCategory.δ 1) (SimplexCategory.δ 0)
      2 (by decide) 1 (by decide) (by decide)).symm
  have hw : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (v ≫ s) ≫ E.hom =
      stdSimplex.δ 0 ≫ horn₂₂.ι₀₂ ≫ q := by
    simp only [Functor.map_comp, ← Category.assoc, hv, ← hs]
    simp [E]
  -- The vertex of `C` at the apex of the cospan `q` is the image under `E` of the vertex of
  -- `Cᵒᵖᵒᵖ` at the apex of the span `s`.
  have hvertex : yonedaEquiv (stdSimplex.δ 0 ≫ horn₂₂.ι₀₂ ≫ q) =
      E.hom.app _ (opObjEquiv.symm (yonedaEquiv (v ≫ s))) := by
    rw [← hw, ← Category.assoc, yonedaEquiv_comp,
      stdSimplex.yonedaEquiv_opIso_inv_comp_opFunctor_map]
  exact (isTerminalVertex_iff_of_iso E _).1 (hvertex ▸ hq)

/-- A cone on a cospan over a terminal vertex is a pullback cone exactly when its restriction to
the two sources is a binary product cone. -/
theorem isLimit_iff_isLimit_coprod_sources_of_isTerminalVertex
    {q : (Λ[2, 2] : SSet.{u}) ⟶ C}
    (hq : C.IsTerminalVertex (yonedaEquiv (stdSimplex.δ 0 ≫ horn₂₂.ι₀₂ ≫ q)))
    (c : (slice q) _⦋0⦌) :
    IsLimit q c ↔
      IsLimit (horn₂₂.ιSources ≫ q) ((map horn₂₂.ιSources (𝟙 C) (by simp)).app _ c) := by
  let e : (Λ[2, 0] : SSet.{u}).op ≅ (Λ[2, 2] : SSet.{u}) := horn.opIso 2 0
  let E : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  let s : (Λ[2, 0] : SSet.{u}) ⟶ C.op := opFunctor.preimage (e.hom ≫ q ≫ E.inv)
  have hs : e.hom ≫ q ≫ E.inv = opFunctor.map s := (Functor.map_preimage _ _).symm
  let e₀ := stdSimplex.opIso.{u} ⦋0⦌
  let k := (coprod.braiding (Δ[0] : SSet.{u}) Δ[0]).hom ≫
    coprod.map e₀.inv e₀.inv ≫ coprodComparison opFunctor (Δ[0] : SSet.{u}) Δ[0]
  have hk : k ≫ opFunctor.map horn₂₀.ιTargets = horn₂₂.ιSources ≫ e.inv :=
    horn₂₂.ιSources_comp_opIso_inv.symm
  let d := (map e.hom E.inv hs).app _ c
  have h := isLimit_op_iff_isLimit_op_coprod_targets_of_isTerminalVertex
    (isTerminalVertex_op_op_of_isTerminalVertex hs hq) d
  have hr : k ≫ opFunctor.map (horn₂₀.ιTargets ≫ s) ≫ E.hom = horn₂₂.ιSources ≫ q := by
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, hk, ← hs]
    simp [e, E]
  -- The vertex `d` is by definition the image of `c`, so both sides are images of `c` under
  -- composites of maps of slices.
  have hm : (map k E.hom hr).app _
      ((map (opFunctor.map horn₂₀.ιTargets) (𝟙 _) (by simp)).app _ d) =
        (map horn₂₂.ιSources (𝟙 C) (by simp)).app _ c := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, map_comp, map_comp]
    simp [reassoc_of% hk]
  refine (isLimit_map_iff_of_isIso e.hom E.inv hs c).symm.trans (h.trans ?_)
  rw [← isLimit_map_iff_of_isIso k E.hom hr, hm]

/-- The cone point is compatible with passing to opposites. -/
private lemma π_app_opSliceIso_inv {p : K ⟶ C} (c : (slice (opFunctor.map p)) _⦋0⦌) :
    (coslice.π p).app _ ((coslice.opSliceIso p).inv.app _
      ((slice (opFunctor.map p)).opObjEquiv.symm c)) =
        opObjEquiv ((π (opFunctor.map p)).app _ c) :=
  congrArg (fun g ↦ g.app (op ⦋0⦌) ((slice (opFunctor.map p)).opObjEquiv.symm c))
    (coslice.opSliceIso_inv_comp_π p)

/-- A diagram has a limit whose cone point has a property `P` exactly when its opposite has a
colimit whose cone point has the property `P`. -/
private lemma exists_isLimit_mem_iff_op (p : K ⟶ C) (P : C _⦋0⦌ → Prop) :
    (∃ c, IsLimit p c ∧ P ((π p).app _ c)) ↔ ∃ c, coslice.IsColimit (opFunctor.map p) c ∧
      P (opObjEquiv ((coslice.π (opFunctor.map p)).app _ c)) := by
  let i := opFunctorCompOpFunctorIso.{u}.inv.app K
  let g := opFunctorCompOpFunctorIso.{u}.hom.app C
  have hi : i ≫ opFunctor.map (opFunctor.map p) ≫ g = p :=
    (opFunctorCompOpFunctorIso.inv.naturality_assoc p _).symm.trans
      ((congrArg (p ≫ ·) (opFunctorCompOpFunctorIso.{u}.inv_hom_id_app C)).trans
        (Category.comp_id p))
  let E := asIso (map i g hi)
  have hE (c) : (π p).app _ (E.hom.app _ c) = g.app _ ((π _).app _ c) :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) c) (map_π i g hi)
  let O := coslice.opSliceIso (opFunctor.map p)
  let F := (slice (opFunctor.map (opFunctor.map p))).opObjEquiv (n := op ⦋0⦌)
  constructor
  · rintro ⟨c, hc, hP⟩
    obtain ⟨d, rfl⟩ : ∃ d, E.hom.app _ d = c := ⟨E.inv.app _ c, by simp⟩
    refine ⟨O.inv.app _ (F.symm d), (coslice.isColimit_iff_isLimit_op _).2 ?_, ?_⟩
    · simpa [O, F] using (isLimit_map_iff_of_isIso i g hi d).1 hc
    · exact (π_app_opSliceIso_inv d).symm ▸ ((hE d) ▸ hP)
  · rintro ⟨c, hc, hP⟩
    obtain ⟨d, rfl⟩ : ∃ d, O.inv.app _ (F.symm d) = c := ⟨F (O.hom.app _ c), by simp⟩
    refine ⟨E.hom.app _ d, (isLimit_map_iff_of_isIso i g hi d).2 ?_, ?_⟩
    · simpa [O, F] using (coslice.isColimit_iff_isLimit_op _).1 hc
    · exact (hE d).symm ▸ ((π_app_opSliceIso_inv d) ▸ hP)

/-- Let `P` be a property of vertices of a quasicategory which is closed under equivalences, holds
for some terminal vertex, and holds for the pullbacks of cospans with values in `P`, which are
required to exist. Then a finite simplicial diagram with values in `P` has a limit, with cone point
in `P`. -/
theorem exists_isLimit_of_finite_of_mem [C.Quasicategory] {P : C _⦋0⦌ → Prop}
    (hP : IsClosedUnderEquivalences P)
    (hpull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, (∀ k, P (q.app _ k)) →
      ∃ c, IsLimit q c ∧ P ((π q).app _ c))
    (hterminal : ∃ x, C.IsTerminalVertex x ∧ P x) [K.Finite] (p : K ⟶ C)
    (hp : ∀ k, P (p.app _ k)) : ∃ c, IsLimit p c ∧ P ((π p).app _ c) := by
  let P' : C.op _⦋0⦌ → Prop := fun x ↦ P (opObjEquiv x)
  have hP' : IsClosedUnderEquivalences P' := isClosedUnderEquivalences_iff.2 fun x y e he hx ↦ by
    obtain ⟨x, rfl⟩ := (opObjEquiv (X := C) (n := op ⦋0⦌)).symm.surjective x
    obtain ⟨y, rfl⟩ := (opObjEquiv (X := C) (n := op ⦋0⦌)).symm.surjective y
    obtain ⟨e', he'⟩ := (Edge.opEquiv (x₀ := x) (x₁ := y)).surjective he.invStruct.inv
    exact isClosedUnderEquivalences_iff.1 hP e' ((Edge.isEquivalence_opEquiv_iff _).1
      (he' ▸ he.invStruct.invStructInv.isEquivalence)) hx
  refine (exists_isLimit_mem_iff_op p P).2 (coslice.exists_isColimit_of_finite_of_mem hP'
    (fun q hq ↦ ?_) ?_ (opFunctor.map p) fun k ↦ hp (opObjEquiv k))
  · let e := horn.opIsoLast.{u} 2
    let r := opFunctor.preimage (e.hom ≫ q)
    have hr : opFunctor.map r = e.hom ≫ q := Functor.map_preimage _ _
    have h := (exists_isLimit_mem_iff_op r P).1 (hpull r fun k ↦
      (show P' ((opFunctor.map r).app _ (opObjEquiv.symm k)) from
        congrArg (fun f ↦ f.app _ (opObjEquiv.symm k)) hr ▸ hq _))
    rw [hr] at h
    obtain ⟨c, hc, hPc⟩ := h
    let E := asIso (coslice.map (p := q) (q := e.hom ≫ q) e.hom (𝟙 C.op) (by simp))
    obtain ⟨d, rfl⟩ : ∃ d, E.hom.app _ d = c := ⟨E.inv.app _ c, by simp⟩
    refine ⟨d, (coslice.isColimit_map_iff_of_isIso _ _ _ d).1 hc, ?_⟩
    have hE : (coslice.π (e.hom ≫ q)).app _ (E.hom.app _ d) = (coslice.π q).app _ d :=
      congrArg (fun f ↦ f.app (op ⦋0⦌) d)
        ((coslice.map_π e.hom (𝟙 C.op) _).trans (Category.comp_id _))
    exact hE ▸ hPc
  · obtain ⟨x, hx, hPx⟩ := hterminal
    exact ⟨opObjEquiv.symm x, (isInitialVertex_op_iff x).2 hx, hPx⟩

/-- A quasicategory with a terminal vertex and pullbacks has limits of all finite simplicial
diagrams. A pullback is the limit of a cospan indexed by `Λ[2, 2]`. -/
theorem exists_isLimit_of_finite [C.Quasicategory]
    (hpull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsLimit q c)
    (hterminal : ∃ x, C.IsTerminalVertex x) [K.Finite] (p : K ⟶ C) :
    ∃ c, IsLimit p c :=
  let ⟨c, hc, _⟩ := exists_isLimit_of_finite_of_mem (P := fun _ ↦ True)
    (isClosedUnderEquivalences_iff.2 fun _ _ _ _ _ ↦ trivial)
    (fun q _ ↦ (hpull q).imp fun _ h ↦ ⟨h, trivial⟩) (hterminal.imp fun _ h ↦ ⟨h, trivial⟩) p
    fun _ ↦ trivial
  ⟨c, hc⟩

end slice

end SSet
