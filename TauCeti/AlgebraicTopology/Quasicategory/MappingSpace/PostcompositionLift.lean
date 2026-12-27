/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
import TauCeti.AlgebraicTopology.SimplicialNerve.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract

/-!
# Filling prisms along an edge which induces equivalences of mapping spaces

Let `e : y ⟶ z` be an edge of a quasicategory `C`, and let `x ⟶ x'` be an edge such that
postcomposition with `e` is a weak homotopy equivalence on the mapping spaces out of `x` and out of
`x'`. A triangle with vertices `x`, `y`, `z` and a triangle with vertices `x`, `x'`, `z` which have
the edge from `x` to `z` in common are then faces of a `3`-simplex with vertices `x`, `x'`, `y`, `z`
and last edge `e`.

Indeed the restriction `C_{/e} ⟶ C_{/z}` is a right fibration, whose restrictions to the fibres over
`x` and `x'` are trivial fibrations. Hence the edge of `C_{/z}` given by the second triangle lifts
to an edge of `C_{/e}` whose source is the first triangle.

## Main results

* `SSet.rightMappingSpace.exists_join_of_isWeakHomotopyEquivalence_postcomp`,
  `SSet.rightMappingSpace.exists_simplex_of_isWeakHomotopyEquivalence_postcomp`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.2 and §2.1.2.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet.rightMappingSpace

variable {C : SSet.{u}} [Quasicategory C] {y z : C _⦋0⦌}

/-- The restriction from the cones over an edge to the cones over its target. -/
private noncomputable abbrev sliceTgt (e : Edge y z) :
    slice (yonedaEquiv.symm e.edge) ⟶ slice (yonedaEquiv.symm z) :=
  slice.map (stdSimplex.δ 0) (𝟙 C) (by simp)

private instance rightFibration_sliceTgt (e : Edge y z) : RightFibration (sliceTgt e) := by
  let q : slice (yonedaEquiv.symm e.edge) ⟶
      slice (stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge) :=
    slice.map (stdSimplex.δ 0) (𝟙 C) (by simp)
  have : RightFibration q := slice.rightFibration_map _ _
  have he : sliceTgt e = q ≫ slice.map (𝟙 _) (𝟙 C) (by simp) := by simp [q]
  rw [he]
  infer_instance

/-- The restriction to the fibres over `x` is a trivial fibration. -/
private lemma exists_rlp (x : C _⦋0⦌) (e : Edge y z)
    (h : IsWeakHomotopyEquivalence (postcomp x e)) :
    ∃ p : (postcompSpace x e : SSet) ⟶ (fiber (slice.π (yonedaEquiv.symm z)) x : SSet),
      (monomorphisms SSet).rlp p ∧
        p ≫ (fiber (slice.π (yonedaEquiv.symm z)) x).ι = (postcompSpace x e).ι ≫ sliceTgt e := by
  obtain ⟨s, hs, hs'⟩ := exists_section_postcomp (x := x) e
  have h₁ := isWeakHomotopyEquivalence_of_rlp_monomorphisms (postcompSpace.rlp_src x e)
  have h₂ : IsWeakHomotopyEquivalence s := by
    have : IsWeakHomotopyEquivalence (s ≫ postcompSpace.src x e) := hs ▸ inferInstance
    exact .of_postcomp _ (postcompSpace.src x e)
  have h₃ : IsWeakHomotopyEquivalence (postcompSpace.tgt x e) := by
    rw [← hs'] at h
    exact .of_precomp s _
  exact ⟨postcompSpace.tgt x e ≫ (sliceFiberIso x z).inv,
    MorphismProperty.comp_mem _ _ _ ((rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2 h₃)
      (rlp_of_isIso _ _), by rw [Category.assoc, postcompSpace.tgt_comp_sliceFiberIso_inv_ι]⟩

/-- An edge of `C_{/z}` lifts to `C_{/e}` with prescribed source. -/
private lemma exists_edge_lift (e : Edge y z) {x x' : C _⦋0⦌}
    (h : IsWeakHomotopyEquivalence (postcomp x e)) (h' : IsWeakHomotopyEquivalence (postcomp x' e))
    (v : (slice (yonedaEquiv.symm e.edge)) _⦋0⦌) (hv : (slice.π _).app _ v = x)
    {b : (slice (yonedaEquiv.symm z)) _⦋0⦌} (hb : (slice.π _).app _ b = x')
    (t : Edge ((sliceTgt e).app _ v) b) :
    ∃ (v' : _) (t' : Edge v v'), (sliceTgt e).app _ t'.edge = t.edge := by
  obtain ⟨p, hp, hp'⟩ := exists_rlp x e h
  obtain ⟨p', hq, hq'⟩ := exists_rlp x' e h'
  -- A lift `v'` of the target, and a lift `t'` of the edge with target `v'`.
  obtain ⟨v', hv'⟩ := app_surjective_of_rlp_monomorphisms hq (op ⦋0⦌)
    ⟨b, (mem_fiber_iff _ _ _).2 (by simpa [SimplexCategory.const_eq_id] using hb)⟩
  have hv'' : (sliceTgt e).app _ v'.val = b :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hq' (op ⦋0⦌)) v').symm.trans
      (congrArg Subtype.val hv')
  obtain ⟨w, hw, t', ht'⟩ : ∃ (w : _) (_ : (sliceTgt e).app _ w = (sliceTgt e).app _ v)
      (t' : Edge w v'.val), (sliceTgt e).app _ t'.edge = t.edge := by
    obtain ⟨t', ht', ht''⟩ := RightFibration.exists_lift_last (sliceTgt e) (n := 1) t.edge
      v'.val (by
      rw [hv'']
      exact (congrArg (fun f ↦ (slice (yonedaEquiv.symm z)).map (Quiver.Hom.op f) t.edge)
        (by ext i; fin_cases i; rfl)).trans t.tgt_eq)
    refine ⟨(slice (yonedaEquiv.symm e.edge)).δ 1 t', ?_, ⟨t', rfl, ?_⟩, ht'⟩
    · exact (δ_naturality_apply (sliceTgt e) 1 t').trans ((congrArg _ ht').trans t.src_eq)
    · rw [← ht'']
      exact congrArg (fun f ↦ (slice (yonedaEquiv.symm e.edge)).map (Quiver.Hom.op f) t')
        (by ext i; fin_cases i; rfl)
  -- The two lifts of the source are joined by an edge in the fibre.
  have hπ (a) : (slice.π (yonedaEquiv.symm z)).app (op ⦋0⦌) ((sliceTgt e).app _ a) =
      (slice.π (yonedaEquiv.symm e.edge)).app _ a := by
    rw [← NatTrans.comp_app_apply, slice.map_π, Category.comp_id]
  let v₀ : (postcompSpace x e : SSet) _⦋0⦌ :=
    ⟨v, (mem_postcompSpace_iff _ _).2 (by simpa [SimplexCategory.const_eq_id] using hv)⟩
  let w₀ : (postcompSpace x e : SSet) _⦋0⦌ :=
    ⟨w, (mem_postcompSpace_iff _ _).2 (by
      simpa [SimplexCategory.const_eq_id, ← hπ, hw] using (hπ v).trans hv)⟩
  have hval (a : (postcompSpace x e : SSet) _⦋0⦌) : (p.app _ a).val = (sliceTgt e).app _ a.val :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) a) hp'
  have hvw : p.app _ v₀ = p.app _ w₀ :=
    Subtype.ext ((hval v₀).trans (hw.symm.trans (hval w₀).symm))
  obtain ⟨d, hd⟩ := exists_edge_map_eq_of_rlp hp (a := v₀) (b := w₀) (.ofEq (.id _) rfl hvw)
  have hd' : (sliceTgt e).app _ (d.map (postcompSpace x e).ι).edge =
      (Edge.id ((sliceTgt e).app _ v)).edge := by
    have h₁ := congrArg Edge.edge hd
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hp' (op ⦋1⦌)) d.edge
    refine h₂.symm.trans ((congrArg Subtype.val h₁).trans ?_)
    exact congrArg (fun a ↦ (Edge.id a).edge) (hval v₀)
  let τ := Edge.CompStruct.idComp t
  obtain ⟨l, c, hc⟩ := InnerFibration.exists_compStruct (sliceTgt e) τ.simplex
    (d.map (postcompSpace x e).ι) t' (by rw [τ.d₂, hd']) (by rw [τ.d₀]; exact ht'.symm)
  exact ⟨_, l, (congrArg ((sliceTgt e).app _) c.d₁).symm.trans
    ((δ_naturality_apply (sliceTgt e) 1 _).trans ((congrArg _ hc).trans τ.d₁))⟩

/-- **Filling prisms.** Let `e : y ⟶ z` be an edge of a quasicategory such that postcomposition with
`e` is a weak homotopy equivalence on the mapping spaces out of `x` and out of `x'`. A triangle
`(x, y, z)` with last edge `e` and a triangle `(x, x', z)`, with the same edge from `x` to `z`, are
faces of a `3`-simplex `(x, x', y, z)`. -/
theorem exists_join_of_isWeakHomotopyEquivalence_postcomp (e : Edge y z)
    (s : join (Δ[0] : SSet.{u}) Δ[1] ⟶ C) (t : join (Δ[1] : SSet.{u}) Δ[0] ⟶ C)
    (hs : join.inr _ _ ≫ s = yonedaEquiv.symm e.edge)
    (hst : join.map (stdSimplex.δ 1) (𝟙 _) ≫ t = join.map (𝟙 _) (stdSimplex.δ 0) ≫ s)
    (h : IsWeakHomotopyEquivalence (postcomp (yonedaEquiv (join.inl _ _ ≫ s)) e))
    (h' : IsWeakHomotopyEquivalence
      (postcomp (yonedaEquiv (stdSimplex.δ 0 ≫ join.inl _ _ ≫ t)) e)) :
    ∃ r : join (Δ[1] : SSet.{u}) Δ[1] ⟶ C, join.map (stdSimplex.δ 1) (𝟙 _) ≫ r = s ∧
      join.map (𝟙 _) (stdSimplex.δ 0) ≫ r = t := by
  let S : Δ[0] ⟶ slice (yonedaEquiv.symm e.edge) := slice.homEquiv.symm ⟨s, hs⟩
  have ht : join.inr _ _ ≫ t = yonedaEquiv.symm z := by
    have := congrArg (join.inr _ _ ≫ ·) hst
    simp only [join.inr_map_assoc, Category.id_comp, hs] at this
    simpa using this
  let T : Δ[1] ⟶ slice (yonedaEquiv.symm z) := slice.homEquiv.symm ⟨t, ht⟩
  have hST : stdSimplex.δ 1 ≫ T = S ≫ sliceTgt e := by
    refine slice.hom_ext ?_
    rw [slice.homEquiv_comp_coe, slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.comp_id]
    exact hst
  let b := (slice (yonedaEquiv.symm z)).δ 0 (yonedaEquiv T)
  let t' : Edge ((sliceTgt e).app _ (yonedaEquiv S)) b := ⟨yonedaEquiv T,
    (stdSimplex.yonedaEquiv_δ_comp T 1).symm.trans
      ((congrArg yonedaEquiv hST).trans (yonedaEquiv_comp _ _)), rfl⟩
  obtain ⟨v', l, hl⟩ := exists_edge_lift e h h' (yonedaEquiv S) (by
      rw [← yonedaEquiv_comp, slice.comp_π, Equiv.apply_symm_apply]) (b := b) (by
      change (slice.π _).app _ ((slice (yonedaEquiv.symm z)).δ 0 (yonedaEquiv T)) = _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv_comp, Category.assoc, slice.comp_π,
        Equiv.apply_symm_apply]) t'
  refine ⟨(slice.homEquiv (yonedaEquiv.symm l.edge)).val, ?_, ?_⟩
  · rw [← slice.homEquiv_comp_coe, stdSimplex.δ_comp_yonedaEquiv_symm, l.src_eq,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · have h₁ := slice.homEquiv_comp_map_coe (yonedaEquiv.symm l.edge) (stdSimplex.δ 0) (𝟙 C)
      (q := yonedaEquiv.symm z) (by simp)
    have h₂ : yonedaEquiv.symm l.edge ≫ sliceTgt e = T := by
      rw [yonedaEquiv_symm_comp, hl]
      exact Equiv.symm_apply_apply _ _
    refine (congrArg (join.map (𝟙 _) (stdSimplex.δ 0) ≫ ·) (Category.comp_id _)).symm.trans
      (h₁.symm.trans ?_)
    rw [h₂, Equiv.apply_symm_apply]

/-- The isomorphism `Δ[a] ⋆ Δ[b] ≅ Δ[a + b + 1]` is natural. -/
private lemma map_comp_stdSimplexIso_hom {a b a' b' : ℕ} (f : (Δ[a] : SSet.{u}) ⟶ Δ[a'])
    (g : (Δ[b] : SSet.{u}) ⟶ Δ[b']) (k : (Δ[a + b + 1] : SSet.{u}) ⟶ Δ[a' + b' + 1])
    (hf : ∀ j : Fin (a + 1), yonedaEquiv k (Fin.castLE (by omega) j) =
      Fin.castLE (by omega) (yonedaEquiv f j))
    (hg : ∀ j : Fin (b + 1), yonedaEquiv k (Fin.cast (by omega) (Fin.natAdd (a + 1) j)) =
      Fin.cast (by omega) (Fin.natAdd (a' + 1) (yonedaEquiv g j))) :
    join.map f g ≫ (join.stdSimplexIso a' b').hom = (join.stdSimplexIso a b).hom ≫ k := by
  refine join.hom_ext_stdSimplex ?_ ?_ <;>
  · apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun j ↦ ?_
    first
    | rw [join.inl_map_assoc, stdSimplex.yonedaEquiv_comp_apply,
        join.yonedaEquiv_inl_comp_stdSimplexIso_hom, ← hf, ← Category.assoc,
        stdSimplex.yonedaEquiv_comp_apply, join.yonedaEquiv_inl_comp_stdSimplexIso_hom]
    | rw [join.inr_map_assoc, stdSimplex.yonedaEquiv_comp_apply,
        join.yonedaEquiv_inr_comp_stdSimplexIso_hom, ← hg, ← Category.assoc,
        stdSimplex.yonedaEquiv_comp_apply, join.yonedaEquiv_inr_comp_stdSimplexIso_hom]

/-- **Filling prisms.** The variant of `exists_join_of_isWeakHomotopyEquivalence_postcomp` for
simplices. -/
theorem exists_simplex_of_isWeakHomotopyEquivalence_postcomp (e : Edge y z) (s t : C _⦋2⦌)
    (hs : C.δ 0 s = e.edge) (hst : C.δ 1 s = C.δ 1 t) {x x' : C _⦋0⦌} (hx : C.δ 1 (C.δ 1 s) = x)
    (hx' : C.δ 1 (C.δ 0 t) = x') (h : IsWeakHomotopyEquivalence (postcomp x e))
    (h' : IsWeakHomotopyEquivalence (postcomp x' e)) :
    ∃ r : C _⦋3⦌, C.δ 1 r = s ∧ C.δ 2 r = t := by
  have hs₀ : join.inr _ _ ≫ (join.stdSimplexIso 0 1).hom = stdSimplex.δ.{u} (n := 1) 0 := by
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun j ↦ ?_
    refine (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := 1) j).trans ?_
    fin_cases j <;> rfl
  have h₁ : join.map (stdSimplex.δ 1) (𝟙 _) ≫ (join.stdSimplexIso 1 0).hom =
      (join.stdSimplexIso 0 0).hom ≫ stdSimplex.δ.{u} (n := 1) 1 :=
    map_comp_stdSimplexIso_hom _ _ _ (fun j ↦ by fin_cases j; rfl) fun j ↦ by fin_cases j; rfl
  have h₂ : join.map (𝟙 _) (stdSimplex.δ 0) ≫ (join.stdSimplexIso 0 1).hom =
      (join.stdSimplexIso 0 0).hom ≫ stdSimplex.δ.{u} (n := 1) 1 :=
    map_comp_stdSimplexIso_hom _ _ _ (fun j ↦ by fin_cases j; rfl) fun j ↦ by fin_cases j; rfl
  have h₃ : join.map (stdSimplex.δ 1) (𝟙 _) ≫ (join.stdSimplexIso 1 1).hom =
      (join.stdSimplexIso 0 1).hom ≫ stdSimplex.δ.{u} (n := 2) 1 :=
    map_comp_stdSimplexIso_hom _ _ _ (fun j ↦ by fin_cases j; rfl) fun j ↦ by fin_cases j <;> rfl
  have h₄ : join.map (𝟙 _) (stdSimplex.δ 0) ≫ (join.stdSimplexIso 1 1).hom =
      (join.stdSimplexIso 1 0).hom ≫ stdSimplex.δ.{u} (n := 2) 2 :=
    map_comp_stdSimplexIso_hom _ _ _ (fun j ↦ by fin_cases j <;> rfl) fun j ↦ by fin_cases j; rfl
  have h₅ : join.inl _ _ ≫ (join.stdSimplexIso 0 1).hom =
      stdSimplex.δ.{u} (n := 0) 1 ≫ stdSimplex.δ (n := 1) 1 := by
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun j ↦ ?_
    refine (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 0) (m := 1) j).trans ?_
    fin_cases j; rfl
  have h₆ : stdSimplex.δ 0 ≫ join.inl _ _ ≫ (join.stdSimplexIso 1 0).hom =
      stdSimplex.δ.{u} (n := 0) 1 ≫ stdSimplex.δ (n := 1) 0 := by
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun j ↦ ?_
    rw [stdSimplex.yonedaEquiv_comp_apply]
    refine (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 1) (m := 0) _).trans ?_
    fin_cases j; rfl
  obtain ⟨r, hr, hr'⟩ := exists_join_of_isWeakHomotopyEquivalence_postcomp e
    ((join.stdSimplexIso 0 1).hom ≫ yonedaEquiv.symm s)
    ((join.stdSimplexIso 1 0).hom ≫ yonedaEquiv.symm t)
    (by rw [reassoc_of% hs₀, stdSimplex.δ_comp_yonedaEquiv_symm, hs])
    (by rw [reassoc_of% h₁, reassoc_of% h₂, stdSimplex.δ_comp_yonedaEquiv_symm,
      stdSimplex.δ_comp_yonedaEquiv_symm, hst])
    (by
      rw [reassoc_of% h₅, stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply, hx]
      exact h)
    (by
      rw [reassoc_of% h₆, stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply, hx']
      exact h')
  refine ⟨yonedaEquiv ((join.stdSimplexIso 1 1).inv ≫ r), ?_, ?_⟩ <;>
    apply yonedaEquiv.symm.injective
  · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← cancel_epi (join.stdSimplexIso 0 1).hom, ← reassoc_of% h₃, Iso.hom_inv_id_assoc, hr]
  · rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← cancel_epi (join.stdSimplexIso 1 0).hom, ← reassoc_of% h₄, Iso.hom_inv_id_assoc, hr']

end SSet.rightMappingSpace
