module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial MonoidalClosed

universe u

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- Lifting along `(Λ[1, 0] ⊗ Δ[n + 1]) ∪ (Δ[1] ⊗ ∂Δ[n + 1]) ⟶ Δ[1] ⊗ Δ[n + 1]`, curried. -/
lemma exists_lift_boundary_succ_pre [InnerFibration p] (β : Δ[1] ⟶ S) {n : ℕ}
    (t₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ ihomOver p β) (b₀ : Δ[n + 1] ⟶ ihomOver p (Λ[1, 0].ι ≫ β))
    (w₀ : t₀ ≫ ihomOver.pre Λ[1, 0].ι = ∂Δ[n + 1].ι ≫ b₀)
    (ht₀ : ∀ z : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌,
      (Edge.mk' (yonedaEquiv (ihomOver.obj₀Equiv (t₀.app _ z)).val)).IsCoCartesian p) :
    ∃ l : Δ[n + 1] ⟶ ihomOver p β,
      ∂Δ[n + 1].ι ≫ l = t₀ ∧ l ≫ ihomOver.pre Λ[1, 0].ι = b₀ := by
  have hw : Λ[1, 0].ι ▷ _ ≫ (ihomOver.homEquiv t₀).val =
      _ ◁ ∂Δ[n + 1].ι ≫ (ihomOver.homEquiv b₀).val := by
    rw [← ihomOver.homEquiv_comp_pre_coe, w₀, ihomOver.homEquiv_comp_coe]
  have hpush := Subcomplex.unionProd.isPushout Λ[1, 0] ∂Δ[n + 1]
  let a := hpush.desc (ihomOver.homEquiv t₀).val (ihomOver.homEquiv b₀).val hw
  -- The vertical edge over the vertex `0` of `Δ[n + 1]` lies in `Δ[1] ⊗ ∂Δ[n + 1]`.
  let y : (Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u})) _⦋1⦌ :=
    (yonedaEquiv (𝟙 Δ[1]), (Edge.id (boundary.vertex n 0)).edge)
  have hy : ((Subcomplex.unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1]).app _ y).val =
      (stdSimplex.edge 1 0 1 (Fin.zero_le _), stdSimplex.const (n + 1) 0 _) := by
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> rfl
    · change ((Edge.id (boundary.vertex n 0)).edge).val = _
      rw [Edge.id_edge]
      change Δ[n + 1].σ 0 (boundary.vertex n 0).val = _
      rw [boundary.vertex_val]
      ext i; fin_cases i <;> rfl
  obtain ⟨L, hL₁, hL₂⟩ := prodStdSimplex.exists_lift_unionProd_horn_zero (m := 0) p a
    (fst _ _ ≫ β)
    (hpush.hom_ext (by simp [a, (ihomOver.homEquiv t₀).property])
      (by simp [a, (ihomOver.homEquiv b₀).property]))
    (hy ▸ ((Subcomplex.unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1]).app _ y).property) (by
      refine (ht₀ (boundary.vertex n 0)).of_edge_eq ?_
      have h₂ := hpush.inl_desc (ihomOver.homEquiv t₀).val (ihomOver.homEquiv b₀).val hw
      rw [Edge.mk'_edge, Edge.mk'_edge, ihomOver.obj₀Equiv_app_coe, yonedaEquiv_comp,
        ← Category.id_comp (lift _ _), yonedaEquiv_comp, lift_id_const_app_one, ← h₂]
      exact congrArg (a.app _) (Subtype.ext hy))
  refine ⟨ihomOver.homEquiv.symm ⟨L, hL₂⟩, ihomOver.homEquiv.injective (Subtype.ext ?_),
    ihomOver.homEquiv.injective (Subtype.ext ?_)⟩
  · rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply, ← Subcomplex.unionProd.ι₁_ι,
      Category.assoc, hL₁, hpush.inl_desc]
  · rw [ihomOver.homEquiv_comp_pre_coe, Equiv.apply_symm_apply, ← Subcomplex.unionProd.ι₂_ι,
      Category.assoc, hL₁, hpush.inr_desc]

/-- Maps out of `Λ[1, 0]` agree when they agree on its vertex. -/
lemma horn_one_zero_hom_ext {Z : SSet.{u}} {f g : (Λ[1, 0] : SSet.{u}) ⟶ Z}
    (h : horn.ι 0 1 (by decide) ≫ f = horn.ι 0 1 (by decide) ≫ g) : f = g :=
  horn.hom_ext' fun j hj ↦ by
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    exact h

/-- **Existence of coCartesian transport.** Along every edge of the base of a coCartesian fibration
there is a functor between the fibres. -/
theorem CoCartesianFibration.nonempty_coCartesianTransport [CoCartesianFibration p] {s t : S _⦋0⦌}
    (e : Edge s t) : Nonempty (CoCartesianTransport p e) := by
  let β : Δ[1] ⟶ S := yonedaEquiv.symm e.edge
  have hβ₀ : stdSimplex.δ 1 ≫ β = const s := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]; exact yonedaEquiv_symm_zero s
  have hβ₁ : stdSimplex.δ 0 ≫ β = const t := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]; exact yonedaEquiv_symm_zero t
  have hβ : Λ[1, 0].ι ≫ β = const s := horn_one_zero_hom_ext (by
    rw [horn.ι_ι_assoc, hβ₀, comp_const])
  let b : (fiber p s : SSet) ⟶ ihomOver p (Λ[1, 0].ι ≫ β) :=
    ihomOver.homEquiv.symm ⟨snd _ _ ≫ (fiber p s).ι, by
      rw [hβ, Category.assoc, fiber.ι_comp, comp_const, comp_const]⟩
  obtain ⟨l, -, hl, hQ⟩ := exists_lift_of_forall_boundary_succ
    (ihomOver.pre (p := p) (f := β) Λ[1, 0].ι)
    (fun v ↦ (Edge.mk' (yonedaEquiv (ihomOver.obj₀Equiv v).val)).IsCoCartesian p)
    (fun n t₀ b₀ w₀ ht₀ ↦ exists_lift_boundary_succ_pre β t₀ b₀ w₀ ht₀)
    (initial.to (fiber p s : SSet)) (initial.to _) b (initial.hom_ext _ _)
    (fun y ↦ by simpa [boundary_zero] using ((initial.to (∂Δ[0] : SSet.{u})).app _ y).property) (fun z ↦ by
      obtain ⟨y, f, hf, hfe⟩ := exists_isCoCartesian_lift (p := p) (x := z.val) (t := t)
        (Edge.mk e.edge (e.src_eq.trans (fiber.app_coe_obj₀ p z).symm) e.tgt_eq)
      refine ⟨ihomOver.obj₀Equiv.symm ⟨yonedaEquiv.symm f.edge, ?_⟩, ?_, ?_⟩
      · rw [yonedaEquiv_symm_comp]; exact congrArg _ hfe
      · refine hf.of_edge_eq ?_
        rw [Edge.mk'_edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · apply ihomOver.obj₀Equiv.injective
        apply Subtype.ext
        rw [ihomOver.obj₀Equiv_pre_app_coe, Equiv.apply_symm_apply, ihomOver.obj₀Equiv_app_coe,
          Equiv.apply_symm_apply, lift_snd_assoc, const_comp]
        refine horn_one_zero_hom_ext ?_
        rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq, comp_const]
        exact yonedaEquiv_symm_zero _)
  let H : (fiber p s : SSet) ⊗ Δ[1] ⟶ X := (β_ _ _).hom ≫ (ihomOver.homEquiv l).val
  have hH : H ≫ p = snd _ _ ≫ β := by
    simp [H, (ihomOver.homEquiv l).property]
  have hl' : Λ[1, 0].ι ▷ _ ≫ (ihomOver.homEquiv l).val = snd _ _ ≫ (fiber p s).ι := by
    rw [← ihomOver.homEquiv_comp_pre_coe, hl, Equiv.apply_symm_apply]
  exact ⟨{
    functor := fiber.lift (ι₁ ≫ H) p t (by
      have h := congrArg (fun φ ↦ φ.app _ (stdSimplex.obj₀Equiv.symm 0)) hβ₁
      rw [Category.assoc, hH, ι₁_snd_assoc, const_comp]
      refine congrArg _ (Eq.trans (congrArg _ ?_) (h.trans ?_))
      · ext i; fin_cases i; rfl
      · simp [const_app, SimplexCategory.const_eq_id])
    homotopy := H
    ι₀_homotopy := by
      have h : ι₀ ≫ (β_ (fiber p s : SSet) Δ[1]).hom =
          lift (const (yonedaEquiv (horn.ι 0 1 (by decide)))) (𝟙 _) ≫ Λ[1, 0].ι ▷ _ := by
        rw [lift_whiskerRight, const_comp]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, braiding_hom_fst, ι₀_snd, lift_fst]
          refine congrArg _ ?_
          rw [← yonedaEquiv_comp, horn.ι_ι]
          ext i; fin_cases i; rfl
        · rw [Category.assoc, braiding_hom_snd, ι₀_fst, lift_snd]
      rw [← Category.assoc, h, Category.assoc, hl', lift_snd_assoc, Category.id_comp]
    ι₁_homotopy := by simp
    homotopy_comp := hH
    isCoCartesian x := (hQ x).of_edge_eq (by
      rw [Edge.mk'_edge, Edge.mk'_edge, ihomOver.obj₀Equiv_app_coe]
      simp [H]) }⟩

end SSet

#print axioms SSet.CoCartesianFibration.nonempty_coCartesianTransport
