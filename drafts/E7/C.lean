namespace AlgebraicGeometry.Scheme.Modules

variable {E X Z Y : Scheme.{u}}

structure IsCechExcisive (e : E ⟶ X) (f : X ⟶ Y) (i : Z ⟶ Y) (V : Y.Opens) {ι : Type u}
    (U : ι → X.Opens) : Prop where
  iSup_eq : ⨆ j, U j = f ⁻¹ᵁ V
  isAffineOpen : ∀ j, IsAffineOpen (U j)
  exists_d_eq : ∀ (n : ℕ), ∀ x ∈ cechIdeal (f.app V).hom U (fun j ↦ iSup_eq ▸ le_iSup U j)
      (RingHom.ker (i.app V).hom) (fun W ↦ RingHom.ker (e.app W).hom) (n + 1),
    (cechAlgComplex (f.app V).hom U _).d (n + 1) x = 0 →
      ∃ y ∈ cechIdeal (f.app V).hom U (fun j ↦ iSup_eq ▸ le_iSup U j)
        (RingHom.ker (i.app V).hom) (fun W ↦ RingHom.ker (e.app W).hom) n,
        (cechAlgComplex (f.app V).hom U _).d n y = x

namespace IsCechExcisive

variable {e : E ⟶ X} {f : X ⟶ Y} {i : Z ⟶ Y} {V : Y.Opens} {ι : Type u} {U : ι → X.Opens}
  (h : IsCechExcisive e f i V U)

include h in
private theorem le (j : ι) : U j ≤ f ⁻¹ᵁ V :=
  h.iSup_eq ▸ le_iSup U j

private abbrev ideal (n : ℕ) :
    Submodule Γ(Y, V) ((cechAlgComplex (f.app V).hom U h.le).K n) :=
  (cechIdeal (f.app V).hom U h.le (RingHom.ker (i.app V).hom)
    (fun W ↦ RingHom.ker (e.app W).hom) n).restrictScalars Γ(Y, V)

private theorem mem_ideal_one (a : Γ(Y, V)) : a ∈ h.ideal 1 ↔ i.app V a = 0 :=
  iff_of_eq (congrArg (a ∈ ·) (cechIdeal_one ..))

variable (P : Y.Modules)

private theorem exists_lTensor_d_eq [Module.Flat Γ(Y, V) Γ(P, V)] (n : ℕ)
    {t : Γ(P, V) ⊗[Γ(Y, V)] (cechAlgComplex (f.app V).hom U h.le).K (n + 1)}
    (ht : t ∈ LinearMap.range ((h.ideal (n + 1)).subtype.lTensor Γ(P, V)))
    (hdt : ((cechAlgComplex (f.app V).hom U h.le).d (n + 1)).lTensor Γ(P, V) t = 0) :
    ∃ s ∈ LinearMap.range ((h.ideal n).subtype.lTensor Γ(P, V)),
      ((cechAlgComplex (f.app V).hom U h.le).d n).lTensor Γ(P, V) s = t :=
  Module.Flat.exists_lTensor_eq_of_mem_range ((cechAlgComplex (f.app V).hom U h.le).d_d n)
    (h.exists_d_eq n) ht hdt

variable [P.IsQuasicoherent] (hV : IsAffineOpen V) [Finite ι] [IsAffineHom (Limits.pullback.diagonal f)]

omit [Finite ι] in
include h hV in
private theorem isAffineOpen_iInf {κ : Type*} [Finite κ] [Nonempty κ] (σ : κ → ι) :
    IsAffineOpen (⨅ k, U (σ k)) :=
  hV.iInf_of_le_preimage f (fun _ ↦ h.isAffineOpen _) fun _ ↦ h.le _

include h hV in
private theorem cechSections_bijective (m : ℕ) :
    Function.Bijective (f.cechSections P h.le m) :=
  f.tensorSections_bijective P _ _ _ hV (h.isAffineOpen_iInf hV)
    (CechCochain.equivPi (f.app V).hom U h.le m).bijective

variable [Module.Flat Γ(Y, V) Γ(P, V)]

include hV in
private theorem mem_range_ideal_iff [IsAffineHom e] (m : ℕ)
    (t : Γ(P, V) ⊗[Γ(Y, V)] CechCochain (f.app V).hom U h.le m) :
    t ∈ LinearMap.range ((h.ideal (m + 2)).subtype.lTensor Γ(P, V)) ↔
      ∀ σ, e.pullbackSections _ (⨅ k, U (σ k)) (f.cechSections P h.le m t σ) = 0 :=
  Scheme.Hom.mem_range_lTensor_subtype_iff P e f _ _ _ hV (h.isAffineOpen_iInf hV)
    (fun b ↦ mem_cechIdeal_add_two _ _ _ _ _ m b) t

include h hV in
private theorem exists_cechDifferential_eq [IsAffineHom e] (m : ℕ)
    {x : ∀ σ : Fin (m + 2) → ι, Γ((pullback f).obj P, ⨅ k, U (σ k))}
    (hx : ∀ σ, e.pullbackSections _ _ (x σ) = 0)
    (hdx : cechDifferential ((pullback f).obj P).presheaf U (m + 1) x = 0) :
    ∃ y : ∀ σ : Fin (m + 1) → ι, Γ((pullback f).obj P, ⨅ k, U (σ k)),
      (∀ σ, e.pullbackSections _ _ (y σ) = 0) ∧
        cechDifferential ((pullback f).obj P).presheaf U m y = x := by
  obtain ⟨t, rfl⟩ := (h.cechSections_bijective P hV (m + 1)).surjective x
  rw [← Scheme.Hom.cechSections_d] at hdx
  obtain ⟨s, hs, rfl⟩ := h.exists_lTensor_d_eq P (m + 2) ((h.mem_range_ideal_iff P hV _ _).2 hx)
    ((h.cechSections_bijective P hV (m + 2)).injective (hdx.trans (map_zero _).symm))
  exact ⟨_, (h.mem_range_ideal_iff P hV _ _).1 hs, (f.cechSections_d P h.le m s).symm⟩

include h hV in
private theorem exists_pullbackSectionsLE_eq [IsAffineHom e] [IsAffineHom i]
    {x : ∀ σ : Fin 1 → ι, Γ((pullback f).obj P, ⨅ k, U (σ k))}
    (hx : ∀ σ, e.pullbackSections _ _ (x σ) = 0)
    (hdx : cechDifferential ((pullback f).obj P).presheaf U 0 x = 0) :
    ∃ a : Γ(P, V), i.pullbackSections P V a = 0 ∧ ∀ σ : Fin 1 → ι,
      f.pullbackSectionsLE P V _ ((iInf_le (fun k ↦ U (σ k)) 0).trans (h.le _)) a = x σ := by
  obtain ⟨t, rfl⟩ := (h.cechSections_bijective P hV 0).surjective x
  rw [← Scheme.Hom.cechSections_d] at hdx
  obtain ⟨s, hs, rfl⟩ := h.exists_lTensor_d_eq P 1 ((h.mem_range_ideal_iff P hV _ _).2 hx)
    ((h.cechSections_bijective P hV 1).injective (hdx.trans (map_zero _).symm))
  exact ⟨TensorProduct.rid _ _ s, (Scheme.Hom.mem_range_lTensor_subtype_ker_iff P i hV
    h.mem_ideal_one s).1 hs, fun σ ↦ (f.cechSections_algebraMap P h.le s σ).symm⟩

include h hV in
private theorem eq_zero_of_pullbackSections_eq_zero [IsAffineHom i] {a : Γ(P, V)}
    (hf : f.pullbackSections P V a = 0) (hi : i.pullbackSections P V a = 0) : a = 0 := by
  have ht : (TensorProduct.rid _ _).symm a ∈
      LinearMap.range ((h.ideal 1).subtype.lTensor Γ(P, V)) :=
    (Scheme.Hom.mem_range_lTensor_subtype_ker_iff P i hV h.mem_ideal_one _).2
      (by rwa [LinearEquiv.apply_symm_apply])
  obtain ⟨s, -, hs⟩ := h.exists_lTensor_d_eq P 0 ht
    ((h.cechSections_bijective P hV 0).injective (funext fun σ ↦
      (f.cechSections_algebraMap P h.le _ σ).trans (by
        rw [LinearEquiv.apply_symm_apply, Scheme.Hom.pullbackSectionsLE_apply, hf, map_zero, map_zero,
          Pi.zero_apply])))
  refine (TensorProduct.rid Γ(Y, V) Γ(P, V)).symm.injective (hs.symm.trans ?_)
  rw [map_zero]
  exact congr($(LinearMap.lTensor_zero _) s)

include h hV in
theorem subsingleton_cohomologyOn_kernel [IsAffineHom e] (n : ℕ) :
    Subsingleton (cohomologyOn (kernel (res e ((pullback f).obj P))) (n + 1) (f ⁻¹ᵁ V)) := by
  let M := (pullback f).obj P
  let κ := kernel.ι (res e M)
  have hinj (W : X.Opens) : Function.Injective (κ.app W) :=
    (ModuleCat.mono_iff_injective ((sectionsFunctor W).map κ)).1 inferInstance
  have hU (s : Finset ι) (hs : s.Nonempty) : IsAffineOpen (s.inf U) := by
    have := hs.to_subtype
    rw [Finset.inf_eq_iInf, iInf_subtype']
    exact h.isAffineOpen_iInf hV Subtype.val
  refine (exact_cechDifferential_iff_subsingleton_H' ((toSheaf X).obj (kernel (res e M)))
    h.iSup_eq (fun s hs k ↦ subsingleton_cohomologyOn_succ_of_isAffineOpen _
      (hU s hs) k) n).1 fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy, hyx⟩ := h.exists_cechDifferential_eq P hV n (x := fun σ ↦ κ.app _ (x σ))
      (fun σ ↦ ?_) ?_
    · choose z hz using fun σ : Fin (n + 1) → ι ↦
        (sectionsFunctor (⨅ k, U (σ k))).exists_map_kernel_ι_eq (res e M) (y σ)
          ((res_app_apply e M _ _).trans (hy σ))
      refine ⟨z, funext fun σ ↦ hinj _ ?_⟩
      have hz' : (fun σ ↦ κ.app _ (z σ)) = y := funext hz
      exact (congrFun (cechDifferential_naturality U κ.mapPresheaf n z) σ).symm.trans
        (congrFun ((congrArg _ hz').trans hyx) σ)
    · rw [← res_app_apply, ← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition,
        Hom.zero_app, AddCommGrpCat.zero_apply]
    · refine (cechDifferential_naturality U κ.mapPresheaf (n + 1) x).trans (funext fun τ ↦ ?_)
      exact (congrArg (κ.app _) (congrFun hx τ)).trans (map_zero _)
  · rintro ⟨y, rfl⟩
    exact cechDifferential_cechDifferential _ _ n y

include h hV in
private theorem exists_pullbackSections_eq [IsAffineHom e] [IsAffineHom i]
    {x : Γ((pullback f).obj P, f ⁻¹ᵁ V)} (hx : e.pullbackSections _ _ x = 0) :
    ∃ a : Γ(P, V), i.pullbackSections P V a = 0 ∧ f.pullbackSections P V a = x := by
  let M := (pullback f).obj P
  have hU (σ : Fin 1 → ι) : ⨅ k, U (σ k) ≤ f ⁻¹ᵁ V := (iInf_le _ 0).trans (h.le _)
  obtain ⟨a, ha, hax⟩ := h.exists_pullbackSectionsLE_eq P hV
    (x := fun σ ↦ M.presheaf.map (homOfLE (hU σ)).op x) (fun σ ↦ ?_) ?_
  · refine ⟨a, ha, TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun y hy ↦ ?_⟩
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (h.iSup_eq.ge hy)
    exact ⟨⨅ k : Fin 1, U ((fun _ ↦ j) k), hU _, by simpa using hj,
      (f.pullbackSectionsLE_apply P V _ _ a).symm.trans (hax fun _ ↦ j)⟩
  · exact (e.pullbackSections_restrict M _ (homOfLE (hU σ)) x).symm.trans
      ((congrArg _ hx).trans (map_zero _))
  · funext τ
    rw [cechDifferential_apply, Fin.sum_univ_two]
    simp
    sorry

include h hV in
theorem existsUnique_section [IsAffineHom e] [IsClosedImmersion i] {q : E ⟶ Z}
    (w : e ≫ f = q ≫ i) (x : Γ((pullback f).obj P, f ⁻¹ᵁ V)) (z : Γ((pullback i).obj P, i ⁻¹ᵁ V))
    (hxz : e.pullbackSections _ _ x = (resSquare w P).app V z) :
    ∃! s : Γ(P, V), f.pullbackSections P V s = x ∧ i.pullbackSections P V s = z := by
  refine existsUnique_of_exists_of_unique ?_ fun s s' hs hs' ↦ sub_eq_zero.1
    (h.eq_zero_of_pullbackSections_eq_zero P hV ?_ ?_)
  · obtain ⟨a, rfl⟩ := (res i P).app_surjective_of_epi_of_isAffineOpen V hV z
    have ha : e.pullbackSections _ _ (f.pullbackSections P V a) =
        (resSquare w P).app V ((res i P).app V a) := by
      have := congr($(res_comp_map_res w P).app V a)
      sorry
    obtain ⟨b, hb, hbx⟩ := h.exists_pullbackSections_eq P hV
      (x := x - f.pullbackSections P V a) ((map_sub _ _ _).trans (sub_eq_zero.2 (hxz.trans ha.symm)))
    exact ⟨a + b, by rw [map_add, hbx, add_sub_cancel],
      (map_add _ a b).trans (by rw [hb, add_zero, res_app_apply])⟩
  · rw [map_sub, hs.1, hs'.1, sub_self]
  · rw [map_sub, hs.2, hs'.2, sub_self]

end IsCechExcisive

theorem isExcisive_of_isCechExcisive {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
    [IsAffineHom e] [IsClosedImmersion i] [IsAffineHom (Limits.pullback.diagonal f)]
    (w : e ≫ f = q ≫ i) {κ : Type*} {V : κ → Y.Opens}
    (hV : TopologicalSpace.Opens.IsBasis (Set.range V)) (hVa : ∀ k, IsAffineOpen (V k))
    (h : ∀ k, ∃ (ι : Type u) (_ : Finite ι) (U : ι → X.Opens), IsCechExcisive e f i (V k) U)
    (P : Y.Modules) [P.IsQuasicoherent] (hP : ∀ k, Module.Flat Γ(Y, V k) Γ(P, V k)) :
    IsExcisive w P where
  isPullback := isPullback_of_isBasis (res_comp_map_res w P) hV fun k x z hxz ↦ by
    obtain ⟨ι, _, U, h⟩ := h k
    simp only [res_app_apply]
    exact h.existsUnique_section P (hVa k) w x z ((res_app_apply e _ _ _).symm.trans hxz)
  isZero_higherDirectImage n := f.isZero_higherDirectImage_succ_of_isBasis _ n hV <| by
    rintro _ ⟨k, rfl⟩
    obtain ⟨ι, _, U, h⟩ := h k
    exact h.subsingleton_cohomologyOn_kernel P (hVa k) n

end AlgebraicGeometry.Scheme.Modules
