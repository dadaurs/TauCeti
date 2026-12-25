import P7a.Extension
import P7a.Vanishing
open CategoryTheory TauCeti TauCeti.AffineGrassmannian
open scoped TensorProduct
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The statement (E) of Stmts83. -/
example {S : Set (Fin n → ℕ)} (_hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      Majorizes μ ν) (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) {m : ℕ} (hm : 0 < m)
    (t : (schubertDetPow.{u} p n S m).sections) :
    ∀ᶠ e in Filter.atTop, ∃ w : (schubertDetPow.{u} p n (insert μ S) (m * p ^ e)).sections,
      ∀ (A : PerfAlg.{u} p) (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (hΛ : Λ.val ∈ (wittTypeSubfunctor p n S).obj A),
        PointModule.eval w Λ =
          PointModule.appAt (tensorPowMulIso (wittDetLine p n) m (p ^ e)).hom
            ((wittTypeι p n (insert μ S)).app A Λ)
            (PointModule.pow (M := tensorPow (wittDetLine p n) m)
              (x := (wittTypeι p n (insert μ S)).app A Λ) (PointModule.eval t ⟨Λ.val, hΛ⟩)
              (p ^ e)) := by
  obtain ⟨w, hw⟩ := exists_section_insert_eval_eq hmod hμ hμS hm t
  refine .of_forall fun e ↦ ?_
  let ι := wittTypeι.{u} p n (insert μ S)
  let D := wittDetLine.{u} p n
  refine ⟨PointModule.mapSection ((PointModule.pullback ι).map (tensorPowMulIso D m (p ^ e)).hom)
    (PointModule.mapSection (PointModule.pullbackTensorPowIso ι (tensorPow D m) (p ^ e)).inv
      (PointModule.sectionPow w (p ^ e))), fun A Λ hΛ ↦ ?_⟩
  rw [PointModule.eval_mapSection, PointModule.eval_mapSection, PointModule.eval_sectionPow, ← hw]
  have h := PointModule.appAt_pullbackTensorPowIso_hom_pow ι (tensorPow D m) (p ^ e) Λ
    (PointModule.eval w Λ)
  have h' := congr(PointModule.appAt
    $((PointModule.pullbackTensorPowIso ι (tensorPow D m) (p ^ e)).hom_inv_id) Λ
      (PointModule.pow (M := tensorPow D m) (x := ι.app A Λ) (PointModule.eval w Λ) (p ^ e)))
  exact congrArg (PointModule.appAt (tensorPowMulIso D m (p ^ e)).hom (ι.app A Λ))
    ((congrArg _ h.symm).trans h')

/-- (V), first statement of Stmts83. -/
example {S : Set (Fin n → ℕ)} (_hS : S.Finite)
    {μ : Fin n → ℕ} (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K) (hΛ : HasExactType μ Λ.val) :
    ∃ m > 0, ∃ w : (schubertDetPow.{u} p n (insert μ S) m).sections, PointModule.eval w Λ ≠ 0 ∧
      ∀ (A : PerfAlg.{u} p) (Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A),
        Λ'.val ∈ (wittTypeSubfunctor p n S).obj A → PointModule.eval w Λ' = 0 :=
  exists_section_ne_zero_of_hasExactType hμS hK hΛ

/-- (V), second statement of Stmts83, with its redundant first conclusion. -/
example {S : Set (Fin n → ℕ)} (_hS : S.Finite)
    {μ : Fin n → ℕ} (hμS : ∀ ν ∈ S, ¬ Majorizes μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K} (hΛ : HasExactType μ Λ.val)
    (hΛ' : HasExactType μ Λ'.val) (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
      PointModule.eval s Λ ≠ 0 ∧
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := by
  obtain ⟨m, hm, s, t, h⟩ := exists_sections_separating_of_hasExactType hμS hK hΛ hΛ' hne
  by_cases hs : PointModule.eval s Λ = 0
  · refine ⟨m, hm, t, s, fun ht ↦ h ?_, h.symm⟩
    rw [hs, ht]
    exact (TensorProduct.zero_tmul _ _).trans (TensorProduct.zero_tmul _ _).symm
  · exact ⟨m, hm, s, t, hs, h⟩

#print axioms exists_section_insert_eval_eq
#print axioms exists_section_pullback_eval_eq
#print axioms exists_isClosedImmersion_iff_of_forall_exists_section
#print axioms mem_or_hasExactType
#print axioms PointModule.exists_sections_separating_of_eval_eq_zero
