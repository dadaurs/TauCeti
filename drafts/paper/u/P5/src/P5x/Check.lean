import P5x.Gluing
open CategoryTheory TauCeti TauCeti.AffineGrassmannian
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
/-- The statement of Stmts83. -/
example {S : Set (Fin n → ℕ)} (_hS : S.Finite) (μ : Fin n → ℕ) (m : ℕ)
    (s : (resolutionDetPow.{u} p μ m).sections) (t : (schubertDetPow.{u} p n S m).sections)
    (hst : ∀ (A : PerfAlg.{u} p) (c : (demazureResolution p n μ).obj A)
      (Λ : (wittTypeSubfunctor p n S).toFunctor.obj A)
      (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
        ((demazureResolutionToEffective μ).app A c) = (wittTypeι p n S).app A Λ),
      (tensorPow (wittDetLine p n) m).restrict (𝟙 A) h (PointModule.eval s c) =
        PointModule.eval t Λ) :
    ∃! w : (schubertDetPow.{u} p n (insert μ S) m).sections,
      (∀ (A : PerfAlg.{u} p) (c : (demazureResolution p n μ).obj A)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
          ((demazureResolutionToEffective μ).app A c) = (wittTypeι p n _).app A Λ),
        (tensorPow (wittDetLine p n) m).restrict (𝟙 A) h (PointModule.eval s c) =
          PointModule.eval w Λ) ∧
      ∀ (A : PerfAlg.{u} p) (Λ₀ : (wittTypeSubfunctor p n S).toFunctor.obj A)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
          ((wittTypeι p n S).app A Λ₀) = (wittTypeι p n _).app A Λ),
        (tensorPow (wittDetLine p n) m).restrict (𝟙 A) h (PointModule.eval t Λ₀) =
          PointModule.eval w Λ :=
  existsUnique_section_insert s t fun K _ ↦ hst K

/-- Values of the glued section on `Gr_S`, in the form of the statement (E) of P7a. -/
example {S : Set (Fin n → ℕ)} {μ : Fin n → ℕ} {m : ℕ} {t : (schubertDetPow.{u} p n S m).sections}
    {w : (schubertDetPow.{u} p n (insert μ S) m).sections}
    (hw : ∀ (A : PerfAlg.{u} p) (Λ₀ : (wittTypeSubfunctor p n S).toFunctor.obj A)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
          ((wittTypeι p n S).app A Λ₀) = (wittTypeι p n _).app A Λ),
        (tensorPow (wittDetLine p n) m).restrict (𝟙 A) h (PointModule.eval t Λ₀) =
          PointModule.eval w Λ) {A : PerfAlg.{u} p}
    (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
    (hΛ : Λ.val ∈ (wittTypeSubfunctor p n S).obj A) :
    PointModule.eval w Λ = PointModule.eval t ⟨Λ.val, hΛ⟩ :=
  (hw A ⟨Λ.val, hΛ⟩ Λ (Functor.map_id_apply _ _ _)).symm.trans
    (PointModule.restrict_id (M := tensorPow (wittDetLine p n) m) _ _ _)
#print axioms existsUnique_section_wittTypeSubfunctor_insert
#print axioms restrict_eval_eq_restrict_eval_of_demazureResolution
#print axioms existsUnique_section_insert
#print axioms PointModule.IsCartesian.existsUnique_section_of_isVCovering
