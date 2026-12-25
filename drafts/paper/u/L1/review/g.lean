import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Filtration
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
open Module TauCeti TauCeti.Module TauCeti.ProjectiveLattice Finset
open scoped TensorProduct
namespace T
variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {π : B} {r : ℕ} {Λ Λ' : ProjectiveLattice B K V}
section
variable {B' K' V' : Type*} [CommRing B'] [CommRing K'] [Algebra B' K']
variable [AddCommGroup V'] [Module B' V'] [Module K' V'] [IsScalarTower B' K' V']
variable [Algebra B B'] [Algebra K K'] [Algebra B K'] [IsScalarTower B K K']
  [IsScalarTower B B' K']
variable [Module B V'] [Module K V'] [IsScalarTower K K' V'] [IsScalarTower B K V']
  [IsScalarTower B B' V'] [IsScalarTower B K' V']
variable (S : Submonoid B) [IsLocalization S K]
  [IsLocalization (Algebra.algebraMapSubmonoid B' S) K'] [FaithfulSMul B' K']

theorem baseChange (h : IsModification π r Λ Λ') {f : V →ₗ[K] V'} (hf : IsBaseChange K' f) :
    IsModification (algebraMap B B' π) r (Λ.baseChange B' S hf) (Λ'.baseChange B' S hf) := by
  have := h.projective
  let : Algebra (B ⧸ Ideal.span {π}) (B' ⧸ Ideal.span {algebraMap B B' π}) :=
    (Ideal.quotientMap _ (algebraMap B B') (by simp [Ideal.mem_comap])).toAlgebra
  have : IsScalarTower B (B ⧸ Ideal.span {π}) (B' ⧸ Ideal.span {algebraMap B B' π}) :=
    .of_algebraMap_eq fun _ ↦ rfl
  let e : (B' ⧸ Ideal.span {algebraMap B B' π}) ⊗[B ⧸ Ideal.span {π}]
      ((B ⧸ Ideal.span {π}) ⊗[B] RelQuotient Λ Λ') ≃ₗ[B' ⧸ Ideal.span {algebraMap B B' π}]
        (B' ⧸ Ideal.span {algebraMap B B' π}) ⊗[B']
          RelQuotient (Λ.baseChange B' S hf) (Λ'.baseChange B' S hf) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange _ _ _ _ _ ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange B B' _ _ _).symm ≪≫ₗ
        (relQuotientBaseChangeEquiv S hf h.le).baseChange B' _ _ _
  refine ⟨baseChange_mono S hf h.le, fun v ↦ smul_mem_baseChange S hf h.smul_mem,
    .of_equiv' e, fun q ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_baseChange, h.rank]
end

variable {B' : Type*} [CommRing B'] {n : ℕ} {ι : Type*} [Finite ι]
  [FaithfulSMul B' (Localization.Away (n : B'))]
  {Λ Λ' : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
theorem away (h : IsModification π r Λ Λ') (f : B →+* B') {π' : B'}
    (hπ : f π = π') :
    IsModification π' r (Λ.awayNatCastBaseChange f) (Λ'.awayNatCastBaseChange f) := by
  subst hπ
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  rw [awayNatCastBaseChange_eq_baseChange, awayNatCastBaseChange_eq_baseChange]
  exact baseChange (B' := B') _ h _

-- general form of the filtration comparison
section
variable {f : B →+* B'} [Algebra B B'] {Λ₀ Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
 {Λ₀' Λ' : ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B'))}
variable (f) in
def IsRQ (e : B' ⊗[B] RelQuotient Λ₀ Λ ≃ₗ[B'] RelQuotient Λ₀' Λ') : Prop :=
  ∀ (x : Λ₀.toSubmodule) (y : Λ₀'.toSubmodule),
    (y : ι → _) = (Localization.awayNatCastMap n f).compLeft ι
      (x : ι → Localization.Away (n : B)) →
      e (1 ⊗ₜ Submodule.Quotient.mk x) = Submodule.Quotient.mk y

theorem ex (halg : algebraMap B B' = f) (h : Λ ≤ Λ₀)
    (h₀ : Λ₀.awayNatCastBaseChange f = Λ₀')
    (h₁ : Λ.awayNatCastBaseChange f = Λ') :
    ∃ e : B' ⊗[B] RelQuotient Λ₀ Λ ≃ₗ[B'] RelQuotient Λ₀' Λ', IsRQ f e := by
  subst h₀ h₁
  obtain rfl : ‹Algebra B B'› = f.toAlgebra :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun halg)
  refine ⟨relQuotientAwayNatCastBaseChangeEquiv f h, fun x y hxy ↦ ?_⟩
  rw [relQuotientAwayNatCastBaseChangeEquiv_tmul_mk]
  exact congrArg _ (Subtype.ext ((one_smul _ _).trans hxy.symm))

theorem mb {κ : Type*} [Fintype κ] {μ : κ → ℕ} {π : B} {π' : B'} (hπ : IsUnit (algebraMap B (Localization.Away (n : B)) π)) (hπ' : IsUnit (algebraMap B' (Localization.Away (n : B')) π')) (h : Λ ≤ Λ₀) (h' : Λ' ≤ Λ₀')
    {e : B' ⊗[B] RelQuotient Λ₀ Λ ≃ₗ[B'] RelQuotient Λ₀' Λ'}
    (he : IsRQ f e)
    (c : {c : ℕ → ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B)) //
      c 0 = Λ₀ ∧ IsDemazureChain π μ c ∧ c (univ.sup μ) = Λ})
    (c' : {c : ℕ → ProjectiveLattice B' (Localization.Away (n : B')) (ι → Localization.Away (n : B')) //
      c 0 = Λ₀' ∧ IsDemazureChain π' μ c ∧ c (univ.sup μ) = Λ'})
    (hc : ∀ i, (c.val i).awayNatCastBaseChange f = c'.val i) (i : ℕ) :
    (((demazureChainEquiv hπ μ h c).N
      i).baseChange B').map e.toLinearMap =
      (demazureChainEquiv hπ' μ h' c').N i := by
  have hle (i) : c.val i ≤ Λ₀ := (c.property.2.1.antitone i.zero_le).trans c.property.1.le
  have hle' (i) : c'.val i ≤ Λ₀' := (c'.property.2.1.antitone i.zero_le).trans c'.property.1.le
  have hmem {x} (hx : x ∈ c.val i) :
      (Localization.awayNatCastMap n f).compLeft ι x ∈ c'.val i :=
    hc i ▸ compLeft_mem_awayNatCastBaseChange _ hx
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hx := hmem ((mk_mem_demazureChainEquiv_N_iff _ h c i x).1 hy)
    rw [SetLike.mem_coe, Submodule.mem_comap]
    exact (he x ⟨_, hle' i hx⟩ rfl).symm ▸ (mk_mem_demazureChainEquiv_N_iff _ h' c' i _).2 hx
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [mk_mem_demazureChainEquiv_N_iff] at hy
    have hspan : (c'.val i).toSubmodule ≤ (Submodule.comap (Submodule.mkQ _)
        ((((demazureChainEquiv hπ μ h c).N
          i).baseChange B').map e.toLinearMap)).map Λ₀'.toSubmodule.subtype := by
      rw [← hc i]
      exact (toSubmodule_awayNatCastBaseChange_le_iff _).2 fun v hv ↦
        ⟨⟨_, hle' i (hmem hv)⟩, ⟨1 ⊗ₜ Submodule.Quotient.mk ⟨v, hle i hv⟩,
          Submodule.tmul_mem_baseChange_of_mem 1 ((mk_mem_demazureChainEquiv_N_iff _ h c i _).2 hv),
          he _ _ rfl⟩, rfl⟩
    obtain ⟨y', hy', hyy'⟩ := hspan hy
    exact Subtype.ext hyy' ▸ hy'
end
end T
-- use in the Witt setting
open CategoryTheory TauCeti.AffineGrassmannian
universe u
example {p : ℕ} [Fact p.Prime] {n : ℕ} {A B : PerfAlg.{u} p} {f : A ⟶ B}
  [Algebra (WittVector p A.obj) (WittVector p B.obj)]
  {Λ₀ Λ : WittLattice n A} {Λ₀' Λ' : WittLattice n B}
    (halg : algebraMap (WittVector p A.obj) (WittVector p B.obj) = WittVector.map f.hom.hom) (h : Λ ≤ Λ₀)
    (h₀ : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀')
    (h₁ : (perfectWittLatticeFunctor p n).map f Λ = Λ') :
    ∃ e : WittVector p B.obj ⊗[WittVector p A.obj] RelQuotient Λ₀ Λ ≃ₗ[WittVector p B.obj] RelQuotient Λ₀' Λ',
      T.IsRQ (WittVector.map f.hom.hom) e := T.ex halg h h₀ h₁
