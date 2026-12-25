import TauCeti.RingTheory.Filtration.Demazure.DeterminantLine
import TauCeti.RingTheory.Filtration.AssociatedGraded
import TauCeti.RingTheory.RingHom.VCover.Pi
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.IsogenyCokernel
import TauCeti.RingTheory.WittVector.ExactType
set_option autoImplicit false
open TensorProduct Finset
universe u
namespace TauCeti
variable {p : ℕ} [Fact p.Prime]
local notation "𝕎" => WittVector p
theorem injective_lTensor_span_natCast_wittVector {A S : Type*} [CommRing A] [CommRing S]
    [IsReduced S] (hS : (p : S) = 0) [Algebra (𝕎 A) (𝕎 S)] :
    Function.Injective ((Ideal.span {(p : 𝕎 A)}).subtype.lTensor (𝕎 S)) := sorry
--BEGIN
/-! ## D1. The determinant line over a field -/

/-- The associated graded module of the `I`-adic filtration of `M`, over `A ⧸ I`. -/
abbrev AdicGraded {A : Type*} [CommRing A] (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M] :
    Type _ :=
  (A ⧸ I) ⊗[A] (I.stableFiltration (⊤ : Submodule A M)).AssociatedGraded

/-- The determinant of the `I`-adic graded module of `M`, for `I` maximal. -/
abbrev AdicDet {A : Type*} [CommRing A] (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M] :
    Type _ :=
  ⋀[A ⧸ I]^(Module.finrank (A ⧸ I) (AdicGraded I M)) (AdicGraded I M)

namespace Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]

/-- The symbol of an element of `I ^ m M` in the `I`-adic graded module. -/
noncomputable def adicSymbol (I : Ideal A) (m : ℕ)
    (x : (I.stableFiltration (⊤ : Submodule A M)).N m) : AdicGraded I M :=
  1 ⊗ₜ Ideal.Filtration.AssociatedGraded.mk (I.stableFiltration ⊤) m x

/-- For `I` maximal, the determinant line of the first `h` steps of a filtration from `M` to `0` is
the determinant of the `I`-adic graded module, by wedging symbols, bottom step first. -/
noncomputable def detLineAdicEquiv [I.IsMaximal] (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) :
    F.detLine h ≃ₗ[A ⧸ I] AdicDet I M := sorry

/-- A family adapted to the first `h` steps of `F`: elements `y a j` of `F.N a`, as many as the rank
of the `a`-th graded piece, and degrees `m a j` with `y a j ∈ I ^ m a j M`, such that the symbols are
linearly independent. (The classes of the `y a j` are then a basis of the `a`-th graded piece.) -/
structure AdaptedFamily (F : I.Filtration M) (h : ℕ) where
  /-- The rank of the `a`-th graded piece. -/
  rank : Fin h → ℕ
  /-- The elements. -/
  elt (a : Fin h) : Fin (rank a) → F.N a
  /-- The degrees of the symbols. -/
  deg (a : Fin h) : Fin (rank a) → ℕ
  finrank_eq (a : Fin h) :
    Module.finrank (A ⧸ I) (F.ReducedSubquotient a (a + 1)) = rank a
  mem_adic (a : Fin h) (j : Fin (rank a)) :
    (elt a j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (deg a j)
  linearIndependent_symbol : LinearIndependent (A ⧸ I) fun q : Σ a, Fin (rank a) ↦
    adicSymbol I (deg q.1 q.2) ⟨(elt q.1 q.2 : M), mem_adic q.1 q.2⟩

/-- Adapted families exist. For filtrations `F` of `M` and `G` of `M` refining `F` along `s`, a
family adapted to `G` regroups to one adapted to `F`. -/
theorem nonempty_adaptedFamily [I.IsMaximal] (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) :
    Nonempty (AdaptedFamily F h) := sorry

/-- The value of `detLineAdicEquiv` on the wedges of an adapted family. With
`nonempty_adaptedFamily` this determines the isomorphism. -/
theorem coe_detLineAdicEquiv_tprod [I.IsMaximal] (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥)
    (Y : AdaptedFamily F h)
    (x : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1)))
    (hx : ∀ a : Fin h, (x a : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a (a + 1))) =
      ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a) fun j ↦ 1 ⊗ₜ Submodule.Quotient.mk (Y.elt a j)) :
    (detLineAdicEquiv F h₀ hh (PiTensorProduct.tprod (A ⧸ I) x) :
        ExteriorAlgebra (A ⧸ I) (AdicGraded I M)) =
      (List.ofFn fun a : Fin h ↦ ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a.rev) fun j ↦
        adicSymbol I (Y.deg a.rev j) ⟨(Y.elt a.rev j : M), Y.mem_adic a.rev j⟩).prod := sorry

/-- The comparison with the adic determinant does not change under refinement. -/
theorem detLineAdicEquiv_refine [I.IsMaximal] (F G : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h : ℕ}
    (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥) {s : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1)) (h₀ : s 0 = 0)
    (hFG : ∀ i ≤ h, F.N i = G.N (s i)) (x : F.detLine h) :
    detLineAdicEquiv G (h := s h) (by rw [← h₀, ← hFG 0 h.zero_le, hF₀])
      (by rw [← hFG h le_rfl, hFh]) (Ideal.Filtration.detLineRefineOfEqZero hs hFG h₀ x) =
      detLineAdicEquiv F hF₀ hFh x := sorry

/-- The adic determinant is functorial in isomorphisms. -/
noncomputable def adicDetCongr {M' : Type*} [AddCommGroup M'] [Module A M'] (I : Ideal A)
    (e : M ≃ₗ[A] M') : AdicDet I M ≃ₗ[A ⧸ I] AdicDet I M' := sorry

theorem detLineAdicEquiv_congr [I.IsMaximal] {M' : Type*} [AddCommGroup M'] [Module A M']
    (e : M ≃ₗ[A] M') (F : I.Filtration M) (G : I.Filtration M')
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h : ℕ}
    (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥) (hG₀ : G.N 0 = ⊤) (hGh : G.N h = ⊥)
    (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) (x : F.detLine h) :
    detLineAdicEquiv G hG₀ hGh (Ideal.Filtration.detLineCongr e hG x) =
      adicDetCongr I e (detLineAdicEquiv F hF₀ hFh x) := sorry

section BaseChange

variable {A' : Type*} [CommRing A'] [Algebra A A'] {J : Ideal A'} [Algebra (A ⧸ I) (A' ⧸ J)]
  [IsScalarTower A (A ⧸ I) (A' ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module A' M']

/-- The base change map of adic determinants, for `A'` flat and `J = I A'`. -/
noncomputable def adicDetBaseChange [Module.Flat A A'] (hJ : J = I.map (algebraMap A A'))
    (e : A' ⊗[A] M ≃ₗ[A'] M') : AdicDet I M →ₛₗ[algebraMap (A ⧸ I) (A' ⧸ J)] AdicDet J M' := sorry

theorem adicDetBaseChange_injective [I.IsMaximal] [J.IsMaximal] [Module.Flat A A']
    (hJ : J = I.map (algebraMap A A')) (e : A' ⊗[A] M ≃ₗ[A'] M') :
    Function.Injective (adicDetBaseChange hJ e) := sorry

/-- The comparison with the adic determinant commutes with flat base change. -/
theorem detLineAdicEquiv_baseChange [I.IsMaximal] [J.IsMaximal] [Module.Flat A A']
    (hJ : J = I.map (algebraMap A A')) (e : A' ⊗[A] M ≃ₗ[A'] M')
    (F : I.Filtration M) (G : J.Filtration M')
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h : ℕ}
    (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥) (hG₀ : G.N 0 = ⊤) (hGh : G.N h = ⊥)
    (hG : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A')) (x : F.detLine h) :
    detLineAdicEquiv G hG₀ hGh (Ideal.Filtration.detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ x)) =
      adicDetBaseChange hJ e (detLineAdicEquiv F hF₀ hFh x) := sorry

end BaseChange

/-- The filtration of `M ⧸ P` by the images of the steps. -/
def quotient (F : I.Filtration M) (P : Submodule A M) : I.Filtration (M ⧸ P) where
  N i := (F.N i).map P.mkQ
  mono i := Submodule.map_mono (F.mono i)
  smul_le i := by
    rw [← Submodule.map_smul'']
    exact Submodule.map_mono (F.smul_le i)

/-- The map of reduced subquotients `F.N a ⧸ F.N b → (F.N a + P) ⧸ (F.N b + P)`. -/
noncomputable def reducedSubquotientMkQ (F : I.Filtration M) (P : Submodule A M) (a b : ℕ) :
    F.ReducedSubquotient a b →ₗ[A ⧸ I] (quotient F P).ReducedSubquotient a b :=
  (Submodule.mapQ ((F.N b).comap (F.N a).subtype)
    (((quotient F P).N b).comap ((quotient F P).N a).subtype) (P.mkQ.submoduleMap (F.N a))
    fun z hz ↦ show P.mkQ z ∈ (F.N b).map P.mkQ from Submodule.mem_map_of_mem hz).baseChange (A ⧸ I)

/-- The quotient by a step has the same graded pieces before this step, and none after it. -/
theorem hasFiniteProjectiveGradedPieces_quotient (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} {P : Submodule A M} (hP : F.N h = P) :
    (quotient F P).HasFiniteProjectiveGradedPieces := sorry

/-- The first `h` steps have the same determinant line on `M` and on `M ⧸ F.N h`. -/
noncomputable def detLineQuotientEquiv (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} {P : Submodule A M} (hP : F.N h = P)
    [(quotient F P).HasFiniteProjectiveGradedPieces] :
    F.detLine h ≃ₗ[A ⧸ I] (quotient F P).detLine h := sorry

theorem detLineQuotientEquiv_tprod (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} {P : Submodule A M} (hP : F.N h = P)
    [(quotient F P).HasFiniteProjectiveGradedPieces]
    (x : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1)))
    (y : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) ((quotient F P).ReducedSubquotient a (a + 1)))
    (hxy : ∀ a : Fin h, (y a : ExteriorAlgebra (A ⧸ I) ((quotient F P).ReducedSubquotient a (a + 1))) =
      ExteriorAlgebra.map (reducedSubquotientMkQ F P a (a + 1))
        (x a : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a (a + 1)))) :
    detLineQuotientEquiv F hP (PiTensorProduct.tprod (A ⧸ I) x) =
      PiTensorProduct.tprod (A ⧸ I) y := sorry

/-- **Common bottom step.** If the last steps `F.N h = G.N k = P` agree, elements of the determinant
lines of the steps before with the same adic determinant on `M ⧸ P` have the same adic determinant
on `M` after multiplication by an element of the determinant of `P`. -/
theorem detLineAdicEquiv_detLineSuccEquiv_eq [I.IsMaximal] (F G : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h k : ℕ}
    (hF₀ : F.N 0 = ⊤) (hG₀ : G.N 0 = ⊤) {P : Submodule A M} (hF : F.N h = P) (hG : G.N k = P)
    (hF' : F.N (h + 1) = ⊥) (hG' : G.N (k + 1) = ⊥)
    [(quotient F P).HasFiniteProjectiveGradedPieces]
    [(quotient G P).HasFiniteProjectiveGradedPieces] (x : F.detLine h) (y : G.detLine k)
    (hxy : detLineAdicEquiv (quotient F P) (h := h) (by simp [quotient, hF₀])
        (by simp [quotient, hF]) (detLineQuotientEquiv F hF x) =
      detLineAdicEquiv (quotient G P) (h := k) (by simp [quotient, hG₀])
        (by simp [quotient, hG]) (detLineQuotientEquiv G hG y))
    (u : F.detSubquotient (F.smul_le h)) :
    detLineAdicEquiv F hF₀ hF' (F.detLineSuccEquiv h (x ⊗ₜ u)) =
      detLineAdicEquiv G hG₀ hG' (G.detLineSuccEquiv k (y ⊗ₜ
        (F.reducedSubquotientCongr G (.refl A M) (by simp [hF, hG])
          (by simp [hF', hG'])).projectiveDeterminantCongr u)) := sorry

end Filtration

namespace DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}

/-- The comparison for a Demazure filtration. -/
noncomputable def detLineAdicEquiv [I.IsMaximal] (F : I.DemazureFiltration μ M) :
    F.detLine ≃ₗ[A ⧸ I] AdicDet I M :=
  Filtration.detLineAdicEquiv F.toFiltration F.N_zero F.N_sup_eq_bot

end DemazureFiltration

/-! ## D2. Canonical isomorphisms of determinant lines over a perfect ring -/

section Canonical

variable {A : Type u} [CommRing A] {I : Ideal (WittVector p A)} {Q : Type u} [AddCommGroup Q]
  [Module (WittVector p A) Q] {κ κ' : Type} [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}

theorem isMaximal_map_span_natCast (hI : I = Ideal.span {(p : 𝕎 A)}) (K : Type*) [Field K]
    [CharP K p] [PerfectRing K p] [Algebra (𝕎 A) (𝕎 K)] :
    (I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal := sorry

theorem injective_lTensor_of_eq_span (hI : I = Ideal.span {(p : 𝕎 A)}) {S : Type*} [CommRing S]
    [PerfectRing S p] (hS : (p : S) = 0) [Algebra (𝕎 A) (𝕎 S)] :
    Function.Injective (I.subtype.lTensor (𝕎 S)) := by
  subst hI
  have := isReduced_of_perfectRing_of_natCast_eq_zero hS
  exact injective_lTensor_span_natCast_wittVector hS

/-- An isomorphism of determinant lines is canonical if at every perfect field it is the comparison
through the determinant of the `p`-adic graded module. The ideal is a variable, equal to `(p)`,
because base change replaces it by its extension. -/
def IsCanonicalDetLineEquiv (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) (e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine) : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
    letI := (WittVector.map (p := p) φ).toAlgebra
    have hK : Function.Injective (I.subtype.lTensor (𝕎 K)) :=
      injective_lTensor_of_eq_span hI (CharP.cast_eq_zero K p)
    haveI := isMaximal_map_span_natCast hI K
    ∀ x : F.detLine,
      DemazureFiltration.detLineAdicEquiv (G.baseChange (𝕎 K) hK)
          (G.detLineBaseChangeEquiv (𝕎 K) hK (1 ⊗ₜ e x)) =
        DemazureFiltration.detLineAdicEquiv (F.baseChange (𝕎 K) hK)
          (F.detLineBaseChangeEquiv (𝕎 K) hK (1 ⊗ₜ x))

theorem IsCanonicalDetLineEquiv.eq [PerfectRing A p] (hA : (p : A) = 0)
    {hI : I = Ideal.span {(p : 𝕎 A)}} {F : I.DemazureFiltration μ Q}
    {G : I.DemazureFiltration ν Q} {e e' : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine}
    (he : IsCanonicalDetLineEquiv hI F G e) (he' : IsCanonicalDetLineEquiv hI F G e') :
    e = e' := sorry

/-- Two filtrations which refine the same filtration have a canonical isomorphism. The coarse
filtration `H` need not have a Demazure type. -/
theorem exists_isCanonicalDetLineEquiv_of_refines (hI : I = Ideal.span {(p : 𝕎 A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) (H : I.Filtration Q)
    [H.HasFiniteProjectiveGradedPieces] {h : ℕ} {s t : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (ht : ∀ i < h, t i ≤ t (i + 1)) (hs₀ : s 0 = 0) (ht₀ : t 0 = 0)
    (hsh : s h = univ.sup μ) (hth : t h = univ.sup ν)
    (hF : ∀ i ≤ h, H.N i = F.N (s i)) (hG : ∀ i ≤ h, H.N i = G.N (t i)) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := sorry

/-- Canonical isomorphisms exist if they exist on a finite family that is jointly a v-cover. -/
theorem exists_isCanonicalDetLineEquiv_of_isVCover [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, PerfectRing (B k) p] (hB : ∀ k, (p : B k) = 0)
    (f : ∀ k, A →+* B k) (hf : (RingHom.pi f).IsVCover)
    (h : ∀ k, letI := (WittVector.map (p := p) (f k)).toAlgebra
      have hk := injective_lTensor_of_eq_span (S := B k) hI (hB k)
      ∃ e, IsCanonicalDetLineEquiv (p := p)
        (by rw [hI, Ideal.map_span, Set.image_singleton, map_natCast])
        (F.baseChange (𝕎 (B k)) hk) (G.baseChange (𝕎 (B k)) hk) e) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := sorry

theorem existsUnique_isCanonicalDetLineEquiv [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) :
    ∃! e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := sorry

/-- Canonical isomorphisms are stable under base change. -/
theorem IsCanonicalDetLineEquiv.baseChange {hI : I = Ideal.span {(p : 𝕎 A)}}
    {F : I.DemazureFiltration μ Q} {G : I.DemazureFiltration ν Q}
    {e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine} (he : IsCanonicalDetLineEquiv hI F G e)
    {B : Type u} [CommRing B] [PerfectRing B p] (hB : (p : B) = 0) (f : A →+* B) :
    letI := (WittVector.map (p := p) f).toAlgebra
    have hk := injective_lTensor_of_eq_span (S := B) hI hB
    IsCanonicalDetLineEquiv (p := p)
      (by rw [hI, Ideal.map_span, Set.image_singleton, map_natCast])
      (F.baseChange (𝕎 B) hk) (G.baseChange (𝕎 B) hk)
      ((F.detLineBaseChangeEquiv (𝕎 B) hk).symm ≪≫ₗ
        e.baseChange (𝕎 A ⧸ I) (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) _ _ ≪≫ₗ
          G.detLineBaseChangeEquiv (𝕎 B) hk) := sorry

end Canonical
--END
end TauCeti
