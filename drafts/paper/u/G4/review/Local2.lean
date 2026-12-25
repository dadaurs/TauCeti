module
import all TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Basic
import all TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.ExactType
import TauCeti.RingTheory.Filtration.Demazure.Principal
open Finset
universe v
namespace TauCeti.ProjectiveLattice.IsDemazureChain
variable {B K : Type*} {V : Type v} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]
variable {κ : Type*} [Fintype κ] {π : B} {μ : κ → ℕ} {c c' : ℕ → ProjectiveLattice B K V}
theorem loc [IsLocalRing B]
    (H : ∀ {M : Type v} [AddCommGroup M] [Module B M] (F : (Ideal.span {π}).DemazureFiltration μ M),
      (∀ i, F.N i = Ideal.span {π} ^ i • ⊤) → Nonempty (M ≃ₗ[B] ∀ j, B ⧸ Ideal.span {π} ^ μ j))
    (hc : IsDemazureChain π μ c) :
    Nonempty (RelQuotient (c 0) (c (univ.sup μ)) ≃ₗ[B] ∀ j, B ⧸ Ideal.span {π} ^ μ j) ↔
      ∀ i, ∀ x ∈ c i, ∃ y ∈ c 0, x - π ^ i • y ∈ c (i + 1) := by
  refine ⟨fun hμ i x hx ↦ ?_, fun h ↦ H (toDemazureFiltration hc rfl rfl) fun i ↦
        le_antisymm (fun z hz ↦ ?_) (Ideal.DemazureFiltration.pow_smul_top_le _ i)⟩
  · obtain ⟨y, hy, hxy⟩ := hc.exists_sub_pow_smul_mem_of_nonempty_linearEquiv hμ hx
    exact ⟨y, hy, hc.apply_sup_le _ hxy⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨y, hy, hxy⟩ := exists_sub_pow_smul_mem_add h (univ.sup μ)
        ((mk_mem_toDemazureFiltration_N_iff hc rfl rfl i x).mp hz)
    exact (mk_mem_span_pow_smul_top_iff i x).mpr
        ⟨y, hy, hc.antitone (Nat.le_add_left _ i) hxy⟩
end TauCeti.ProjectiveLattice.IsDemazureChain
