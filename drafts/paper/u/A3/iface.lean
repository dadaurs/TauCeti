import TauCeti.RingTheory.WittVector.DemazureFiltration.ValuationRing
set_option autoImplicit false
open TensorProduct
universe u
namespace TauCeti
variable {p : ℕ} [Fact p.Prime]
local notation "𝕎" => WittVector p
/-- Demazure filtrations over the fraction fields `K i` of perfect valuation rings `V i` extend to
the product `∏ V i`. -/
theorem existsUnique_demazureFiltration_pi_valuationRing {ι : Type u} (V K : ι → Type u)
    [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] [∀ i, CharP (V i) p]
    [∀ i, PerfectRing (V i) p] [∀ i, Field (K i)] [∀ i, Algebra (V i) (K i)]
    [∀ i, IsFractionRing (V i) (K i)] [∀ i, CharP (K i) p] [∀ i, PerfectRing (K i) p]
    [∀ i, Algebra (𝕎 (∀ i, V i)) (𝕎 (K i))]
    (halg : ∀ i, algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)) =
      WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i)))
    {Q : Type u} [AddCommGroup Q] [Module (𝕎 (∀ i, V i)) Q]
    (hQ : Module.IsFPD (𝕎 (∀ i, V i)) Q 1)
    (htors : Module.IsTorsion' Q (Submonoid.powers (p : 𝕎 (∀ i, V i))))
    {κ : Type*} [Fintype κ] {μ : κ → ℕ}
    (F : ∀ i, ((Ideal.span {(p : 𝕎 (∀ i, V i))}).map
      (algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)))).DemazureFiltration μ
        (𝕎 (K i) ⊗[𝕎 (∀ i, V i)] Q)) :
    ∃! G : (Ideal.span {(p : 𝕎 (∀ i, V i))}).DemazureFiltration μ Q,
      ∀ i, G.baseChange (𝕎 (K i))
        (WittVector.lTensor_subtype_span_p_injective_of_isReduced) = F i :=
  WittVector.existsUnique_demazureFiltration_pi_valuationRing halg hQ htors F

/-- The steps of a Demazure filtration over `∏ V i` are determined by the fraction fields. Hence two
filtrations, of any types, with a common step over every `K i` have it over `∏ V i`. -/
theorem mem_demazureFiltration_N_iff_forall_fractionRing {ι : Type u} (V K : ι → Type u)
    [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] [∀ i, CharP (V i) p]
    [∀ i, PerfectRing (V i) p] [∀ i, Field (K i)] [∀ i, Algebra (V i) (K i)]
    [∀ i, IsFractionRing (V i) (K i)] [∀ i, CharP (K i) p] [∀ i, PerfectRing (K i) p]
    [∀ i, Algebra (𝕎 (∀ i, V i)) (𝕎 (K i))]
    (halg : ∀ i, algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)) =
      WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i)))
    {Q : Type u} [AddCommGroup Q] [Module (𝕎 (∀ i, V i)) Q]
    (hQ : Module.IsFPD (𝕎 (∀ i, V i)) Q 1)
    (htors : Module.IsTorsion' Q (Submonoid.powers (p : 𝕎 (∀ i, V i))))
    {κ : Type*} [Fintype κ] {μ : κ → ℕ}
    (G : (Ideal.span {(p : 𝕎 (∀ i, V i))}).DemazureFiltration μ Q) (j : ℕ) (x : Q) :
    x ∈ G.N j ↔ ∀ i, (1 : 𝕎 (K i)) ⊗ₜ[𝕎 (∀ i, V i)] x ∈ (G.N j).baseChange (𝕎 (K i)) :=
  WittVector.mem_demazureFiltration_N_iff_forall_fractionRing K halg G j x


end TauCeti
