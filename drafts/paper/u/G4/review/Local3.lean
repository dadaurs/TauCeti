module
import all TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.PluckerSections
import TauCeti.RingTheory.WittVector.Units
import Mathlib
open CategoryTheory Finset
namespace TauCeti.AffineGrassmannian
open ProjectiveLattice
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ : Fin n → ℕ} {A K : PerfAlg.{u} p}
local notation "𝕎" => WittVector p
/-- **Exact type and generation of the graded pieces.** The last lattice of a point `c` of the
Demazure resolution over a field `K` has exact type `μ` if and only if, for every `i`, the classes
of the vectors `p ^ i e_j` generate the graded piece `c i ⧸ c (i + 1)`. -/
theorem loc_hasExactType_iff_forall_span_eq_top [IsLocalRing K.obj]
    (H : ∀ {B V L : Type u} [CommRing B] [CommRing L] [Algebra B L] [AddCommGroup V] [Module B V]
      [Module L V] [IsScalarTower B L V] {π : B} {c : ℕ → ProjectiveLattice B L V} [IsLocalRing B],
      IsDemazureChain π μ c →
      (Nonempty (RelQuotient (c 0) (c (univ.sup μ)) ≃ₗ[B] ∀ j, B ⧸ Ideal.span {π} ^ μ j) ↔
        ∀ i, ∀ x ∈ c i, ∃ y ∈ c 0, x - π ^ i • y ∈ c (i + 1)))
    (c : (demazureResolution p n μ).obj K) :
    HasExactType μ (c.val (univ.sup μ)) ↔ ∀ i, Submodule.span K.obj
      (Set.range fun j ↦ PointModule.eval (demazureGradedSection p μ i j) c) = ⊤ := by
  have : CharP K.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr K.natCast_eq_zero
  have : IsLocalHom (WittVector.constantCoeff : 𝕎 K.obj →+* K.obj) :=
    ⟨fun _ h ↦ _root_.WittVector.isUnit_iff_isUnit_coeff_zero.mpr h⟩
  have : IsLocalRing (𝕎 K.obj) := RingHom.domain_isLocalRing (WittVector.constantCoeff : 𝕎 K.obj →+* K.obj)
  rw [hasExactType_iff_nonempty, H c.property.2,
    c.property.1]
  refine forall_congr' fun i ↦ ?_
  -- Two elements of `c i` have the same class exactly when their difference lies in `c (i + 1)`.
  have hmk (x y : (c.val i).toSubmodule) :
      demazureGradedLatticeMk i c x = demazureGradedLatticeMk i c y ↔
        (x : Fin n → Localization.Away (p : 𝕎 K.obj)) - y ∈ c.val (i + 1) := by
    rw [← sub_eq_zero, ← map_sub, demazureGradedLatticeMk_eq_zero_iff, Submodule.coe_sub]
  simp only [Submodule.eq_top_iff', (demazureGradedLatticeMk_surjective i c).forall,
    Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := h x x.property
    obtain ⟨b, hb⟩ := (standardEquiv _ _ _).surjective ⟨y, hy⟩
    obtain rfl := congrArg Subtype.val hb
    exact ⟨fun j ↦ WittVector.constantCoeff (b j),
      (demazureGradedLatticeMk_pow_smul i c b).symm.trans ((hmk _ _).mpr hxy).symm⟩
  · obtain ⟨a, ha⟩ := h ⟨x, hx⟩
    choose b hb using fun j ↦ WittVector.constantCoeff_surjective p (a j)
    have hy := (standardEquiv _ (Localization.Away (p : 𝕎 K.obj)) _ b).property
    refine ⟨_, hy, (hmk ⟨x, hx⟩ ⟨_, pow_smul_mem_of_mem_standard i c hy⟩).mp ?_⟩
    rw [← ha, demazureGradedLatticeMk_pow_smul i c b]
    simp [hb]

end TauCeti.AffineGrassmannian
