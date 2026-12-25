module
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.Algebra.Order.BigOperators.Majorization.SumMin
import TauCeti.RingTheory.RingHom.VCover.Equalizer
public section
open CategoryTheory
namespace TauCeti.AffineGrassmannian
open ProjectiveLattice
universe u
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
local notation "𝕎" => WittVector p

theorem exists_ideal_hasQuotientTypeLE_iff {A : (isReducedFpAlgebra.{u} p).FullSubcategory}
    (μ : Fin n → ℕ) (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ I : Ideal A.obj, ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔ I ≤ RingHom.ker φ := by
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff μ Λ
  refine ⟨I, fun K _ _ _ φ ↦ ?_⟩
  have := hI (A' := ⟨.of K, isReducedFpAlgebra_of_charP⟩)
    (ObjectProperty.homMk (CommRingCat.ofHom φ))
  rwa [mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE] at this

variable {S : Set (Fin n → ℕ)} {A : PerfAlg.{u} p}

/-- totals are bounded -/
theorem exists_forall_sum_le (Λ : WittLattice n A) : ∃ N : ℕ, ∀ ⦃K : Type u⦄ [Field K] [CharP K p]
    [PerfectRing K p] (φ : A.obj →+* K) (μ : Fin n → ℕ),
      (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ → ∑ i, μ i ≤ N := by
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_smul_mem (Submonoid.powers (p : 𝕎 A.obj))
    (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ
  refine ⟨∑ _ : Fin n, m, fun K _ _ _ φ μ h ↦ ?_⟩
  have hmK := awayNatCastBaseChange_mono (WittVector.map φ)
    ((diagonal_const_natCast_le_iff m
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj))).mpr hm)
  rw [awayNatCastBaseChange_diagonal _ _ _
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))] at hmK
  have hl := length_relQuotient_eq_add hmK h.le_standard
  rw [h.length_relQuotient, (hasQuotientTypeLE_diagonal (WittVector.irreducible p) _
    (fun _ : Fin n ↦ m)).length_relQuotient] at hl
  exact_mod_cast le_add_self.trans hl.ge

/-- **`Gr_S` is closed** for every `S`. -/
theorem exists_ideal_map_mem_wittTypeSubfunctor_iff (S : Set (Fin n → ℕ)) (Λ : WittLattice n A) :
    ∃ I : Ideal A.obj, ∀ {B : PerfAlg.{u} p} (f : A ⟶ B),
      (perfectWittLatticeFunctor p n).map f Λ ∈ (wittTypeSubfunctor p n S).obj B ↔
        I ≤ RingHom.ker f.hom.hom := by
  obtain ⟨N, hN⟩ := exists_forall_sum_le Λ
  choose J hJ using fun μ ↦ exists_ideal_hasQuotientTypeLE_iff
    (A := ⟨A.obj, isPerfectFpAlgebra_le_isReducedFpAlgebra _ A.property⟩) μ Λ
  have hT : {μ ∈ S | ∑ i, μ i ≤ N}.Finite :=
    (Set.Finite.pi' fun _ ↦ Set.finite_Iic N).subset fun μ h i ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h.2
  refine ⟨∏ μ ∈ hT.toFinset, J μ, fun {B} f ↦ ?_⟩
  have key {K : Type u} [Field K] [CharP K p] [PerfectRing K p] (φ : B.obj →+* K) :
      (∃ μ ∈ S, (((perfectWittLatticeFunctor p n).map f Λ).awayNatCastBaseChange
        (WittVector.map φ)).HasQuotientTypeLE μ) ↔
          ∏ μ ∈ hT.toFinset, J μ ≤ RingHom.ker (φ.comp f.hom.hom) := by
    rw [perfectWittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp,
      (RingHom.ker_isPrime _).prod_le]
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨μ, hμ, h⟩ ↦ ⟨μ, ⟨hμ, hN _ μ h⟩, (hJ μ _).mp h⟩,
      fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ.1, (hJ μ _).mpr h⟩⟩
  refine ⟨fun h a ha ↦ eq_zero_of_forall_map_perfectField_eq_zero p B.natCast_eq_zero
    fun K _ _ _ φ ↦ (key φ).mp (mem_wittTypeSubfunctor.mp h φ) ha,
    fun h ↦ mem_wittTypeSubfunctor.mpr fun K _ _ _ φ ↦ (key φ).mpr fun a ha ↦ ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (h ha), map_zero]

variable {Λ : WittLattice n A}
theorem mem_of_jointly_injective {κ : Sort*} {B : κ → PerfAlg.{u} p} (f : ∀ k, A ⟶ B k)
    (hf : ∀ a, (∀ k, (f k).hom.hom a = 0) → a = 0)
    (h : ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ ∈ (wittTypeSubfunctor p n S).obj (B k)) :
    Λ ∈ (wittTypeSubfunctor p n S).obj A := by
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_wittTypeSubfunctor_iff S Λ
  have := (hI (𝟙 A)).mpr fun a ha ↦ hf a fun k ↦ (hI (f k)).mp (h k) ha
  rwa [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at this

theorem mem_of_isVCover {κ : Type} {B : κ → PerfAlg.{u} p}
    (f : ∀ k, A ⟶ B k) (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (h : ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ ∈ (wittTypeSubfunctor p n S).obj (B k)) :
    Λ ∈ (wittTypeSubfunctor p n S).obj A :=
  mem_of_jointly_injective f (fun _ ha ↦ (injective_iff_map_eq_zero _).mp hf.injective _
    (funext ha)) h
#print axioms mem_of_isVCover
end TauCeti.AffineGrassmannian
