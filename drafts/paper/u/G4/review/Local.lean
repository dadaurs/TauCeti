module
public import TauCeti.RingTheory.Filtration.Demazure
import all TauCeti.RingTheory.Filtration.Demazure.Principal
import TauCeti.RingTheory.Filtration.Demazure.Principal
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Graded
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.Tactic.Module

open Finset TensorProduct

namespace Ideal.DemazureFiltration

variable {A : Type*} [CommRing A] {π : A} {ι : Type*} [Fintype ι] {μ : ι → ℕ}
  {M : Type*} [AddCommGroup M] [Module A M]

theorem mem_N_iff (F : (span {π}).DemazureFiltration μ M) (hF : ∀ i, F.N i = span {π} ^ i • ⊤)
    {i : ℕ} {x : M} : x ∈ F.N i ↔ ∃ m, π ^ i • m = x := by
  rw [hF, span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

/-- generation -/
theorem gen (F : (span {π}).DemazureFiltration μ M) (hF : ∀ i, F.N i = span {π} ^ i • ⊤)
    {e : ι → M} (h : ∀ i m, π ^ (i + 1) • m = 0 →
      ∃ a : ι → A, π ^ i • (m - ∑ j, a j • e j) ∈ F.N (i + 1)) (i : ℕ) (m : M) :
    ∃ a : ι → A, π ^ i • m = π ^ i • ∑ j, a j • e j := by
  obtain hi | hi := le_total (univ.sup μ) i
  · have h0 (x : M) : π ^ i • x = 0 := by
      have := (F.mem_N_iff hF (i := i)).mpr ⟨x, rfl⟩
      rwa [F.N_eq_bot_of_forall_le i fun j ↦ (le_sup (mem_univ j)).trans hi] at this
    exact ⟨0, by rw [h0, h0]⟩
  induction hi using Nat.decreasingInduction generalizing m with
  | self =>
    have h0 (x : M) : π ^ univ.sup μ • x = 0 := by
      have := (F.mem_N_iff hF (i := univ.sup μ)).mpr ⟨x, rfl⟩
      rwa [F.N_sup_eq_bot] at this
    exact ⟨0, by rw [h0, h0]⟩
  | of_succ i _ ih =>
    obtain ⟨b, hb⟩ := ih m
    obtain ⟨a, ha⟩ := h i (m - ∑ j, b j • e j) (by rw [smul_sub, hb, sub_self])
    obtain ⟨w, hw⟩ := (F.mem_N_iff hF).mp ha
    obtain ⟨c, hc⟩ := ih w
    refine ⟨fun j ↦ b j + a j + π * c j, ?_⟩
    simp only [add_smul, mul_smul, sum_add_distrib, ← Finset.smul_sum]
    rw [hc, pow_succ, mul_smul] at hw
    rw [smul_add, hw, ← smul_add]
    congr 1
    abel

/-- independence -/
theorem indep (F : (span {π}).DemazureFiltration μ M) (hF : ∀ i, F.N i = span {π} ^ i • ⊤)
    {e : ι → M} (he : ∀ m, ∃ a : ι → A, m = ∑ j, a j • e j)
    (he₀ : ∀ j, π ^ μ j • e j = 0) {a : ι → A} (ha : ∑ j, a j • e j = 0) (j : ι) :
    a j ∈ span {π} ^ μ j := by
  suffices H : ∀ i j, a j ∈ span {π} ^ min i (μ j) by
    simpa using H (μ j) j
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have hz (j) (hj : μ j ≤ i) : a j • e j = 0 := by
      have := ih j
      rw [min_eq_right hj, span_singleton_pow, mem_span_singleton'] at this
      obtain ⟨b, hb⟩ := this
      rw [← hb, mul_smul, he₀, smul_zero]
    have hb (j) : ∃ b, i < μ j → a j = π ^ i * b := by
      by_cases hj : i < μ j
      · have := ih j
        rw [min_eq_left hj.le, span_singleton_pow, mem_span_singleton] at this
        exact this.imp fun _ h _ ↦ h
      · exact ⟨0, fun h ↦ (hj h).elim⟩
    choose b hb using hb
    have he₀' (j) (hj : μ j ≤ i) : π ^ i • e j = 0 := by
      rw [← Nat.sub_add_cancel hj, pow_add, mul_smul, he₀, smul_zero]
    have hsum : π ^ i • ∑ j, b j • e j = 0 := by
      rw [← ha, Finset.smul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      obtain hj | hj := le_or_gt (μ j) i
      · rw [hz j hj, smul_comm, he₀' j hj, smul_zero]
      · rw [hb j hj, mul_smul]
    intro j
    obtain hj | hj := le_or_gt (μ j) i
    · simpa [min_eq_right hj, min_eq_right (hj.trans i.le_succ)] using ih j
    · rw [min_eq_left hj, hb j hj, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (mem_span_singleton_self π) i)
        (F.mem_span_of_pow_smul_sum_mem (hF i) he he₀' (hsum ▸ zero_mem _) hj)

/-- Kernel of a surjection of finite projectives over a local ring. -/
theorem exists_span_ker {R P Q κ : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [Module.Finite R P] [Module.Projective R P] [Module.Finite R Q]
    [Module.Projective R Q] [Fintype κ] {g : P →ₗ[R] Q} (hg : Function.Surjective g)
    (h : Module.finrank R P = Fintype.card κ + Module.finrank R Q) :
    ∃ y : κ → P, (∀ j, g (y j) = 0) ∧ LinearMap.ker g ≤ Submodule.span R (Set.range y) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g .id hg
  let E := ((LinearMap.exact_subtype_ker_map g).splitSurjectiveEquiv
    (Submodule.injective_subtype _) ⟨s, hs⟩).1
  have : Module.Projective R (P) := inferInstance
  have hP : Module.Projective R (LinearMap.ker g × Q) := .of_equiv E
  have hf : Module.Finite R (LinearMap.ker g × Q) := .equiv E
  have : Module.Projective R (LinearMap.ker g) :=
    .of_split (LinearMap.inl R _ Q) (LinearMap.fst R _ Q) (LinearMap.fst_comp_inl ..)
  have : Module.Finite R (LinearMap.ker g) :=
    .of_surjective (LinearMap.fst R _ Q) LinearMap.fst_surjective
  have : Module.Free R (LinearMap.ker g) := Module.free_of_flat_of_isLocalRing
  have : Module.Free R Q := Module.free_of_flat_of_isLocalRing
  have hk : Module.finrank R (LinearMap.ker g) = Fintype.card κ := by
    rw [E.finrank_eq, Module.finrank_prod] at h
    omega
  let b := (Module.finBasisOfFinrankEq R _ hk).reindex (Fintype.equivFin κ).symm
  refine ⟨fun j ↦ b j, fun j ↦ (b j).property, ?_⟩
  have := congrArg (Submodule.map (LinearMap.ker g).subtype) b.span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
  exact this.ge

theorem step [IsLocalRing A] (F : (span {π}).DemazureFiltration μ M)
    (hF : ∀ i, F.N i = span {π} ^ i • ⊤) (hπ : ¬ IsUnit π) (i : ℕ) :
    ∃ e : {j // μ j = i + 1} → M, (∀ j, π ^ (i + 1) • e j = 0) ∧
      ∀ m, π ^ (i + 1) • m = 0 → ∃ a : {j // μ j = i + 1} → A,
        π ^ i • (m - ∑ j, a j • e j) ∈ F.N (i + 1) := by
  classical
  have : Nontrivial (A ⧸ span {π}) :=
    Ideal.Quotient.nontrivial_iff.mpr (mt span_singleton_eq_top.mp hπ)
  have : IsLocalRing (A ⧸ span {π}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hπN {k x} (hx : x ∈ F.N k) : π • x ∈ F.N (k + 1) :=
    F.smul_le k (Submodule.smul_mem_smul (mem_span_singleton_self π) hx)
  -- multiplication by `π` on graded pieces
  let l : F.N i →ₗ[A] F.N (i + 1) :=
    ((LinearMap.lsmul A M π).domRestrict _).codRestrict _ fun x ↦ hπN x.property
  let g : F.GradedPiece i →ₗ[A] F.GradedPiece (i + 1) :=
    Submodule.mapQ _ _ l fun x hx ↦ hπN hx
  have hg : Function.Surjective (g.baseChange (A ⧸ span {π})) := by
    refine LinearMap.baseChange_surjective _ fun y ↦ ?_
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨m, rfl⟩ := (F.mem_N_iff hF).mp hy
    refine ⟨Submodule.Quotient.mk ⟨π ^ i • m, (F.mem_N_iff hF).mpr ⟨m, rfl⟩⟩, ?_⟩
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    exact (smul_smul π _ m).trans (congrArg (· • m) (pow_succ' π i).symm)
  have hr (k) : Module.finrank (A ⧸ span {π}) ((A ⧸ span {π}) ⊗[A] F.GradedPiece k) =
      #{j | k < μ j} := by
    have : Module.Free (A ⧸ span {π}) ((A ⧸ span {π}) ⊗[A] F.GradedPiece k) :=
      Module.free_of_flat_of_isLocalRing
    exact (congrFun Module.rankAtStalk_eq_finrank_of_free (IsLocalRing.closedPoint _)).symm.trans
      (F.rankAtStalk_gr k _)
  obtain ⟨y, hy, hspan⟩ := exists_span_ker (κ := {j // μ j = i + 1}) hg (by
    rw [hr, hr, Fintype.card_subtype, ← card_union_of_disjoint (disjoint_filter.mpr (by omega)),
      ← filter_or]
    congr 1; ext j; simp; omega)
  have hlift (j) : ∃ e : M, π ^ (i + 1) • e = 0 ∧ ∃ h : π ^ i • e ∈ F.N i,
      y j = 1 ⊗ₜ (Submodule.Quotient.mk ⟨_, h⟩ : F.GradedPiece i) := by
    obtain ⟨z, hz⟩ := TensorProduct.exists_one_tmul_eq (M := F.GradedPiece i) (span {π}) (y j)
    obtain ⟨⟨z, hzN⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨m, rfl⟩ := (F.mem_N_iff hF).mp hzN
    have h := hy j
    rw [← hz, LinearMap.baseChange_tmul] at h
    have h' : π • π ^ i • m ∈ F.N (i + 2) :=
      (Submodule.one_tmul_subquotient_mk_eq_zero_iff (F.smul_le (i + 1))
        (l ⟨_, hzN⟩)).mp h
    obtain ⟨w, hw⟩ := (F.mem_N_iff hF).mp h'
    have hw' : π ^ i • (m - π • w) ∈ F.N i := (F.mem_N_iff hF).mpr ⟨_, rfl⟩
    refine ⟨m - π • w, ?_, hw', ?_⟩
    · rw [smul_sub, smul_smul, ← pow_succ, hw, pow_succ', mul_smul, sub_self]
    · rw [← hz, ← sub_eq_zero, ← tmul_sub, ← Submodule.Quotient.mk_sub]
      refine (Submodule.one_tmul_subquotient_mk_eq_zero_iff (F.smul_le i) _).mpr ?_
      refine (F.mem_N_iff hF).mpr ⟨w, ?_⟩
      simp [smul_sub, smul_smul, pow_succ]
  choose e he heN hye using hlift
  refine ⟨e, he, fun m hm ↦ ?_⟩
  have hmN : π ^ i • m ∈ F.N i := (F.mem_N_iff hF).mpr ⟨m, rfl⟩
  have hker : (1 : A ⧸ span {π}) ⊗ₜ[A] (Submodule.Quotient.mk ⟨_, hmN⟩ : F.GradedPiece i) ∈
      LinearMap.ker (g.baseChange (A ⧸ span {π})) := by
    rw [LinearMap.mem_ker, LinearMap.baseChange_tmul]
    refine (Submodule.one_tmul_subquotient_mk_eq_zero_iff (F.smul_le (i + 1))
        (l ⟨_, hmN⟩)).mpr ?_
    have : (l ⟨_, hmN⟩ : M) = 0 := 
      (smul_smul π _ m).trans ((congrArg (· • m) (pow_succ' π i).symm).trans hm)
    rw [this]; exact zero_mem _
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hspan hker)
  choose a ha using fun j ↦ Ideal.Quotient.mk_surjective (γ j)
  refine ⟨a, ?_⟩
  have hmem : π ^ i • (m - ∑ j, a j • e j) ∈ F.N i := (F.mem_N_iff hF).mpr ⟨_, rfl⟩
  refine (Submodule.one_tmul_subquotient_mk_eq_zero_iff (F.smul_le i) ⟨_, hmem⟩).mp ?_
  have hs : (⟨_, hmem⟩ : F.N i) = ⟨_, hmN⟩ - ∑ j, a j • ⟨_, heN j⟩ := Subtype.ext (by
    simp only [smul_sub, Finset.smul_sum, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
    exact congrArg _ (sum_congr rfl fun j _ ↦ smul_comm _ _ _))
  rw [hs, ← Submodule.mkQ_apply, map_sub, map_sum, tmul_sub, tmul_sum, sub_eq_zero]
  refine hγ.symm.trans (sum_congr rfl fun j _ ↦ ?_)
  rw [hye, ← ha, map_smul, tmul_smul, Submodule.mkQ_apply]
  exact algebraMap_smul (A ⧸ span {π}) (a j) _

theorem nonempty_linearEquiv_of_forall_N_eq [IsLocalRing A] (F : (span {π}).DemazureFiltration μ M)
    (hF : ∀ i, F.N i = span {π} ^ i • ⊤) : Nonempty (M ≃ₗ[A] ∀ j, A ⧸ span {π} ^ μ j) := by
  classical
  by_cases hπ : IsUnit π
  · have h1 : span {π} = ⊤ := span_singleton_eq_top.mpr hπ
    have : Subsingleton M := by
      have := F.N_sup_eq_bot
      rw [hF, h1, Ideal.top_pow, Submodule.top_smul] at this
      exact (Submodule.subsingleton_iff A).mp (subsingleton_of_top_le_bot this.le)
    have (j : ι) : Subsingleton (A ⧸ span {π} ^ μ j) := by
      rw [h1, Ideal.top_pow]; exact Submodule.Quotient.subsingleton_iff.mpr rfl
    exact ⟨.ofSubsingleton _ _⟩
  choose e he hgen using F.step hF hπ
  let e' (j : ι) : M := if h : μ j ≠ 0 then e (μ j - 1) ⟨j, by omega⟩ else 0
  have he'0 (j) : π ^ μ j • e' j = 0 := by
    by_cases h : μ j = 0
    · simp [e', h]
    · have := he (μ j - 1) ⟨j, by omega⟩
      simp only [e', dite_eq_left h]
      convert this using 2
      congr 1
      omega
  have he' (i) (j : {j // μ j = i + 1}) : e' j = e i j := by
    obtain ⟨j, hj⟩ := j
    obtain rfl : i = μ j - 1 := by omega
    simp only [e']
    rw [dite_eq_left (by omega)]
  have hG (i m) (hm : π ^ (i + 1) • m = 0) :
      ∃ a : ι → A, π ^ i • (m - ∑ j, a j • e' j) ∈ F.N (i + 1) := by
    obtain ⟨a, ha⟩ := hgen i m hm
    refine ⟨fun j ↦ if h : μ j = i + 1 then a ⟨j, h⟩ else 0, ?_⟩
    convert ha using 3
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ μ j = i + 1),
      Fintype.sum_eq_zero (fun j : {j // ¬ μ j = i + 1} ↦ _) fun j ↦ by simp [j.property], add_zero]
    exact Fintype.sum_congr _ _ fun j ↦ by simp [j.property, he']
  have hg (m) : ∃ a : ι → A, m = ∑ j, a j • e' j := by simpa using F.gen hF hG 0 m
  let f : (∀ j, A ⧸ span {π} ^ μ j) →ₗ[A] M := LinearMap.lsum A _ A fun j ↦
    Submodule.liftQ _ (LinearMap.toSpanSingleton A M (e' j)) fun a ha ↦ by
      rw [span_singleton_pow, mem_span_singleton'] at ha
      obtain ⟨b, rfl⟩ := ha
      simp [mul_smul, he'0]
  have hf (a : ι → A) : f (fun j ↦ Ideal.Quotient.mk _ (a j)) = ∑ j, a j • e' j := by
    simp only [f, LinearMap.lsum_apply, LinearMap.sum_apply]
    exact sum_congr rfl fun j _ ↦ rfl
  refine ⟨(LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_,
    fun m ↦ ?_⟩).symm⟩
  · choose a ha using fun j ↦ Ideal.Quotient.mk_surjective (x j)
    obtain rfl : (fun j ↦ Ideal.Quotient.mk _ (a j)) = x := funext ha
    rw [hf] at hx
    exact funext fun j ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (F.indep hF hg he'0 hx j)
  · obtain ⟨a, rfl⟩ := hg m
    exact ⟨_, hf a⟩

end Ideal.DemazureFiltration
#print axioms Ideal.DemazureFiltration.nonempty_linearEquiv_of_forall_N_eq
