module

public import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic
public import TauCeti.RingTheory.Filtration.DeterminantLine.Quotient
import TauCeti.LinearAlgebra.LinearIndependent.Sigma
import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.ShortExact
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.TensorProduct.Quotient

public section

open Module TauCeti TensorProduct

namespace Ideal

section Kernel

variable {A : Type*} [CommRing A] (I : Ideal A) {M : Type*} [AddCommGroup M] [Module A M]

theorem adicGradedMap_surjective {M' : Type*} [AddCommGroup M'] [Module A M'] {f : M →ₗ[A] M'}
    (hf : Function.Surjective f) : Function.Surjective (I.adicGradedMap f) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_adicSymbol_eq_top, Submodule.span_le,
    Set.iUnion_subset_iff]
  rintro m _ ⟨⟨y, hy⟩, rfl⟩
  have hm : (I.stableFiltration (⊤ : Submodule A M')).N m =
      ((I.stableFiltration (⊤ : Submodule A M)).N m).map f := by
    simp [Submodule.map_smul'', LinearMap.range_eq_top.2 hf]
  obtain ⟨x, hx, rfl⟩ := hm.le hy
  exact ⟨I.adicSymbol m ⟨x, hx⟩, I.adicGradedMap_adicSymbol f m ⟨x, hx⟩⟩

private theorem exists_eq_sum_adicSymbol (v : I.AdicGraded M) :
    ∃ (s : Finset ℕ) (x : ∀ m, (I.stableFiltration (⊤ : Submodule A M)).N m),
      v = ∑ m ∈ s, I.adicSymbol m (x m) := by
  classical
  obtain ⟨w, rfl⟩ := TensorProduct.exists_one_tmul_eq
    (M := (I.stableFiltration (⊤ : Submodule A M)).AssociatedGraded) I v
  choose x hx using fun m ↦ Submodule.Quotient.mk_surjective _ (w m)
  refine ⟨w.support, x, ?_⟩
  simp only [adicSymbol_apply, Filtration.AssociatedGraded.mk_apply, hx, ← tmul_sum]
  rw [DirectSum.sum_support_of]

@[simp]
theorem ker_adicGradedMap_mkQ (P : Submodule A M) :
    (I.adicGradedMap P.mkQ).ker = I.adicSymbolSpan P := by
  refine le_antisymm (fun v hv ↦ ?_) (adicSymbolSpan_le_iff.2 fun m x hx ↦ ?_)
  · obtain ⟨s, x, rfl⟩ := I.exists_eq_sum_adicSymbol v
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have h : I.adicComponent (M ⧸ P) m
        (I.adicGradedMap P.mkQ (∑ n ∈ s, I.adicSymbol n (x n))) = 0 := by
      rw [LinearMap.mem_ker.1 hv, map_zero]
    rw [map_sum, map_sum, Finset.sum_eq_single_of_mem m hm fun n _ hn ↦ by
        rw [adicGradedMap_adicSymbol, adicComponent_adicSymbol_of_ne I hn],
      adicGradedMap_adicSymbol, adicComponent_adicSymbol_self,
      Submodule.one_tmul_subquotient_mk_eq_zero_iff (Filtration.smul_le _ m)] at h
    have hm : (I.stableFiltration (⊤ : Submodule A (M ⧸ P))).N (m + 1) =
        ((I.stableFiltration (⊤ : Submodule A M)).N (m + 1)).map P.mkQ := by
      simp [Submodule.map_smul'']
    obtain ⟨y, hy, hxy⟩ := hm.le h
    -- So `x m` lies in `P` modulo `I ^ (m + 1) M`.
    have hy' : I.adicSymbol m ⟨y, Filtration.mono _ m hy⟩ = 0 := (I.adicSymbol_eq_zero_iff _).2 hy
    rw [← sub_zero (I.adicSymbol m (x m)), ← hy', ← map_sub]
    exact adicSymbol_mem_adicSymbolSpan ((Submodule.Quotient.eq P).1 hxy.symm)
  · rw [LinearMap.mem_ker, adicGradedMap_adicSymbol, adicSymbol_eq_zero_iff]
    simp [(Submodule.Quotient.mk_eq_zero P).2 hx]

end Kernel

namespace Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} [I.IsMaximal] {M : Type*} [AddCommGroup M]
  [Module A M] {F G : I.Filtration M} [F.HasFiniteProjectiveGradedPieces]
  [G.HasFiniteProjectiveGradedPieces] {P : Submodule A M} {h k : ℕ}

namespace AdaptedFamily

@[simps]
private noncomputable def quotient (Y : F.AdaptedFamily (h + 1)) (hF : F.N h = P)
    (hF' : F.N (h + 1) = ⊥) : (F.quotient P).AdaptedFamily h where
  rank a := Y.rank a.castSucc
  elt a j := ⟨P.mkQ (Y.elt a.castSucc j), Submodule.mem_map_of_mem (Y.elt a.castSucc j).property⟩
  deg a := Y.deg a.castSucc
  finrank_eq a := (F.reducedSubquotientQuotientEquiv a
    (hF.ge.trans (F.antitone a.isLt))).finrank_eq.symm.trans (Y.finrank_eq a.castSucc)
  mem_adic a j := I.map_mem_stableFiltration_top_N P.mkQ (Y.mem_adic a.castSucc j)
  linearIndependent_symbol := by
    have hli := Y.linearIndependent_symbol.comp
      (fun q : Σ a : Fin h, Fin (Y.rank a.castSucc) ↦ ⟨q.1.castSucc, q.2⟩) (by
        rintro ⟨a, i⟩ ⟨b, j⟩ hab
        simp only [Sigma.mk.injEq, Fin.castSucc_inj] at hab
        obtain ⟨rfl, hab⟩ := hab
        rw [eq_of_heq hab])
    have hdisj := (Y.linearIndependent_symbol.disjoint_span_image
      (s := {q | (q.1 : ℕ) < h}) (t := {q | h ≤ q.1})
      (Set.disjoint_left.2 fun _ h₁ h₂ ↦ (Set.mem_ofPred.1 h₁).not_ge h₂))
    have := hli.map (f := I.adicGradedMap P.mkQ) (hdisj.mono ?_ ?_)
    · simpa only [Function.comp_def, adicGradedMap_adicSymbol] using this
    · refine Submodule.span_mono ?_
      rintro _ ⟨q, rfl⟩
      exact ⟨_, q.1.isLt, rfl⟩
    · rw [ker_adicGradedMap_mkQ, ← hF]
      exact Y.adicSymbolSpan_le hF' h.le_succ

private theorem exists_wedge_last_eq_and_symbol_last_eq (Y : F.AdaptedFamily (h + 1))
    (hG₀ : G.N 0 = ⊤) (hi : (F.N h).map (LinearEquiv.refl A M).toLinearMap = G.N k)
    (hj : (F.N (h + 1)).map (LinearEquiv.refl A M).toLinearMap = G.N (k + 1))
    (hG' : G.N (k + 1) = ⊥) :
    ∃ Z : G.AdaptedFamily (k + 1),
      Z.wedge (Fin.last k) =
        (reducedSubquotientCongr F G (.refl A M) hi hj).projectiveDeterminantCongr
          (Y.wedge (Fin.last h)) ∧
      ExteriorAlgebra.ιMulti (A ⧸ I) _ (Z.symbol (Fin.last k)) =
        ExteriorAlgebra.ιMulti (A ⧸ I) _ (Y.symbol (Fin.last h)) := by
  have hF' : F.N (h + 1) = ⊥ := by simpa [hG'] using hj
  have hN : F.N h = G.N k := by simpa using hi
  obtain ⟨Z⟩ := nonempty_adaptedFamily (h := k + 1) hG₀
  have H (a : Fin (k + 1)) : ∃ (r : ℕ) (y : Fin r → G.N a) (d : Fin r → ℕ)
      (hy : ∀ j, (y j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (d j)),
      finrank (A ⧸ I) (G.ReducedSubquotient a (a + 1)) = r ∧
      LinearIndependent (A ⧸ I) (fun j ↦
        (I.adicSymbolSpan (G.N (a + 1))).mkQ (I.adicSymbol (d j) ⟨(y j : M), hy j⟩)) ∧
      ∀ ha : (a : ℕ) = k,
        ExteriorAlgebra.ιMulti (A ⧸ I) r (fun j ↦ 1 ⊗ₜ Submodule.Quotient.mk (y j)) =
          ExteriorAlgebra.map (reducedSubquotientCongr F G (k := a) (l := a + 1) (.refl A M)
            (ha ▸ hi) (ha ▸ hj)).toLinearMap (Y.wedge (Fin.last h)) ∧
        ExteriorAlgebra.ιMulti (A ⧸ I) r (fun j ↦ I.adicSymbol (d j) ⟨(y j : M), hy j⟩) =
          ExteriorAlgebra.ιMulti (A ⧸ I) _ (Y.symbol (Fin.last h)) := by
    induction a using Fin.lastCases with
    | cast a =>
      exact ⟨_, _, _, _, Z.finrank_eq _, Z.linearIndependent_mkQ_symbol hG' _,
        fun ha ↦ (a.isLt.ne ha).elim⟩
    | last =>
      refine ⟨Y.rank (Fin.last h), fun j ↦ ⟨Y.elt (Fin.last h) j, hN.le (Y.elt _ j).property⟩,
        Y.deg (Fin.last h), Y.mem_adic (Fin.last h), ?_, ?_, fun _ ↦ ⟨?_, rfl⟩⟩
      · exact (reducedSubquotientCongr F G (.refl A M) hi hj).finrank_eq.symm.trans
          (Y.finrank_eq (Fin.last h))
      · exact (Y.linearIndependent_symbol.comp _ sigma_mk_injective).map' _
          (by simp [Submodule.ker_mkQ, hG'])
      · rw [coe_wedge, ExteriorAlgebra.map_apply_ιMulti]
        exact congrArg _ (funext fun j ↦ (reducedSubquotientCongr_tmul _ hi hj 1 _).symm)
  choose r y d hy hr hli hlast using H
  exact ⟨{
    rank := r
    elt := y
    deg := d
    finrank_eq := hr
    mem_adic := hy
    linearIndependent_symbol :=
      linearIndependent_sigma_of_mkQ (T := fun a : Fin (k + 1) ↦ I.adicSymbolSpan (G.N (a + 1)))
        (v := fun (a : Fin (k + 1)) j ↦ I.adicSymbol (d a j) ⟨(y a j : M), hy a j⟩)
        (fun a b hab j ↦ adicSymbol_mem_adicSymbolSpan (G.antitone hab (y b j).property))
        fun a ↦ hli a }, Subtype.ext (by simpa using (hlast (Fin.last k) rfl).1), (hlast (Fin.last k) rfl).2⟩

private noncomputable def initSymbolProd (Y : F.AdaptedFamily (h + 1)) :
    ExteriorAlgebra (A ⧸ I) (I.AdicGraded M) :=
  (List.ofFn fun a : Fin h ↦ ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a.rev.castSucc)
    (Y.symbol a.rev.castSucc)).prod

private theorem symbolProd_eq_mul (Y : F.AdaptedFamily (h + 1)) :
    Y.symbolProd = ExteriorAlgebra.ιMulti (A ⧸ I) _ (Y.symbol (Fin.last h)) * Y.initSymbolProd := by
  have H (B : Fin (h + 1) → ExteriorAlgebra (A ⧸ I) (I.AdicGraded M)) :
      (List.ofFn fun a ↦ B a.rev).prod =
        B (Fin.last h) * (List.ofFn fun a : Fin h ↦ B a.rev.castSucc).prod := by
    simp [List.ofFn_succ, Fin.rev_succ]
  exact Y.symbolProd_def.trans (H fun a ↦ ExteriorAlgebra.ιMulti (A ⧸ I) _ (Y.symbol a))

private theorem map_initSymbolProd (Y : F.AdaptedFamily (h + 1)) (hF : F.N h = P)
    (hF' : F.N (h + 1) = ⊥) :
    ExteriorAlgebra.map (I.adicGradedMap P.mkQ) Y.initSymbolProd =
      (Y.quotient hF hF').symbolProd := by
  simp only [initSymbolProd, symbolProd_def, map_list_prod, List.map_ofFn, Function.comp_def,
    ExteriorAlgebra.map_apply_ιMulti, adicGradedMap_adicSymbol]
  rfl

private theorem tprod_wedge_quotient [(F.quotient P).HasFiniteProjectiveGradedPieces]
    (Y : F.AdaptedFamily (h + 1)) (hF : F.N h = P) (hF' : F.N (h + 1) = ⊥) :
    PiTensorProduct.tprod (A ⧸ I) (Y.quotient hF hF').wedge =
      detLineQuotientEquiv hF.ge (PiTensorProduct.tprod (A ⧸ I) fun a : Fin h ↦
        Y.wedge a.castSucc) := by
  rw [detLineQuotientEquiv_tprod]
  refine congrArg _ (funext fun a ↦ Subtype.ext ?_)
  rw [coe_wedge, LinearEquiv.coe_projectiveDeterminantCongr_apply, coe_wedge,
    ExteriorAlgebra.map_apply_ιMulti]
  exact congrArg _ (funext fun j ↦
    (F.reducedSubquotientQuotientEquiv_tmul _ 1 (Y.elt a.castSucc j)).symm)

private theorem ιMulti_symbol_last_mul_eq (Y : F.AdaptedFamily (h + 1)) (hF : F.N h = P)
    (hF' : F.N (h + 1) = ⊥) {z z' : ExteriorAlgebra (A ⧸ I) (I.AdicGraded M)}
    (hz : ExteriorAlgebra.map (I.adicGradedMap P.mkQ) z =
      ExteriorAlgebra.map (I.adicGradedMap P.mkQ) z') :
    ExteriorAlgebra.ιMulti (A ⧸ I) _ (Y.symbol (Fin.last h)) * z =
      ExteriorAlgebra.ιMulti (A ⧸ I) _ (Y.symbol (Fin.last h)) * z' := by
  classical
  let v := Y.symbol (Fin.last h)
  let e : Fin (Y.rank (Fin.last h)) → Fin (Y.rank (Fin.last h)) → A ⧸ I :=
    Pi.basisFun (A ⧸ I) _
  have he : ExteriorAlgebra.map (Fintype.linearCombination (A ⧸ I) v)
      (ExteriorAlgebra.ιMulti (A ⧸ I) _ e) = ExteriorAlgebra.ιMulti (A ⧸ I) _ v := by
    rw [ExteriorAlgebra.map_apply_ιMulti]
    exact congrArg _ (funext fun j ↦ by simp [e])
  have hexact : Function.Exact (Fintype.linearCombination (A ⧸ I) v) (I.adicGradedMap P.mkQ) := by
    rw [LinearMap.exact_iff, ker_adicGradedMap_mkQ, Fintype.range_linearCombination, ← hF]
    refine le_antisymm ((Y.adicSymbolSpan_le hF' h.le_succ).trans (Submodule.span_mono ?_))
      (Submodule.span_le.2 (Set.range_subset_iff.2 (Y.symbol_mem_adicSymbolSpan (Fin.last h))))
    rintro _ ⟨⟨a, j⟩, ha, rfl⟩
    obtain rfl : a = Fin.last h := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.1 a.isLt) ha)
    exact ⟨j, rfl⟩
  rw [← he]
  refine exteriorAlgebra_map_mul_eq_of_mem_projectiveDeterminant hexact
    (I.adicGradedMap_surjective P.mkQ_surjective) ?_ hz
  rw [projectiveDeterminant_constantRank (r := Y.rank (Fin.last h)) fun p ↦ by simp]
  exact ExteriorAlgebra.ιMulti_range _ _ ⟨_, rfl⟩

private theorem coe_detLineAdicEquiv_detLineSuccEquiv_tmul_wedge
    [(F.quotient P).HasFiniteProjectiveGradedPieces] (Y : F.AdaptedFamily (h + 1))
    (hF₀ : F.N 0 = ⊤) (hF : F.N h = P) (hF' : F.N (h + 1) = ⊥) (x : F.detLine h)
    {z : ExteriorAlgebra (A ⧸ I) (I.AdicGraded M)}
    (hz : ExteriorAlgebra.map (I.adicGradedMap P.mkQ) z =
      (F.quotient P).detLineAdicEquiv (h := h) (by simp [hF₀]) (by simp [hF])
        (detLineQuotientEquiv hF.ge x)) :
    (F.detLineAdicEquiv hF₀ hF' (F.detLineSuccEquiv h (x ⊗ₜ Y.wedge (Fin.last h))) :
        ExteriorAlgebra (A ⧸ I) (I.AdicGraded M)) =
      ExteriorAlgebra.ιMulti (A ⧸ I) _ (Y.symbol (Fin.last h)) * z := by
  let := Ideal.Quotient.field I
  have hsucc : F.detLineSuccEquiv h (PiTensorProduct.tprod (A ⧸ I)
      (fun a : Fin h ↦ Y.wedge a.castSucc) ⊗ₜ Y.wedge (Fin.last h)) =
        PiTensorProduct.tprod (A ⧸ I) Y.wedge :=
    ((LinearEquiv.symm_apply_eq _).1 (F.detLineSuccEquiv_symm_tprod h Y.wedge)).symm
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one
    (Invertible.finrank_eq_one (A ⧸ I) (F.detLine h))
    (PiTensorProduct.tprod_ne_zero (R := A ⧸ I) fun a : Fin h ↦ Y.wedge_ne_zero hF' a.castSucc) x
  rw [← smul_tmul', map_smul, map_smul, hsucc, Submodule.coe_smul, coe_detLineAdicEquiv_tprod_wedge,
    symbolProd_eq_mul, ← mul_smul_comm]
  refine Y.ιMulti_symbol_last_mul_eq hF hF' ?_
  rw [hz, map_smul, map_smul, map_smul, Submodule.coe_smul, Y.map_initSymbolProd hF hF',
    ← Y.tprod_wedge_quotient hF hF', coe_detLineAdicEquiv_tprod_wedge]

end AdaptedFamily

theorem detLineAdicEquiv_detLineSuccEquiv_eq [(F.quotient P).HasFiniteProjectiveGradedPieces]
    [(G.quotient P).HasFiniteProjectiveGradedPieces] (hF₀ : F.N 0 = ⊤) (hG₀ : G.N 0 = ⊤)
    (hF : F.N h = P) (hG : G.N k = P) (hF' : F.N (h + 1) = ⊥) (hG' : G.N (k + 1) = ⊥)
    {x : F.detLine h} {y : G.detLine k}
    (hxy : (F.quotient P).detLineAdicEquiv (h := h) (by simp [hF₀]) (by simp [hF])
        (detLineQuotientEquiv hF.ge x) =
      (G.quotient P).detLineAdicEquiv (h := k) (by simp [hG₀]) (by simp [hG])
        (detLineQuotientEquiv hG.ge y)) (u : F.detSubquotient (F.smul_le h)) :
    F.detLineAdicEquiv hF₀ hF' (F.detLineSuccEquiv h (x ⊗ₜ u)) =
      G.detLineAdicEquiv hG₀ hG' (G.detLineSuccEquiv k (y ⊗ₜ
        (reducedSubquotientCongr F G (.refl A M) (by simp [hF, hG])
          (by simp [hF', hG'])).projectiveDeterminantCongr u)) := by
  let := Ideal.Quotient.field I
  obtain ⟨Y⟩ := nonempty_adaptedFamily (h := h + 1) hF₀
  obtain ⟨Z, hZ, hZσ⟩ := Y.exists_wedge_last_eq_and_symbol_last_eq (G := G) (k := k) hG₀
    (by simp [hF, hG]) (by simp [hF', hG']) hG'
  obtain ⟨z, hz⟩ := ExteriorAlgebra.map_surjective_iff.2
    (I.adicGradedMap_surjective P.mkQ_surjective) ((F.quotient P).detLineAdicEquiv (h := h)
      (by simp [hF₀]) (by simp [hF]) (detLineQuotientEquiv hF.ge x))
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one
    (Invertible.finrank_eq_one (A ⧸ I) (projectiveDeterminant (A ⧸ I)
      (F.ReducedSubquotient h (h + 1)))) (Y.wedge_ne_zero hF' (Fin.last h)) u
  simp only [map_smul, tmul_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [Y.coe_detLineAdicEquiv_detLineSuccEquiv_tmul_wedge hF₀ hF hF' x hz, ← hZσ,
    ← Z.coe_detLineAdicEquiv_detLineSuccEquiv_tmul_wedge hG₀ hG hG' y (by rw [hz, hxy]), hZ]

end Filtration

end Ideal
