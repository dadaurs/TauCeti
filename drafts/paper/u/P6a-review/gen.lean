module
public import TauCeti.AlgebraicGeometry.LineBundle.Perfection.AugmentedBaseLocus
import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Picard
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Sections
import TauCeti.AlgebraicGeometry.Noetherian
public section
open CategoryTheory AlgebraicGeometry
universe u
namespace TauCeti.AlgebraicGeometry.LineBundleClass
open Scheme.Modules
variable {X : Scheme.{u}}

theorem augmentedBaseLocus_pow (l : LineBundleClass X) {n : ℕ} (hn : 0 < n) :
    (l ^ n).augmentedBaseLocus = l.augmentedBaseLocus := by
  refine compl_injective (Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩) <;>
    obtain ⟨N, hN, M, hM, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp hx
  · exact notMem_augmentedBaseLocus_iff.mpr ⟨n * N, Nat.mul_pos hn hN, M, by rwa [pow_mul], s, hs⟩
  · obtain ⟨t, ht⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow
      (L := M.objTensorPow n) hn (mk_objTensorPow M n) s
    refine notMem_augmentedBaseLocus_iff.mpr ⟨N, hN, M.objTensorPow n, ?_, t, ht.ge hs⟩
    rw [mk_objTensorPow, pow_right_comm, ← inv_pow, ← mul_pow]
    exact hM.pow hn

/-- core of both private extension lemmas -/
theorem exists_pullbackSections_eq_of_isPerfect {p : ℕ} [Fact p.Prime] {Y Z : Scheme.{u}}
    [Scheme.IsPerfect Y p] [Scheme.IsPerfect Z p] {g : Y ⟶ Z} {M : InvertibleSheaf Z}
    {n : ℕ} {s : Γ((Scheme.Modules.pullback g).obj M.obj, ⊤)}
    {t : Γ(TauCeti.tensorPow M.obj (p ^ n), ⊤)}
    (h : ((Scheme.Modules.pullback g).mapTensorPowIso M.obj (p ^ n)).hom.app ⊤
      (g.pullbackSections _ ⊤ t) = tensorPowSection s (p ^ n)) :
    ∃ r, g.pullbackSections M.obj ⊤ r = s := by
  obtain ⟨r, rfl⟩ := (bijective_tensorPowSection_of_isPerfect M.obj (p := p) n ⊤).surjective t
  have h' := g.mapTensorPowIso_hom_app_pullbackSectionsLE M.obj _ le_rfl r (p ^ n)
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at h'
  exact ⟨r, (bijective_tensorPowSection_of_isPerfect _ (p := p) n ⊤).injective (h'.symm.trans h)⟩

theorem surj2 {p : ℕ} [Fact p.Prime] {Y Z : Scheme.{u}}
    [Scheme.IsPerfect Y p] [Scheme.IsPerfect Z p] {g : Y ⟶ Z} (M : InvertibleSheaf Z)
    {K : Z.Modules} {n : ℕ} (e : K ≅ TauCeti.tensorPow M.obj (p ^ n))
    (h : Function.Surjective (g.pullbackSections K ⊤)) :
    Function.Surjective (g.pullbackSections M.obj ⊤) := by
  intro s
  let φ := (Scheme.Modules.pullback g).mapIso e ≪≫
    (Scheme.Modules.pullback g).mapTensorPowIso M.obj (p ^ n)
  obtain ⟨r, hr⟩ := h (φ.inv.app ⊤ (tensorPowSection s (p ^ n)))
  refine exists_pullbackSections_eq_of_isPerfect (n := n) (t := e.hom.app ⊤ r) ?_
  refine (congrArg _ (g.pullbackSections_naturality _ ⊤ e.hom r).symm).trans ?_
  exact (congrArg (φ.hom.app ⊤) hr).trans (Iso.modules_inv_hom_id_app_apply φ ⊤ _)

theorem surj1 {B : Scheme.{u}} {p : ℕ} [Fact p.Prime] [CompactSpace B]
    [QuasiSeparatedSpace B] {hX : (p : Γ(X, ⊤)) = 0} {hB : (p : Γ(B, ⊤)) = 0} {i : B ⟶ X}
    {a : LineBundleClass X} (hi : i.ExtendsSectionsUpToPowers p a) {m : ℕ} (hm : 0 < m)
    {N : InvertibleSheaf X} (hN : mk N = a ^ m) :
    Function.Surjective ((i.perfection p hB hX).pullbackSections
      ((Scheme.Modules.pullback (X.fromPerfection p hX)).obj N.obj) ⊤) := by
  intro s
  let g := i.perfection p hB hX
  let π := X.fromPerfection p hX
  have hg : (g ≫ π).ExtendsSectionsUpToPowers p a := by
    rw [Scheme.Hom.perfection_fromPerfection]
    exact (extendsSectionsUpToPowers_fromPerfection _).comp hi
  let c := (pullbackComp g π).app N.obj
  obtain ⟨e, t, ht⟩ := Scheme.Hom.extendsSectionsUpToPowers_iff.mp hg m hm N hN (c.hom.app ⊤ s)
  refine exists_pullbackSections_eq_of_isPerfect (M := (InvertibleSheaf.pullback π).obj N) (n := e)
    (t := ((Scheme.Modules.pullback π).mapTensorPowIso N.obj (p ^ e)).hom.app ⊤
      (π.pullbackSections _ ⊤ t)) ?_
  have hc : Function.Injective ((TauCeti.tensorPowMap c.hom (p ^ e)).app ⊤) := by
    have : IsIso (TauCeti.tensorPowMap c.hom (p ^ e)) :=
      by rw [← TauCeti.tensorPowMapIso_hom]; infer_instance
    exact (ConcreteCategory.bijective_of_isIso _).injective
  refine hc ?_
  have h₁ : ((pullbackComp g π).hom.app _).app ⊤ (g.pullbackSections _ ⊤
      (π.pullbackSections _ ⊤ t)) = (g ≫ π).pullbackSections _ ⊤ t :=
    (congrArg _ (Scheme.Hom.pullbackSections_comp π _ ⊤ g t).symm).trans
      (Iso.modules_inv_hom_id_app_apply ((pullbackComp g π).app _) _ _)
  refine Eq.trans ?_ (((congrArg _ h₁).trans ht).trans
    (tensorPowMap_app_tensorPowSection _ _ _).symm)
  refine Eq.trans ?_ (Scheme.Hom.mapTensorPowIso_hom_app_pullbackComp_hom_app g π N.obj _ _).symm
  exact congrArg _ (congrArg _ (g.pullbackSections_naturality _ ⊤ _ _).symm)

example {B : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f] {i : B ⟶ X}
  [IsClosedImmersion i] : CompactSpace B ∧ QuasiSeparatedSpace B ∧ CompactSpace X ∧ QuasiSeparatedSpace X := by
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have : IsNoetherian B := isNoetherian_of_finiteType i
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

variable {p : ℕ} [Fact p.Prime] {hX : (p : Γ(X, ⊤)) = 0}
theorem abl {a : LineBundleClass X} :
    (pullback (X.fromPerfection p hX) a).augmentedBaseLocus =
      X.fromPerfection p hX ⁻¹' a.augmentedBaseLocus := by
  refine (augmentedBaseLocus_pullback_subset _ a).antisymm ?_
  rw [← Set.compl_subset_compl]
  intro x hx
  obtain ⟨N, hN, M, hM, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp hx
  have hp (k : ℕ) : 0 < p ^ k := Nat.pow_pos (Fact.out : p.Prime).pos
  have := hM.compactSpace
  have := hM.quasiSeparatedSpace
  let e := (IsUniversalHomeomorphism.isHomeomorph (X.fromPerfection p hX)).homeomorph
  have : CompactSpace X := e.compactSpace
  have : QuasiSeparatedSpace X := (quasiSeparatedSpace_congr e).mp inferInstance
  obtain ⟨m, b, hb⟩ := exists_pullback_fromPerfection_eq_pow (mk M)
  obtain ⟨M₀, rfl⟩ := mk_surjective b
  rw [pullback_mk] at hb
  obtain ⟨s₀, hs₀⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow (hp m) hb s
  obtain ⟨k, t, ht⟩ := Scheme.Hom.extendsSectionsUpToPowers_iff.mp
    (extendsSectionsUpToPowers_fromPerfection (hX := hX) (mk M₀)) 1 one_pos M₀ (pow_one _).symm s₀
  have ht' := Scheme.Hom.preimage_nonvanishingLocus_eq_of_mapTensorPowIso_hom_app_eq (g := X.fromPerfection p hX) (M := M₀.obj) (U := ⊤) (hp k) ht
  refine (notMem_augmentedBaseLocus_iff (l := a)).mpr ⟨N * (p ^ m * p ^ k),
    Nat.mul_pos hN (Nat.mul_pos (hp m) (hp k)), M₀.objTensorPow (p ^ k), ?_, t,
    (ht'.trans hs₀).ge hs⟩
  rw [← isAmple_pullback_fromPerfection_iff (hX := hX), pullback_mul, pullback_pow, pullback_inv,
    mk_objTensorPow, pullback_pow, pullback_mk, hb, ← pow_mul, pow_mul, ← inv_pow, ← mul_pow]
  exact hM.pow (Nat.mul_pos (hp m) (hp k))

theorem abl' {l : LineBundleClass (X.perfection p hX)} {a : LineBundleClass X} {n : ℕ}
    (h : pullback (X.fromPerfection p hX) a = l ^ p ^ n) :
    l.augmentedBaseLocus = X.fromPerfection p hX ⁻¹' a.augmentedBaseLocus := by
  rw [← abl, h, augmentedBaseLocus_pow _ (Nat.pow_pos (Fact.out : p.Prime).pos)]

/-- in-file fix of the second half -/
theorem half2 {l : LineBundleClass (X.perfection p hX)} {a : LineBundleClass X} {n : ℕ}
    (h : pullback (X.fromPerfection p hX) a = l ^ p ^ n) :
    l.augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' a.augmentedBaseLocus := by
  refine Set.compl_subset_compl.mp fun x hx ↦ ?_
  obtain ⟨N, hN, M, hM, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp
    fun h' ↦ hx (augmentedBaseLocus_pullback_subset (X.fromPerfection p hX) a h')
  exact notMem_augmentedBaseLocus_iff.mpr ⟨p ^ n * N,
    Nat.mul_pos (Nat.pow_pos (Fact.out : p.Prime).pos) hN, M, by rwa [pow_mul, ← h], s, hs⟩
