import sys
f='/home/user/TauCeti/TauCeti/AlgebraicGeometry/LineBundle/Perfection/AugmentedBaseLocus.lean'
s=open(f).read()
a=s.index("  · obtain ⟨N, hN, M, hM, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp hx\n    refine notMem_augmentedBaseLocus_iff.mpr ⟨p ^ n * N")
b=s.index("/-- If the augmented base locus of `l` lies over the image")
s=s[:a]+"""  · obtain ⟨N, hN, M, hM, s, hs⟩ := notMem_augmentedBaseLocus_iff.mp fun h' ↦
      hx (augmentedBaseLocus_pullback_subset (X.fromPerfection p hX) a h')
    exact notMem_augmentedBaseLocus_iff.mpr
      ⟨p ^ n * N, Nat.mul_pos (hp n) hN, M, by rwa [pow_mul, ← h], s, hs⟩

"""+s[b:]
a=s.index("/-- Let `N` be a line bundle on `X`, with pullback")
b=s.index("/-! ### Main results -/")
s=s[:a]+"""/-- Between perfect schemes, extension of sections up to powers of `p` gives extension: if the
`p ^ n`-th power of a section `s` of `g^* M` is the pullback of a section of `M^{⊗ p ^ n}`, then `s`
is the pullback of the `p ^ n`-th root of that section. -/
private theorem exists_pullbackSections_eq_of_isPerfect {Y Z : Scheme.{u}} [Scheme.IsPerfect Y p]
    [Scheme.IsPerfect Z p] {g : Y ⟶ Z} {M : InvertibleSheaf Z} {n : ℕ}
    {s : Γ((Scheme.Modules.pullback g).obj M.obj, ⊤)}
    {t : Γ(TauCeti.tensorPow M.obj (p ^ n), ⊤)}
    (h : ((Scheme.Modules.pullback g).mapTensorPowIso M.obj (p ^ n)).hom.app ⊤
      (g.pullbackSections _ ⊤ t) = tensorPowSection s (p ^ n)) :
    ∃ r, g.pullbackSections M.obj ⊤ r = s := by
  obtain ⟨r, rfl⟩ := (bijective_tensorPowSection_of_isPerfect M.obj (p := p) n ⊤).surjective t
  have h' := g.mapTensorPowIso_hom_app_pullbackSectionsLE M.obj _ le_rfl r (p ^ n)
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at h'
  exact ⟨r, (bijective_tensorPowSection_of_isPerfect _ (p := p) n ⊤).injective (h'.symm.trans h)⟩

/-- Let `N` be a line bundle on `X`, with pullback `π^* N` to the perfection. If sections extend
along `B ⟶ X` up to powers of `p`, then every section of `π^* N` on `B^perf` extends to `X^perf`. -/
private theorem surjective_pullbackSections_perfection_pullback_fromPerfection [CompactSpace B]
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
  -- The `p ^ e`-th power of `s` is the pullback along `g` of the pullback of `t` along `π`.
  refine exists_pullbackSections_eq_of_isPerfect (M := (InvertibleSheaf.pullback π).obj N) (n := e)
    (t := ((Scheme.Modules.pullback π).mapTensorPowIso N.obj (p ^ e)).hom.app ⊤
      (π.pullbackSections _ ⊤ t)) ?_
  -- It suffices to compare the images under `c`, which both come from `t` along `g ≫ π`.
  have hc : Function.Injective ((TauCeti.tensorPowMap c.hom (p ^ e)).app ⊤) := by
    rw [← TauCeti.tensorPowMapIso_hom]
    exact (ConcreteCategory.bijective_of_isIso _).injective
  have h : c.hom.app ⊤ (g.pullbackSections _ ⊤ (π.pullbackSections _ ⊤ t)) =
      (g ≫ π).pullbackSections _ ⊤ t :=
    (congrArg _ (Scheme.Hom.pullbackSections_comp π _ ⊤ g t).symm).trans
      (Iso.modules_inv_hom_id_app_apply c _ _)
  refine hc (Eq.trans ?_ (((congrArg _ h).trans ht).trans
    (tensorPowMap_app_tensorPowSection _ _ _).symm))
  refine Eq.trans ?_ (Scheme.Hom.mapTensorPowIso_hom_app_pullbackComp_hom_app g π N.obj _ _).symm
  exact congrArg _ (congrArg _ (g.pullbackSections_naturality _ ⊤ _ _).symm)

/-- To extend sections of a line bundle `M` from one perfect scheme to another, it suffices to
extend sections of a line bundle isomorphic to `M^{⊗ p ^ n}`. -/
private theorem surjective_pullbackSections_of_iso_tensorPow {Y Z : Scheme.{u}}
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

"""+s[b:]
open(sys.argv[1],'w').write(s)
