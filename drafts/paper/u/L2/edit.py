import re
R='/home/user/TauCeti/TauCeti/'
L='/tmp/claude-0/s/646376591868/scratchpad/paper/u/L2/'
def sub(s,a,b):
    assert s.count(a)==1,(s.count(a),a); return s.replace(a,b)
# PointModule/Quotient
f=R+'RingTheory/Perfect/PointModule/Quotient.lean'; s=open(f).read()
s=sub(s,'import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact\n','import Mathlib.RingTheory.Flat.LocallyFree\nimport TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange\nimport TauCeti.RingTheory.TensorProduct.IsBaseChange\n')
i=s.index('# Quotients of modules'); j=s.index('## Main definitions')
s=s[:i]+'''# Quotients of modules on functors of perfect rings

Let `φ : M ⟶ Q` be a morphism of modules on a functor `F` of perfect rings
(`TauCeti.PointModule F`) which is surjective on values, so that `Q` is the quotient of `M` by the
kernels `N_x` of `M_x → Q_x`. If `M` is Cartesian and every `N_x` is a point of the Grassmannian of
quotients of rank `r` of `M_x`, that is, `Q_x` is finite projective of rank `r`, then `Q` is a
vector bundle of rank `r`. Nothing has to be assumed on the transition maps of `Q`: the map
`B ⊗[A] Q_x → Q_y` given by a transition map `Q_x → Q_y` is surjective, since this holds for `M`,
and a surjection between finite projective modules of the same rank is bijective.

'''+s[j:]
i=s.index('* `TauCeti.PointModule.IsCartesian.of_surjective`'); j=s.index('-/\n\npublic section')
s=s[:i]+'''* `TauCeti.PointModule.IsCartesian.isVectorBundle_of_surjective`: quotients which are vector
  bundles.
'''+s[j:]
i=s.index('namespace IsCartesian'); 
h=open(L+'review/hker2.lean').read()
h=h[h.index('theorem IsCartesian'):h.index('\n#print')].replace("surjective'","surjective")
h=sub(h,'  refine .of_span_range_eq_top_of','''  -- The image of `Q_x` spans `Q_y`, since the image of `M_x` spans `M_y`; now compare ranks.
  refine .of_span_range_eq_top_of''')
s=s[:i]+'''/-- **Quotients which are vector bundles.** Let `φ : M ⟶ Q` be surjective on values, with `M`
Cartesian. If the kernel at each `x` is a point of the Grassmannian of quotients of rank `r` of
`M_x`, then `Q` is a vector bundle of rank `r`. -/
'''+h+'\nend TauCeti.PointModule\n'
open(f,'w').write(s)
# Graded
f=R+'AlgebraicGeometry/AffineGrassmannian/Witt/Resolution/Graded.lean'; s=open(f).read()
i=s.index('/-- For the base change `c\'` of a chain'); j=s.index('/-- The submodule `c ↦ c (i + 1) ⧸ p (c i)` of `c')
s=s[:i]+'''/-- The submodules given by the lattices `c (i + 1)` are stable under the transition maps. -/
private theorem restrict_mem_stepSubmodule (i : ℕ) (f : A ⟶ B)
    {c : (demazureResolution p n μ).obj A} {c' : (demazureResolution p n μ).obj B}
    (h : (demazureResolution p n μ).map f c = c')
    (a : ((PointModule.pullback (demazureResolutionStep.{u} μ i)).obj
      (latticeReduction p n)).value c) (ha : a ∈ (stepSubmodule i c).toSubmodule) :
    ((PointModule.pullback (demazureResolutionStep.{u} μ i)).obj
      (latticeReduction p n)).restrict f h a ∈ (stepSubmodule i c').toSubmodule := by
  have hspan := toSubmodule_modificationEquiv_eq_span f
    (by rw [← h, NatTrans.naturality_apply]) (stepModification i c) (stepModification i c')
    (by subst h; rfl)
  rw [PointModule.restrict_pullback]
  exact Submodule.span_le.mp hspan.ge ⟨a, ha, rfl⟩

'''+s[j:]
s=sub(s,'''    (x : (c.val i).toSubmodule)
    (hx : (x : Fin n → Localization.Away (p : 𝕎 A.obj)) ∈
      (show WittLattice n A from (demazureResolutionStep μ i).app A c)) :
    PointModule.appAt (demazureGradedMk p μ i) c (latticeReductionMk _ ⟨x, hx⟩) =
      demazureGradedLatticeMk i c x :=
''','''    (x : (show WittLattice n A from (demazureResolutionStep μ i).app A c).toSubmodule) :
    PointModule.appAt (demazureGradedMk p μ i) c (latticeReductionMk _ x) =
      demazureGradedLatticeMk i c ⟨x, demazureResolutionStep_app_apply μ i c ▸ x.property⟩ :=
''')
s=sub(s,'''  rw [← appAt_demazureGradedMk_latticeReductionMk i c x hx]
''','''  have h₀ := appAt_demazureGradedMk_latticeReductionMk i c ⟨x, hx⟩
  rw [← h₀]
''')
i=s.index('    (demazureGraded.{u} p μ i).IsVectorBundle #'); j=s.index('/-- The determinant of the')
s=s[:i]+'''    (demazureGraded.{u} p μ i).IsVectorBundle #{j | i < μ j} :=
  (isVectorBundle_latticeReduction.isCartesian.pullback _).isVectorBundle_of_surjective
    (demazureGradedMk p μ i) (fun _ ↦ appAt_demazureGradedMk_surjective i)
    (fun _ c ↦ stepSubmodule i c) fun _ ↦ ker_appAt_demazureGradedMk i

'''+s[j:]
open(f,'w').write(s)
# Presheaf/Quotient
f=R+'Algebra/Category/ModuleCat/Presheaf/Quotient.lean'; s=open(f).read()
s=sub(s,'''projection `N.mkQ : M ⟶ N.quotient`. It is surjective on values, with kernel `N`. In the abelian
category of presheaves of modules this is a cokernel of the inclusion of `N`; here its values are
explicit quotients of modules.
''','''projection `N.mkQ : M ⟶ N.quotient`. It is surjective on values, with kernel `N`. It has the
universal property of a cokernel of the inclusion `N.ι`: a morphism that vanishes on `N` factors
through `N.mkQ`, uniquely because `N.mkQ` is an epimorphism. This is dual to the universal property
of `N.ι` in `TauCeti.Algebra.Category.ModuleCat.Presheaf.Submodule`.
''')
s=sub(s,'''projection `M ⟶ N.quotient`.

''','''projection `M ⟶ N.quotient`.
* `PresheafOfModules.Submodule.desc`: the morphism from `N.quotient` induced by a morphism from `M`
  that vanishes on `N`.

''')
s=sub(s,'''  kernel `N`.
-/''','''  kernel `N`.
* `PresheafOfModules.Submodule.ι_mkQ`, `PresheafOfModules.Submodule.mkQ_desc`: the inclusion of `N`
  followed by the projection is zero, and `N.desc φ hφ` factors `φ` through the projection.
-/''')
s=sub(s,'{M : PresheafOfModules.{v} R}\n','\n  {M P : PresheafOfModules.{v} R}').replace('R}  (N : M.Sub','R} (N : M.Sub').replace('RingCat.{u}} \n','RingCat.{u}}\n')
s=sub(s,'\nend PresheafOfModules.Submodule','''
/-- The projection `M ⟶ N.quotient` is an epimorphism. -/
instance : Epi N.mkQ :=
  epi_of_surjective fun X ↦ N.mkQ_app_surjective X

/-- The inclusion of `N` followed by the projection `M ⟶ N.quotient` is zero. -/
@[reassoc (attr := simp)]
theorem ι_mkQ : N.ι ≫ N.mkQ = 0 := by
  ext X x
  exact N.mkQ_app_eq_zero_iff.mpr x.property

/-- A morphism from `M` that vanishes on `N` factors through the quotient of `M` by `N`. -/
noncomputable def desc (φ : M ⟶ P) (hφ : ∀ X, ∀ x ∈ N.obj X, φ.app X x = 0) :
    N.quotient ⟶ P where
  app X := ModuleCat.ofHom ((N.obj X).liftQ (φ.app X).hom (hφ X))
  naturality {X Y} f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ x
    exact naturality_apply φ f x

/-- `N.desc φ hφ` factors `φ` through the projection `N.mkQ`. -/
@[reassoc (attr := simp)]
theorem mkQ_desc (φ : M ⟶ P) (hφ : ∀ X, ∀ x ∈ N.obj X, φ.app X x = 0) :
    N.mkQ ≫ N.desc φ hφ = φ :=
  (rfl)

/-- On values, `N.desc φ hφ` carries the class of `x` to `φ x`. -/
@[simp]
theorem desc_app_mkQ_app (φ : M ⟶ P) (hφ : ∀ X, ∀ x ∈ N.obj X, φ.app X x = 0) (X : Cᵒᵖ)
    (x : M.obj X) : (N.desc φ hφ).app X (N.mkQ.app X x) = φ.app X x :=
  (rfl)

end PresheafOfModules.Submodule''')
open(f,'w').write(s)
