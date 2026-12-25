module

public import Mathlib.AlgebraicGeometry.Cover.Directed
public import TauCeti.Algebra.Category.Ring.PerfAlg
public import TauCeti.AlgebraicGeometry.Cover.Open
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Ring
public import TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion
public import TauCeti.AlgebraicGeometry.Modules.Sections.AffineGluing
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.Sites.Big.Pullback
public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import TauCeti.RingTheory.Perfect.PointModule.Hom

public section

universe u

section F0


open CategoryTheory AlgebraicGeometry Opposite


namespace TauCeti

variable {p : ℕ}

/-- The functor of points `A ↦ Hom(Spec A, Y)` of a scheme `Y` on perfect rings in which
`p = 0`. -/
noncomputable abbrev perfectPoints (p : ℕ) (Y : Scheme.{u}) : PerfAlg.{u} p ⥤ Type u :=
  ObjectProperty.ι _ ⋙ Y.ringPoints

/-- The map of functors of points induced by a morphism of schemes `g`: it sends `x` to
`x ≫ g`. -/
noncomputable abbrev perfectPointsMap (p : ℕ) {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    perfectPoints p Y ⟶ perfectPoints p Z :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ (yoneda.map g))

variable [Fact p.Prime]

/-- The spectrum of an object of `TauCeti.PerfAlg p` is a perfect scheme. -/
instance isPerfect_Spec_obj (A : PerfAlg.{u} p) : (Spec A.obj).IsPerfect p :=
  (Scheme.isPerfect_Spec_iff A.obj).mpr ⟨A.natCast_eq_zero, inferInstance⟩

/-- The ring of sections of a perfect scheme over an open, as a perfect ring in which `p = 0`. -/
abbrev perfectSections (p : ℕ) [Fact p.Prime] (Y : Scheme.{u}) [Y.IsPerfect p] (U : Y.Opens) :
    PerfAlg.{u} p :=
  ⟨Γ(Y, U), isPerfectFpAlgebra_iff.mpr ⟨inferInstance,
    Scheme.natCast_app_eq_zero Scheme.IsPerfect.natCast_eq_zero U⟩⟩

variable {Y Z : Scheme.{u}} {A : PerfAlg.{u} p}

/-- A point `Spec A ⟶ Y` of a perfect scheme landing in an affine open `V` factors through the point
`Spec Γ(Y, V) ⟶ Y`, by a map of perfect rings. -/
theorem exists_specMap_comp_fromSpec_eq [Y.IsPerfect p] {V : Y.Opens} (hV : IsAffineOpen V)
    (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ V) :
    ∃ f : perfectSections p Y V ⟶ A, Spec.map f.hom ≫ hV.fromSpec = x := by
  have h : Set.range x ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact hx (Set.mem_univ y)
  refine ⟨ObjectProperty.homMk (Spec.preimage (IsOpenImmersion.lift hV.fromSpec x h)), ?_⟩
  rw [ObjectProperty.homMk_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

/-- For an affine open `W` of the spectrum of a perfect ring `A`, the morphism
`Spec Γ(Spec A, W) ⟶ Spec A` is given by a map of perfect rings. -/
theorem exists_specMap_eq_fromSpec (A : PerfAlg.{u} p) {W : (Spec A.obj).Opens}
    (hW : IsAffineOpen W) :
    ∃ f : A ⟶ perfectSections p (Spec A.obj) W, Spec.map f.hom = hW.fromSpec :=
  ⟨ObjectProperty.homMk (Spec.preimage hW.fromSpec), Spec.map_preimage _⟩

omit [Fact p.Prime] in
/-- A map of functors of points commutes with composition with maps of spectra. -/
theorem specMap_comp_app {B : PerfAlg.{u} p} (η : perfectPoints p Y ⟶ perfectPoints p Z)
    (f : A ⟶ B) (x : Spec A.obj ⟶ Y) :
    Spec.map f.hom ≫ (η.app A x : Spec A.obj ⟶ Z) = η.app B (Spec.map f.hom ≫ x) :=
  (η.naturality_apply f x).symm

/-- A morphism `g : Y ⟶ Z` from a perfect scheme induces the natural transformation `η` of functors
of points if it does so on the points of the affine opens of `Y`. -/
private theorem comp_eq_app_of_fromSpec [Y.IsPerfect p] (η : perfectPoints p Y ⟶ perfectPoints p Z)
    {g : Y ⟶ Z} (hg : ∀ V : Y.affineOpens, V.property.fromSpec ≫ g =
      η.app (perfectSections p Y V) V.property.fromSpec) (x : Spec A.obj ⟶ Y) :
    x ≫ g = η.app A x := by
  -- The affine opens of `Spec A` mapping into an affine open of `Y` cover `Spec A`.
  refine Scheme.hom_ext_of_isOpenCover_fromSpec x.iSup_affineOpens_le_preimage_eq_top fun ⟨W, V, hWV⟩ ↦ ?_
  obtain ⟨f, hf⟩ := exists_specMap_eq_fromSpec A W.property
  obtain ⟨k, hk⟩ := exists_specMap_comp_fromSpec_eq (A := perfectSections p (Spec A.obj) W)
    V.property (W.property.fromSpec ≫ x) (by
      rw [Scheme.Hom.comp_preimage, ← W.property.fromSpec_preimage_self]
      exact W.property.fromSpec.preimage_mono hWV)
  -- Both sides are the image under `η` of the point `Spec Γ(Spec A, W) ⟶ Y`.
  rw [← Category.assoc, ← hk, Category.assoc, hg, specMap_comp_app, hk, ← hf, specMap_comp_app]

/-- **Morphisms from a perfect scheme are the natural transformations of the functors of points on
perfect rings**, for an arbitrary target scheme. -/
theorem bijective_perfectPointsMap [Y.IsPerfect p] :
    Function.Bijective (perfectPointsMap p : (Y ⟶ Z) → _) := by
  refine ⟨fun g h H ↦ Scheme.hom_ext_of_fromSpec fun V ↦
    congr($(H).app (perfectSections p Y V) V.property.fromSpec), fun η ↦ ?_⟩
  -- The morphism on the affine open `V` is the image of the point `Spec Γ(Y, V) ⟶ Y`.
  let a (V : Y.affineOpens) : V.val.toScheme ⟶ Z :=
    V.property.isoSpec.hom ≫ η.app (perfectSections p Y V) V.property.fromSpec
  have ha {V W : Y.affineOpens} (h : V ≤ W) : Y.homOfLE h ≫ a W = a V := by
    obtain ⟨r, hr⟩ := exists_specMap_comp_fromSpec_eq (A := perfectSections p Y V) W.property
      V.property.fromSpec (V.property.fromSpec_preimage_self.ge.trans
        (V.property.fromSpec.preimage_mono h))
    have e : Y.homOfLE h ≫ W.property.isoSpec.hom = V.property.isoSpec.hom ≫ Spec.map r.hom := by
      have : IsOpenImmersion W.property.fromSpec := W.property.isOpenImmersion_fromSpec
      rw [← cancel_mono W.property.fromSpec, Category.assoc, Category.assoc, hr,
        V.property.isoSpec_hom_fromSpec, W.property.isoSpec_hom_fromSpec, Y.homOfLE_ι]
    dsimp only [a]
    rw [reassoc_of% e, specMap_comp_app, hr]
  let g : Y ⟶ Z := Y.directedAffineCover.glueMorphismsOfLocallyDirected a fun h ↦ ha h.le
  have hg (V : Y.affineOpens) : V.val.ι ≫ g = a V :=
    Y.directedAffineCover.map_glueMorphismsOfLocallyDirected _ _ V
  refine ⟨g, ?_⟩
  ext A x
  refine comp_eq_app_of_fromSpec η (fun V ↦ ?_) x
  rw [← V.property.isoSpec_inv_ι, Category.assoc, hg, Iso.inv_hom_id_assoc,
    V.property.isoSpec_inv_ι]

end TauCeti

end F0

section F1


open CategoryTheory AlgebraicGeometry Opposite


namespace TauCeti

variable {p : ℕ}

/-- The points of `Y` on perfect rings, as schemes `x : Spec A ⟶ Y` over `Y`. -/
private noncomputable def perfectPointsToOver (p : ℕ) (Y : Scheme.{u}) :
    (perfectPoints p Y).Elementsᵒᵖ ⥤ Over Y where
  obj x := Over.mk (Y := Spec x.unop.obj.obj) (f := x.unop.val)
  map g := Over.homMk (Spec.map g.unop.hom.hom) g.unop.map_val
  map_id x := by ext1; exact Spec.map_id _
  map_comp f g := by ext1; exact Spec.map_comp _ _

/-- The functor which sends an `𝒪_Y`-module `E` to the module `x ↦ Γ(Spec A, x^* E)` on the functor
of points `x : Spec A ⟶ Y` of `Y` on perfect rings in which `p = 0`. -/
noncomputable def pointModuleFunctor (p : ℕ) (Y : Scheme.{u}) :
    Y.Modules ⥤ PointModule (perfectPoints p Y) :=
  Scheme.bigPresheafFunctor Y ⋙ PresheafOfModules.pushforward (F := perfectPointsToOver p Y)
    { app x := (forget₂ CommRingCat RingCat).map (Scheme.ΓSpecIso x.unop.unop.obj.obj).inv
      naturality _ _ f := congrArg (forget₂ CommRingCat RingCat).map
        (Scheme.ΓSpecIso_inv_naturality f.unop.unop.hom.hom) }

variable {Y : Scheme.{u}} (E : Y.Modules) {A B : PerfAlg.{u} p}

/-- The elements of `Γ(Spec A, x^* E)`, as elements of the value at `x` of the module of points
of `E`. -/
noncomputable def pointModuleValue (x : Spec A.obj ⟶ Y) :
    Γ((Scheme.Modules.pullback x).obj E, ⊤) ≃+ ((pointModuleFunctor p Y).obj E).value x :=
  AddEquiv.refl _

/-- `A` acts on the value at `x` through `A ≅ Γ(Spec A, 𝒪)`. -/
theorem smul_pointModuleValue (x : Spec A.obj ⟶ Y) (r : A.obj)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    r • pointModuleValue E x a = pointModuleValue E x ((Scheme.ΓSpecIso A.obj).inv r • a) :=
  (rfl)

/-- The identification of `Γ(Spec A, x^* E)` with the value at `x` is semilinear over
`Γ(Spec A, 𝒪) ≅ A`. -/
@[simp]
theorem pointModuleValue_smul (x : Spec A.obj ⟶ Y) (r : Γ(Spec A.obj, ⊤))
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    pointModuleValue E x (r • a) = (Scheme.ΓSpecIso A.obj).hom r • pointModuleValue E x a := by
  rw [smul_pointModuleValue]
  exact congrArg (fun r ↦ pointModuleValue E x (r • a))
    (Iso.hom_inv_id_apply (Scheme.ΓSpecIso A.obj) r).symm

/-- The transition maps of the module of points are the restriction maps
`Γ(Spec A, x^* E) ⟶ Γ(Spec B, y^* E)` of the big site. -/
theorem restrict_pointModuleValue (f : A ⟶ B) {x : Spec A.obj ⟶ Y} {y : Spec B.obj ⟶ Y}
    (h : Spec.map f.hom ≫ x = y) (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    ((pointModuleFunctor p Y).obj E).restrict f h (pointModuleValue E x a) =
      pointModuleValue E y (E.bigSectionsRestrictLE (Spec.map f.hom) h ⊤ ⊤ (by simp) a) := by
  let F : Over.mk y ⟶ Over.mk x := Over.homMk (Spec.map f.hom) h
  rw [PointModule.restrict_eq_map]
  exact (E.bigPresheaf_map_apply F a).trans (E.bigSectionsRestrict_eq_bigSectionsRestrictLE F a)

/-- The transition maps of the module of points carry the pullback `x^* s` of a section `s` of `E`
over an open `U` to its pullback `y^* s`. -/
theorem restrict_pointModuleValue_pullbackSectionsLE (f : A ⟶ B) {x : Spec A.obj ⟶ Y}
    {y : Spec B.obj ⟶ Y} (h : Spec.map f.hom ≫ x = y) {U : Y.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (hy : ⊤ ≤ y ⁻¹ᵁ U) (s : Γ(E, U)) :
    ((pointModuleFunctor p Y).obj E).restrict f h
        (pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx s)) =
      pointModuleValue E y (y.pullbackSectionsLE E U ⊤ hy s) := by
  rw [restrict_pointModuleValue, E.bigSectionsRestrictLE_pullbackSectionsLE _ _ U ⊤ ⊤ hx _ hy]

variable {E} in
/-- A morphism `φ : E ⟶ E'` acts on the module of points through its pullbacks `x^* φ`. -/
@[simp]
theorem appAt_pointModuleFunctor_map {E' : Y.Modules} (φ : E ⟶ E') (x : Spec A.obj ⟶ Y)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    PointModule.appAt ((pointModuleFunctor p Y).map φ) x (pointModuleValue E x a) =
      pointModuleValue E' x (((Scheme.Modules.pullback x).map φ).app ⊤ a) :=
  (rfl)

end TauCeti

end F1

section F2


open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace


namespace TauCeti

variable {p : ℕ} {Y : Scheme.{u}} {E : Y.Modules} {A : PerfAlg.{u} p}

/-- If `Spec B` is an open subscheme of `Spec A`, elements of the value at `x : Spec A ⟶ Y` with the
same image under `A ⟶ B` agree as sections over `Spec B`. -/
private theorem presheaf_map_eq_of_restrict_eq {B : PerfAlg.{u} p} (f : A ⟶ B)
    [IsOpenImmersion (Spec.map f.hom)] {x : Spec A.obj ⟶ Y} {W : (Spec A.obj).Opens}
    (hW : (Spec.map f.hom).opensRange = W) {a b : Γ((Scheme.Modules.pullback x).obj E, ⊤)}
    (h : ((pointModuleFunctor p Y).obj E).restrict (y := Spec.map f.hom ≫ x) f rfl
        (pointModuleValue E x a) =
      ((pointModuleFunctor p Y).obj E).restrict (y := Spec.map f.hom ≫ x) f rfl
        (pointModuleValue E x b)) :
    ((Scheme.Modules.pullback x).obj E).presheaf.map (homOfLE le_top : W ⟶ ⊤).op a =
      ((Scheme.Modules.pullback x).obj E).presheaf.map (homOfLE le_top : W ⟶ ⊤).op b := by
  subst hW
  have hf : ⊤ ≤ Spec.map f.hom ⁻¹ᵁ (Spec.map f.hom).opensRange := by
    rw [Scheme.Hom.preimage_opensRange]
  rw [restrict_pointModuleValue, restrict_pointModuleValue] at h
  -- Restriction to `Spec B` factors through restriction to `W`, whose sections it identifies.
  refine ((Spec.map f.hom).bijective_pullbackSectionsLE_of_opensRange_eq _ rfl hf).injective ?_
  have h' := (pointModuleValue E (Spec.map f.hom ≫ x)).injective h
  rw [E.bigSectionsRestrictLE_apply, E.bigSectionsRestrictLE_apply] at h'
  rw [Scheme.Hom.pullbackSectionsLE_map _ _ ⊤ _ (by simp),
    Scheme.Hom.pullbackSectionsLE_map _ _ ⊤ _ (by simp)]
  exact (ConcreteCategory.bijective_of_isIso _).injective h'

/-- The preimages of the affine opens contained in an open `U` cover `Spec A`, if `x : Spec A ⟶ Y`
lands in `U`. -/
private theorem iSup_preimage_affineOpens_eq_top {x : Spec A.obj ⟶ Y} {U : Y.Opens}
    (hx : ⊤ ≤ x ⁻¹ᵁ U) : ⨆ V : {V : Y.Opens // IsAffineOpen V ∧ V ≤ U}, x ⁻¹ᵁ V.val = ⊤ := by
  refine top_le_iff.mp fun z _ ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (hx (Set.mem_univ z)) U.isOpen
  exact Opens.mem_iSup.mpr ⟨⟨V, hV, hVU⟩, hzV⟩

variable (E) in
/-- The section of the module of points of `E` whose value at `x` is `x^* s`. -/
private noncomputable def toPointModuleSections (s : Γ(E, ⊤)) :
    ((pointModuleFunctor p Y).obj E).sections :=
  PointModule.mkSection
    (fun _ (x : Spec _ ⟶ Y) ↦ pointModuleValue E x (x.pullbackSectionsLE E ⊤ ⊤ le_top s))
    fun _ _ f _ _ h ↦ restrict_pointModuleValue_pullbackSectionsLE E f h _ _ s

variable (E) in
private theorem eval_toPointModuleSections (s : Γ(E, ⊤)) (x : Spec A.obj ⟶ Y) :
    PointModule.eval (toPointModuleSections (p := p) E s) x =
      pointModuleValue E x (x.pullbackSectionsLE E ⊤ ⊤ le_top s) := by
  rw [toPointModuleSections]
  exact PointModule.eval_mkSection (F := perfectPoints p Y) _ _ x

variable [Fact p.Prime]

/-- **The values of the module of points are separated for the Zariski topology.** Two elements of
the value at `x : Spec A ⟶ Y` agree if they have the same image under every map of perfect rings
`A ⟶ B` such that `Spec B` maps into a member of a given open cover of `Spec A`. -/
theorem pointModuleFunctor_value_ext {x : Spec A.obj ⟶ Y} {ι : Type*} {U : ι → (Spec A.obj).Opens}
    (hU : ⨆ i, U i = ⊤) {a b : ((pointModuleFunctor p Y).obj E).value x}
    (H : ∀ (B : PerfAlg.{u} p) (f : A ⟶ B) (i : ι), ⊤ ≤ Spec.map f.hom ⁻¹ᵁ U i →
      ((pointModuleFunctor p Y).obj E).restrict (y := Spec.map f.hom ≫ x) f rfl a =
        ((pointModuleFunctor p Y).obj E).restrict (y := Spec.map f.hom ≫ x) f rfl b) : a = b := by
  obtain ⟨a, rfl⟩ := (pointModuleValue E x).surjective a
  obtain ⟨b, rfl⟩ := (pointModuleValue E x).surjective b
  refine congrArg _ (Scheme.Modules.sections_ext_of_iSup_eq_top hU fun W hW i hWi hWx ↦ ?_)
  obtain ⟨f, hf⟩ := exists_specMap_eq_fromSpec A hW
  have : IsOpenImmersion (Spec.map f.hom) := hf ▸ hW.isOpenImmersion_fromSpec
  refine presheaf_map_eq_of_restrict_eq f (by simp only [hf, hW.opensRange_fromSpec]) (H _ f i ?_)
  simp only [hf]
  exact hW.fromSpec_preimage_self.ge.trans (hW.fromSpec.preimage_mono hWi)

/-- A section over an affine open `V` is determined by its pullback to the point
`Spec Γ(Y, V) ⟶ Y`, which can be prescribed. -/
private theorem existsUnique_pullbackSectionsLE_fromSpec [Y.IsPerfect p] {V : Y.Opens}
    (hV : IsAffineOpen V)
    (a : ((pointModuleFunctor p Y).obj E).value (A := perfectSections p Y V) hV.fromSpec) :
    ∃! s : Γ(E, V), pointModuleValue (A := perfectSections p Y V) E hV.fromSpec
      (hV.fromSpec.pullbackSectionsLE E V ⊤ hV.fromSpec_preimage_self.ge s) = a :=
  ((pointModuleValue (A := perfectSections p Y V) E hV.fromSpec).bijective.comp
    (hV.fromSpec.bijective_pullbackSectionsLE_of_opensRange_eq E hV.opensRange_fromSpec
      _)).existsUnique a

section Glue

variable [Y.IsPerfect p] {U : Y.Opens}
  {a : ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y), ⊤ ≤ x ⁻¹ᵁ U →
    ((pointModuleFunctor p Y).obj E).value x}

/-- In a compatible family of elements at the points landing in `U`, if the element at
`Spec Γ(Y, V) ⟶ Y` is the pullback of a section `b` over the affine open `V ≤ U`, then so are the
elements at all points landing in `V`. -/
private theorem pointModuleValue_pullbackSectionsLE_eq_of_fromSpec
    (ha : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : Spec A.obj ⟶ Y) (y : Spec B.obj ⟶ Y)
      (hx : ⊤ ≤ x ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ U) (h : Spec.map f.hom ≫ x = y),
      ((pointModuleFunctor p Y).obj E).restrict f h (a A x hx) = a B y hy)
    {V : Y.Opens} (hV : IsAffineOpen V) (hVU : ⊤ ≤ hV.fromSpec ⁻¹ᵁ U) {b : Γ(E, V)}
    (hb : pointModuleValue (A := perfectSections p Y V) E hV.fromSpec
      (hV.fromSpec.pullbackSectionsLE E V ⊤ hV.fromSpec_preimage_self.ge b) =
        a (perfectSections p Y V) hV.fromSpec hVU)
    {x : Spec A.obj ⟶ Y} (hx : ⊤ ≤ x ⁻¹ᵁ V) (hxU : ⊤ ≤ x ⁻¹ᵁ U) :
    pointModuleValue E x (x.pullbackSectionsLE E V ⊤ hx b) = a A x hxU := by
  obtain ⟨f, hf⟩ := exists_specMap_comp_fromSpec_eq hV x hx
  rw [← ha _ _ f _ _ hVU hxU hf, ← hb, restrict_pointModuleValue_pullbackSectionsLE]

/-- **Sections of `E` over an open `U` of a perfect scheme are determined by their pullbacks to the
points `x : Spec A ⟶ Y` landing in `U`, which can be prescribed.** Any family of elements of
`Γ(Spec A, x^* E)`, compatible with the transition maps, consists of the pullbacks `x^* s` of a
unique section `s` of `E` over `U`. -/
theorem existsUnique_pointModuleValue_pullbackSectionsLE_eq
    (ha : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : Spec A.obj ⟶ Y) (y : Spec B.obj ⟶ Y)
      (hx : ⊤ ≤ x ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ U) (h : Spec.map f.hom ≫ x = y),
      ((pointModuleFunctor p Y).obj E).restrict f h (a A x hx) = a B y hy) :
    ∃! s : Γ(E, U), ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U),
      pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx s) = a A x hx := by
  -- An affine open `V ≤ U` gives the point `Spec Γ(Y, V) ⟶ Y`, landing in `U`.
  have hle {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ U) : ⊤ ≤ hV.fromSpec ⁻¹ᵁ U :=
    hV.fromSpec_preimage_self.ge.trans (hV.fromSpec.preimage_mono hVU)
  choose b hb hb' using fun (V : Y.Opens) (hV : IsAffineOpen V) (hVU : V ≤ U) ↦
    existsUnique_pullbackSectionsLE_fromSpec hV (a (perfectSections p Y V) _ (hle hV hVU))
  obtain ⟨s, hs, hs'⟩ := E.existsUnique_section_of_isAffineOpen U b fun V W hV hW hVU hWV ↦ by
    refine hb' W hW _ _ ?_
    dsimp only
    have hW' : ⊤ ≤ hW.fromSpec ⁻¹ᵁ V :=
      hW.fromSpec_preimage_self.ge.trans (hW.fromSpec.preimage_mono hWV)
    rw [Scheme.Hom.pullbackSectionsLE_map _ _ _ _ hW']
    exact pointModuleValue_pullbackSectionsLE_eq_of_fromSpec ha hV _ (hb V hV hVU) _ _
  refine ⟨s, fun A x hx ↦ ?_, fun t ht ↦ hs' t fun V hV hVU ↦ hb' V hV hVU _ ?_⟩
  · refine pointModuleFunctor_value_ext (iSup_preimage_affineOpens_eq_top hx)
      fun B f ⟨V, hV, hVU⟩ hf ↦ ?_
    have hy : ⊤ ≤ (Spec.map f.hom ≫ x) ⁻¹ᵁ U := hf.trans ((Spec.map f.hom).preimage_mono
      (x.preimage_mono hVU))
    -- On `V` the section `s` is `b V`, whose pullbacks are the given elements.
    have hsV := (Spec.map f.hom ≫ x).pullbackSectionsLE_map E U ⊤ hy (homOfLE hVU) hf s
    rw [hs V hV hVU] at hsV
    have hbV := pointModuleValue_pullbackSectionsLE_eq_of_fromSpec ha hV _ (hb V hV hVU) hf hy
    exact (restrict_pointModuleValue_pullbackSectionsLE E f rfl hx hy s).trans
      ((congrArg _ hsV.symm).trans (hbV.trans (ha _ _ f x _ hx hy rfl).symm))
  · dsimp only
    rw [Scheme.Hom.pullbackSectionsLE_map _ _ _ _ (hle hV hVU), ht]

end Glue

/-- Sections of `E` over an open `U` of a perfect scheme agree if their pullbacks to all points
`x : Spec A ⟶ Y` landing in `U` agree. -/
theorem eq_of_forall_pointModuleValue_pullbackSectionsLE_eq [Y.IsPerfect p] {U : Y.Opens}
    {s t : Γ(E, U)} (h : ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U),
      pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx s) =
        pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx t)) : s = t :=
  (existsUnique_pointModuleValue_pullbackSectionsLE_eq
    (a := fun _ x hx ↦ pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx t))
    fun _ _ f _ _ hx hy hf ↦ restrict_pointModuleValue_pullbackSectionsLE E f hf hx hy t).unique h
      fun _ _ _ ↦ rfl

section Sections

variable [Y.IsPerfect p] (E)

private theorem bijective_toPointModuleSections :
    Function.Bijective (toPointModuleSections (p := p) E) :=
  Function.bijective_iff_existsUnique _ |>.mpr fun σ ↦
    (existsUnique_congr fun s ↦
      ⟨fun h ↦ PointModule.sections_ext fun A x ↦
        (eval_toPointModuleSections E s x).trans (h A x le_top),
      fun h _ x _ ↦ (eval_toPointModuleSections E s x).symm.trans (h ▸ rfl)⟩).mp
    (existsUnique_pointModuleValue_pullbackSectionsLE_eq (U := ⊤)
      (a := fun _ x _ ↦ PointModule.eval σ x)
      fun _ _ f _ _ _ _ h ↦ PointModule.restrict_eval σ f h)

/-- **Global sections of an `𝒪_Y`-module on a perfect scheme are the sections of its module of
points.** The section given by `s` has value `x^* s` at `x`
(`TauCeti.eval_pointModuleSectionsEquiv_symm`). -/
noncomputable def pointModuleSectionsEquiv :
    ((pointModuleFunctor p Y).obj E).sections ≃ Γ(E, ⊤) :=
  (Equiv.ofBijective _ (bijective_toPointModuleSections E)).symm

/-- The value at `x` of the section of the module of points given by a global section `s` is the
pullback `x^* s`. -/
@[simp]
theorem eval_pointModuleSectionsEquiv_symm (s : Γ(E, ⊤)) (x : Spec A.obj ⟶ Y) :
    PointModule.eval ((pointModuleSectionsEquiv (p := p) E).symm s) x =
      pointModuleValue E x (x.pullbackSections E ⊤ s) :=
  (eval_toPointModuleSections E s x).trans (congrArg _ (x.pullbackSectionsLE_top E s))

/-- The pullback along `x` of the global section given by a section `σ` of the module of points is
the value of `σ` at `x`. -/
theorem pointModuleValue_pullbackSections_pointModuleSectionsEquiv
    (σ : ((pointModuleFunctor p Y).obj E).sections) (x : Spec A.obj ⟶ Y) :
    pointModuleValue E x (x.pullbackSections E ⊤ (pointModuleSectionsEquiv (p := p) E σ)) =
      PointModule.eval σ x := by
  rw [← eval_pointModuleSectionsEquiv_symm, Equiv.symm_apply_apply]

end Sections

end TauCeti

end F2

section F3


open CategoryTheory AlgebraicGeometry Opposite


namespace TauCeti

variable {p : ℕ} {Y Y' : Scheme.{u}}

section Value

variable (g : Y' ⟶ Y) (E : Y.Modules) {A : PerfAlg.{u} p} (y : Spec A.obj ⟶ Y')

/-- The identification `(y ≫ g)^* E ≅ y^* g^* E` on global sections, as an additive identification
of the values at `y ≫ g` and at `y` of the modules of points of `E` and of `g^* E`. -/
private noncomputable def pullbackValueAddEquiv :
    ((pointModuleFunctor p Y).obj E).value (y ≫ g) ≃+
      ((pointModuleFunctor p Y').obj ((Scheme.Modules.pullback g).obj E)).value y :=
  ((pointModuleValue E (y ≫ g)).symm.trans (Scheme.Modules.sectionsLinearEquiv
    ((Scheme.Modules.pullbackComp y g).symm.app E) ⊤).toAddEquiv).trans
      (pointModuleValue ((Scheme.Modules.pullback g).obj E) y)

private theorem pullbackValueAddEquiv_pointModuleValue
    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :
    pullbackValueAddEquiv g E y (pointModuleValue (p := p) (A := A) E (y ≫ g) a) =
      pointModuleValue ((Scheme.Modules.pullback g).obj E) y
        (((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a) := by
  simp [pullbackValueAddEquiv]

/-- The identification of values `TauCeti.pullbackValueAddEquiv` is linear. -/
private noncomputable def pullbackValueEquiv :
    ((pointModuleFunctor p Y).obj E).value (y ≫ g) ≃ₗ[A.obj]
      ((pointModuleFunctor p Y').obj ((Scheme.Modules.pullback g).obj E)).value y where
  toAddEquiv := pullbackValueAddEquiv g E y
  map_smul' r a := by
    obtain ⟨a, rfl⟩ := (pointModuleValue E (y ≫ g)).surjective a
    rw [smul_pointModuleValue]
    refine (pullbackValueAddEquiv_pointModuleValue g E y _).trans ?_
    rw [Scheme.Modules.Hom.app_smul, ← smul_pointModuleValue,
      ← pullbackValueAddEquiv_pointModuleValue]
    rfl

private theorem pullbackValueEquiv_pointModuleValue
    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :
    pullbackValueEquiv g E y (pointModuleValue (p := p) (A := A) E (y ≫ g) a) =
      pointModuleValue ((Scheme.Modules.pullback g).obj E) y
        (((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a) :=
  pullbackValueAddEquiv_pointModuleValue g E y a

variable {y} in
private theorem pullbackValueEquiv_restrict {B : PerfAlg.{u} p} (f : A ⟶ B)
    {z : Spec B.obj ⟶ Y'} (h : Spec.map f.hom ≫ y = z) (h' : Spec.map f.hom ≫ y ≫ g = z ≫ g)
    (a : ((pointModuleFunctor p Y).obj E).value (y ≫ g)) :
    pullbackValueEquiv g E z (((pointModuleFunctor p Y).obj E).restrict f h' a) =
      ((pointModuleFunctor p Y').obj ((Scheme.Modules.pullback g).obj E)).restrict f h
        (pullbackValueEquiv g E y a) := by
  obtain ⟨a, rfl⟩ := (pointModuleValue E (y ≫ g)).surjective a
  let E' := (Scheme.Modules.pullback g).obj E
  let b := ((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a
  have h₁ : pullbackValueEquiv g E z (pointModuleValue E (z ≫ g)
      (E.bigSectionsRestrictLE (Spec.map f.hom) h' ⊤ ⊤ (by simp) a)) =
        pointModuleValue E' z (E'.bigSectionsRestrictLE (Spec.map f.hom) h ⊤ ⊤ (by simp) b) :=
    (pullbackValueEquiv_pointModuleValue g E z _).trans (congrArg _
      (Scheme.Modules.bigSectionsRestrictLE_pullbackComp_inv_app g E _ h ⊤ ⊤ (by simp) a).symm)
  exact (congrArg _ (restrict_pointModuleValue E f h' a)).trans (h₁.trans
    ((restrict_pointModuleValue E' f h b).symm.trans
      (congrArg _ (pullbackValueEquiv_pointModuleValue g E y a).symm)))

variable {E} in
private theorem pullbackValueEquiv_naturality {E' : Y.Modules} (φ : E ⟶ E')
    (a : ((pointModuleFunctor p Y).obj E).value (y ≫ g)) :
    pullbackValueEquiv g E' y (PointModule.appAt ((pointModuleFunctor p Y).map φ) (y ≫ g) a) =
      PointModule.appAt ((pointModuleFunctor p Y').map ((Scheme.Modules.pullback g).map φ)) y
        (pullbackValueEquiv g E y a) := by
  obtain ⟨a, rfl⟩ := (pointModuleValue E (y ≫ g)).surjective a
  rw [appAt_pointModuleFunctor_map, pullbackValueEquiv_pointModuleValue,
    pullbackValueEquiv_pointModuleValue, appAt_pointModuleFunctor_map]
  exact congrArg _ congr($((Scheme.Modules.pullbackComp y g).inv.naturality φ).app ⊤ a)

/-- The isomorphism of `TauCeti.pointModuleFunctorPullbackIso` for one module `E`. -/
private noncomputable def pullbackObjIso (p : ℕ) :
    (PointModule.pullback (perfectPointsMap p g)).obj ((pointModuleFunctor p Y).obj E) ≅
      (pointModuleFunctor p Y').obj ((Scheme.Modules.pullback g).obj E) :=
  PointModule.isoMk (fun _ y ↦ pullbackValueEquiv g E y)
    fun _ _ f _ z h a ↦ (congrArg (pullbackValueEquiv g E z)
      (PointModule.restrict_pullback (perfectPointsMap p g) _ f h a)).trans
        (pullbackValueEquiv_restrict g E f h _ a)

private theorem appAt_pullbackObjIso_hom (a : ((pointModuleFunctor p Y).obj E).value (y ≫ g)) :
    PointModule.appAt (pullbackObjIso g E p).hom y a = pullbackValueEquiv g E y a := by
  rw [pullbackObjIso]
  exact PointModule.appAt_isoMk_hom
    (M := (PointModule.pullback (perfectPointsMap p g)).obj ((pointModuleFunctor p Y).obj E)) (fun _ y ↦ pullbackValueEquiv g E y) _ y a

end Value

/-- **Pullback.** For `g : Y' ⟶ Y`, the module of points of `g^* E` is the pullback of the module of
points of `E` along the map of functors of points given by `g`, naturally in the `𝒪_Y`-module `E`.
At a point `y : Spec A ⟶ Y'` it is the identification `(y ≫ g)^* E ≅ y^* g^* E`
(`TauCeti.appAt_pointModuleFunctorPullbackIso_hom`). -/
noncomputable def pointModuleFunctorPullbackIso (p : ℕ) (g : Y' ⟶ Y) :
    pointModuleFunctor p Y ⋙ PointModule.pullback (perfectPointsMap p g) ≅
      Scheme.Modules.pullback g ⋙ pointModuleFunctor p Y' :=
  NatIso.ofComponents (fun E ↦ pullbackObjIso g E p) fun φ ↦
    PointModule.hom_ext fun _ y a ↦ (appAt_pullbackObjIso_hom g _ y _).trans
      ((pullbackValueEquiv_naturality g y φ a).trans
        (congrArg _ (appAt_pullbackObjIso_hom g _ y a).symm))

section

variable {A : PerfAlg.{u} p} (g : Y' ⟶ Y) (E : Y.Modules) (y : Spec A.obj ⟶ Y')

/-- The value of the pullback isomorphism at a point `y` is the identification
`(y ≫ g)^* E ≅ y^* g^* E`. -/
theorem appAt_pointModuleFunctorPullbackIso_hom (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (pointModuleValue (p := p) (A := A) E (y ≫ g) a) =
      pointModuleValue ((Scheme.Modules.pullback g).obj E) y
        (((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a) :=
  (appAt_pullbackObjIso_hom g E y _).trans (pullbackValueEquiv_pointModuleValue g E y a)

/-- The pullback isomorphism carries pullbacks of local sections of `E` to pullbacks of their
pullbacks to `Y'`. -/
theorem appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE {U : Y.Opens} {U' : Y'.Opens}
    (hU : U' ≤ g ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ U') (hy' : ⊤ ≤ (y ≫ g) ⁻¹ᵁ U) (s : Γ(E, U)) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (pointModuleValue (p := p) (A := A) E (y ≫ g) ((y ≫ g).pullbackSectionsLE E U ⊤ hy' s)) =
      pointModuleValue ((Scheme.Modules.pullback g).obj E) y
        (y.pullbackSectionsLE _ U' ⊤ hy (g.pullbackSectionsLE E U U' hU s)) := by
  rw [appAt_pointModuleFunctorPullbackIso_hom, Scheme.Hom.pullbackSectionsLE_comp _ _ _ _ _ hU hy]

/-- On sections, the pullback isomorphism is the pullback of sections: the value at `y ≫ g` of the
section given by `s` is carried to the value at `y` of the section given by `g^* s`. -/
theorem appAt_pointModuleFunctorPullbackIso_hom_eval [Fact p.Prime] [Y.IsPerfect p]
    [Y'.IsPerfect p] (s : Γ(E, ⊤)) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (PointModule.eval ((pointModuleSectionsEquiv (p := p) E).symm s) (y ≫ g)) =
      PointModule.eval ((pointModuleSectionsEquiv (p := p) _).symm (g.pullbackSections E ⊤ s)) y := by
  have h := appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE (p := p) g E y (U := ⊤)
    (U' := ⊤) le_top le_top le_top s
  rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSectionsLE_top,
    Scheme.Hom.pullbackSectionsLE_top] at h
  exact (congrArg _ (eval_pointModuleSectionsEquiv_symm E s (y ≫ g))).trans
    (h.trans (eval_pointModuleSectionsEquiv_symm _ _ y).symm)

end

end TauCeti

end F3

section F4


open CategoryTheory AlgebraicGeometry Opposite


namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} {E E' : Y.Modules}

section Preimage

variable [Y.IsPerfect p] (ψ : (pointModuleFunctor p Y).obj E ⟶ (pointModuleFunctor p Y).obj E')

/-- A morphism `ψ` of modules of points acts on sections over opens. -/
private theorem existsUnique_preimage (U : Y.Opens) (s : Γ(E, U)) :
    ∃! t : Γ(E', U), ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U),
      pointModuleValue E' x (x.pullbackSectionsLE E' U ⊤ hx t) =
        PointModule.appAt ψ x (pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx s)) :=
  existsUnique_pointModuleValue_pullbackSectionsLE_eq
    (a := fun _ x hx ↦
      PointModule.appAt ψ x (pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx s)))
    fun _ _ f _ _ hx hy h ↦ (PointModule.appAt_restrict ψ f h _).symm.trans
      (congrArg _ (restrict_pointModuleValue_pullbackSectionsLE E f h hx hy s))

/-- The action of `ψ` on sections over an open. -/
private noncomputable def preimageApp (U : Y.Opens) (s : Γ(E, U)) : Γ(E', U) :=
  (existsUnique_preimage ψ U s).choose

private theorem pointModuleValue_pullbackSectionsLE_preimageApp {U : Y.Opens} (s : Γ(E, U))
    {A : PerfAlg.{u} p} (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U) :
    pointModuleValue E' x (x.pullbackSectionsLE E' U ⊤ hx (preimageApp ψ U s)) =
      PointModule.appAt ψ x (pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx s)) :=
  (existsUnique_preimage ψ U s).choose_spec.1 A x hx

private theorem preimageApp_add {U : Y.Opens} (s t : Γ(E, U)) :
    preimageApp ψ U (s + t) = preimageApp ψ U s + preimageApp ψ U t :=
  eq_of_forall_pointModuleValue_pullbackSectionsLE_eq (p := p) fun A x hx ↦ by
    simp [pointModuleValue_pullbackSectionsLE_preimageApp]

private theorem preimageApp_smul {U : Y.Opens} (r : Γ(Y, U)) (s : Γ(E, U)) :
    preimageApp ψ U (r • s) = r • preimageApp ψ U s :=
  eq_of_forall_pointModuleValue_pullbackSectionsLE_eq (p := p) fun A x hx ↦ by
    simp [pointModuleValue_pullbackSectionsLE_preimageApp]

private theorem preimageApp_map {U V : Y.Opens} (h : V ≤ U) (s : Γ(E, U)) :
    preimageApp ψ V (E.presheaf.map (homOfLE h).op s) =
      E'.presheaf.map (homOfLE h).op (preimageApp ψ U s) :=
  eq_of_forall_pointModuleValue_pullbackSectionsLE_eq (p := p) fun A x hx ↦ by
    have hxU := hx.trans (x.preimage_mono h)
    rw [pointModuleValue_pullbackSectionsLE_preimageApp,
      Scheme.Hom.pullbackSectionsLE_map _ _ _ _ hxU, Scheme.Hom.pullbackSectionsLE_map _ _ _ _ hxU,
      pointModuleValue_pullbackSectionsLE_preimageApp]

/-- The morphism of `𝒪_Y`-modules given by a morphism of modules of points. -/
private noncomputable def preimage : E ⟶ E' :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (preimageApp ψ U.unop) (preimageApp_add ψ))
      naturality _ _ i := by
        ext s
        exact preimageApp_map ψ i.unop.le s }
    fun U r s ↦ preimageApp_smul ψ (U := U.unop) r s⟩

private theorem pointModuleValue_pullbackSectionsLE_preimage_app {U : Y.Opens} (s : Γ(E, U))
    {A : PerfAlg.{u} p} (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U) :
    pointModuleValue E' x (x.pullbackSectionsLE E' U ⊤ hx ((preimage ψ).app U s)) =
      PointModule.appAt ψ x (pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx s)) :=
  pointModuleValue_pullbackSectionsLE_preimageApp ψ s x hx

end Preimage

section Ext

variable (ψ : (pointModuleFunctor p Y).obj E ⟶ (pointModuleFunctor p Y).obj E') {A : PerfAlg.{u} p}
  (x : Spec A.obj ⟶ Y)

/-- The morphism between the modules of points of `x^* E` and `x^* E'` on `Spec A` induced by a
morphism `ψ` between those of `E` and `E'`. -/
private noncomputable def pullbackHom :
    (pointModuleFunctor p _).obj ((Scheme.Modules.pullback x).obj E) ⟶
      (pointModuleFunctor p _).obj ((Scheme.Modules.pullback x).obj E') :=
  (pointModuleFunctorPullbackIso p x).inv.app E ≫
    (PointModule.pullback (perfectPointsMap p x)).map ψ ≫
      (pointModuleFunctorPullbackIso p x).hom.app E'

omit [Fact p.Prime] in
private theorem appAt_pullbackHom {B : PerfAlg.{u} p} (w : Spec B.obj ⟶ Spec A.obj)
    (m : ((pointModuleFunctor p Y).obj E).value (w ≫ x)) :
    PointModule.appAt (pullbackHom ψ x) w
        (PointModule.appAt ((pointModuleFunctorPullbackIso p x).hom.app E) w m) =
      PointModule.appAt ((pointModuleFunctorPullbackIso p x).hom.app E') w
        (PointModule.appAt ψ (w ≫ x) m) := by
  have h : (pointModuleFunctorPullbackIso p x).hom.app E ≫ pullbackHom ψ x =
      (PointModule.pullback (perfectPointsMap p x)).map ψ ≫
        (pointModuleFunctorPullbackIso p x).hom.app E' := by
    rw [pullbackHom, Iso.hom_inv_id_app_assoc]
  exact congr(PointModule.appAt $h w m)

/-- A morphism of modules of points is determined by its effect on the pullbacks of local sections
of `E`. -/
private theorem hom_ext_of_pullbackSectionsLE
    {ψ ψ' : (pointModuleFunctor p Y).obj E ⟶ (pointModuleFunctor p Y).obj E'}
    (h : ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y) (U : Y.Opens) (hx : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(E, U)),
      PointModule.appAt ψ x (pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx s)) =
        PointModule.appAt ψ' x (pointModuleValue E x (x.pullbackSectionsLE E U ⊤ hx s))) :
    ψ = ψ' := by
  -- At `x : Spec A ⟶ Y`, both morphisms are compared through morphisms `x^* E ⟶ x^* E'` of sheaves
  -- on `Spec A`, and their values at `x` are read off at the point `𝟙` of `Spec A`.
  suffices H : ∀ (A : PerfAlg.{u} p) (x y : Spec A.obj ⟶ Y), y = 𝟙 _ ≫ x →
      ∀ a : ((pointModuleFunctor p Y).obj E).value y,
        PointModule.appAt ψ y a = PointModule.appAt ψ' y a from
    PointModule.hom_ext fun A x a ↦ H A x x (Category.id_comp x).symm a
  rintro A x _ rfl a
  have hpre : preimage (pullbackHom ψ x) = preimage (pullbackHom ψ' x) := by
    refine Scheme.Modules.pullback_hom_ext fun U s ↦
      eq_of_forall_pointModuleValue_pullbackSectionsLE_eq (p := p) fun B w hw ↦ ?_
    rw [pointModuleValue_pullbackSectionsLE_preimage_app,
      pointModuleValue_pullbackSectionsLE_preimage_app, ← Scheme.Hom.pullbackSectionsLE_self,
      ← appAt_pointModuleFunctorPullbackIso_hom_pullbackSectionsLE x E w le_rfl hw hw,
      appAt_pullbackHom, appAt_pullbackHom]
    exact congrArg _ (h B (w ≫ x) U hw s)
  apply (PointModule.bijective_appAt_hom ((pointModuleFunctorPullbackIso p x).app E') _).injective
  refine (appAt_pullbackHom ψ x _ a).symm.trans (Eq.trans ?_ (appAt_pullbackHom ψ' x _ a))
  -- Every element of the value of `x^* E` at `𝟙` is the pullback along `𝟙` of a global section.
  obtain ⟨b, hb⟩ := (pointModuleValue ((Scheme.Modules.pullback x).obj E) (𝟙 _)).surjective
    (PointModule.appAt ((pointModuleFunctorPullbackIso p x).hom.app E) (𝟙 (Spec A.obj)) a)
  have hT : ⊤ ≤ 𝟙 (Spec A.obj) ⁻¹ᵁ ⊤ := le_top
  obtain ⟨c, rfl⟩ := (Scheme.Hom.bijective_pullbackSectionsLE_of_opensRange_eq (𝟙 (Spec A.obj))
    ((Scheme.Modules.pullback x).obj E) (Scheme.Hom.opensRange_of_isIso _) hT).surjective b
  rw [← hb, ← pointModuleValue_pullbackSectionsLE_preimage_app,
    ← pointModuleValue_pullbackSectionsLE_preimage_app, hpre]

end Ext

/-- **`E ↦ (x ↦ Γ(Spec A, x^* E))` is fully faithful for a perfect scheme `Y`**: morphisms of
`𝒪_Y`-modules are the morphisms of the modules which they give on the functor of points of `Y` on
perfect rings. -/
noncomputable def pointModuleFunctorFullyFaithful (p : ℕ) [Fact p.Prime] (Y : Scheme.{u})
    [Y.IsPerfect p] : (pointModuleFunctor p Y).FullyFaithful where
  preimage := preimage
  map_preimage ψ := hom_ext_of_pullbackSectionsLE fun A x U hx s ↦ by
    rw [appAt_pointModuleFunctor_map, ← pointModuleValue_pullbackSectionsLE_preimage_app,
      Scheme.Hom.pullbackSectionsLE_naturality]
  preimage_map φ := Scheme.Modules.hom_ext _ _ fun U ↦ by
    ext s
    refine eq_of_forall_pointModuleValue_pullbackSectionsLE_eq (p := p) fun A x hx ↦ ?_
    rw [pointModuleValue_pullbackSectionsLE_preimage_app, appAt_pointModuleFunctor_map,
      Scheme.Hom.pullbackSectionsLE_naturality]

/-- The functor sending an `𝒪_Y`-module to its module of points is full if `Y` is perfect. -/
instance full_pointModuleFunctor [Y.IsPerfect p] : (pointModuleFunctor p Y).Full :=
  (pointModuleFunctorFullyFaithful p Y).full

/-- The functor sending an `𝒪_Y`-module to its module of points is faithful if `Y` is perfect. -/
instance faithful_pointModuleFunctor [Y.IsPerfect p] : (pointModuleFunctor p Y).Faithful :=
  (pointModuleFunctorFullyFaithful p Y).faithful

end TauCeti

end F4
