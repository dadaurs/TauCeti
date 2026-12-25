module

public import R2x.Datum
public import R2x.PullHom
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Perfect
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.FullyFaithful
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Gluing
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.HomGluing
import TauCeti.RingTheory.RingHom.VCover.Pi
import TauCeti.RingTheory.RingHom.VCover.ValuativeLift

public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace TauCeti.PointModule

section Pullback

variable {p : ℕ} {F G H : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G} {θ : F ⟶ H} {M : PointModule G}
  {N : PointModule H}

/-- hom between pullbacks. -/
private noncomputable def pullbackHomMk
    (l : ∀ (A : PerfAlg.{u} p) (x : F.obj A),
      M.value (η.app A x) →ₗ[A.obj] N.value (θ.app A x))
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (_ : F.map f x = y)
      (h₁ : G.map f (η.app A x) = η.app B y) (h₂ : H.map f (θ.app A x) = θ.app B y)
      (m : M.value (η.app A x)), l B y (M.restrict f h₁ m) = N.restrict f h₂ (l A x m)) :
    (PointModule.pullback η).obj M ⟶ (PointModule.pullback θ).obj N :=
  homMk l fun A B f x y e m ↦ (congrArg (l B y) (restrict_pullback η M f e m)).trans
    ((h A B f x y e _ _ m).trans (restrict_pullback θ N f e _).symm)

private theorem appAt_pullbackHomMk
    (l : ∀ (A : PerfAlg.{u} p) (x : F.obj A),
      M.value (η.app A x) →ₗ[A.obj] N.value (θ.app A x))
    (h : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (_ : F.map f x = y)
      (h₁ : G.map f (η.app A x) = η.app B y) (h₂ : H.map f (θ.app A x) = θ.app B y)
      (m : M.value (η.app A x)), l B y (M.restrict f h₁ m) = N.restrict f h₂ (l A x m))
    {A : PerfAlg.{u} p} (x : F.obj A) (m : M.value (η.app A x)) :
    appAt (pullbackHomMk l h) x m = l A x m := by
  rw [pullbackHomMk]
  exact appAt_homMk (M := (PointModule.pullback η).obj M) (N := (PointModule.pullback θ).obj N)
    _ _ x m

end Pullback

/-- Descent datum on values. -/
private structure Transition {p : ℕ} [Fact p.Prime] {κ : Type} {S : Scheme.{u}}
    {X : κ → Scheme.{u}} (f : ∀ k, X k ⟶ S)
    (E : ∀ k, FiniteLocallyFreeSheaf (X k)) where
  hom {k l : κ} {A : PerfAlg.{u} p} (α : Spec A.obj ⟶ X k) (β : Spec A.obj ⟶ X l)
    (h : α ≫ f k = β ≫ f l) :
    ((pointModuleFunctor p _).obj (E k).obj).value α →ₗ[A.obj]
      ((pointModuleFunctor p _).obj (E l).obj).value β
  restrict_hom {k l : κ} {A B : PerfAlg.{u} p} (c : A ⟶ B) (α : Spec A.obj ⟶ X k)
    (β : Spec A.obj ⟶ X l) (h : α ≫ f k = β ≫ f l)
    (α' : Spec B.obj ⟶ X k) (β' : Spec B.obj ⟶ X l)
    (h' : α' ≫ f k = β' ≫ f l) (hα : Spec.map c.hom ≫ α = α')
    (hβ : Spec.map c.hom ≫ β = β') (m : ((pointModuleFunctor p _).obj (E k).obj).value α) :
    hom α' β' h' (((pointModuleFunctor p _).obj (E k).obj).restrict c hα m) =
      ((pointModuleFunctor p _).obj (E l).obj).restrict c hβ (hom α β h m)
  hom_self {k : κ} {A : PerfAlg.{u} p} (α : Spec A.obj ⟶ X k)
    (m : ((pointModuleFunctor p _).obj (E k).obj).value α) : hom α α rfl m = m
  hom_hom {k l j : κ} {A : PerfAlg.{u} p} (α : Spec A.obj ⟶ X k)
    (β : Spec A.obj ⟶ X l) (γ : Spec A.obj ⟶ X j)
    (h : α ≫ f k = β ≫ f l) (h' : β ≫ f l = γ ≫ f j)
    (m : ((pointModuleFunctor p _).obj (E k).obj).value α) :
    hom β γ h' (hom α β h m) = hom α γ (h.trans h') m

section Transition

variable {p : ℕ} [Fact p.Prime] {κ : Type} {S : Scheme.{u}}
  {X : κ → Scheme.{u}} {f : ∀ k, X k ⟶ S} {E : ∀ k, FiniteLocallyFreeSheaf (X k)}

namespace Transition

variable {T T' : Scheme.{u}} [T.IsPerfect p] [T'.IsPerfect p]

/-- The morphism -/
private noncomputable def sheafHom (t : Transition (p := p) f E) {k l : κ} (a : T ⟶ X k) (b : T ⟶ X l)
    (h : a ≫ f k = b ≫ f l) :
    (Scheme.Modules.pullback a).obj (E k).obj ⟶ (Scheme.Modules.pullback b).obj (E l).obj :=
  (pullbackHomEquivPointModule (p := p) a b _ _).symm <|
    pullbackHomMk (fun A (z : Spec A.obj ⟶ T) ↦ t.hom (z ≫ a) (z ≫ b) (by
      rw [Category.assoc, h, Category.assoc]))
      fun _ _ c x y _ h₁ h₂ m ↦ t.restrict_hom c _ _ _ _ _ _ h₁ h₂ m

private theorem sheafHom_app (t : Transition (p := p) f E) {k l : κ} (a : T ⟶ X k) (b : T ⟶ X l)
    (h : a ≫ f k = b ≫ f l) {A : PerfAlg.{u} p} (z : Spec A.obj ⟶ T)
    {α : Spec A.obj ⟶ X k} {β : Spec A.obj ⟶ X l} (hα : z ≫ a = α) (hβ : z ≫ b = β)
    (s : Γ((Scheme.Modules.pullback α).obj (E k).obj, ⊤)) :
    (E l).obj.pointModuleValue β ((modulesPullHom (t.sheafHom a b h) z α β hα hβ).app ⊤ s) =
      t.hom α β (by simp [← hα, ← hβ, h]) ((E k).obj.pointModuleValue α s) := by
  subst hα hβ
  refine (appAt_pullbackHomEquivPointModule (t.sheafHom a b h) z s).symm.trans ?_
  rw [sheafHom, Equiv.apply_symm_apply]
  exact appAt_pullbackHomMk (η := perfectPointsMap p a) (θ := perfectPointsMap p b) _ _ z _

/-- cocycle etc -/
private theorem modulesPullHom_sheafHom (t : Transition (p := p) f E) {k l : κ} (a : T ⟶ X k)
    (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l) (g : T' ⟶ T)
    (a' : T' ⟶ X k) (b' : T' ⟶ X l) (ha : g ≫ a = a') (hb : g ≫ b = b') :
    modulesPullHom (t.sheafHom a b h) g a' b' ha hb =
      t.sheafHom a' b' (by simp [← ha, ← hb, h]) := by
  refine hom_ext_of_modulesPullHom_app (p := p) fun A z s ↦
    ((E l).obj.pointModuleValue (p := p) (A := A) (z ≫ b')).injective ?_
  rw [t.sheafHom_app a' b' _ z rfl rfl, ← t.sheafHom_app a b h (z ≫ g) (by simp [ha])
    (by simp [hb]), modulesPullHom_modulesPullHom]

private theorem sheafHom_self (t : Transition (p := p) f E) {k : κ} (a : T ⟶ X k) :
    t.sheafHom a a rfl = 𝟙 _ := by
  refine hom_ext_of_modulesPullHom_app (p := p) fun A z s ↦
    ((E k).obj.pointModuleValue (p := p) (A := A) (z ≫ a)).injective ?_
  rw [t.sheafHom_app a a _ z rfl rfl, t.hom_self, modulesPullHom_id]
  rfl

private theorem sheafHom_comp (t : Transition (p := p) f E) {k l j : κ} (a : T ⟶ X k)
    (b : T ⟶ X l) (c : T ⟶ X j) (h : a ≫ f k = b ≫ f l)
    (h' : b ≫ f l = c ≫ f j) :
    t.sheafHom a b h ≫ t.sheafHom b c h' = t.sheafHom a c (h.trans h') := by
  refine hom_ext_of_modulesPullHom_app (p := p) fun A z s ↦
    ((E j).obj.pointModuleValue (p := p) (A := A) (z ≫ c)).injective ?_
  rw [t.sheafHom_app a c _ z rfl rfl, ← t.hom_hom (z ≫ a) (z ≫ b) (z ≫ c) (by simp [h])
    (by simp [h']), ← t.sheafHom_app a b h z rfl rfl, ← t.sheafHom_app b c h' z rfl rfl,
    modulesPullHom_comp _ _ z rfl rfl rfl]
  rfl

variable (p) in
/-- Vector bundles on perfect schemes. -/
private noncomputable abbrev vectPerfect : LocallyDiscrete (PerfectQCQSScheme.{u} p)ᵒᵖ ⥤ᵖ Cat :=
  (Scheme.isPerfectQCQS p).ι.op.toPseudofunctor.comp vectPseudofunctor.{u}

/-- Underlying -/
private theorem vectPseudofunctor_pullHom_hom_hom {X₁ X₂ Y Y' : Scheme.{u}}
    {M₁ : vectPseudofunctor.obj (.mk (op X₁))} {M₂ : vectPseudofunctor.obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (vectPseudofunctor.map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      (vectPseudofunctor.map f₂.op.toLoc).toFunctor.obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (pullHom φ g gf₁ gf₂ hgf₁ hgf₂).hom.hom =
      modulesPullHom (M₁ := M₁.obj.obj) (M₂ := M₂.obj.obj) φ.hom.hom g gf₁ gf₂ hgf₁ hgf₂ := by
  have h : (pullHom φ g gf₁ gf₂ hgf₁ hgf₂).hom = pullHom (F := qcohPseudofunctor) (M₁ := M₁.obj)
      (M₂ := M₂.obj) φ.hom g gf₁ gf₂ hgf₁ hgf₂ := by
    subst hgf₁ hgf₂
    rfl
  exact ((congrArg InducedCategory.Hom.hom h).trans
    (qcohPseudofunctor_pullHom_hom _ _ _ _ _ _)).trans
      (modulesPullHom_eq_pullHom (M₁ := M₁.obj.obj) (M₂ := M₂.obj.obj) φ.hom.hom g gf₁ gf₂ hgf₁
        hgf₂).symm

/-- obj -/
private noncomputable def vectObj {X : κ → Scheme.{u}}
    (E : ∀ k, FiniteLocallyFreeSheaf (X k)) (k : κ) :
    vectPseudofunctor.obj (.mk (op (X k))) :=
  (vectPseudofunctorEquiv (X k)).inverse.obj (E k)

/-- The morphism of `sheafHom` in the category of vector bundles. -/
private noncomputable def vectHom (t : Transition (p := p) f E) {k l : κ}
    (a : T ⟶ X k) (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l) :
    (vectPseudofunctor.map a.op.toLoc).toFunctor.obj
        (vectObj E k) ⟶
      (vectPseudofunctor.map b.op.toLoc).toFunctor.obj
        (vectObj E l) :=
  ObjectProperty.homMk (ObjectProperty.homMk (t.sheafHom a b h))

private theorem vectHom_hom_hom (t : Transition (p := p) f E) {k l : κ}
    (a : T ⟶ X k) (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l) :
    (t.vectHom a b h).hom.hom = t.sheafHom a b h := rfl

private theorem pullHom_vectHom (t : Transition (p := p) f E) {k l : κ} (a : T ⟶ X k)
    (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l) (g : T' ⟶ T)
    (a' : T' ⟶ X k) (b' : T' ⟶ X l) (ha : g ≫ a = a') (hb : g ≫ b = b') :
    pullHom (F := vectPseudofunctor) (t.vectHom a b h) g a' b' ha hb =
      t.vectHom a' b' (by simp [← ha, ← hb, h]) :=
  ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    ((vectPseudofunctor_pullHom_hom_hom (t.vectHom a b h) _ _ _ _ _).trans
      (t.modulesPullHom_sheafHom a b h g a' b' ha hb)))

private theorem vectHom_self (t : Transition (p := p) f E) {k : κ} (a : T ⟶ X k) :
    t.vectHom a a rfl = 𝟙 _ :=
  ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (t.sheafHom_self a))

private theorem vectHom_comp (t : Transition (p := p) f E) {k l j : κ} (a : T ⟶ X k)
    (b : T ⟶ X l) (c : T ⟶ X j) (h : a ≫ f k = b ≫ f l)
    (h' : b ≫ f l = c ≫ f j) :
    t.vectHom a b h ≫ t.vectHom b c h' = t.vectHom a c (h.trans h') :=
  ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (t.sheafHom_comp a b c h h'))

section

variable [CompactSpace S] [QuasiSeparatedSpace S] [S.IsPerfect p] [∀ k, CompactSpace (X k)]
  [∀ k, QuasiSeparatedSpace (X k)] [∀ k, (X k).IsPerfect p]

variable (p) in
/-- objects -/
private abbrev perfectObj (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T] [T.IsPerfect p] :
    PerfectQCQSScheme.{u} p :=
  ⟨T, Scheme.isPerfectQCQS_iff.2 ⟨‹_›, ‹_›, ‹_›⟩⟩

private noncomputable def descentData (t : Transition (p := p) f E) :
    (vectPerfect p).DescentData fun k ↦
      (ObjectProperty.homMk (f k) : perfectObj p (X k) ⟶ perfectObj p S) where
  obj := vectObj E
  hom _ _ _ _ a b ha hb := t.vectHom a.hom b.hom congr(($(ha.trans hb.symm)).hom)
  pullHom_hom _ _ g _ _ _ _ _ a b ha hb a' b' ha' hb' :=
    (pullHom_toPseudofunctor_comp (F := vectPseudofunctor) (Scheme.isPerfectQCQS p).ι
      (t.vectHom a.hom b.hom congr(($(ha.trans hb.symm)).hom)) g a' b' ha' hb').trans
        (t.pullHom_vectHom a.hom b.hom _ g.hom a'.hom b'.hom _ _)
  hom_self _ _ _ a _ := t.vectHom_self a.hom
  hom_comp _ _ _ _ _ a b c _ _ _ := t.vectHom_comp a.hom b.hom c.hom _ _

/-- the extension -/
private noncomputable def schemeDescentData (t : Transition (p := p) f E) :
    vectPseudofunctor.DescentData f :=
  (Pseudofunctor.DescentData.compFunctor (Scheme.isPerfectQCQS p).ι vectPseudofunctor _).obj
    t.descentData

private theorem schemeDescentData_hom (t : Transition (p := p) f E) [CompactSpace T]
    [QuasiSeparatedSpace T] {k l : κ} (a : T ⟶ X k) (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l) :
    t.schemeDescentData.hom (a ≫ f k) a b rfl h.symm = t.vectHom a b h := by
  let a' : perfectObj p T ⟶ perfectObj p (X k) := ObjectProperty.homMk a
  let b' : perfectObj p T ⟶ perfectObj p (X l) := ObjectProperty.homMk b
  exact (Pseudofunctor.DescentData.compHom_eq_pullHom (F := vectPseudofunctor) t.descentData
    (a' ≫ ObjectProperty.homMk (f k)) a' b' rfl (ObjectProperty.hom_ext _ h.symm) (𝟙 _) a b
      (Category.id_comp _) (Category.id_comp _)).trans (pullHom_id (F := vectPseudofunctor) _)

private theorem exists_iso_schemeDescentData [Finite κ] (t : Transition (p := p) f E)
    (hf : IsVSurjective f) :
    ∃ N : vectPseudofunctor.obj (.mk (op S)),
      Nonempty ((vectPseudofunctor.toDescentData f).obj N ≅
        t.schemeDescentData) := by
  have := hf.isEquivalence_toDescentData_vectPseudofunctor p
  exact ⟨_, ⟨(vectPseudofunctor.toDescentData f).objObjPreimageIso
    t.schemeDescentData⟩⟩

/-- Effective descent. -/
private theorem exists_iso_of_obj_eq {C : Type*} [Category* C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {ι : Type*} {Z : C} {Y : ι → C} {g : ∀ k, Y k ⟶ Z}
    {D : F.DescentData g} {N : F.obj (.mk (op Z))} (e : (F.toDescentData g).obj N ≅ D)
    {W : ∀ k, F.obj (.mk (op (Y k)))} (hW : D.obj = W) :
    ∃ χ : ∀ k, ((F.toDescentData g).obj N).obj k ≅ W k,
      ∀ (T : C) (k l : ι) (a : T ⟶ Y k) (b : T ⟶ Y l) (sq : CommSq a b (g k) (g l))
        (φ : (F.map a.op.toLoc).toFunctor.obj (W k) ⟶ (F.map b.op.toLoc).toFunctor.obj (W l))
        (_ : D.hom (a ≫ g k) a b rfl sq.w.symm ≍ φ),
        (F.map a.op.toLoc).toFunctor.map (χ k).hom ≫ φ =
          ((F.toDescentData g).obj N).hom (a ≫ g k) a b rfl sq.w.symm ≫
            (F.map b.op.toLoc).toFunctor.map (χ l).hom := by
  subst hW
  refine ⟨fun k ↦ Pseudofunctor.DescentData.isoApp e k, fun T k l a b sq φ hφ ↦ ?_⟩
  rw [← eq_of_heq hφ]
  exact Pseudofunctor.DescentData.isoApp_hom_comm e (a ≫ g k) a b rfl sq.w.symm

private theorem exists_vect [Finite κ] (t : Transition (p := p) f E)
    (hf : IsVSurjective f) :
    ∃ (N : vectPseudofunctor.obj (.mk (op S)))
      (χ : ∀ k, ((vectPseudofunctor.toDescentData f).obj N).obj k ≅ vectObj E k),
      ∀ (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T] [T.IsPerfect p] (k l : κ)
        (a : T ⟶ X k) (b : T ⟶ X l) (sq : CommSq a b (f k) (f l)),
        (vectPseudofunctor.map a.op.toLoc).toFunctor.map (χ k).hom ≫ t.vectHom a b sq.w =
          ((vectPseudofunctor.toDescentData f).obj N).hom (a ≫ f k) a b rfl
            sq.w.symm ≫ (vectPseudofunctor.map b.op.toLoc).toFunctor.map (χ l).hom := by
  obtain ⟨N, ⟨e⟩⟩ := t.exists_iso_schemeDescentData hf
  obtain ⟨χ, hχ⟩ := exists_iso_of_obj_eq e (W := vectObj E) rfl
  exact ⟨N, χ, fun T _ _ _ k l a b sq ↦ hχ T k l a b sq _ (heq_of_eq (t.schemeDescentData_hom a b sq.w))⟩

/-- descends 2 -/
private theorem exists_sheaf [Finite κ] (t : Transition (p := p) f E)
    (hf : IsVSurjective f) :
    ∃ (N : FiniteLocallyFreeSheaf S)
      (χ : ∀ k, (Scheme.Modules.pullback (f k)).obj N.obj ≅ (E k).obj),
      ∀ (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T] [T.IsPerfect p] (k l : κ)
        (a : T ⟶ X k) (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l),
        (Scheme.Modules.pullback a).map (χ k).hom ≫ t.sheafHom a b h =
          (Scheme.Modules.pullbackCompIsoOfCommSq ⟨h⟩).hom.app N.obj ≫
            (Scheme.Modules.pullback b).map (χ l).hom := by
  obtain ⟨N, χ, hχ⟩ := t.exists_vect hf
  exact ⟨(vectPseudofunctorEquiv S).functor.obj N,
    fun k ↦ ((vectPseudofunctorEquiv (X k)).functor ⋙ ObjectProperty.ι _).mapIso (χ k),
    fun T _ _ _ k l a b h ↦ (vectPseudofunctor_toDescentData_obj_hom_comp_iff f
      ⟨h⟩ N (χ k).hom (χ l).hom (t.vectHom a b h)).mp (hχ T k l a b ⟨h⟩)⟩

omit [T.IsPerfect p] [Fact p.Prime] in
/-- change of points -/
private theorem restrict_pointModuleValue_of_eq (N : T.Modules) {A : PerfAlg.{u} p}
    {x y : Spec A.obj ⟶ T} (h : x = y) (h' : Spec.map (𝟙 A : A ⟶ A).hom ≫ x = y)
    (s : Γ((Scheme.Modules.pullback x).obj N, ⊤)) :
    ((pointModuleFunctor p T).obj N).restrict (𝟙 A) h' (N.pointModuleValue x s) =
      N.pointModuleValue y (((Scheme.Modules.pullbackCongr h).hom.app N).app ⊤ s) := by
  subst h
  exact PointModule.restrict_id _ _ _ _

private theorem hom_pointModuleValue (t : Transition (p := p) f E) {k l : κ} {A : PerfAlg.{u} p}
    (α : Spec A.obj ⟶ X k) (β : Spec A.obj ⟶ X l)
    (h : α ≫ f k = β ≫ f l) (s : Γ((Scheme.Modules.pullback α).obj (E k).obj, ⊤)) :
    t.hom α β h ((E k).obj.pointModuleValue α s) =
      (E l).obj.pointModuleValue β ((t.sheafHom α β h).app ⊤ s) := by
  rw [← t.sheafHom_app α β h (𝟙 _) (Category.id_comp _) (Category.id_comp _),
    modulesPullHom_id_left]

/-- descends 3 -/
private theorem exists_pointModule [Finite κ] (t : Transition (p := p) f E)
    (hf : IsVSurjective f) :
    ∃ (N : FiniteLocallyFreeSheaf S) (_ : ∀ r : ℕ, (∀ k z, (E k).rank z = r) → ∀ z, N.rank z = r)
      (θ : ∀ k, (PointModule.pullback (perfectPointsMap p (f k))).obj
        ((pointModuleFunctor p _).obj N.obj) ≅ (pointModuleFunctor p _).obj (E k).obj),
      ∀ (k l : κ) (A : PerfAlg.{u} p) (α : Spec A.obj ⟶ X k) (β : Spec A.obj ⟶ X l)
        (h : α ≫ f k = β ≫ f l)
        (h' : Spec.map (𝟙 A : A ⟶ A).hom ≫ α ≫ f k = β ≫ f l)
        (m : ((pointModuleFunctor p _).obj N.obj).value (α ≫ f k)),
        t.hom α β h (appAt (θ k).hom α m) = appAt (θ l).hom β
          (((pointModuleFunctor p _).obj N.obj).restrict (𝟙 A) h' m) := by
  obtain ⟨N, χ, hχ⟩ := t.exists_sheaf hf
  refine ⟨N, fun r hr z ↦ ?_, fun k ↦ (pointModuleFunctorPullbackIso p (f k)).app N.obj ≪≫
    (pointModuleFunctor p _).mapIso (χ k), fun k l A α β h h' m ↦ ?_⟩
  · obtain ⟨k, y, rfl⟩ := hf.exists_mem_range z
    rw [← N.rank_mk_pullback_obj_apply (f k)
      (Scheme.Modules.isFiniteLocallyFree_pullback (f k) N.property) y, ← hr k y]
    exact congr($(FiniteLocallyFreeSheaf.rank_eq_of_iso (E := ⟨_, _⟩) (χ k)) y)
  obtain ⟨s, rfl⟩ := (N.obj.pointModuleValue (α ≫ f k)).surjective m
  have hθ (k : κ) (α : Spec A.obj ⟶ X k)
      (s : Γ((Scheme.Modules.pullback (α ≫ f k)).obj N.obj, ⊤)) :
      appAt ((pointModuleFunctorPullbackIso p (f k)).app N.obj ≪≫
        (pointModuleFunctor p _).mapIso (χ k)).hom α (N.obj.pointModuleValue (α ≫ f k) s) =
      (E k).obj.pointModuleValue α (((Scheme.Modules.pullbackComp α (f k)).inv.app N.obj ≫
        (Scheme.Modules.pullback α).map (χ k).hom).app ⊤ s) :=
    (congrArg _ ((f k).appAt_pointModuleFunctorPullbackIso_hom N.obj α s)).trans
      ((χ k).hom.appAt_pointModuleFunctor_map α _)
  rw [restrict_pointModuleValue_of_eq _ h h']
  refine (congrArg _ (hθ k α s)).trans (Eq.trans ?_ (hθ l β _).symm)
  have key : ((Scheme.Modules.pullbackComp α (f k)).inv.app N.obj ≫
      (Scheme.Modules.pullback α).map (χ k).hom) ≫ t.sheafHom α β h =
      (Scheme.Modules.pullbackCongr h).hom.app N.obj ≫
        (Scheme.Modules.pullbackComp β (f l)).inv.app N.obj ≫
          (Scheme.Modules.pullback β).map (χ l).hom := by
    rw [Category.assoc, hχ (Spec A.obj) k l α β h, Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
    simp
  exact (t.hom_pointModuleValue α β h _).trans
    congr((E l).obj.pointModuleValue β (($key).app ⊤ s))

end

end Transition

end Transition

/-! ### vsurj -/

section Local

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G} {M : PointModule F}
  {A B C : PerfAlg.{u} p}

/-- A finite family of maps of rings which is jointly a v-cover gives a v-surjective family of
spectra. -/
private theorem isVSurjective_specMap {κ : Type} [Finite κ] {B : κ → PerfAlg.{u} p}
    (f : ∀ k, A ⟶ B k) (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) :
    IsVSurjective fun k ↦ Spec.map (f k).hom := by
  refine (isVSurjective_iff _).mpr fun V _ _ _ g ↦ ?_
  obtain ⟨k, h⟩ := RingHom.hasValuativeLift_pi_iff.mp
    ((RingHom.isVCover_iff_forall_hasValuativeLift _).mp hf V (Spec.preimage g).hom)
  obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', h⟩ := (RingHom.hasValuativeLift_iff _ _).mp h
  refine ⟨k, W, i₁, i₂, i₃, e, Spec.map (CommRingCat.ofHom ψ), he, he', ?_⟩
  rw [← Spec.map_preimage g, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext h)

/-! ### Local -/

/-- The map of functors `Spec B → F` given by a point `y ∈ F(B)`. -/
private noncomputable def pointMap (y : F.obj B) : perfectPoints p (Spec B.obj) ⟶ F where
  app C := ↾fun z : Spec C.obj ⟶ Spec B.obj ↦ F.map (ObjectProperty.homMk (Spec.preimage z)) y
  naturality C C' c := by
    ext z
    have h : ObjectProperty.homMk (Spec.preimage (Spec.map c.hom ≫ z)) =
        (ObjectProperty.homMk (Spec.preimage z) : B ⟶ C) ≫ c :=
      ObjectProperty.hom_ext _ (Spec.map_injective (by simp))
    exact (congrArg (fun a ↦ F.map a y) h).trans (by simp)

private theorem pointMap_app (y : F.obj B) (z : Spec C.obj ⟶ Spec B.obj) :
    (pointMap y).app C z = F.map (ObjectProperty.homMk (Spec.preimage z)) y := rfl

private theorem pointMap_app_specMap (y : F.obj B) (b : B ⟶ C) :
    (pointMap y).app C (Spec.map b.hom) = F.map b y :=
  congrArg (fun a ↦ F.map a y) (ObjectProperty.hom_ext _ (Spec.preimage_map b.hom))

variable (D : DescentDatum η M)

private theorem map_app_eq {ι : Type*} {R : ι → PerfAlg.{u} p} {x : G.obj A} (f : ∀ k, A ⟶ R k)
    (y : ∀ k, F.obj (R k)) (hy : ∀ k, G.map (f k) x = η.app _ (y k)) {k l : ι}
    {α : Spec C.obj ⟶ Spec (R k).obj} {β : Spec C.obj ⟶ Spec (R l).obj}
    (h : α ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom) :
    η.app C ((pointMap (y k)).app C α) = η.app C ((pointMap (y l)).app C β) := by
  have H (k : ι) (α : Spec C.obj ⟶ Spec (R k).obj) : η.app C ((pointMap (y k)).app C α) =
      G.map (ObjectProperty.homMk (Spec.preimage (α ≫ Spec.map (f k).hom))) x := by
    rw [pointMap_app, η.naturality_apply, ← hy, ← G.map_comp_apply]
    refine congrArg (fun a ↦ G.map a x) (ObjectProperty.hom_ext _ (Spec.map_injective ?_))
    simp
  rw [H, H, h]

/-- iso on values -/
private noncomputable def pointEquiv {y : F.obj B} {N : PointModule (perfectPoints p (Spec B.obj))}
    (i : N ≅ (PointModule.pullback (pointMap y)).obj M) (α : Spec C.obj ⟶ Spec B.obj) :
    N.value α ≃ₗ[C.obj] M.value ((pointMap y).app C α) :=
  .ofBijective (appAt i.hom α).hom (bijective_appAt_hom i α)

private theorem pointEquiv_restrict {y : F.obj B} {N : PointModule (perfectPoints p (Spec B.obj))}
    (i : N ≅ (PointModule.pullback (pointMap y)).obj M) (c : A ⟶ C) {α : Spec A.obj ⟶ Spec B.obj}
    {α' : Spec C.obj ⟶ Spec B.obj} (h : Spec.map c.hom ≫ α = α')
    (h' : F.map c ((pointMap y).app A α) = (pointMap y).app C α') (m : N.value α) :
    pointEquiv i α' (N.restrict c h m) = M.restrict c h' (pointEquiv i α m) :=
  (appAt_restrict i.hom c h m).trans (restrict_pullback (pointMap y) M c h _)

private theorem map_pointMap_app (y : F.obj B) (c : A ⟶ C) {α : Spec A.obj ⟶ Spec B.obj}
    {α' : Spec C.obj ⟶ Spec B.obj} (h : Spec.map c.hom ≫ α = α') :
    F.map c ((pointMap y).app A α) = (pointMap y).app C α' :=
  ((pointMap y).naturality_apply c α).symm.trans (congrArg _ h)

private theorem hom_restrict_eq (c : A ⟶ B) {v v' : F.obj A} {w w' : F.obj B}
    (hv : F.map c v = w) (hv' : F.map c v' = w') (h : η.app A v = η.app A v')
    (h' : η.app B w = η.app B w') (m : M.value v) :
    D.hom w w' h' (M.restrict c hv m) = M.restrict c hv' (D.hom v v' h m) := by
  subst hv hv'
  exact (D.restrict_hom c v v' h h' m).symm

variable {ι : Type} {R : ι → PerfAlg.{u} p} {x : G.obj A} {f : ∀ k, A ⟶ R k}
  {y : ∀ k, F.obj (R k)} (hy : ∀ k, G.map (f k) x = η.app _ (y k))
  {E : ∀ k, FiniteLocallyFreeSheaf (Spec (R k).obj)}

private noncomputable def transitionHom
    (i : ∀ k, (pointModuleFunctor p _).obj (E k).obj ≅ (PointModule.pullback (pointMap (y k))).obj M)
    {k l : ι} (α : Spec C.obj ⟶ Spec (R k).obj)
    (β : Spec C.obj ⟶ Spec (R l).obj) (h : α ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom) :
    ((pointModuleFunctor p _).obj (E k).obj).value α →ₗ[C.obj]
      ((pointModuleFunctor p _).obj (E l).obj).value β :=
  (pointEquiv (i l) β).symm.toLinearMap ∘ₗ (D.hom _ _ (map_app_eq f y hy h)).hom ∘ₗ
    (pointEquiv (i k) α).toLinearMap

private theorem pointEquiv_transitionHom
    (i : ∀ k, (pointModuleFunctor p _).obj (E k).obj ≅ (PointModule.pullback (pointMap (y k))).obj M)
    {k l : ι} (α : Spec C.obj ⟶ Spec (R k).obj)
    (β : Spec C.obj ⟶ Spec (R l).obj) (h : α ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom)
    (m : ((pointModuleFunctor p _).obj (E k).obj).value α) :
    pointEquiv (i l) β (transitionHom D hy i α β h m) =
      D.hom _ _ (map_app_eq f y hy h) (pointEquiv (i k) α m) :=
  (pointEquiv (i l) β).apply_symm_apply _

variable [Fact p.Prime]

private noncomputable def transition
    (i : ∀ k, (pointModuleFunctor p _).obj (E k).obj ≅ (PointModule.pullback (pointMap (y k))).obj M) :
    Transition (p := p) (fun k ↦ Spec.map (f k).hom) E where
  hom α β h := transitionHom D hy i α β h
  restrict_hom {k l _ _} c α β h α' β' h' hα hβ m := by
    refine (pointEquiv (i l) β').injective
      ((pointEquiv_transitionHom D hy i α' β' h' _).trans ?_)
    refine (congrArg _ (pointEquiv_restrict (i k) c hα (map_pointMap_app _ c hα) m)).trans ?_
    refine (hom_restrict_eq D c _ (map_pointMap_app _ c hβ) (map_app_eq f y hy h) _ _).trans ?_
    refine Eq.trans ?_ (pointEquiv_restrict (i l) c hβ (map_pointMap_app _ c hβ) _).symm
    exact congrArg _ (pointEquiv_transitionHom D hy i α β h m).symm
  hom_self {k _} α m := (pointEquiv (i k) α).injective <|
    (pointEquiv_transitionHom D hy i α α rfl m).trans (D.hom_self _ _)
  hom_hom {k l j _} α β γ h h' m := (pointEquiv (i j) γ).injective <| by
    refine (pointEquiv_transitionHom D hy i β γ h' _).trans
      (Eq.trans ?_ (pointEquiv_transitionHom D hy i α γ _ m).symm)
    exact (congrArg _ (pointEquiv_transitionHom D hy i α β h m)).trans (D.hom_hom _ _ _ _ _ _)

private theorem exists_descended [Finite ι] (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    {r : ℕ} (hM : M.IsVectorBundle r) :
    ∃ (N : PointModule (perfectPoints p (Spec A.obj))) (_ : N.IsVectorBundle r)
      (j : ∀ k, (PointModule.pullback (perfectPointsMap p (Spec.map (f k).hom))).obj N ≅
        (PointModule.pullback (pointMap (y k))).obj M),
      ∀ (k l : ι) (C : PerfAlg.{u} p) (α : Spec C.obj ⟶ Spec (R k).obj)
        (β : Spec C.obj ⟶ Spec (R l).obj) (h : α ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom)
        (h' : Spec.map (𝟙 C : C ⟶ C).hom ≫ α ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom)
        (m : N.value (α ≫ Spec.map (f k).hom)),
        pointEquiv (j l) β (N.restrict (𝟙 C) h' m) =
          D.hom _ _ (map_app_eq f y hy h) (pointEquiv (j k) α m) := by
  choose E hE i using fun k ↦ exists_pointModuleFunctor_iso _ (hM.pullback (pointMap (y k)))
  let i (k) := (i k).some
  obtain ⟨N, hN, θ, hθ⟩ := (transition D hy i).exists_pointModule (isVSurjective_specMap f hf)
  refine ⟨_, isVectorBundle_pointModuleFunctor N (hN r hE), fun k ↦ θ k ≪≫ i k,
    fun k l C α β h h' m ↦ ?_⟩
  exact (congrArg (pointEquiv (i l) β) (hθ k l C α β h h' m).symm).trans
    (pointEquiv_transitionHom D hy i α β h _)

include hy in
private theorem exists_descended' [Finite ι] (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    {r : ℕ} (hM : M.IsVectorBundle r) :
    ∃ (N : PointModule (perfectPoints p (Spec A.obj))) (_ : N.IsVectorBundle r)
      (j : ∀ k, (PointModule.pullback (perfectPointsMap p (Spec.map (f k).hom))).obj N ≅
        (PointModule.pullback (pointMap (y k))).obj M),
      ∀ (k l : ι) (B C : PerfAlg.{u} p) (c : B ⟶ C) (α : Spec B.obj ⟶ Spec (R k).obj)
        (β : Spec C.obj ⟶ Spec (R l).obj)
        (h : Spec.map c.hom ≫ α ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom)
        (h' : G.map c (η.app B ((pointMap (y k)).app B α)) = η.app C ((pointMap (y l)).app C β))
        (m : N.value (α ≫ Spec.map (f k).hom)),
        pointEquiv (j l) β (N.restrict c h m) = D.restrict c h' (pointEquiv (j k) α m) := by
  obtain ⟨N, hN, j, hj⟩ := exists_descended D hy hf hM
  refine ⟨N, hN, j, fun k l B C c α β h h' m ↦ ?_⟩
  -- Pull back `α` to `C` first, and compare over `C`.
  have h₁ : (Spec.map c.hom ≫ α) ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom := by
    rw [Category.assoc, h]
  have h₂ : Spec.map c.hom ≫ α ≫ Spec.map (f k).hom =
      (Spec.map c.hom ≫ α) ≫ Spec.map (f k).hom := (Category.assoc _ _ _).symm
  have h₃ : Spec.map (𝟙 C : C ⟶ C).hom ≫ (Spec.map c.hom ≫ α) ≫ Spec.map (f k).hom =
      β ≫ Spec.map (f l).hom := by rw [h₁]; exact perfectPoints p _ |>.map_id_apply _ _
  refine (congrArg _ (N.restrict_restrict_of_comp_eq (Category.comp_id c) h₂ h₃ h m).symm).trans ?_
  refine (hj k l C (Spec.map c.hom ≫ α) β h₁ h₃ _).trans (Eq.trans (congrArg _ ?_)
    (D.restrict_eq_hom_restrict c (map_pointMap_app (y k) c rfl) h' _ _).symm)
  exact (congrArg _ (restrict_pullback (perfectPointsMap p (Spec.map (f k).hom)) N c rfl m).symm).trans
    (pointEquiv_restrict (j k) c rfl _ m)

/-- change of point -/
private noncomputable def valueCongr (N : PointModule F) {x y : F.obj A} (h : x = y) :
    N.value x ≃ₗ[A.obj] N.value y := by
  subst h
  exact LinearEquiv.refl _ _

omit [Fact p.Prime] in
private theorem valueCongr_restrict (N : PointModule F) (c : A ⟶ B) {v v' : F.obj A}
    {w w' : F.obj B} (hv : v = v') (hw : w = w') (h : F.map c v = w) (h' : F.map c v' = w')
    (m : N.value v) :
    valueCongr N hw (N.restrict c h m) = N.restrict c h' (valueCongr N hv m) := by
  subst hv hw
  rfl

omit [Fact p.Prime] in
private theorem valueCongr_restrict_datum (c : A ⟶ B) {v v' : F.obj A}
    {w w' : F.obj B} (hv : v = v') (hw : w = w') (h : G.map c (η.app A v) = η.app B w)
    (h' : G.map c (η.app A v') = η.app B w') (m : M.value v) :
    valueCongr M hw (D.restrict c h m) = D.restrict c h' (valueCongr M hv m) := by
  subst hv hw
  rfl

/-- The points of the spectrum of `A`. -/
private noncomputable def coyonedaMap (A : PerfAlg.{u} p) :
    coyoneda.obj (op A) ⟶ perfectPoints p (Spec A.obj) where
  app C := ↾fun q : A ⟶ C ↦ Spec.map q.hom
  naturality C C' c := by
    ext q
    exact Spec.map_comp _ _

include hy in
private theorem exists_localModel [Finite ι] (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    {r : ℕ} (hM : M.IsVectorBundle r) : Nonempty (D.LocalModel x r) := by
  obtain ⟨N, hN, j, hj⟩ := exists_descended' D hy hf hM
  have hq {C : PerfAlg.{u} p} {k : ι} {b : R k ⟶ C} {q : A ⟶ C} (h : f k ≫ b = q) :
      Spec.map q.hom = Spec.map b.hom ≫ Spec.map (f k).hom := by
    rw [← h, ← Spec.map_comp]
    rfl
  refine ⟨⟨ι, R, f, hf, y, hy, (PointModule.pullback (coyonedaMap A)).obj N, hN.pullback _,
    fun k C b q h ↦ (valueCongr N (hq h)).trans ((pointEquiv (j k) (Spec.map b.hom)).trans
      (valueCongr M (pointMap_app_specMap (y k) b))),
    fun {k l B C b b' q q'} h h' c hc hG m ↦ ?_⟩⟩
  have h₁ : Spec.map c.hom ≫ Spec.map q.hom = Spec.map q'.hom := by
    rw [← hc, ← Spec.map_comp]
    rfl
  have h₂ : Spec.map c.hom ≫ Spec.map b.hom ≫ Spec.map (f k).hom =
      Spec.map b'.hom ≫ Spec.map (f l).hom := by rw [← hq h, ← hq h', h₁]
  have h₃ : G.map c (η.app B ((pointMap (y k)).app B (Spec.map b.hom))) =
      η.app C ((pointMap (y l)).app C (Spec.map b'.hom)) := by
    rwa [pointMap_app_specMap, pointMap_app_specMap]
  have key : valueCongr M (pointMap_app_specMap (y l) b') (pointEquiv (j l) (Spec.map b'.hom)
      (valueCongr N (hq h') (N.restrict c h₁ m))) =
      D.restrict c hG (valueCongr M (pointMap_app_specMap (y k) b)
        (pointEquiv (j k) (Spec.map b.hom) (valueCongr N (hq h) m))) := by
    refine Eq.trans (congrArg _ ?_) (valueCongr_restrict_datum D c _ _ h₃ hG _)
    exact (congrArg _ (valueCongr_restrict N c (hq h) (hq h') h₁ h₂ m)).trans
      (hj k l B C c (Spec.map b.hom) (Spec.map b'.hom) h₂ h₃ _)
  exact (congrArg _ (restrict_pullback (coyonedaMap A) N c hc m)).trans key

end Local

/-- Main -/
theorem exists_descent {p : ℕ} [Fact p.Prime] {F G : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G}
    (hη : ∀ (A : PerfAlg.{u} p) (x : G.obj A), ∃ (κ : Type) (_ : _root_.Finite κ) (B : κ → PerfAlg.{u} p)
    (f : ∀ k, A ⟶ B k), (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
      ∀ k, ∃ y : F.obj (B k), η.app (B k) y = G.map (f k) x) {M : PointModule F}
    (D : DescentDatum η M) {r : ℕ} (hM : M.IsVectorBundle r) :
    ∃ (N : PointModule G) (_ : N.IsVectorBundle r) (θ : (PointModule.pullback η).obj N ≅ M),
      ∀ {A : PerfAlg.{u} p} (y y' : F.obj A) (h : η.app A y = η.app A y')
        (h' : G.map (𝟙 A) (η.app A y) = η.app A y') (m : N.value (η.app A y)),
        appAt θ.hom y' (N.restrict (𝟙 A) h' m) = D.hom y y' h (appAt θ.hom y m) := by
  refine D.exists_iso_of_forall_localModel hM fun A x ↦ ?_
  obtain ⟨κ, _, B, f, hf, hy⟩ := hη A x
  choose y hy using hy
  exact exists_localModel D (y := y) (fun k ↦ (hy k).symm) hf hM

end TauCeti.PointModule
