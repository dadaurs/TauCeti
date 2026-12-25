import SheafPerf
import Site

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

noncomputable section

namespace PerfSite

variable (p : ℕ) [Fact p.Prime]

/-- perfect qcqs schemes, with morphisms lifted to the universe of the objects -/
abbrev Big := ULiftHom.{u + 1} (PerfectQCQSScheme.{u} p)

abbrev down : Big.{u} p ⥤ PerfectQCQSScheme.{u} p :=
  (ULiftHom.equiv (C := PerfectQCQSScheme.{u} p)).inverse

/-- the v-topology on the hom-lifted category -/
def J : GrothendieckTopology (Big.{u} p) :=
  (down p).inducedTopology (PerfectQCQSScheme.vTopology p)

example : HasPullbacks (PerfectQCQSScheme.{u} p) := inferInstance
instance : HasPullbacks (Big.{u} p) :=
  Adjunction.hasLimitsOfShape_of_equivalence (down p)
example : HasSheafify (J.{u} p) AddCommGrpCat.{u+1} := inferInstance
example : EnoughInjectives (Sheaf (J.{u} p) AddCommGrpCat.{u+1}) := inferInstance
instance : HasExt.{u+1} (Sheaf (J.{u} p) AddCommGrpCat.{u+1}) := hasExt_of_enoughInjectives _
instance (X : Big.{u} p) : HasFiniteProducts (Over X) := by
  have := Over.ConstructProducts.over_binaryProduct_of_pullback (B := X)
  have := Over.over_hasTerminal X
  exact hasFiniteProducts_of_has_binary_and_terminal
instance (X : Big.{u} p) (Y : Over X) : HasFiniteProducts (Over Y) := by
  have := Over.ConstructProducts.over_binaryProduct_of_pullback (B := Y)
  have := Over.over_hasTerminal Y
  exact hasFiniteProducts_of_has_binary_and_terminal
example (X : Big.{u} p) : HasSheafify ((J.{u} p).over X) AddCommGrpCat.{u+1} := inferInstance
example (X : Big.{u} p) : EnoughInjectives (Sheaf ((J.{u} p).over X) AddCommGrpCat.{u+1}) := inferInstance

instance (X : Big.{u} p) : (Over.post (X := X) (down p)).IsEquivalence := inferInstance

instance : Functor.IsDenseSubsite (J.{u} p) (PerfectQCQSScheme.vTopology p) (down p) :=
  inferInstanceAs (Functor.IsDenseSubsite
    ((down p).inducedTopology (PerfectQCQSScheme.vTopology p)) _ (down p))

theorem isContinuous_post_down (X : Big.{u} p) : (Over.post (X := X) (down p)).IsContinuous
    ((J.{u} p).over X) ((PerfectQCQSScheme.vTopology p).over ((down p).obj X)) := by
  have h : CoverPreserving (J.{u} p) (PerfectQCQSScheme.vTopology p) (down p) :=
    Functor.IsDenseSubsite.coverPreserving _ _ _
  exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _) (h.overPost X)

variable {p}

/-- sections of the pullbacks of `N`, in the universe where sheafification exists -/
def bundlePresheaf (X : Big.{u} p) (N : (ULiftHom.objDown X).obj.Modules) :
    (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (Over.post (X := X) (down p)).op ⋙ sectionsPresheaf (ULiftHom.objDown X) N ⋙
    AddCommGrpCat.uliftFunctor.{u + 1}

theorem isSheaf_bundlePresheaf (X : Big.{u} p) (N : (ULiftHom.objDown X).obj.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree _ N) :
    Presheaf.IsSheaf ((J.{u} p).over X) (bundlePresheaf X N) := by
  have := isContinuous_post_down p X
  have h := isSheaf_sectionsPresheaf (ULiftHom.objDown X) N hN
  have : (Over.post (X := X) (down p)).IsContinuous ((J.{u} p).over X)
    ((PerfectQCQSScheme.vTopology p).over (ULiftHom.objDown X)) := this
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{u + 1}),
    isSheaf_iff_isSheaf_of_type]
  rw [isSheaf_iff_isSheaf_of_type] at h
  have h' := Functor.op_comp_isSheaf_of_isSheaf_type (F := Over.post (X := X) (down p))
    (J := (J.{u} p).over X) h
  have h'' : Presieve.IsSheaf ((J.{u} p).over X) (((Over.post (X := X) (down p)).op ⋙
      sectionsPresheaf (ULiftHom.objDown X) N ⋙ forget AddCommGrpCat.{u}) ⋙
        CategoryTheory.uliftFunctor.{u + 1, u}) := Presieve.isSheaf_comp_uliftFunctor _ h'
  refine Presieve.isSheaf_iso _ ?_ h''
  exact NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- the v-sheaf of sections of a vector bundle on a perfect scheme -/
def bundleSheaf (X : Big.{u} p) (N : (ULiftHom.objDown X).obj.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree _ N) :
    Sheaf ((J.{u} p).over X) AddCommGrpCat.{u + 1} := ⟨_, isSheaf_bundlePresheaf X N hN⟩

/-- the affine objects of a slice -/
def isAffineOver (X : Big.{u} p) : ObjectProperty (Over X) := fun Y ↦
  IsAffine (ULiftHom.objDown Y.left).obj

instance (X : Big.{u} p) : HasExt.{u + 1} (Sheaf ((J.{u} p).over X) AddCommGrpCat.{u + 1}) :=
  hasExt_of_enoughInjectives _
instance (X : Big.{u} p) (Y : Over X) :
    HasExt.{u + 1} (Sheaf (((J.{u} p).over X).over Y) AddCommGrpCat.{u + 1}) :=
  hasExt_of_enoughInjectives _

/-- Cartan's criterion applies on the slice itself. -/
theorem subsingleton_H'_bundleSheaf (X : Big.{u} p) (N : (ULiftHom.objDown X).obj.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree _ N) (n : ℕ) (Y : Over X)
    (hY : isAffineOver X Y) : Subsingleton ((bundleSheaf X N hN).H' (n + 1) Y) := by
  refine TauCeti.CategoryTheory.subsingleton_H'_succ_of_forall_cech_exactAt (isAffineOver X)
    (bundleSheaf X N hN) ?_ n Y hY
  intro Y hY S hS
  sorry

/-- T2 -/
theorem subsingleton_H_bundleSheaf (X : Big.{u} p) [IsAffine (ULiftHom.objDown X).obj]
    (N : (ULiftHom.objDown X).obj.Modules) (hN : Scheme.Modules.isFiniteLocallyFree _ N) (n : ℕ) :
    Subsingleton ((bundleSheaf X N hN).H (n + 1)) := sorry

/-- degree zero -/
def H_zero_equiv (X : Big.{u} p) (N : (ULiftHom.objDown X).obj.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree _ N) :
    (bundleSheaf X N hN).H 0 ≃+ Γ(N, ⊤) := sorry

end PerfSite
end
