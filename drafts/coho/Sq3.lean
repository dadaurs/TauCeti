module
public import Mathlib
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
universe u
noncomputable section
namespace AlgebraicGeometry.Scheme.Modules
variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

/-- `M ⟶ g_* g^* M` -/
abbrev res {S T : Scheme.{u}} (g : T ⟶ S) (M : S.Modules) :
    M ⟶ (pushforward g).obj ((pullback g).obj M) :=
  (pullbackPushforwardAdjunction g).unit.app M

lemma res_app_apply {S T : Scheme.{u}} (g : T ⟶ S) (M : S.Modules) (V : S.Opens) (s : Γ(M, V)) :
    (res g M).app V s = g.pullbackSections M V s :=
  (Scheme.Hom.pullbackSections_apply _ _ _ _).symm

/-- the identification `q^* i^* P ≅ e^* f^* P` -/
abbrev squareIso (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    (pullback q).obj ((pullback i).obj P) ≅ (pullback e).obj ((pullback f).obj P) :=
  (pullbackCompIsoOfCommSq ⟨w.symm⟩).app P

lemma squareIso_naturality (w : e ≫ f = q ≫ i) {P P' : Y.Modules} (a : P ⟶ P') :
    (pullback q).map ((pullback i).map a) ≫ (squareIso w P').hom =
      (squareIso w P).hom ≫ (pullback e).map ((pullback f).map a) :=
  (pullbackCompIsoOfCommSq ⟨w.symm⟩).hom.naturality a

/-- the restriction `i_* i^* P ⟶ f_* e_* e^* f^* P` -/
def resSquare (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    (pushforward i).obj ((pullback i).obj P) ⟶
      (pushforward f).obj ((pushforward e).obj ((pullback e).obj ((pullback f).obj P))) :=
  (pushforward i).map (res q ((pullback i).obj P) ≫ (pushforward q).map (squareIso w P).hom) ≫
    (pushforwardComp q i).hom.app _ ≫ (pushforwardCongr w.symm).hom.app _ ≫
      (pushforwardComp e f).inv.app _

lemma preimage_le_of_comp_eq (w : e ≫ f = q ≫ i) (V : Y.Opens) :
    e ⁻¹ᵁ f ⁻¹ᵁ V ≤ q ⁻¹ᵁ i ⁻¹ᵁ V :=
  (TauCeti.AlgebraicGeometry.preimage_preimage_eq_of_comp_eq w V).ge

/-- on sections, `resSquare` is `squareIso ∘ q^*` -/
lemma resSquare_app_apply (w : e ≫ f = q ≫ i) (P : Y.Modules) (V : Y.Opens)
    (s : Γ((pullback i).obj P, i ⁻¹ᵁ V)) :
    (resSquare w P).app V s = (squareIso w P).hom.app (e ⁻¹ᵁ f ⁻¹ᵁ V)
      (q.pullbackSectionsLE _ (i ⁻¹ᵁ V) (e ⁻¹ᵁ f ⁻¹ᵁ V) (preimage_le_of_comp_eq w V) s) := by
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  refine Eq.trans ?_ ((squareIso w P).hom.naturality_apply _ _).symm
  simp only [resSquare, Scheme.Modules.Hom.comp_app, pushforwardComp_hom_app_app,
    pushforwardComp_inv_app_app, pushforwardCongr_hom_app_app, Scheme.Hom.pullbackSections_apply]
  rfl

lemma resSquare_naturality (w : e ≫ f = q ≫ i) {P P' : Y.Modules} (a : P ⟶ P') :
    (pushforward i).map ((pullback i).map a) ≫ resSquare w P' = resSquare w P ≫
      (pushforward f).map ((pushforward e).map ((pullback e).map ((pullback f).map a))) := by
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext s
  have h₁ := resSquare_app_apply w P' V (((pullback i).map a).app (i ⁻¹ᵁ V) s)
  have h₂ := resSquare_app_apply w P V s
  have h₃ := q.pullbackSectionsLE_naturality _ _ _ (preimage_le_of_comp_eq w V)
    ((pullback i).map a) s
  have h₄ := congrArg (fun φ ↦ φ.app (e ⁻¹ᵁ f ⁻¹ᵁ V)
    (q.pullbackSectionsLE _ (i ⁻¹ᵁ V) _ (preimage_le_of_comp_eq w V) s)) (squareIso_naturality w a)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h₄ ⊢
  exact h₁.trans (((congrArg _ h₃).symm.trans h₄).trans (congrArg _ h₂.symm))

theorem res_comp_map_res (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    res f P ≫ (pushforward f).map (res e ((pullback f).obj P)) = res i P ≫ resSquare w P := by
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext s
  have h := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE ⟨w.symm⟩ P V _ le_rfl _ le_rfl
    (e ⁻¹ᵁ f ⁻¹ᵁ V) (preimage_le_of_comp_eq w V) le_rfl s
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self,
    Scheme.Hom.pullbackSectionsLE_self] at h
  have h₂ := resSquare_app_apply w P V (i.pullbackSections P V s)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, res_app_apply]
  refine Eq.trans ?_ (h.symm.trans h₂.symm)
  exact res_app_apply e _ (f ⁻¹ᵁ V) _

end AlgebraicGeometry.Scheme.Modules

open Scheme.Modules in
/-- pullback on cohomology along a composite -/
theorem AlgebraicGeometry.Scheme.Hom.cohomologyPullback_comp {X W Z : Scheme.{u}} (a : Z ⟶ W)
    (b : W ⟶ X) (M : X.Modules) (n : ℕ) (x : Cohomology M n) :
    (a ≫ b).cohomologyPullback M n x = cohomologyMap ((pullbackComp a b).hom.app M) n
      (a.cohomologyPullback _ n (b.cohomologyPullback M n x)) := by
  obtain ⟨y, rfl⟩ : ∃ y, (cohomologyOnTopIso M n).hom y = x :=
    (ConcreteCategory.bijective_of_isIso (cohomologyOnTopIso M n).hom).2 x
  have h1 := (a ≫ b).cohomologyOnTopIso_hom_cohomologyOnPullback M n y
  have h2 := b.cohomologyOnTopIso_hom_cohomologyOnPullback M n y
  have h3 := a.cohomologyOnTopIso_hom_cohomologyOnPullback _ n (b.cohomologyOnPullback M n ⊤ y)
  have h4 : (a ≫ b).cohomologyOnPullback M n ⊤ y =
      cohomologyOnMap ((pullbackComp a b).hom.app M) n ⊤
        (a.cohomologyOnPullback _ n ⊤ (b.cohomologyOnPullback M n ⊤ y)) := by
    rw [Scheme.Hom.cohomologyOnPullback_comp]; rfl
  rw [← h1, ← h2]
  refine (congrArg _ h4).trans ?_
  refine (cohomologyOnTopIso_hom_cohomologyOnMap _ ((pullbackComp a b).hom.app M) n _).trans ?_
  rw [cohomologyFunctor_map]
  exact congrArg (cohomologyMap ((pullbackComp a b).hom.app M) n) h3
#print axioms AlgebraicGeometry.Scheme.Hom.cohomologyPullback_comp
#print axioms AlgebraicGeometry.Scheme.Modules.res_comp_map_res
#print axioms AlgebraicGeometry.Scheme.Modules.resSquare_naturality
