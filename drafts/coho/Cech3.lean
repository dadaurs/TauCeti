module
public import Mathlib
import TauCeti.CategoryTheory.Limits.Lattice
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Leray
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Over
public import TauCeti.Topology.Sheaves.Leray.Basic
public import TauCeti.CategoryTheory.Sites.Over.Basic
@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti TauCeti.CategoryTheory

universe u
noncomputable section
namespace Cech3

/-- the Čech differential in coordinates, for a presheaf of abelian groups on opens -/
def cechD {X : TopCat.{u}} (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) {ι : Type u} (U : ι → Opens X)
    (n : ℕ) : (∀ σ : Fin (n + 1) → ι, P.obj (op (⨅ k, U (σ k)))) →+
      (∀ τ : Fin (n + 2) → ι, P.obj (op (⨅ k, U (τ k)))) :=
  ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • AddMonoidHom.mk' (fun x τ ↦
    P.map (homOfLE (le_iInf fun k ↦ iInf_le (fun j ↦ U (τ j)) (m.succAbove k))).op
      (x (τ ∘ m.succAbove))) (fun x y ↦ by ext; simp)

variable {X : TopCat.{u}} (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) {ι : Type u} (U : ι → Opens X)

lemma cechD_apply (n : ℕ) (x) (τ : Fin (n + 2) → ι) : cechD P U n x τ =
    ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
      P.map (homOfLE (le_iInf fun k ↦ iInf_le (fun j ↦ U (τ j)) (m.succAbove k))).op
        (x (τ ∘ m.succAbove)) := by
  rw [cechD, AddMonoidHom.finsetSum_apply, Finset.sum_apply]
  rfl

/-- the product of opens is the infimum -/
def isoInf {n : ℕ} (σ : Fin n → ι) : (∏ᶜ fun k ↦ U (σ k)) ≅ ⨅ k, U (σ k) where
  hom := homOfLE (le_iInf fun k ↦ (Pi.π (fun k ↦ U (σ k)) k).le)
  inv := Pi.lift fun k ↦ homOfLE (iInf_le _ k)

/-- coordinates of Čech cochains -/
def coord (n : ℕ) : ((cechComplexFunctor U).obj P).X n ≃+
    ∀ σ : Fin (n + 1) → ι, P.obj (op (⨅ k, U (σ k))) :=
  (cechXIso U P n).addCommGroupIsoToAddEquiv.trans <|
    AddEquiv.mk' ((Concrete.productEquiv _).trans
      (Equiv.piCongrRight fun σ ↦ (P.mapIso (isoInf U σ).op).addCommGroupIsoToAddEquiv.symm.toEquiv))
      fun x y ↦ funext fun σ ↦ by simp

lemma coord_apply (n : ℕ) (x : ((cechComplexFunctor U).obj P).X n) (σ : Fin (n + 1) → ι) :
    coord P U n x σ = P.map (isoInf U σ).inv.op (Pi.π (fun σ : Fin (n + 1) → ι ↦
      P.obj (op (∏ᶜ fun k ↦ U (σ k)))) σ ((cechXIso U P n).hom x)) := by
  exact congrArg _ (Concrete.productEquiv_apply_apply _ _ _)

lemma coord_d (n : ℕ) (x : ((cechComplexFunctor U).obj P).X n) :
    coord P U (n + 1) (((cechComplexFunctor U).obj P).d n (n + 1) x) = cechD P U n (coord P U n x) := by
  funext τ
  rw [coord_apply, cechD_apply]
  have h := ConcreteCategory.congr_hom (cechComplexFunctor_obj_d_comp_cechXIso_hom_π U P n τ) x
  simp only [ConcreteCategory.comp_apply] at h
  rw [h]
  have hs (y : ((cechComplexFunctor U).obj P).X n) (g : Fin (n + 2) → (((cechComplexFunctor U).obj P).X n ⟶ P.obj (op (∏ᶜ fun k ↦ U (τ k))))) :
      (∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • g m) y =
        ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • g m y := by
    change (∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • g m).hom y = _
    rw [show (∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • g m).hom =
      ∑ m : Fin (n + 2), ((-1 : ℤ) ^ (m : ℕ) • g m).hom from map_sum AddCommGrpCat.homAddEquiv _ _,
      AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_zsmul, coord_apply]
  congr 1
  have hP {A B C : (Opens X)ᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) (y : P.obj A) :
      P.map g (P.map f y) = P.map (f ≫ g) y := by rw [P.map_comp]; rfl
  simp only [ConcreteCategory.comp_apply]
  refine (hP _ _ _).trans (Eq.trans ?_ (hP (isoInf U (τ ∘ m.succAbove)).inv.op
    (homOfLE (le_iInf fun k ↦ iInf_le (fun j ↦ U (τ j)) (m.succAbove k))).op _).symm)
  rfl

theorem exactAt_cechComplexFunctor_iff (n : ℕ) : ((cechComplexFunctor U).obj P).ExactAt (n + 1) ↔
      Function.Exact (cechD P U n) (cechD P U (n + 1)) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff_function_exact]
  exact (Function.Exact.iff_of_ladder_addEquiv (coord P U n) (coord P U (n + 1)) (coord P U (n + 2))
    (AddMonoidHom.ext fun x ↦ (coord_d P U n x).symm)
    (AddMonoidHom.ext fun x ↦ (coord_d P U (n + 1) x).symm)).symm

theorem subsingleton_H'_of_exact (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (W : Opens X) (hW : ⨆ j, U j = W)
    (hF : ∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton (F.H' (k + 1) (s.inf U)))
    (n : ℕ) (h : Function.Exact (cechD F.obj U n) (cechD F.obj U (n + 1))) :
    Subsingleton (F.H' (n + 1) W) := by
  let J := Opens.grothendieckTopology X
  have hle (j) : U j ≤ W := hW ▸ le_iSup U j
  let V : ι → Over W := fun j ↦ Over.mk (homOfLE (hle j))
  have hprod (m : ℕ) (a : Fin (m + 1) → ι) : IsIso (piComparison (Over.forget W) fun j ↦ V (a j)) := by
    let t : (∏ᶜ fun j ↦ U (a j)) ⟶ W := Pi.π _ 0 ≫ homOfLE (hle _)
    let l : Over.mk t ⟶ ∏ᶜ fun j ↦ V (a j) := Pi.lift fun j ↦ Over.homMk (Pi.π _ j)
    exact ⟨l.left, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hcov : (J.over W).CoversTop V := (J.coversTop_over_mk_iff fun j ↦ homOfLE (hle j)).2 (by
    intro x hx
    rw [← hW] at hx
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    exact ⟨U j, homOfLE (hle j), Sieve.ofArrows_mk _ _ j, hj⟩)
  have hE : ((cechComplexFunctor V).obj (F.over W).obj).ExactAt (n + 1) :=
    (Functor.exactAt_cechComplexFunctor_obj_comp_iff (Over.forget W) V F.obj hprod (n + 1)).2
      ((exactAt_cechComplexFunctor_iff F.obj U n).2 h)
  have hH (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ) :
      Subsingleton ((F.over W).H' (k + 1) (∏ᶜ fun j ↦ V (a j))) := by
    have : Subsingleton (F.H' (k + 1) (∏ᶜ fun j ↦ V (a j)).left) := by
      have hh := hprod m a
      have e : (∏ᶜ fun j ↦ V (a j)).left = ∏ᶜ fun j ↦ U (a j) :=
        le_antisymm (piComparison (Over.forget W) fun j ↦ V (a j)).le
          (inv (piComparison (Over.forget W) fun j ↦ V (a j))).le
      rw [e]
      exact CompleteLattice.finite_product_of_forall_finset_inf
        (p := fun W ↦ Subsingleton (F.H' (k + 1) W)) U (fun s hs ↦ hF s hs k) a
    have e := (((J.cohomologyPresheafFunctorOverIso W (k + 1)).app F).app
      (op (∏ᶜ fun j ↦ V (a j)))).addCommGroupIsoToAddEquiv.toEquiv
    exact (e.subsingleton_congr).1 this
  have := (homologyCechComplexIsoH V Over.mkIdTerminal hcov (F.over W) hH (n + 1))
  have h0 : IsZero (AddCommGrpCat.of (Sheaf.H.{u} (F.over W) (n + 1))) :=
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 hE).of_iso this.symm
  have h1 := AddCommGrpCat.subsingleton_of_isZero (h0.of_iso (F.cohomologyPresheafObjIsoOverH (n + 1) W))
  exact h1

end Cech3
#print axioms Cech3.exactAt_cechComplexFunctor_iff
#print axioms Cech3.subsingleton_H'_of_exact
