import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Detection
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
import TauCeti.CategoryTheory.Sites.SheafCohomology.Over
import TauCeti.CategoryTheory.Sites.SheafCohomology.DisjointSections
import TauCeti.CategoryTheory.Sites.Over.Basic

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [∀ X : C, HasFiniteProducts (Over X)]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{v}]
  [∀ X : C, HasExt.{v} (Sheaf (J.over X) AddCommGrpCat.{v})]
  [∀ X : C, EnoughInjectives (Sheaf (J.over X) AddCommGrpCat.{v})]

/-- **Cartan's criterion on a site, for coverings by one object.** -/
theorem subsingleton_H'_succ_of_forall_cech_exactAt (B : ObjectProperty C)
    (F : Sheaf J AddCommGrpCat.{v})
    (hcov : ∀ X, B X → ∀ S ∈ J X, ∃ (T : C) (f : T ⟶ X),
      Sieve.generate (Presieve.singleton f) ∈ J X ∧
      (∃ (ι : Type v) (V : ι → C) (g : ∀ i, V i ⟶ T), (∀ i, S (g i ≫ f)) ∧
        ∀ G : Sheaf J AddCommGrpCat.{v},
          Nonempty (IsLimit (Fan.mk (G.obj.obj (op T)) fun i ↦ G.obj.map (g i).op))) ∧
      (∀ m : ℕ, B (∏ᶜ fun _ : Fin (m + 1) ↦ Over.mk f).left) ∧
      ∀ n : ℕ, ((cechComplexFunctor fun _ : PUnit.{v + 1} ↦ Over.mk f).obj
        (F.over X).obj).ExactAt (n + 1))
    (n : ℕ) (X : C) (hX : B X) : Subsingleton (F.H' (n + 1) X) := by
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  suffices ∀ x : F.H' (n + 1) X, x = 0 from ⟨fun x y ↦ (this x).trans (this y).symm⟩
  intro x
  obtain ⟨T, f, hfJ, ⟨κ, V, g, hg, hV⟩, hBT, hC⟩ := hcov X hX _
    ((injectiveResolution F).cohomologyPresheaf_equalizerSieve_zero_mem n x)
  let e (k : ℕ) (V : Over X) : F.H' k V.left ≅ (F.over X).H' k V :=
    ((J.cohomologyPresheafFunctorOverIso X k).app F).app (op V)
  have hU : (J.over X).CoversTop (fun _ : PUnit.{v + 1} ↦ Over.mk f) := by
    rw [GrothendieckTopology.coversTop_over_mk_iff]
    rwa [Sieve.ofArrows, Presieve.ofArrows_pUnit]
  refine (e (n + 1) (Over.mk (𝟙 X))).addCommGroupIsoToAddEquiv.injective ?_
  rw [map_zero]
  refine cohomologyPresheaf_eq_zero_of_cechExactAt (J := J.over X) _ Over.mkIdTerminal hU n
    (F := F.over X) (fun m a k hk ↦ ?_) (hC n) _ fun i ↦ ?_
  · have := ih k hk _ (hBT m)
    exact (e (k + 1) (∏ᶜ fun _ : Fin (m + 1) ↦ Over.mk f)).addCommGroupIsoToAddEquiv.symm.injective.subsingleton
  · have hnat := ((J.cohomologyPresheafFunctorOverIso X (n + 1)).app F).hom.naturality
      (Over.mkIdTerminal.from (Over.mk f)).op
    have hx := ConcreteCategory.congr_hom hnat x
    have hf' : (F.cohomologyPresheaf (n + 1)).map f.op x = 0 := by
      refine (injectiveResolution F).cohomologyPresheaf_eq_zero_of_isLimit_restrictions n g
        (fun G ↦ (hV G).some) _ fun i ↦ ?_
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      exact (hg i).trans (map_zero _)
    have hfr : (Over.mkIdTerminal.from (Over.mk f)).left = f := by
      simpa using Over.w (Over.mkIdTerminal.from (Over.mk f))
    refine hx.symm.trans ?_
    rw [ConcreteCategory.comp_apply]
    refine (congrArg _ ?_).trans (map_zero _)
    change (F.cohomologyPresheaf (n + 1)).map (Over.mkIdTerminal.from (Over.mk f)).left.op x = 0
    rw [hfr]
    exact hf'

end TauCeti.CategoryTheory
#print axioms TauCeti.CategoryTheory.subsingleton_H'_succ_of_forall_cech_exactAt
