/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Map
import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Universal

/-!
# The Segal condition and universal arrows

Let `M` be a functor from finite pointed sets to quasicategories which satisfies the Segal
condition. Morphisms of `M⟨n⟩` in the homotopy category are families of morphisms of `M⟨1⟩`, and
every family of `n` objects of `M⟨1⟩` comes from an object of `M⟨n⟩`. Consequently, for a natural
transformation `f : M ⟶ N` between two such functors and an object `d` of `N⟨n⟩`, the inert
projections send the universal arrow `f c ⟶ d` to universal arrows.

## Main results

* `SSet.IsSegalDiagram.bijective_homotopyCategory_map`
* `SSet.IsSegalDiagram.exists_isEquivalence_map_ρ`
* `SSet.IsSegalDiagram.isTerminalVertex_leftComma_map_ρ`

## References

* J. Lurie, *Higher Algebra*, §§2.0.0 and 7.3.2.
-/

public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace SSet

open HomotopyCategory QCat leftComma

private lemma mapHomotopyCategory_comp_eq {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ D}
    {f' : A ⟶ C} {g' : C ⟶ D} (h : f ≫ g = f' ≫ g') :
    mapHomotopyCategory f ⋙ mapHomotopyCategory g =
      mapHomotopyCategory f' ⋙ mapHomotopyCategory g' :=
  (mapHomotopyCategory_comp _ _).symm.trans
    ((congrArg mapHomotopyCategory h).trans (mapHomotopyCategory_comp _ _))

/-- Morphisms in the homotopy category of a product are families of morphisms. -/
private lemma bijective_piObj {J : Type} (X : J → SSet.{u}) [∀ j, Quasicategory (X j)]
    (a b : (piObj X) _⦋0⦌) :
    Function.Bijective fun (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) (j : J) ↦
      (mapHomotopyCategory (piObj.proj X j)).map φ := by
  constructor
  · intro φ φ' h
    obtain ⟨e, rfl⟩ := homMk_surjective φ
    obtain ⟨e', rfl⟩ := homMk_surjective φ'
    have H (j) : Nonempty (Edge.CompStruct (e.map (piObj.proj X j)) (Edge.id (b j))
        (e'.map (piObj.proj X j))) :=
      (homMk_comp_homMk_eq_iff _ _ _).1 (((congrArg (_ ≫ ·) (homMk_id _)).trans
        (Category.comp_id _)).trans (congrFun h j))
    refine (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (homMk_id _).symm).trans <|
      (homMk_comp_homMk_eq_iff e (Edge.id b) e').2
      ⟨{ simplex := fun j ↦ (H j).some.simplex
         d₂ := funext fun j ↦ (H j).some.d₂
         d₀ := funext fun j ↦ (H j).some.d₀
         d₁ := funext fun j ↦ (H j).some.d₁ }⟩)
  · intro ψ
    choose e he using fun j ↦ homMk_surjective (ψ j)
    exact ⟨homMk (Edge.mk (fun j ↦ (e j).edge) (funext fun j ↦ (e j).src_eq)
      (funext fun j ↦ (e j).tgt_eq)), funext he⟩

/-- If objects and morphisms of `A` and `B` are families of objects and morphisms of `A'` and `B'`,
then the components of a universal arrow from `F` are universal arrows from `F'`. -/
private lemma bijective_component {J : Type} {A B A' B' : Type*} [Category* A] [Category* B]
    [Category* A'] [Category* B'] (F : A ⥤ B) (F' : A' ⥤ B') (P : J → A ⥤ A') (Q : J → B ⥤ B')
    (θ : ∀ j, P j ⋙ F' ≅ F ⋙ Q j)
    (hP : ∀ a b, Function.Bijective fun (φ : a ⟶ b) j ↦ (P j).map φ)
    (hQ : ∀ a b, Function.Bijective fun (φ : a ⟶ b) j ↦ (Q j).map φ)
    (hP' : ∀ y : J → A', ∃ c, ∀ j, Nonempty ((P j).obj c ≅ y j)) {a : A} {d : B} (ε : F.obj a ⟶ d)
    (hε : ∀ c, Function.Bijective fun φ : c ⟶ a ↦ F.map φ ≫ ε) (i : J) (c' : A') :
    Function.Bijective fun φ : c' ⟶ (P i).obj a ↦ F'.map φ ≫ (θ i).hom.app a ≫ (Q i).map ε := by
  classical
  obtain ⟨c, hc⟩ := hP' (Function.update (fun j ↦ (P j).obj a) i c')
  have α : (P i).obj c ≅ c' := (hc i).some ≪≫ eqToIso (Function.update_self ..)
  have hβ (j) (h : j ≠ i) : Nonempty ((P j).obj c ⟶ (P j).obj a) :=
    ⟨(hc j).some.hom ≫ eqToHom (Function.update_of_ne h ..)⟩
  have hF (j) {x : c ⟶ a} : (Q j).map (F.map x ≫ ε) =
      (θ j).inv.app c ≫ F'.map ((P j).map x) ≫ (θ j).hom.app a ≫ (Q j).map ε := by
    have := (θ j).hom.naturality_assoc x ((Q j).map ε)
    dsimp at this
    rw [this, Iso.inv_hom_id_app_assoc, Functor.map_comp]
  constructor
  · intro φ φ' h
    have γ (j) : Nonempty ((P j).obj c ⟶ (P j).obj a) := by
      by_cases hj : j = i
      · subst hj
        exact ⟨α.hom ≫ φ⟩
      · exact hβ j hj
    let y (ψ : c' ⟶ (P i).obj a) : ∀ j, (P j).obj c ⟶ (P j).obj a :=
      Function.update (fun j ↦ (γ j).some) i (α.hom ≫ ψ)
    choose Ψ hΨ using fun ψ ↦ (hP c a).2 (y ψ)
    have hΨi (ψ) : (P i).map (Ψ ψ) = α.hom ≫ ψ := (congrFun (hΨ ψ) i).trans (by simp [y])
    have hΨj (ψ) {j} (hj : j ≠ i) : (P j).map (Ψ ψ) = (γ j).some :=
      (congrFun (hΨ ψ) j).trans (by simp [y, hj])
    have key : Ψ φ = Ψ φ' := by
      refine (hε c).1 ((hQ _ _).1 (funext fun j ↦ ?_))
      by_cases hj : j = i
      · subst hj
        dsimp only at h ⊢
        rw [hF, hF, hΨi, hΨi, F'.map_comp, F'.map_comp, Category.assoc, Category.assoc, h]
      · dsimp only
        rw [hF, hF, hΨj _ hj, hΨj _ hj]
    rw [← cancel_epi α.hom, ← hΨi, ← hΨi, key]
  · intro g
    have γ (j) : Nonempty ((Q j).obj (F.obj c) ⟶ (Q j).obj d) := by
      by_cases hj : j = i
      · subst hj
        exact ⟨(θ j).inv.app c ≫ F'.map α.hom ≫ g⟩
      · exact ⟨(θ j).inv.app c ≫ F'.map (hβ j hj).some ≫ (θ j).hom.app a ≫ (Q j).map ε⟩
    obtain ⟨G, hG⟩ := (hQ (F.obj c) d).2 (Function.update (fun j ↦ (γ j).some) i
      ((θ i).inv.app c ≫ F'.map α.hom ≫ g))
    obtain ⟨Ψ, rfl⟩ := (hε c).2 G
    have hi := (congrFun hG i).trans (Function.update_self ..)
    dsimp only at hi
    rw [hF, cancel_epi] at hi
    refine ⟨α.inv ≫ (P i).map Ψ, ?_⟩
    dsimp only
    rw [F'.map_comp, Category.assoc, hi, ← F'.map_comp_assoc, α.inv_hom_id, F'.map_id,
      Category.id_comp]

private lemma bijective_of_eq {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {a a' : A}
    {d : B} (h : a' = a) {ε : F.obj a ⟶ d} {ε' : F.obj a' ⟶ d}
    (hε : eqToHom (congrArg F.obj h) ≫ ε = ε') {c : A}
    (hb : Function.Bijective fun φ : c ⟶ a ↦ F.map φ ≫ ε) :
    Function.Bijective fun φ : c ⟶ a' ↦ F.map φ ≫ ε' := by
  subst h hε
  simpa using hb

namespace IsSegalDiagram

variable {M N : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (M.obj n)]
  [∀ n, Quasicategory (N.obj n)] (hM : IsSegalDiagram M) (hN : IsSegalDiagram N)

include hM

/-- Morphisms of `M⟨n⟩` in the homotopy category are families of morphisms of `M⟨1⟩`. -/
theorem bijective_homotopyCategory_map {n : FinPointed.{u}} (a b : (M.obj n) _⦋0⦌) :
    Function.Bijective fun (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) (i : Fin n.len) ↦
      (mapHomotopyCategory (M.map (FinPointed.ρ i))).map φ := by
  let P : M.obj n ⟶ piObj fun _ : Fin n.len ↦ M.obj (.mk 1) :=
    piObj.lift fun i ↦ M.map (FinPointed.ρ i)
  have : (mapHomotopyCategory P).IsEquivalence := (hM n).isEquivalence_mapHomotopyCategory
  have h := (bijective_piObj (fun _ : Fin n.len ↦ M.obj (.mk 1)) (P.app _ a) (P.app _ b)).comp
    ⟨(mapHomotopyCategory P).map_injective (X := .mk a) (Y := .mk b),
      (mapHomotopyCategory P).map_surjective⟩
  refine Eq.mpr (congrArg Function.Bijective (funext fun φ ↦ ?_)) h
  obtain ⟨e, rfl⟩ := homMk_surjective φ
  rfl

/-- Every family of objects of `M⟨1⟩` comes from an object of `M⟨n⟩`. -/
theorem exists_isEquivalence_map_ρ {n : FinPointed.{u}} (y : Fin n.len → (M.obj (.mk 1)) _⦋0⦌) :
    ∃ c : (M.obj n) _⦋0⦌, ∀ i, ∃ e : Edge ((M.map (FinPointed.ρ i)).app _ c) (y i),
      e.IsEquivalence := by
  obtain ⟨c, e, he⟩ := (hM n).exists_isEquivalence y
  exact ⟨c, fun i ↦ ⟨e.map (piObj.proj _ i), he.map _⟩⟩

include hN

/-- **The inert projections preserve universal arrows.** -/
theorem isTerminalVertex_leftComma_map_ρ (f : M ⟶ N) {n : FinPointed.{u}} (i : Fin n.len)
    {d : (N.obj n) _⦋0⦌} {d' : (N.obj (.mk 1)) _⦋0⦌} (hd : (N.map (FinPointed.ρ i)).app _ d = d')
    (h : ∃ z, (leftComma (f.app (.mk 1)) d').IsTerminalVertex z)
    {z : (leftComma (f.app n) d) _⦋0⦌} (hz : (leftComma (f.app n) d).IsTerminalVertex z) :
    (leftComma (f.app (.mk 1)) d').IsTerminalVertex
      ((leftComma.map (M.map (FinPointed.ρ i)) (N.map (FinPointed.ρ i)) (f.naturality _) hd).app _
        z) := by
  subst hd
  refine leftComma.isTerminalVertex_of_bijective h fun c' ↦ ?_
  have hc := bijective_component (mapHomotopyCategory (f.app n))
    (mapHomotopyCategory (f.app (.mk 1))) (fun j ↦ mapHomotopyCategory (M.map (FinPointed.ρ j)))
    (fun j ↦ mapHomotopyCategory (N.map (FinPointed.ρ j)))
    (fun j ↦ eqToIso (mapHomotopyCategory_comp_eq (f.naturality (FinPointed.ρ j))))
    (fun a b ↦ by
      obtain ⟨a, rfl⟩ := a.mk_surjective
      obtain ⟨b, rfl⟩ := b.mk_surjective
      exact hM.bijective_homotopyCategory_map a b)
    (fun a b ↦ by
      obtain ⟨a, rfl⟩ := a.mk_surjective
      obtain ⟨b, rfl⟩ := b.mk_surjective
      exact hN.bijective_homotopyCategory_map a b)
    (fun y ↦ by
      choose y' hy using fun j ↦ (y j).mk_surjective
      obtain ⟨c, hc⟩ := hM.exists_isEquivalence_map_ρ y'
      refine ⟨mk c, fun j ↦ ?_⟩
      obtain ⟨e, he⟩ := hc j
      exact ⟨@asIso _ _ _ _ (homMk e)
        ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk e).1 he) ≪≫ eqToIso (hy j)⟩)
    (a := mk ((leftComma.π (f.app n) d).app _ z)) (d := mk d) (homMk (leftComma.leg z)) (fun c ↦ by
      obtain ⟨c, rfl⟩ := c.mk_surjective
      exact leftComma.bijective_of_isTerminalVertex hz c) i (mk c')
  have hπ : (π (f.app (.mk 1)) _).app _ ((leftComma.map (M.map (FinPointed.ρ i))
      (N.map (FinPointed.ρ i)) (f.naturality _) rfl).app _ z) =
      (M.map (FinPointed.ρ i)).app _ ((π (f.app n) d).app _ z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (leftComma.map_π (f.naturality _) rfl)
      (op ⦋0⦌)) z
  refine bijective_of_eq _ (congrArg HomotopyCategory.mk hπ) ?_ hc
  have := congr_eqToHom_comp_homMk_comp_eqToHom (leg (map (M.map (FinPointed.ρ i))
    (N.map (FinPointed.ρ i)) (f.naturality _) rfl |>.app _ z))
    ((leg z).map (N.map (FinPointed.ρ i)))
    ((leg_map_edge (f.naturality (FinPointed.ρ i)) rfl z).trans (Edge.map_edge _ _).symm) rfl rfl
    (congrArg HomotopyCategory.mk ((congrArg ((f.app (.mk 1)).app _) hπ).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (FinPointed.ρ i)) (op ⦋0⦌)) _))) rfl
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id, Category.comp_id] at this
  exact ((congrArg (fun t ↦ eqToHom _ ≫ t ≫ homMk ((leg z).map (N.map (FinPointed.ρ i))))
    (eqToHom_app (mapHomotopyCategory_comp_eq (f.naturality (FinPointed.ρ i)))
      (mk ((π (f.app n) d).app _ z)))).trans
    (eqToHom_trans_assoc _ _ _)).trans this.symm

end IsSegalDiagram

end SSet

end
