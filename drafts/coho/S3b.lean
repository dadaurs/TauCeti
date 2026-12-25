import S3a

set_option autoImplicit false
open TauCeti
open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace TensorProduct

universe u

noncomputable section

/-! ### E2: relative ring-valued Čech complexes -/

namespace TauCeti

/-- the alternating sum of restrictions, on cochains with values in a presheaf of groups -/
def cechDifferential {C : Type*} [Category* C] [HasFiniteProducts C] {ι : Type u}
    (U : ι → C) (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    (∀ σ : Fin (n + 1) → ι, G.obj (op (∏ᶜ fun k ↦ U (σ k)))) →+
      ∀ σ : Fin (n + 2) → ι, G.obj (op (∏ᶜ fun k ↦ U (σ k))) :=
  AddMonoidHom.mk' (fun x σ ↦ ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
    G.map (Pi.lift fun k ↦ Pi.π (fun j ↦ U (σ j)) (m.succAbove k)).op (x (σ ∘ m.succAbove)))
    fun x y ↦ by ext σ; simp [Finset.sum_add_distrib]

/-- the dictionary with `cechComplexFunctor` -/
theorem exactAt_cechComplexFunctor_iff {C : Type*} [Category* C] [HasFiniteProducts C]
    {ι : Type u} (U : ι → C) (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    ((cechComplexFunctor U).obj G).ExactAt (n + 1) ↔
      Function.Exact (cechDifferential U G n) (cechDifferential U G (n + 1)) := sorry

theorem cechDifferential_comp {C : Type*} [Category* C] [HasFiniteProducts C] {ι : Type u}
    (U : ι → C) (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) (x) :
    cechDifferential U G (n + 1) (cechDifferential U G n x) = 0 := sorry

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X Y : Scheme.{u}} (f : X ⟶ Y) {V : Y.Opens} (ρ : A →+* Γ(Y, V))
  {ι : Type u} (U : ι → X.Opens) (hU : ∀ j, U j ≤ f ⁻¹ᵁ V)

/-- the open `U (σ 0) ∩ … ∩ U (σ n)` -/
abbrev cechOpen {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens) {n : ℕ} (σ : Fin (n + 1) → ι) :
    X.Opens := ∏ᶜ fun k ↦ U (σ k)

variable {U} in
lemma cechOpen_le {n : ℕ} (hU : ∀ j, U j ≤ f ⁻¹ᵁ V) (σ : Fin (n + 1) → ι) :
    cechOpen U σ ≤ f ⁻¹ᵁ V := (leOfHom (Pi.π _ 0)).trans (hU _)

/-- the terms of the relative Čech complex: `0`, `Γ(Y, V)`, `∏ Γ(X, U j)`, … -/
def relCechX {X Y : Scheme.{u}} (V : Y.Opens) {ι : Type u} (U : ι → X.Opens) : ℕ → Type u
  | 0 => PUnit
  | 1 => Γ(Y, V)
  | n + 2 => ∀ σ : Fin (n + 1) → ι, Γ(X, cechOpen U σ)

instance (n : ℕ) : CommRing (relCechX V U n) := match n with
  | 0 => inferInstanceAs (CommRing PUnit)
  | 1 => inferInstanceAs (CommRing Γ(Y, V))
  | n + 2 => inferInstanceAs (CommRing (∀ σ : Fin (n + 1) → ι, Γ(X, cechOpen U σ)))

/-- the structure maps -/
def relCechStr (n : ℕ) : A →+* relCechX V U n := match n with
  | 0 => ⟨⟨⟨fun _ ↦ PUnit.unit, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩
  | 1 => ρ
  | n + 2 => RingHom.pi fun σ : Fin (n + 1) → ι ↦
      (f.appLE V (cechOpen U σ) (cechOpen_le f hU σ)).hom.comp ρ

/-- the differentials as additive maps -/
def relCechD (n : ℕ) : relCechX V U n →+ relCechX V U (n + 1) := match n with
  | 0 => 0
  | 1 => (RingHom.pi fun σ : Fin 1 → ι ↦
      (f.appLE V (cechOpen U σ) (cechOpen_le f hU σ)).hom).toAddMonoidHom
  | n + 2 => cechDifferential U (X.presheaf ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab) n

/-- **The relative Čech complex** `0 → Γ(Y, V) → ∏ Γ(X, U j) → ∏ Γ(X, U i ⊓ U j) → …` of a
morphism `f : X ⟶ Y` over an open `V` of `Y`, for opens `U j ≤ f ⁻¹ᵁ V`, as a complex of algebras
over a ring `A` mapping to `Γ(Y, V)`. -/
def relCech : AlgComplex A :=
  letI (n : ℕ) : Algebra A (relCechX V U n) := (f.relCechStr ρ U hU n).toAlgebra
  { K := relCechX V U
    d n := { f.relCechD U hU n with map_smul' := sorry }
    d_mem := sorry
    d_d := sorry }

lemma relCech_d_apply (n : ℕ) (x : relCechX V U n) :
    (f.relCech ρ U hU).d n x = f.relCechD U hU n x := rfl

/-! functoriality -/
variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {a : X' ⟶ X} {c : Y' ⟶ Y} (sq : f' ≫ c = a ≫ f)
  {V' : Y'.Opens} (hV : V' ≤ c ⁻¹ᵁ V) {U' : ι → X'.Opens} (hU' : ∀ j, U' j ≤ f' ⁻¹ᵁ V')
  (haU : ∀ j, U' j ≤ a ⁻¹ᵁ U j)

variable {U} in
lemma cechOpen_le_preimage (haU : ∀ j, U' j ≤ a ⁻¹ᵁ U j) {n : ℕ} (σ : Fin (n + 1) → ι) :
    cechOpen U' σ ≤ a ⁻¹ᵁ cechOpen U σ := sorry

variable (a c) in
/-- the map on terms induced by a morphism of arrows -/
def relCechMap (hV : V' ≤ c ⁻¹ᵁ V) (haU : ∀ j, U' j ≤ a ⁻¹ᵁ U j) (n : ℕ) : relCechX V U n →+* relCechX V' U' n := match n with
  | 0 => RingHom.id PUnit
  | 1 => (c.appLE V V' hV).hom
  | n + 2 => RingHom.pi fun σ : Fin (n + 1) → ι ↦
      (a.appLE (cechOpen U σ) (cechOpen U' σ) (cechOpen_le_preimage haU σ)).hom.comp
        (Pi.evalRingHom _ σ)

include sq in
theorem relCechMap_d (n : ℕ) (x : relCechX V U n) :
    relCechMap U a c hV haU (n + 1) (f.relCechD U hU n x) =
      f'.relCechD U' hU' n (relCechMap U a c hV haU n x) := sorry

/-- the contraction when one member of the cover is everything -/
theorem relCech_exact (j₀ : ι) (h₀ : U j₀ = f ⁻¹ᵁ V) (hf : Function.Bijective (f.app V)) (n : ℕ) :
    Function.Exact (f.relCechD U hU n) (f.relCechD U hU (n + 1)) := sorry

/-! the cone of a commutative square -/
variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

variable (e q f i) in
/-- the relative Čech complex of `q : E ⟶ Z`, shifted, over `A → Γ(Y, V)` -/
abbrev relCechShift (w : e ≫ f = q ≫ i) {V : Y.Opens} (ρ : A →+* Γ(Y, V)) (U : ι → X.Opens)
    (hU : ∀ j, U j ≤ f ⁻¹ᵁ V) : AlgComplex A :=
  (q.relCech (V := i ⁻¹ᵁ V) ((i.app V).hom.comp ρ) (fun j ↦ e ⁻¹ᵁ U j) (fun j ↦ by
    have := e.preimage_mono (hU j)
    rwa [← Scheme.Hom.comp_preimage, w, Scheme.Hom.comp_preimage] at this)).shift

/-- the restriction map from `X → Y` to `E → Z` -/
def squareMap (w : e ≫ f = q ≫ i) {V : Y.Opens} (ρ : A →+* Γ(Y, V)) (U : ι → X.Opens)
    (hU : ∀ j, U j ≤ f ⁻¹ᵁ V) (n : ℕ) :
    (f.relCech ρ U hU).K n →ₐ[A] (relCechShift e q f i w ρ U hU).K (n + 1) :=
  { (relCechMap (V := V) (V' := i ⁻¹ᵁ V) (U' := fun j ↦ e ⁻¹ᵁ U j) U e i le_rfl
      (fun _ ↦ le_rfl) n : (f.relCech ρ U hU).K n →+* (relCechShift e q f i w ρ U hU).K (n + 1)) with
    commutes' := sorry }

theorem squareMap_d (w : e ≫ f = q ≫ i) {V : Y.Opens} (ρ : A →+* Γ(Y, V)) (U : ι → X.Opens)
    (hU : ∀ j, U j ≤ f ⁻¹ᵁ V) (n : ℕ) (x) :
    squareMap w ρ U hU (n + 1) ((f.relCech ρ U hU).d n x) =
      (relCechShift e q f i w ρ U hU).d (n + 1) (squareMap w ρ U hU n x) := sorry

/-- the cone of the map of Čech complexes attached to a commutative square -/
abbrev squareCone (w : e ≫ f = q ≫ i) {V : Y.Opens} (ρ : A →+* Γ(Y, V)) (U : ι → X.Opens)
    (hU : ∀ j, U j ≤ f ⁻¹ᵁ V) : AlgComplex A :=
  AlgComplex.cone _ _ (squareMap w ρ U hU) (squareMap_d w ρ U hU)

end AlgebraicGeometry.Scheme.Hom
