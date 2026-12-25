import Cone
import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare
import TauCeti.AlgebraicGeometry.Frobenius.Perfection
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgComplex

variable {A : Type u} [CommRing A]

/-! ### E1: complexes of algebras -/

/-- the shifted complex `0 → K 0 → K 1 → …` -/
def shift (L : AlgComplex A) : AlgComplex A where
  K n := Nat.casesOn n PUnit L.K
  ring n := match n with
    | 0 => inferInstanceAs (CommRing PUnit)
    | n + 1 => inferInstanceAs (CommRing (L.K n))
  alg n := match n with
    | 0 => inferInstanceAs (Algebra A PUnit)
    | n + 1 => inferInstanceAs (Algebra A (L.K n))
  d n := match n with
    | 0 => 0
    | n + 1 => L.d n
  d_mem n := match n with
    | 0 => zero_mem _
    | n + 1 => L.d_mem n
  d_d n := match n with
    | 0 => fun _ ↦ map_zero (L.d 0)
    | n + 1 => L.d_d n

/-- closed gluing data for a map `b` of complexes of algebras -/
structure ClosedGluing (P E : AlgComplex A) (b : ∀ n, P.K n →ₐ[A] E.K (n + 1)) where
  (S T : AlgComplex A)
  a : ∀ n, P.K n →ₐ[A] S.K n
  a_d : ∀ n x, a (n + 1) (P.d n x) = S.d n (a n x)
  c : ∀ n, S.K n →ₐ[A] T.K (n + 1)
  c_d : ∀ n x, c (n + 1) (S.d n x) = T.d (n + 1) (c n x)
  c' : ∀ n, E.K n →ₐ[A] T.K n
  c'_d : ∀ n x, c' (n + 1) (E.d n x) = T.d n (c' n x)
  sq : ∀ n x, c n (a n x) = c' (n + 1) (b n x)
  exact_S : ∀ n, Function.Exact (S.d n) (S.d (n + 1))
  exact_T : ∀ n, Function.Exact (T.d n) (T.d (n + 1))
  subsingleton_T : Subsingleton (T.K 0)
  surjective_c : ∀ n, Function.Surjective (c n)
  exists_lift : ∀ n s e, c n s = c' (n + 1) e → ∃ u, a n u = s ∧ b n u = e
  isNilpotent : ∀ n u, a n u = 0 → b n u = 0 → IsNilpotent u

theorem ClosedGluing.frobExact {P E : AlgComplex A} {b : ∀ n, P.K n →ₐ[A] E.K (n + 1)}
    (G : ClosedGluing P E b) (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0)
    (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)) : (cone P E b hb).FrobExact p :=
  frobExact_cone p hp P E G.S G.T b hb G.a G.a_d G.c G.c_d G.c' G.c'_d G.sq
    (fun n s h ↦ (G.exact_S n s).mp h) (fun n s h ↦ (G.exact_T n s).mp h) G.subsingleton_T
    G.surjective_c G.exists_lift G.isNilpotent

/-- `V ⊗ cone = cone (V ⊗ _)`, in the form needed for Theorem V -/
theorem valExact_cone (p : ℕ) [Fact p.Prime] (hp : (p : A) = 0) (P E : AlgComplex A)
    (b : ∀ n, P.K n →ₐ[A] E.K (n + 1)) (hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x))
    (H : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra A V],
      Nonempty (ClosedGluing (P.baseChange V) (E.baseChange V)
        fun n ↦ Algebra.TensorProduct.map (AlgHom.id V V) (b n))) : (cone P E b hb).ValExact p := sorry

/-- the kernel of a surjective map with exact cone is exact -/
theorem exists_of_exact_cone {P E : AlgComplex A} {b : ∀ n, P.K n →ₐ[A] E.K (n + 1)}
    {hb : ∀ n x, b (n + 1) (P.d n x) = E.d (n + 1) (b n x)} (hE : Subsingleton (E.K 0))
    (hsurj : ∀ n, Function.Surjective (b n)) (n : ℕ)
    (h : Function.Exact ((cone P E b hb).d n) ((cone P E b hb).d (n + 1)))
    (x : P.K (n + 1)) (hx : P.d (n + 1) x = 0) (hbx : b (n + 1) x = 0) :
    ∃ y, b n y = 0 ∧ P.d n y = x := by
  obtain ⟨⟨y, w⟩, hyw⟩ := (h (x, 0)).mp ((cone_d_eq_zero_iff ..).mpr ⟨hx, by rw [hbx, map_zero]⟩)
  rw [cone_d] at hyw
  have h₁ : P.d n y = x := congrArg Prod.fst hyw
  have h₂ : b n y - E.d n w = 0 := congrArg Prod.snd hyw
  cases n with
  | zero =>
    refine ⟨y, ?_, h₁⟩
    rw [sub_eq_zero.mp h₂, Subsingleton.elim w 0, map_zero]
  | succ n =>
    obtain ⟨w, rfl⟩ := hsurj n w
    exact ⟨y - P.d n w, by rw [map_sub, hb, h₂], by rw [map_sub, P.d_d, sub_zero, h₁]⟩

end TauCeti.AlgComplex
