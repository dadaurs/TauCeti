module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Algebra
public import TauCeti.RingTheory.RingHom.VCover
public import TauCeti.RingTheory.WittVector.Tensor.Product
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.RingHom.VCover.PerfectField
import TauCeti.RingTheory.WittVector.Quotient

public section

open Finset Function TensorProduct _root_.WittVector

universe u

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section

variable {A : Type*} [CommRing A] {I : Ideal (𝕎 A)}

theorem foo1 : I = I := rfl
#check foo1
#check I
#check I = I
#check p = 3
theorem foo6 (h : 3 = 3) : 4 = 4 := by exact rfl
#check foo6
