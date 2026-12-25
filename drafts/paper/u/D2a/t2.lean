module
public import Mathlib.RingTheory.WittVector.Basic
import TauCeti.RingTheory.WittVector.Quotient
public section
namespace TauCeti.WittVector
variable {p : ℕ} [Fact p.Prime]
local notation "𝕎" => WittVector p
variable {A : Type*} [CommRing A] {I : Ideal (𝕎 A)}
#check I
