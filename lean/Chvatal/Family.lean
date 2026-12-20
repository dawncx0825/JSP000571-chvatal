module
/- Minimal compatibility interface for the MIT-licensed cube kernel. -/
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Chvatal
abbrev Family (ι : Type*) := Finset (Finset ι)

namespace Family

variable {ι : Type*} [DecidableEq ι]
abbrev IsIncreasing (B : Family ι) : Prop := IsUpperSet (B : Set (Finset ι))
noncomputable def indicator (B : Family ι) (X : Finset ι) : ℝ := if X ∈ B then 1 else 0

variable [Fintype ι]
def dual (B : Family ι) : Family ι := Finset.univ.filter (fun S => Sᶜ ∉ B)
@[simp] theorem mem_dual {B : Family ι} {S : Finset ι} :
    S ∈ B.dual ↔ Sᶜ ∉ B := by simp [dual]

end Family
end Chvatal
