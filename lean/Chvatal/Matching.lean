module
public import Chvatal.Kernel
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Count ordered pairs by their symmetric difference. -/
open scoped symmDiff
open Chvatal
namespace Erdos701
variable {X : Type*} [DecidableEq X] [Fintype X]

def avoid (H : Family X) (i : X) := H.filter fun x => i ∉ x
def edges (H : Family X) (T : Finset X) := H.filter fun x => x ∆ T ∈ H

omit [Fintype X] in
theorem pairs_bound (H : Family X) (T : Finset X) {i : X} (hi : i ∈ T) :
    (edges H T).card ≤ 2 * (avoid H i).card := by
  have h₁ : ((edges H T).filter fun x => i ∈ x).card ≤ (avoid H i).card := by
    apply Finset.card_le_card_of_injOn (fun x => x ∆ T)
    · intro x hx
      obtain ⟨h, hx'⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).2, by
        simp [Finset.mem_symmDiff, hi, hx']⟩
    · intro x _ y _ h
      simpa only [symmDiff_symmDiff_cancel_right] using
        congrArg (fun z : Finset X => z ∆ T) h
  have h₂ : ((edges H T).filter fun x => i ∉ x).card ≤ (avoid H i).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨h, hx'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, hx'⟩
  rw [← Finset.card_filter_add_card_filter_not (fun x => i ∈ x), two_mul]
  exact Nat.add_le_add h₁ h₂

theorem pair_sum (H : Family X) (w : Finset X → ℝ) :
    (∑ x ∈ H, ∑ y ∈ H, w (x ∆ y)) =
      ∑ T, (edges H T).card * w T := by
  have row (x : Finset X) :
      (∑ y ∈ H, w (x ∆ y)) = ∑ T, if x ∆ T ∈ H then w T else 0 := by
    have eq := (show Function.Involutive (fun y : Finset X => x ∆ y)
      from fun y => symmDiff_symmDiff_cancel_left x y).bijective.sum_comp
        (fun T => if x ∆ T ∈ H then w T else 0)
    rw [← eq]
    simp [symmDiff_symmDiff_cancel_left]
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

noncomputable def centered (B : Family X) (x : Finset X) := B.indicator x - (1/2 : ℝ)

theorem centered_mass (B : Family X) :
    (∑ T, fourier (centered B) T ^ 2) = 1/4 := by
  rw [← parseval]
  have c : (fun z => centered B z ^ 2) = fun _ => 1/4 := by
    funext z
    by_cases hz : z ∈ B <;> norm_num [centered, Family.indicator, hz]
  rw [c, cubeMean_const]

theorem centered_dc (B : Family X) (h : B.dual = B) :
    fourier (centered B) ∅ = 0 := by
  have he (x : Finset X) : centered B xᶜ = -centered B x := by
    have hx : x ∈ B ↔ xᶜ ∉ B := by simpa only [h] using
      (Family.mem_dual (B := B) (S := x))
    by_cases hc : xᶜ ∈ B <;> norm_num [centered, Family.indicator, hx, hc]
  have hm := cubeMean_compl (centered B)
  simp_rw [he, cubeMean_neg] at hm
  rw [fourier_empty]
  linarith

theorem overlap (H B : Family X) (hH : H.IsIncreasing) (hB : B.IsIncreasing)
    (h : B.dual = B) (i : X) (hi : ∀ j, (avoid H j).card ≤ (avoid H i).card) :
    (H \ B).card ≤ (avoid H i).card := by
  have kl := auxiliaryKernel_bessel_bound H B hH hB (1/2)
  rw [h] at kl
  let w := fun T => fourier (centered B) T ^ 2
  have ku : (∑ x ∈ H, ∑ y ∈ H, w (x ∆ y)) ≤
      (2 * (avoid H i).card : ℝ) * (1/4) := by
    rw [pair_sum, ← centered_mass B, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    by_cases ht : T = ∅
    · simp [ht, w, centered_dc B h]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr ht
    have he := (pairs_bound H T hj).trans (Nat.mul_le_mul_left 2 (hi j))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (sq_nonneg _)
  have l := kl.trans ku
  exact_mod_cast (show ((H \ B).card : ℝ) ≤ (avoid H i).card by linarith)
end Erdos701
