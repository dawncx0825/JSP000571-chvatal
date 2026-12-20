module
public import Chvatal.Matching

@[expose] public section

open Chvatal
namespace Erdos701
variable {X : Type*} [DecidableEq X] [Fintype X]

/-- Extend an intersecting family by deciding each unforced pair using coordinate i. -/
theorem anchored_extension (i : X) (A : Set (Set X)) (ha : A.Intersecting) :
    ∃ B : Family X, B.IsIncreasing ∧ B.dual = B ∧
      ∀ x : Finset X, (↑x : Set X) ∈ A → x ∈ B := by
  classical
  let U : Finset X → Prop := fun x => ∃ a ∈ A, a ⊆ (x : Set X)
  have hu {x y : Finset X} (h : x ≤ y) : U x → U y := by
    rintro ⟨a, ha', hax⟩
    exact ⟨a, ha', hax.trans (Finset.coe_subset.mpr h)⟩
  have sep (x : Finset X) (h : U x) (hc : U xᶜ) : False := by
    obtain ⟨a, ha', hax⟩ := h
    obtain ⟨b, hb', hbx⟩ := hc
    apply ha ha' hb'
    exact Set.disjoint_left.mpr (fun _ hy hz => Finset.mem_compl.mp (hbx hz) (hax hy))
  let B := Finset.univ.filter fun x => U x ∨ (i ∈ x ∧ ¬ U xᶜ)
  have hb (x) : x ∈ B ↔ U x ∨ (i ∈ x ∧ ¬ U xᶜ) := by simp [B]
  refine ⟨B, ?_, ?_, fun x hx => (hb x).2 (.inl ⟨x, hx, Set.Subset.rfl⟩)⟩
  · intro x y hxy hx
    apply (hb y).2
    rcases (hb x).1 hx with h | ⟨h, h'⟩
    · exact .inl (hu hxy h)
    exact .inr ⟨Finset.mem_of_subset hxy h, fun hy => h' (hu (compl_le_compl hxy) hy)⟩
  · ext x
    rw [Family.mem_dual, hb, hb, compl_compl, Finset.mem_compl]
    by_cases hu : U x
    · simpa [hu] using (show ¬U xᶜ from sep x hu)
    by_cases hi : i ∈ x <;> simp [hu,hi]

def pole (i : X) : Family X := Finset.univ.filter fun x => i ∈ x

theorem balanced (B : Family X) (h : B.dual = B) :
    B.card + B.card = Fintype.card (Finset X) := by
  have k : B.card = Bᶜ.card := by
    apply Finset.card_bij (fun x _ => xᶜ)
    · intro x hx
      exact Finset.mem_compl.mpr (Family.mem_dual.mp (h.symm ▸ hx : x ∈ B.dual))
    · intro x _ y _ he
      simpa using congrArg (fun x : Finset X => xᶜ) he
    · intro x hx
      refine ⟨xᶜ, ?_, compl_compl _⟩
      have hx' : xᶜ ∈ B.dual := Family.mem_dual.mpr (by simp [Finset.mem_compl.mp hx])
      rwa [h] at hx'
  rw [Finset.card_compl] at k
  have := Finset.card_le_univ B
  omega

theorem balance_sheet (D B : Family X) :
    (Dᶜ \ B).card + D.card = Bᶜ.card + (D ∩ B).card := by
  have h : Dᶜ \ B = Bᶜ \ D := by ext x; simp [and_comm]
  have k : Bᶜ ∩ D = D \ B := by ext x; simp [and_comm]
  have a := Finset.card_sdiff_add_card_inter Bᶜ D
  have b := Finset.card_sdiff_add_card_inter D B
  rw [k] at a
  rw [h]
  omega

theorem uniform_cut [Nonempty X] (D : Family X)
    (hd : IsLowerSet (D : Set (Finset X))) :
    ∃ i : X, ∀ A : Set (Set X), A.Intersecting →
      ∃ B : Family X, (∀ x : Finset X, (↑x : Set X) ∈ A → x ∈ B) ∧
        (D ∩ B).card ≤ (D ∩ pole i).card := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => (avoid Dᶜ j).card) Finset.univ_nonempty
  refine ⟨i, fun A ha => ?_⟩
  obtain ⟨B, hb, hs, hsub⟩ := anchored_extension i A ha
  refine ⟨B, hsub, ?_⟩
  have hc : Dᶜ.IsIncreasing := by
    intro x y hxy hx
    exact Finset.mem_compl.mpr (fun hy => Finset.mem_compl.mp hx (hd hxy hy))
  have u := overlap Dᶜ B hc hb hs i (fun j => hi j (Finset.mem_univ j))
  have e : avoid Dᶜ i = Dᶜ \ pole i := by ext x; simp [avoid, pole]
  rw [e] at u
  have p := balanced (pole i) (by ext x; simp [pole])
  have b := balanced B hs
  have eq : Bᶜ.card = (pole i)ᶜ.card := by rw [Finset.card_compl, Finset.card_compl]; omega
  have h1 := balance_sheet D B
  have h2 := balance_sheet D (pole i)
  omega
end Erdos701
