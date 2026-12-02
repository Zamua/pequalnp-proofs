import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6360_aux

private def code (x : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

private def onTable (x : Fin 6 → Bool) : Prop :=
  Nat.testBit ((1769859351 : Nat) + (3116819324 : Nat) * 4294967296) (code x) = true

private def bits (n : Nat) (i : Fin 6) : Bool := n.testBit i.val

private def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)

private def point : Fin 18 → Nat := ![49, 1, 35, 11, 19, 59, 55, 2, 4, 21, 22, 37, 38, 14, 13, 41, 60, 24]

private def blocker : Fin 18 → Fin 18 → Nat :=
  ![![0, 17, 33, 3, 17, 51, 51, 3, 5, 17, 17, 33, 32, 3, 5, 33, 48, 17], ![17, 0, 3, 3, 3, 3, 3, 3, 5, 5, 3, 5, 3, 3, 5, 9, 5, 9], ![33, 3, 0, 3, 3, 43, 39, 3, 3, 3, 3, 33, 39, 3, 3, 33, 32, 3], ![3, 3, 3, 0, 3, 43, 3, 3, 3, 3, 3, 3, 3, 10, 9, 9, 9, 9], ![17, 3, 3, 3, 0, 51, 23, 3, 3, 17, 23, 3, 3, 3, 3, 3, 17, 17], ![51, 3, 43, 43, 51, 0, 51, 3, 3, 17, 23, 33, 39, 10, 9, 43, 57, 25], ![51, 3, 39, 3, 23, 51, 0, 3, 5, 23, 23, 39, 39, 6, 5, 33, 52, 17], ![3, 3, 3, 3, 3, 3, 3, 0, 6, 3, 6, 3, 6, 6, 3, 3, 6, 10], ![5, 5, 3, 3, 3, 3, 5, 6, 0, 5, 6, 5, 6, 6, 5, 5, 12, 12], ![17, 5, 3, 3, 17, 17, 23, 3, 5, 0, 23, 5, 5, 5, 5, 5, 28, 17], ![17, 3, 3, 3, 23, 23, 23, 6, 6, 23, 0, 5, 6, 6, 5, 3, 28, 26], ![33, 5, 33, 3, 3, 33, 39, 3, 5, 5, 5, 0, 39, 5, 5, 33, 44, 5], ![32, 3, 39, 3, 3, 39, 39, 6, 6, 5, 6, 39, 0, 6, 5, 32, 44, 6], ![3, 3, 3, 10, 3, 10, 6, 6, 6, 5, 6, 5, 6, 0, 12, 9, 12, 10], ![5, 5, 3, 9, 3, 9, 5, 3, 5, 5, 5, 5, 5, 12, 0, 9, 12, 9], ![33, 9, 33, 9, 3, 43, 33, 3, 5, 5, 3, 33, 32, 9, 9, 0, 44, 9], ![48, 5, 32, 9, 17, 57, 52, 6, 12, 28, 28, 44, 44, 12, 12, 44, 0, 28], ![17, 9, 3, 9, 17, 25, 17, 10, 12, 17, 26, 5, 6, 10, 9, 9, 28, 0]]

private theorem positive (a : Fin 18) : onTable (bits (point a)) := by
  revert a
  unfold onTable
  decide +kernel

set_option maxRecDepth 20000 in
private theorem blocked : ∀ a b : Fin 18, a ≠ b →
    ¬onTable (bits (blocker a b)) ∧
    ∀ i : Fin 6, bits (blocker a b) i = bits (point a) i ∨
      bits (blocker a b) i = bits (point b) i := by
  unfold onTable
  decide +kernel

end PEqualNP.Outside.L_lib_6360_aux

open PEqualNP.Outside.L_lib_6360_aux

theorem PEqualNP.Outside.L_lib_6360 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 17 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1769859351 : Nat) + (3116819324 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨cover, size, exactCover⟩
  change ∀ x, onTable x ↔ ∃ c ∈ cover, fits c x at exactCover
  have hits (a : Fin 18) : ∃ c : {v // v ∈ cover}, fits c.val (bits (point a)) := by
    obtain ⟨c, hc, h⟩ := (exactCover _).mp (positive a)
    exact ⟨⟨c,hc⟩,h⟩
  choose pick hp using hits
  have inj : Function.Injective pick := by
    intro a b eq
    by_contra ne
    obtain ⟨off, between⟩ := blocked a b ne
    apply off
    apply (exactCover _).mpr
    refine ⟨(pick a).val, (pick a).property, ?_⟩
    intro i
    rcases between i with left | right
    · rw [left]
      exact hp a i
    · rw [right, eq]
      exact hp b i
  have le := Fintype.card_le_of_injective pick inj
  simp only [Fintype.card_fin, Fintype.card_coe] at le
  omega
