import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7210_aux

private def code (x : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

private def onTable (x : Fin 6 → Bool) : Prop :=
  Nat.testBit ((3151425183 : Nat) + (2173121755 : Nat) * 4294967296) (code x) = true

private def bits (n : Nat) (i : Fin 6) : Bool := n.testBit i.val

private def fits (cube : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if x i then 1 else 0)

private def point : Fin 14 → Nat := ![42, 14, 38, 45, 50, 56, 22, 28, 27, 55, 2, 35, 17, 32]

private def blocker : Fin 14 → Fin 14 → Nat :=
  ![![0, 46, 34, 40, 34, 40, 6, 8, 26, 34, 34, 34, 8, 34], ![46, 0, 6, 12, 6, 8, 6, 12, 26, 6, 6, 6, 5, 6], ![34, 6, 0, 37, 34, 34, 6, 6, 6, 54, 6, 34, 5, 34], ![40, 12, 37, 0, 34, 40, 5, 12, 41, 37, 5, 37, 5, 37], ![34, 6, 34, 34, 0, 58, 54, 16, 19, 51, 34, 34, 16, 34], ![40, 8, 34, 40, 58, 0, 16, 60, 26, 51, 8, 34, 16, 40], ![6, 6, 6, 5, 54, 16, 0, 30, 19, 54, 6, 6, 16, 6], ![8, 12, 6, 12, 16, 60, 30, 0, 26, 21, 6, 5, 16, 8], ![26, 26, 6, 41, 19, 26, 19, 26, 0, 19, 19, 19, 19, 8], ![34, 6, 54, 37, 51, 51, 54, 21, 19, 0, 6, 51, 19, 34], ![34, 6, 6, 5, 34, 8, 6, 6, 19, 6, 0, 34, 16, 34], ![34, 6, 34, 37, 34, 34, 6, 5, 19, 51, 34, 0, 19, 34], ![8, 5, 5, 5, 16, 16, 16, 16, 19, 19, 16, 19, 0, 16], ![34, 6, 34, 37, 34, 40, 6, 8, 8, 34, 34, 34, 16, 0]]

private theorem positive (a : Fin 14) : onTable (bits (point a)) := by
  revert a
  unfold onTable
  decide +kernel

set_option maxRecDepth 20000 in
private theorem blocked : ∀ a b : Fin 14, a ≠ b →
    ¬onTable (bits (blocker a b)) ∧
    ∀ i : Fin 6, bits (blocker a b) i = bits (point a) i ∨
      bits (blocker a b) i = bits (point b) i := by
  unfold onTable
  decide +kernel

end PEqualNP.Outside.L_lib_7210_aux

open PEqualNP.Outside.L_lib_7210_aux

theorem PEqualNP.Outside.L_lib_7210 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3151425183 : Nat) + (2173121755 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨cover, size, exactCover⟩
  change ∀ x, onTable x ↔ ∃ c ∈ cover, fits c x at exactCover
  have hits (a : Fin 14) : ∃ c : {v // v ∈ cover}, fits c.val (bits (point a)) := by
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
