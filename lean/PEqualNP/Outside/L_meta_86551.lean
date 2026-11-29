import PEqualNP.Outside.L_meta_46610
import PEqualNP.Outside.L_meta_1322
import PEqualNP.MetaComplexity.Helpers.OneNotRelabel

namespace PEqualNP.Outside.L_meta_86551

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.OneNot

def table (hi lo : ℕ) (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (hi * 2 ^ 32 + lo) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def target := table 4007717024 3904937984
def known := table 4277075688 4276799680

def forward : Fin 6 → Fin 6 := ![0, 4, 1, 2, 5, 3]
def backward : Fin 6 → Fin 6 := ![0, 2, 3, 5, 1, 4]

theorem forward_table : ∀ x, (!(target (fun i => !x (forward i)))) = known x := by decide +kernel
theorem backward_table : ∀ x, (!(known (fun i => !x (backward i)))) = target x := by decide +kernel

theorem output_valid (C : Circuit) {x : Fin 6 → Bool} (h : C.eval (List.ofFn x) = true) :
    C.output < 6 + C.gates.length := by
  by_contra! ho
  change (wiresFrom C.gates (List.ofFn x)).getD C.output false = true at h
  rw [List.getD_eq_default _ _ (by simpa [length_wiresFrom] using ho)] at h
  contradiction

theorem mono_fanin {C : Circuit} (m : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨hop,hl⟩ := m g hg
  change g.op = .and ∨ g.op = .or at hop
  exact ⟨hop.elim Or.inl (fun h => Or.inr (Or.inl h)),hl⟩

-- Gate positions stay fixed while the primary wires are relabeled.
def wire (p : Fin 6 → Fin 6) (i : ℕ) := if h : i < 6 then (p ⟨i,h⟩).val else i

theorem transform (p : Fin 6 → Fin 6) (C : Circuit) (ok : FanInTwo C)
    (valid : C.output < 6 + C.gates.length) :
    ∃ D : Circuit, FanInTwo D ∧ (Monotone2 C → Monotone2 D) ∧ D.size = C.size ∧
      ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = !(C.eval (List.ofFn (fun i => !x (p i)))) := by
  obtain ⟨gs, hl, legal, keep, dual⟩ := PEqualNP.Outside.L_meta_1322 6 C.gates ok
  let r := wire p
  refine ⟨⟨gs.map (on1_relabel r),r C.output⟩, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    exact ⟨(legal a ha).1,by simpa [on1_relabel] using (legal a ha).2⟩
  · intro hm g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    refine ⟨?_,by simpa [on1_relabel] using (legal a ha).2⟩
    change a.op = .and ∨ a.op = .or
    rcases (legal a ha).1 with h | h | hn
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨i,hi⟩ := List.getElem?_of_mem ha
      obtain ⟨b,hb,hop⟩ := keep i a hi hn
      have m := (hm b (List.mem_iff_getElem?.2 ⟨i,hb⟩)).1
      change b.op = .and ∨ b.op = .or at m
      simp [hop] at m
  · simpa [Circuit.size] using hl
  · intro x
    let y : Fin 6 → Bool := fun i => x (p i)
    have sim := on1_relabel_sim r gs (List.ofFn x) (List.ofFn y)
    have start : ∀ i < (List.ofFn y).length,
        (List.ofFn x).getD (r i) false = (List.ofFn y).getD i false := by
      intro i hi
      have lt : i < 6 := by simpa using hi
      simp only [r,wire,dite_eq_left lt]
      rw [on1_getD_ofFn x _ (p ⟨i,lt⟩).isLt, on1_getD_ofFn y _ lt]
    have safe : ∀ i < (List.ofFn y).length, r i < (List.ofFn x).length ∨
        (List.ofFn x).length + gs.length ≤ r i := by
      intro i hi
      have lt : i < 6 := by simpa using hi
      exact Or.inl (by simp [r,wire,lt])
    have shift : ∀ k < gs.length, r ((List.ofFn y).length + k) = (List.ofFn x).length + k := by
      intro k _
      simp [r,wire]
    have after : ∀ i, (List.ofFn y).length + gs.length ≤ i →
        (List.ofFn x).length + gs.length ≤ r i := by
      intro i hi
      simp only [List.length_ofFn] at hi ⊢
      simpa [r,wire,show ¬ i < 6 by omega] using hi
    exact (sim start safe shift after C.output).trans (dual C.output y valid)

theorem replacement (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨C,ok,cap,rep⟩ := h
  have yes := (rep (fun _ => true)).trans (by decide +kernel : target (fun _ => true) = true)
  obtain ⟨D,hd,_,sz,ev⟩ := transform forward C ok (output_valid C yes)
  have fits : HasCircuitSize 6 known s := ⟨D,hd,sz.le.trans cap,fun x => by
    rw [ev,rep,forward_table]⟩
  obtain ⟨M,hm,ms,me⟩ := PEqualNP.Outside.L_meta_46610 s fits
  change ∀ x, M.eval (List.ofFn x) = known x at me
  have myes := (me (fun _ => true)).trans (by decide +kernel : known (fun _ => true) = true)
  obtain ⟨D',_,mono,sz',ev'⟩ := transform backward M (mono_fanin hm) (output_valid M myes)
  exact ⟨D',mono hm,sz'.le.trans ms,fun x => by rw [ev',me,backward_table]⟩

end PEqualNP.Outside.L_meta_86551

theorem PEqualNP.Outside.L_meta_86551 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3904937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3904937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_86551.replacement
