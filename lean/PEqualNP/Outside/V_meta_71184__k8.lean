import PEqualNP.Outside.L_meta_13301

namespace PEqualNP.Outside.V_meta_71184__k8_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_13301_aux

def target (x : Fin 5 → Bool) := (3937053352 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and,[1,2]⟩, ⟨.and,[3,4]⟩, ⟨.and,[5,6]⟩,
  ⟨.or,[0,7]⟩, ⟨.or,[1,2]⟩, ⟨.or,[3,4]⟩, ⟨.or,[9,10]⟩, ⟨.and,[8,11]⟩],12⟩

theorem upper : HasCircuitSize 5 target 8 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩

def input (r : Nat) (i : Fin 5) : Bool := r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_0.testBit r.val = true →
    roots_0.map (·.testBit r.val) = List.ofFn (input r.val) ∧
    goal_0.testBit r.val = target (input r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, HasCircuitSize 5 target t → 8 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_0, Avail mask256 roots_0 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_0 hfan 0 roots_0 roots_0 rfl hsup0
  set out := (execN C.gates roots_0).getD C.output 0
  have hout : out &&& dom_0 = goal_0 &&& dom_0 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_0.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_0 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r,hlt⟩ hd
      have h1 := execN_bit C.gates roots_0 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_0).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_0)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (input r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_0).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_0 &&& mask256 = dom_0 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_0 = goal_0 &&& dom_0 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_0, hd63, hout]
  have hncT : ¬ IsConst dom_0 goal_0 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_0 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail dom_0 roots_0 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_0, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_0 roots_0 0 roots_0 from rfl) hws63
  have hL := low_0 q next hq (avail_of_eq houtm hav_q)
  show 8 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_71184__k8_aux

theorem PEqualNP.Outside.V_meta_71184__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (3937053352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 5 (fun x : Fin 5 → Bool => (3937053352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_71184__k8_aux.upper, PEqualNP.Outside.V_meta_71184__k8_aux.lower⟩
