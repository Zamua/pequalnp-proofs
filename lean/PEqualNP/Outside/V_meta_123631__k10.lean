import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123631__k10_aux

-- Adapted from the Apache-2.0 live-wire checker in upstream PR 12547,
-- as specialized in PEqualNP.Outside.L_meta_20588.

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 300

def ops (x y : W) : List W := [x &&& y, x ||| y] ++ (if x = 0 then [~~~y] else []) ++ (if y = 0 then [~~~x] else [])

def sep (x : W) : BitVec 150 := ((x >>> 150) ^^^ x).setWidth 150

def cuts (ws : List W) : BitVec 150 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 150) ++ (0 : BitVec 150)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W := [(((32767*2^50+515411804640)*2^50+16493177748480)*2^50+527781687951375),(((35184372056064*2^50+3848408141312)*2^50+123149060521987)*2^50+563070216175728),((((33554431*2^50+1090715534753792)*2^50+30787265130496)*2^50+985192484175900)*2^50+962102035328),(((((1048575*2^50+1125899873288192)*2^50+0)*2^50+105556337590275)*2^50+103082360928)*2^50+3298635549696),(((((1125899905794048*2^50+0)*2^50+0)*2^50+985192484175900)*2^50+962102035328)*2^50+30787265130496),(((((34358689792*2^50+1099478073344)*2^50+0)*2^50+4982314111520)*2^50+159434051568644)*2^50+598290022826129),(((((31*2^50+1124800395215871)*2^50+1090716608495615)*2^50+140741783453700)*2^50+137443147904)*2^50+4398180732928),(((((1048544*2^50+33553408)*2^50+35183298347008)*2^50+281552288481352)*2^50+2473976662272)*2^50+79167253192706),(((((1125865547104256*2^50+0)*2^50+0)*2^50+45218795660417)*2^50+321101554290729)*2^50+142150575719716),((653404725135634*2^50+642752881173074)*2^50+301893874371144)]

def inputs : List W := 0 :: rawInputs

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 150) (w : W) : Prop :=
  w.getLsbD (150+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 150) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  by_contra fail
  have ha : a.getLsbD (150+i.val) = a.getLsbD i.val := Classical.byContradiction (fun h => fail (.inl h))
  have hb : b.getLsbD (150+i.val) = b.getLsbD i.val := Classical.byContradiction (fun h => fail (.inr h))
  have hi : 150+i.val < 300 := by omega
  have hj : i.val < 300 := by omega
  have choices : z = a &&& b ∨ z = a ||| b ∨ z = ~~~a ∨ z = ~~~b := by
    by_cases aa : a = 0 <;> by_cases bb : b = 0 <;>
      simp [basicOps,ops,aa,bb] at hz ⊢ <;> tauto
  apply hd
  rcases choices with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hi,hj,decide_true,
      Bool.true_and,ha,hb]


theorem goal_differs : ∀ i : Fin 150, differs i goal := by
  unfold differs
  decide +kernel

theorem cuts_spec (ws : List W) (i : Fin 150) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 150)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  by_cases x : a = 0 <;> by_cases y : b = 0 <;> simp [basicOps,ops,x,y,BitVec.and_comm,BitVec.or_comm,or_comm,or_left_comm,or_assoc]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

abbrev cleanOps (a b : W) := (basicOps a b).erase 0

def oriented (i : Fin 150) (w : W) := w.getLsbD (150+i.val) = true ∧ w.getLsbD i.val = false
def forward (w : W) : BitVec 150 := ((w >>> 150) &&& ~~~w).setWidth 150
def forwards (ws : List W) : BitVec 150 := ws.foldr (fun w v => forward w ||| v) 0
def dirOK (ws : List W) := ws.contains 0 || forwards ws == -1

theorem forward_spec (ws : List W) (i : Fin 150) :
    (forwards ws).getLsbD i.val = true ↔ ∃ w ∈ ws, oriented i w := by
  induction ws with
  | nil => simp [forwards]
  | cons a rest ih =>
    change (forward a ||| forwards rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or,Bool.or_eq_true,ih]
    have hi : i.val < 300 := by omega
    simp [forward,i.isLt,oriented,hi,Nat.add_comm]

theorem dirOK_live {k : ℕ} {ws : List W} (h : live cleanOps goal k ws.toFinset) : dirOK ws = true := by
  by_cases mark : (0 : W) ∈ ws
  · simp [dirOK]; exact Or.inl mark
  suffices eq : forwards ws = -1 by simp [dirOK,eq]
  apply BitVec.eq_of_getElem_eq
  intro j hj
  let i : Fin 150 := ⟨j,hj⟩
  have goalok : ∀ t : Fin 150, oriented t goal := by unfold oriented; decide +kernel
  have preserve (a b z : W) (hz : z ∈ cleanOps a b)
      (hd : z = 0 ∨ oriented i z) : (a = 0 ∨ oriented i a) ∨ (b = 0 ∨ oriented i b) := by
    obtain ⟨nz,op⟩ := Finset.mem_erase.mp hz
    have hd' := hd.resolve_left nz
    by_cases za : a = 0
    · exact Or.inl (Or.inl za)
    by_cases zb : b = 0
    · exact Or.inr (Or.inl zb)
    have hh : z = a &&& b ∨ z = a ||| b := by
      simp only [basicOps,List.mem_toFinset,ops,if_neg za,if_neg zb,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at op
      exact op
    rcases hh with rfl | rfl <;> revert hd' <;>
      simp only [oriented,BitVec.getLsbD_and,BitVec.getLsbD_or] <;>
      cases a.getLsbD (150+i.val) <;> cases a.getLsbD i.val <;>
      cases b.getLsbD (150+i.val) <;> cases b.getLsbD i.val <;> simp
  obtain ⟨v,hv,hq⟩ := live_separates (fun w => w = 0 ∨ oriented i w) (Or.inr (goalok i)) preserve h
  have hm := List.mem_toFinset.mp hv
  have hh := hq.resolve_left (fun e => mark (e ▸ hm))
  have bit := (forward_spec ws i).mpr ⟨v,hm,hh⟩
  change (forwards ws)[j] = (BitVec.allOnes 150)[j]
  rw [BitVec.getElem_allOnes]
  simpa [i,BitVec.getLsbD_eq_getElem hj] using bit

theorem clean_basic {k : ℕ} {s : Finset W} (h : live cleanOps goal k s) : live basicOps goal k s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,ne,z,hz,fresh,rest,eq,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr ⟨a,ha,b,hb,ne,z,(Finset.mem_erase.mp hz).2,fresh,rest,eq,ih tail⟩

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    if w = 0 ∨ w ∈ a :: b :: r then false else
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal])
  | k + 1, extra, ws => dirOK ws && ((ws == [goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r))

set_option maxRecDepth 24000 in
theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (fresh : ¬ (z = 0 ∨ z ∈ a :: b :: r)) (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  rw [if_neg fresh]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

set_option maxRecDepth 24000 in
theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live cleanOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    have dir := dirOK_live h
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rw [optimized,dir,Bool.true_and]; simp [singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live cleanOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have fresh : ¬ (z = 0 ∨ z ∈ a :: b :: r) := by
          rintro (eq|mem)
          · exact (Finset.mem_erase.mp hz).1 eq
          · exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr mem))
        apply dispatch_complete (k := k) (extra := extra) (optimized k) fresh hop hk (by omega) (by omega) (cuts_full (clean_basic hl))
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, dir, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs (Finset.mem_erase.mp hz).2⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ (Finset.mem_erase.mp hz).2)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

set_option maxRecDepth 24000 in
theorem search_complete (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build cleanOps goal n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live cleanOps goal n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full (clean_basic hl'), optimized_complete n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 300 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 300) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 300) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 300, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 300 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 300 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 300 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 300 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops, or_assoc]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops, or_assoc]⟩))

set_option maxRecDepth 4000 in
private theorem full_table (w : List W) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ z, (possible w z ∨ ∃ x ∈ w, z = ~~~x) ∧
      ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,arity⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  rcases hop with old | old | rfl
  · obtain ⟨z,hz,he⟩ := gate_table w w (fun _ h => h) ⟨op,args⟩ ⟨Or.inl old,arity⟩
    exact ⟨z,Or.inl hz,he⟩
  · obtain ⟨z,hz,he⟩ := gate_table w w (fun _ h => h) ⟨op,args⟩ ⟨Or.inr old,arity⟩
    exact ⟨z,Or.inl hz,he⟩
  · cases args with
    | nil => exact ⟨BitVec.allOnes 300,Or.inl (by simp [possible]),by simp [step,GateOp.eval,bit]; decide⟩
    | cons i tail =>
      refine ⟨~~~(w.getD i 0), ?_, ?_⟩
      · rcases read_wire w i with h | h
        · exact Or.inl (by rw [h]; simp [possible])
        · exact Or.inr ⟨_,h,rfl⟩
      · intro k
        simp only [step, List.map_cons, List.map_append, List.map_nil, read_bit]; simp [GateOp.eval,bit]

private theorem classifyFull {available : Finset W} {ws : List W} (hw : represents available ws)
    (mark : 0 ∈ available) {z : W} (hz : possible ws z ∨ ∃ x ∈ ws, z = ~~~x) :
    z = 0 ∨ z = BitVec.allOnes 300 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  rcases hz with h | ⟨x,hx,rfl⟩
  · exact classify hw h
  · rcases hw _ hx with h | h | h
    · simp [h]
    · simp [h]
    · by_cases eq : x = 0
      · simp [eq]
      · exact .inr (.inr (.inr ⟨x,h,0,mark,eq,by simp [basicOps,ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (w : List W) (av : Finset W) (mark : 0 ∈ av) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build cleanOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 300) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := full_table w g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 300 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classifyFull hw mark hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av mark (appendOK (.inl h)) he')
    · exact Or.inl (fn av mark (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av mark (appendOK (.inr (.inr h))) he')
    · by_cases hz0 : z = 0
      · exact Or.inl (fn av mark (appendOK (.inl hz0)) he')
      refine Or.inr ⟨a, ha, b, hb, hab, z, Finset.mem_erase.mpr ⟨hz0,hop⟩, fn (insert z av) (Finset.mem_insert_of_mem mark) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def A (i j : Fin 5) := (9672898 : ℕ).testBit (5*i.val+j.val)
def posL : List (Fin 5 × Fin 5) := [(0,1), (1,1), (1,2), (2,1), (2,2), (3,0), (3,1), (3,2), (4,0), (4,3)]
def negL : List (Fin 5 × Fin 5) := [(0,0), (0,2), (0,3), (0,4), (1,0), (1,3), (1,4), (2,0), (2,3), (2,4), (3,3), (3,4), (4,1), (4,2), (4,4)]
def samp (k : Fin 300) : Fin 5 × Fin 5 := if k.val < 150 then negL.getD (k.val % 15) (0,0) else posL.getD ((k.val-150) / 15) (0,0)
theorem input_rows : ∀ k : Fin 300,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 300, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel


theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 300) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr (List.mem_cons_of_mem 0 hu)))

theorem get_build (C : Circuit) (hg : FanInTwo C) (hr : PEqualNP.Represents.Represents A C) :
    build cleanOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset (by simp [inputs]) initial_rep (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel


end PEqualNP.Outside.V_meta_123631__k10_aux

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [4, 12]⟩, ⟨.not, [4]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [18, 16]⟩], 19⟩

theorem fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem earlier : NestedCover.ReadsBack 10 witness := by
  have h : ∀ j : Fin witness.gates.length,
      ((NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 10+j.val))) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (h ⟨j,hj⟩) i hi)



theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672898 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123631__k10_aux.Witness.witness, PEqualNP.Outside.V_meta_123631__k10_aux.Witness.fan, PEqualNP.Outside.V_meta_123631__k10_aux.Witness.earlier, by decide, ?_⟩
  unfold PEqualNP.Represents.Represents
  decide +kernel

end PEqualNP.Outside.V_meta_123631__k10_aux.Witness

namespace PEqualNP.Outside.V_meta_123631__k10_aux
def root0 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!]
def root1 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!]
def root2 : List W := [inputs[0]!,inputs[1]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!]
def root3 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!]
def root4 : List W := [inputs[0]!,inputs[1]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!]
def root5 : List W := [inputs[0]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!]
def root6 : List W := [inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!]
def root7 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!]
def root8 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[10]!]
def root9 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[10]!]
def root10 : List W := [inputs[0]!,inputs[1]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[10]!]
def root11 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[10]!]
def root12 : List W := [inputs[0]!,inputs[1]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[10]!]
def root13 : List W := [inputs[0]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[10]!]
def root14 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[10]!]
def root15 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[6]!,inputs[7]!,inputs[9]!,inputs[10]!]
def root16 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[9]!,inputs[10]!]
def root17 : List W := [inputs[0]!,inputs[1]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[9]!,inputs[10]!]
def root18 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[9]!,inputs[10]!]
def root19 : List W := [inputs[0]!,inputs[1]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[9]!,inputs[10]!]
def root20 : List W := [inputs[0]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[9]!,inputs[10]!]
def root21 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[9]!,inputs[10]!]
def root22 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[6]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root23 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[5]!,inputs[6]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root24 : List W := [inputs[0]!,inputs[1]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root25 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root26 : List W := [inputs[0]!,inputs[1]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root27 : List W := [inputs[0]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root28 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root29 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root30 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[5]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root31 : List W := [inputs[0]!,inputs[1]!,inputs[4]!,inputs[5]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root32 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[4]!,inputs[5]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root33 : List W := [inputs[0]!,inputs[1]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root34 : List W := [inputs[0]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root35 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root36 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root37 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[3]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root38 : List W := [inputs[0]!,inputs[1]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root39 : List W := [inputs[0]!,inputs[1]!,inputs[2]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root40 : List W := [inputs[0]!,inputs[1]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root41 : List W := [inputs[0]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
def root42 : List W := [inputs[1]!,inputs[2]!,inputs[3]!,inputs[4]!,inputs[5]!,inputs[6]!,inputs[7]!,inputs[8]!,inputs[9]!,inputs[10]!]
end PEqualNP.Outside.V_meta_123631__k10_aux

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Minor
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem build_mono {n : ℕ} {s t : Finset W} (sub : s ⊆ t) {g : W}
    (h : build cleanOps g n s) : build cleanOps g n t := by
  induction n generalizing s t with
  | zero => exact sub h
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,ne,z,hz,tail⟩
    · exact Or.inl (ih sub skip)
    · exact Or.inr ⟨a,sub ha,b,sub hb,ne,z,hz,ih (Finset.insert_subset_insert _ sub) tail⟩

def charged (p : W → W) (v : W) : Prop := v ≠ 0 ∧ (p v = 0 ∨ p v = BitVec.allOnes 300)

instance (p : W → W) (v : W) : Decidable (charged p v) := inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

def zeros (p : W → W) (s : Finset W) : ℕ := (s.filter (charged p)).card
def mapped (p : W → W) (s : Finset W) : Finset W := insert 0 (insert (BitVec.allOnes 300) (s.image p))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem z_insert (p : W → W) (a : W) (s : Finset W) :
    zeros p (insert a s) ≤ zeros p s + (if charged p a then 1 else 0) := by
  classical
  by_cases h : charged p a
  · simpa [zeros,Finset.filter_insert,h] using Finset.card_insert_le a (s.filter (charged p))
  · simp only [zeros,Finset.filter_insert,if_neg h,Nat.add_zero,le_refl]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem z_fresh (p : W → W) {a : W} {s : Finset W} (hn : a ∉ s) :
    zeros p (insert a s) = zeros p s + (if charged p a then 1 else 0) := by
  classical
  by_cases h : charged p a
  · simp [zeros,Finset.filter_insert,h,Finset.card_insert_of_notMem,hn]
  · simp only [zeros,Finset.filter_insert,if_neg h,Nat.add_zero,le_refl]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem mapped_cons (p : W → W) (a : W) (s : Finset W) :
    mapped p (insert a s) = insert (p a) (mapped p s) := by
  ext u; simp [mapped,or_left_comm]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem wire_cases {a b z : W} (hz : z ∈ cleanOps a b) :
    (z = a &&& b ∨ z = a ||| b ∨ (a = 0 ∧ z = ~~~b) ∨ (b = 0 ∧ z = ~~~a)) := by
  have h := (Finset.mem_erase.mp hz).2
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp_all [basicOps,ops,or_assoc,or_comm,or_left_comm]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem charge_out (p : W → W)
    (pand : ∀ a b, p (a &&& b) = p a &&& p b) (por : ∀ a b, p (a ||| b) = p a ||| p b)
    {a b z : W} (hz : z ∈ cleanOps a b)
    (ha : charged p a) (hb : charged p b) : charged p z := by
  obtain ⟨na,ca⟩ := ha
  obtain ⟨nb,cb⟩ := hb
  refine ⟨(Finset.mem_erase.mp hz).1,?_⟩
  rcases wire_cases hz with rfl|rfl|⟨h,_⟩|⟨h,_⟩
  · rw [pand]; rcases ca with ca|ca <;> rcases cb with cb|cb <;> simp [ca,cb]
  · rw [por]; rcases ca with ca|ca <;> rcases cb with cb|cb <;> simp [ca,cb]
  · contradiction
  · contradiction

set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem project_new (p : W → W) (pzero : p 0 = 0)
    (pand : ∀ a b, p (a &&& b) = p a &&& p b) (por : ∀ a b, p (a ||| b) = p a ||| p b)
    (pnot : ∀ a, p (~~~a) = ~~~(p a)) {a b z : W} (hz : z ∈ cleanOps a b)
    (na : p z ≠ p a) (nb : p z ≠ p b) (nz : p z ≠ 0) (no : p z ≠ BitVec.allOnes 300) :
    ¬ charged p a ∧ ¬ charged p b ∧ p a ≠ p b ∧ p z ∈ cleanOps (p a) (p b) := by
  have base : p z ∈ basicOps (p a) (p b) := by
    rcases wire_cases hz with rfl|rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [basicOps,ops,pand]
    · simp [basicOps,ops,por]
    · simp only [basicOps,ops,pzero,pnot,List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,ite_true] <;> simp
    · simp only [basicOps,ops,pzero,pnot,List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,ite_true] <;> simp
  refine ⟨?_,?_,?_,Finset.mem_erase.mpr ⟨nz,base⟩⟩
  · rintro ⟨an,ha|ha⟩ <;> rcases wire_cases hz with rfl|rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp_all [pand,por,pnot] <;> first | exact nb BitVec.allOnes_and | exact na BitVec.and_allOnes | exact nz BitVec.not_allOnes | exact na BitVec.allOnes_or | exact nb BitVec.or_allOnes | exact no BitVec.allOnes_or | exact no BitVec.or_allOnes | exact no (by rw [← eq]; exact BitVec.not_zero)
  · rintro ⟨bn,hb|hb⟩ <;> rcases wire_cases hz with rfl|rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp_all [pand,por,pnot] <;> first | exact nb BitVec.allOnes_and | exact na BitVec.and_allOnes | exact nz BitVec.not_allOnes | exact na BitVec.allOnes_or | exact nb BitVec.or_allOnes | exact no BitVec.allOnes_or | exact no BitVec.or_allOnes | exact no (by rw [← eq]; exact BitVec.not_zero)
  · intro eq
    rcases wire_cases hz with rfl|rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all [pand,por,pnot] <;> first | exact nb BitVec.allOnes_and | exact na BitVec.and_allOnes | exact nz BitVec.not_allOnes | exact na BitVec.allOnes_or | exact nb BitVec.or_allOnes | exact no BitVec.allOnes_or | exact no BitVec.or_allOnes | exact no (by rw [← eq]; exact BitVec.not_zero)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem project_live (p : W → W) (pgoal : p goal = goal) (pzero : p 0 = 0)
    (pand : ∀ a b, p (a &&& b) = p a &&& p b) (por : ∀ a b, p (a ||| b) = p a ||| p b)
    (pnot : ∀ a, p (~~~a) = ~~~(p a))
    {n : ℕ} {s : Finset W} (h : live cleanOps goal n s) :
    ∃ k, k + zeros p s ≤ n ∧ build cleanOps goal k (mapped p s) := by
  classical
  induction n generalizing s with
  | zero =>
    change s = {goal} at h
    subst s
    have a : goal ≠ (0:W) := by decide +kernel
    have b : goal ≠ (BitVec.allOnes 300 : W) := by decide +kernel
    have ng : ¬ charged p goal := by unfold charged; rw [pgoal]; tauto
    refine ⟨0,by simp [zeros,ng],?_⟩
    change goal ∈ mapped p {goal}
    simp [mapped,pgoal]
  | succ n ih =>
    rcases h with skip | ⟨a,ha,b,hb,ne,z,hz,fresh,r,rfl,tail⟩
    · obtain ⟨k,lb,done⟩ := ih skip
      exact ⟨k,by omega,done⟩
    · obtain ⟨k,lb,done⟩ := ih tail
      have fr : z ∉ r := fun hm => fresh (by simp [hm])
      rw [z_fresh p fr] at lb
      have ca := z_insert p a (insert b r)
      have cb := z_insert p b r
      let start := mapped p (insert a (insert b r))
      have rest : mapped p r ⊆ start := by
        dsimp [start]; rw [mapped_cons,mapped_cons]; exact fun _ hm => by simp [hm]
      have ea : p a ∈ start := by simp [start,mapped]
      have eb : p b ∈ start := by simp [start,mapped]
      have ez : (0:W) ∈ start := by simp [start,mapped]
      have eo : (BitVec.allOnes 300 : W) ∈ start := by simp [start,mapped]
      rw [mapped_cons] at done
      by_cases old : p z ∈ start
      · refine ⟨k,?_,build_mono (Finset.insert_subset old rest) done⟩
        by_cases xa : charged p a <;> by_cases xb : charged p b <;> by_cases xz : charged p z <;>
          simp only [xa,xb,xz,ite_true,ite_false,Nat.add_zero] at ca cb lb <;> first | omega | exact False.elim (xz (charge_out p pand por hz xa xb))
      · have hn (u : W) (hu : u ∈ start) : p z ≠ u := fun e => old (e ▸ hu)
        obtain ⟨an,bn,ab,valid⟩ := project_new p pzero pand por pnot hz (hn _ ea) (hn _ eb) (hn _ ez) (hn _ eo)
        refine ⟨k+1,?_,Or.inr ⟨_,ea,_,eb,ab,_,valid,build_mono (Finset.insert_subset_insert _ rest) done⟩⟩
        simp only [if_neg an,if_neg bn,Nat.add_zero] at ca cb
        split at lb <;> omega

end PEqualNP.Outside.V_meta_123631__k10_aux.Minor

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def src (ids : List ℕ) (k : ℕ) : ℕ := ids.getD ((k%150) % ids.length) 0 % 150 + (if k < 150 then 0 else 150)
def pick (ids : List ℕ) (x : W) : W :=
  (BitVec.ofBoolListLE ((List.range 300).map (fun k => x.getLsbD (src ids k)))).cast (by simp)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem val (ids : List ℕ) (x : W) (i : ℕ) (hi : i < 300) : (pick ids x).getLsbD i = x.getLsbD (src ids i) := by
  simp only [pick,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem p_and (ids : List ℕ) (a b : W) : pick ids (a &&& b) = pick ids a &&& pick ids b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_and,val _ _ i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem p_or (ids : List ℕ) (a b : W) : pick ids (a ||| b) = pick ids a ||| pick ids b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or,val _ _ i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem p_not (ids : List ℕ) (a : W) : pick ids (~~~a) = ~~~pick ids a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hs : src ids i < 300 := by unfold src; split <;> omega
  rw [val ids (~~~a) i hi, BitVec.getLsbD_not, BitVec.getLsbD_not, val ids a i hi]; simp [hi,hs]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem p_zero (ids : List ℕ) : pick ids 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [val _ _ i hi]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem bound_root (ws bank : List W) (ids : List ℕ) (n t : ℕ)
    (hg : pick ids goal = goal)
    (charge : n-t ≤ zeros (pick ids) ws.toFinset)
    (start : mapped (pick ids) ws.toFinset = bank.toFinset)
    (nd : bank.Nodup) (reject : search t bank = false) :
    ¬ live cleanOps goal n ws.toFinset := by
  intro run
  obtain ⟨k,cost,done⟩ := project_live _ hg (p_zero ids) (p_and ids) (p_or ids) (p_not ids) run
  rw [start] at done
  have lift {a b : ℕ} (le : a ≤ b) (h : build cleanOps goal a bank.toFinset) : build cleanOps goal b bank.toFinset := by
    induction le with
    | refl => exact h
    | step _ ih => exact Or.inl ih
  have yes := search_complete t bank nd (lift (by omega) done)
  simp [reject] at yes
end PEqualNP.Outside.V_meta_123631__k10_aux.Minor

namespace PEqualNP.Outside.V_meta_123631__k10_aux
abbrev State := ℕ × List W

def branches (extra : ℕ) (a b : W) (r : List W) : List State :=
  (ops a b).flatMap fun w =>
    if w = 0 ∨ w ∈ a :: b :: r then [] else
    let v := sep w ||| cuts r
    (if v == -1 then [(extra, w :: r)] else []) ++
    (if (extra != 0) && (v ||| sep a == -1) then [(extra-1, w :: a :: r)] else []) ++
    (if (extra != 0) && (v ||| sep b == -1) then [(extra-1, w :: b :: r)] else []) ++
    (if (extra ≥ 2) && (v ||| sep a ||| sep b == -1) then [(extra-2, w :: a :: b :: r)] else [])

theorem any_guard (p : Bool) (x : State) (f : State → Bool) :
    (if p then [x] else []).any f = (p && f x) := by cases p <;> simp

theorem branch_eq (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) :
    dispatch extra next a b r = (branches extra a b r).any (fun x => next x.1 x.2) := by
  unfold dispatch branches
  rw [List.any_flatMap]
  dsimp only
  apply congrArg (List.any (ops a b))
  funext w
  by_cases h : w = 0 ∨ w ∈ a :: b :: r
  · simp only [if_pos h,List.any_nil]
  simp only [if_neg h]
  simp only [List.any_append, any_guard]
  generalize (extra != 0) = b₁
  cases b₁ <;> simp [Bool.or_assoc, Bool.and_assoc]

def children (extra : ℕ) (ws : List W) : List State :=
  (pairs ws).flatMap fun (a,b,r) => branches extra a b r

def kept (e : ℕ) (ws : List W) : List State :=
  (children e ws).filter (fun s => dirOK s.2)

end PEqualNP.Outside.V_meta_123631__k10_aux

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem live_step {k extra : ℕ} {ws : List W} (hn : ws.Nodup)
    (room : extra + ws.length = (k+1)+1) (stop : ws ≠ [goal])
    (h : live cleanOps goal (k+1) ws.toFinset) :
    ∃ x ∈ kept extra ws, live cleanOps goal k x.2.toFinset := by
  classical
  let next := fun (_ : ℕ) (v : List W) => decide (live cleanOps goal k v.toFinset)
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact False.elim (stop (singleton_list hn done))
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra next a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live cleanOps goal k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      have fresh : ¬ (z = 0 ∨ z ∈ a :: b :: r) := by
        rintro (eq|mem)
        · exact (Finset.mem_erase.mp hz).1 eq
        · exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr mem))
      apply dispatch_complete (k := k) (extra := extra) next fresh hop hk (by omega) (by omega) (cuts_full (clean_basic hl))
      exact decide_eq_true hl
    have found : ((children extra ws).any (fun x => next x.1 x.2)) = true := by
      simp only [children,List.any_flatMap,List.any_eq_true]
      rcases hm with direct | swap
      · refine ⟨(a,b,r),direct,?_⟩
        exact List.any_eq_true.mp ((branch_eq ..) ▸ go hp hs (Finset.mem_erase.mp hz).2)
      · refine ⟨(b,a,r),swap,?_⟩
        have hh := go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ (Finset.mem_erase.mp hz).2)
        exact List.any_eq_true.mp ((branch_eq ..) ▸ hh)
    obtain ⟨x,hx,hy⟩ := List.any_eq_true.mp found
    have run : live cleanOps goal k x.2.toFinset := of_decide_eq_true hy
    exact ⟨x,List.mem_filter.mpr ⟨hx,dirOK_live run⟩,run⟩

abbrev Dead (k : ℕ) := {s : State // ¬ live cleanOps goal k s.2.toFinset}
def deadLeaf (k e : ℕ) (ws : List W) (hn : ws.Nodup := by decide +kernel)
    (room : e + ws.length = k+1 := by decide +kernel)
    (fail : optimized k e ws = false := by decide +kernel) : Dead k :=
  ⟨(e,ws),fun run => Bool.noConfusion (fail.symm.trans (optimized_complete k ws e hn room run))⟩
def deadNode (k e : ℕ) (ws : List W) (xs : List (Dead k))
    (hn : ws.Nodup := by decide +kernel) (room : e + ws.length = (k+1)+1 := by decide +kernel)
    (stop : ws ≠ [goal] := by decide +kernel)
    (all : kept e ws = xs.map Subtype.val := by decide +kernel) : Dead (k+1) := by
  refine ⟨(e,ws),?_⟩
  intro h
  obtain ⟨x,hx,live⟩ := live_step hn room stop h
  rw [all] at hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  exact v.property live
end PEqualNP.Outside.V_meta_123631__k10_aux.Minor

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def v0 : W := 2037035976334486086268445688409378161051421627040135992365201183016655734687110704311861232
def v1 : W := 0
def v2 : W := 1897137590064134625926452717102753348371609944204713444717100813710758503763676160
def v3 : W := 2037035974437348496204257142589591142669125712646840665780205480777654735765026609821675520
def v4 : W := 62163507413635032874021846281362526378041469934549742955764347937062396012612714791057
def v5 : W := 57894277771594964781797949025331536919187331475203527794816256428552096845824
def v6 : W := 1897079694019623805969955192129609183126385405919575049114358362712581299777904642
def v7 : W := 2036973810929934862938176265628359808446455836704408215631986017855658409847894626937210148
def v8 : W := 46766625800258270939266337725565076226001871536143
def v9 : W := 2037035974437348496204311062482925443948715045294326306431427004637280486052578202419721215
def v10 : W := 1897137590064188545819787018382342681019095584855934968576726563998310096361721855
def v11 : W := 2036973812827072451235571666563096798525090352196001700893184685006444237367324093468606318
def v12 : W := 2037035976334428191990674093444596363102443062129017063304665245826586483506908154086551551
def v13 : W := 2037035974437406392248821882439422968921859210539550844716565400240022937050755406405492733
def v14 : W := 62165404551223330269422781018352605012556961528035004154431498722889915442079246187227
def v15 : W := 1897137590064134625926452717102800114997410202475652711054826378786984505635212303
def v16 : W := 2037035974437348496204257142589591142669172479272640924051144747115380300841252611693211663
def v17 : W := 43557472234441965424307564606143227527169
def v18 : W := 62163507413635032874021846281362526424808095691250541660588720238319907632471358800031
def v19 : W := 46766625146896187422636856360951607133853458628608
def v20 : W := 57894277771594964781797949025331537572549414991833009159429725520700509753359
def v21 : W := 87114944468883930848615129212286455054338
def v22 : W := 1897079694019623805969955192129655949752098549246045431521235312659595015194386447
def v23 : W := 174229888937767861697230258424572910108676
def v24 : W := 2036973810929934862938176265628359808446502603330034244013987516331686744665696055898637615
def v25 : W := 2037035976334486086268391768516043859771879061018450609984918925494755549475785113585351680
def v26 : W := 53919893334301279589332647485640651221523859625750287551592598045695
def v27 : W := 2037035976334486086268391768516043859771925827644250868255858191832481114552011115456887823
def v28 : W := 62163507413635032874021846281362526378041463618716268961679361412465528121844723351552
def v29 : W := 2037035976334486086268391770161498201811697549165950271879270915238185810435053250458713088
def v30 : W := 2037035976334486086268445686763923819011649905473964409590423212912733015341196334004796418
def v31 : W := 2036973810929934862938176265628359808446455836691689433739528963951760600982900804499276800
def v32 : W := 2037035976334486086268391768516043859771879061031169391877375979398653358340778936023285028
def v33 : W := 2037035974437348497971050287474641170972833879365900975820336188350953209609561371885236369
def v34 : W := 2037035974437406390482028737554372940618151044005348446839406393927485767394692501967237120
def v35 : W := 2037035976334428190223880948559546334798734895416403259155231949136085529224082589697011714
def v36 : W := 2036973810929934862938176265628359808446455836647086582171460391357269654826210139511455744
def v37 : W := 62163507471529310645616811063160475403373006853737074430967875731878652441164811636881
def v38 : W := 62165404493329052497827816236554655987224596319955662530813462295425108593912492695699
def v39 : W := 2037035974437348497971050287474641170972833878174342765374941782203595472243907239652001205
def v40 : W := 1897137588297395400934736990078634514663304593251050252642153178969009851874750466
def v41 : W := 2036973810929992757215947860593141606395481168241327402963461221383453226104323179034055972
def v42 : W := 2036973812827014556957800071598315000576065019830793621551561066970016772560475926715114790
def v43 : W := 1766793144885050028303708166712744476566136622586773876976643994072121344
def v44 : W := 62165404551223330215502887684051325423223128800017381532586478263999130127122406345873
def v45 : W := 57894277771593319327455909206843211008119164848923406400770670397755272200192
def v46 : W := 1897137590064134627571907059142571836697521012371339724838494859296789300588321792
def v47 : W := 1897079694019569887722075232889838338314048793769522180940453327593644759455891456
def v48 : W := 1897137590064188544174332676342524193183946556354766312891005848829695044085689346
def v49 : W := 44602851568068572594490946156690664987821056
def v50 : W := 2036973812827072453002310891554812525549209185031415308268630889978268277401962465713065252
def v51 : W := 62163507413633266080876961231334222669874750874239702825056774638588551477850651230208
def v52 : W := 178411406272274290377963784626762659951284224
def v53 : W := 356822812544548580755927569253525319902568448
def v54 : W := 2037035974437348496204257142589591142669125712704162299240731107276043490786711097247429924
def v55 : W := 828288892010148414508632648550419614656645704
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords0 : List ℕ := [19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
def bank0 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2035046683388848748949493055895648299314785910107172459807303270669441563481286511421489344, 1897135780812794214399736513131474118075675583833986604390631100078845359993651968, 2035046683390697805641348513671306579090827733424357679871110055343227232322291769298396169, 1989291048503363990705686401164080061489931562297692836200864592257257401253313330282752, 1895284916636391488336907501899150727736153370334275394917038241762314876541290578]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d0 := (⟨(1,[v0,v1,v2,v3,v4,v5,v6,v7]),by
  apply bound_root [v0,v1,v2,v3,v4,v5,v6,v7] bank0 coords0 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d1 := deadLeaf 8 0 [v0,v1,v8,v2,v3,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d2 := deadLeaf 8 1 [v9,v1,v8,v3,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d3 := deadLeaf 8 0 [v9,v1,v2,v8,v3,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d4 := deadLeaf 8 1 [v10,v1,v8,v2,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d5 := deadLeaf 8 0 [v10,v1,v3,v8,v2,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d6 := deadLeaf 8 1 [v11,v1,v8,v2,v3,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d7 := deadLeaf 8 0 [v11,v1,v4,v8,v2,v3,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d8 := deadLeaf 8 1 [v12,v1,v8,v2,v3,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d9 := deadLeaf 8 0 [v12,v1,v5,v8,v2,v3,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d10 := deadLeaf 8 1 [v13,v1,v8,v2,v3,v4,v5,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d11 := deadLeaf 8 0 [v13,v1,v6,v8,v2,v3,v4,v5,v7]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d12 := deadLeaf 8 1 [v14,v1,v8,v2,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d13 := deadLeaf 8 0 [v14,v1,v7,v8,v2,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d14 := deadLeaf 8 1 [v15,v8,v1,v3,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d15 := deadLeaf 8 1 [v15,v2,v1,v3,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d16 := deadLeaf 8 0 [v15,v8,v2,v1,v3,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d17 := deadLeaf 8 1 [v16,v8,v1,v2,v4,v5,v6,v7]
def coords18 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 84, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 99, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 116, 117, 118, 119, 120, 121, 123, 124, 126, 127, 129, 131, 132, 133, 134]
def bank18 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1852672986085292932181053364317553003801740640670429848588229664336840110915335, 904183985400338180664252496005198311817019663629290388728146869912040113920, 441711766143174064979536686369084080738009442594793308687559065346506880, 904183985505599050315393395014746623982282919948441373336063752449044858921, 15906576683818545135584053460938895638087178639096785036951789192175623014214405462688000, 2021129399650666636948876129349388950019986199336851473432944960342297452231453427872305666]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d18 := (⟨(1,[v16,v3,v1,v2,v4,v5,v6,v7]),by
  apply bound_root [v16,v3,v1,v2,v4,v5,v6,v7] bank18 coords18 8 7
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d19 := deadLeaf 8 0 [v16,v8,v3,v1,v2,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d20 := deadLeaf 8 0 [v17,v8,v4,v1,v2,v3,v5,v6,v7]
def coords21 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 72, 73, 74, 120, 121, 123, 124, 126, 127, 129, 132, 133, 134]
def bank21 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1942667039552301275545330189446629497272434049821856855034839819536915031584773553199, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024, 2035046683390697805641348513671306579090827733771752279562003516128675136909705541497129218]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d21 := (⟨(2,[v18,v1,v2,v3,v5,v6,v7]),by
  apply bound_root [v18,v1,v2,v3,v5,v6,v7] bank21 coords21 8 6
  all_goals decide +kernel⟩ : Dead 8)
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords22 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 72, 73, 74, 120, 121, 123, 124, 126, 127, 129, 132, 133, 134]
def bank22 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1942667039552301275545330189446629497272434049821856855034839819536915031584773553199, 1940771754635664884056993281944730346544756493130988513476681772507974690115591085063, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024, 2035046683390697805641348513671306579090827733771752279562003516128675136909705541497129218]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d22 := (⟨(1,[v18,v8,v1,v2,v3,v5,v6,v7]),by
  apply bound_root [v18,v8,v1,v2,v3,v5,v6,v7] bank22 coords22 8 6
  all_goals decide +kernel⟩ : Dead 8)
def coords23 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 72, 73, 74, 120, 121, 123, 124, 126, 127, 129, 132, 133, 134]
def bank23 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1942667039552301275545330189446629497272434049821856855034839819536915031584773553199, 1895284916636391488336907501899150727678951849903244744747546819721817026500535337, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024, 2035046683390697805641348513671306579090827733771752279562003516128675136909705541497129218]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d23 := (⟨(1,[v18,v4,v1,v2,v3,v5,v6,v7]),by
  apply bound_root [v18,v4,v1,v2,v3,v5,v6,v7] bank23 coords23 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d24 := deadLeaf 8 0 [v18,v8,v4,v1,v2,v3,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d25 := deadLeaf 8 0 [v19,v8,v5,v1,v2,v3,v4,v6,v7]
def coords26 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 72, 73, 74, 120, 121, 123, 124, 126, 127, 129, 132, 133, 134]
def bank26 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1989291048503363990705686401164080061489931393483449612915287262782572842710877844151431, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1895284916636391488336907501899150727678951849903244744747546819721817026500535337, 2035046683390697805641348513671306579090827733771752279562003516128675136909705541497129218]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d26 := (⟨(1,[v20,v5,v1,v2,v3,v4,v6,v7]),by
  apply bound_root [v20,v5,v1,v2,v3,v4,v6,v7] bank26 coords26 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d27 := deadLeaf 8 0 [v20,v8,v5,v1,v2,v3,v4,v6,v7]
def coords28 : List ℕ := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
def bank28 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2037034033665593860539374821603616387173438176885106510963452477221877659965765990421104128, 3533694076900622824888001652535186990240931719066331862475014456609871872, 15912400896220946820332618975746986861748316282203490298017296660291373018106141619069001, 2021123575438265135914850299023536925259839747528904857869895284013327498999820878618822656, 3533262770410094248929880329446047156883051225906651954747178018267087506]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d28 := (⟨(1,[v21,v6,v1,v2,v3,v4,v5,v7]),by
  apply bound_root [v21,v6,v1,v2,v3,v4,v5,v7] bank28 coords28 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d29 := deadLeaf 8 0 [v21,v8,v6,v1,v2,v3,v4,v5,v7]
def coords30 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 72, 73, 74, 120, 121, 123, 124, 126, 127, 129, 132, 133, 134]
def bank30 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2035048624162452441306232570664588523821174278525455092480710619631448063321444542452079879, 1940771754635664884056993281944730346544756493130988513476681772507974690115591085063, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1895284916636391488336907501899150727678951849903244744747546819721817026500535337, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d30 := (⟨(1,[v22,v8,v1,v2,v3,v4,v5,v7]),by
  apply bound_root [v22,v8,v1,v2,v3,v4,v5,v7] bank30 coords30 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d31 := deadLeaf 8 0 [v22,v8,v6,v1,v2,v3,v4,v5,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d32 := deadLeaf 8 0 [v23,v8,v7,v1,v2,v3,v4,v5,v6]
def coords33 : List ℕ := [1, 2, 3, 5, 6, 8, 9, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 27, 28, 29, 31, 32, 33, 35, 36, 38, 39, 42, 43, 44, 46, 47, 48, 50, 51, 53, 54, 57, 58, 59, 61, 62, 63, 65, 66, 68, 69, 72, 73, 74, 136, 137, 138, 140, 141, 143, 144, 147, 148, 149]
def bank33 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1942667039552301275545330189446629497272434049821856855034839819536915031584773553199, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024, 2035046683390697805641348513671306579090827733770357120527100329539175346128229984179062017]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d33 := (⟨(2,[v24,v1,v2,v3,v4,v5,v6]),by
  apply bound_root [v24,v1,v2,v3,v4,v5,v6] bank33 coords33 8 6
  all_goals decide +kernel⟩ : Dead 8)
def coords34 : List ℕ := [19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
def bank34 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1895284916636391488336907501899150727736153370334275394917038241762314876541290578, 2035046683388848748949493055895648299314785910107172459807303270669441563481286511421489344, 1897135780812794214399736513131474118075675583833986604390631100078845359993651968, 2035046683390697805641348513671306579090827733424357679871110055343227232322291769298396169, 1989291048503363990705686401164080061489931562297692836200864592257257401253313330282752]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d34 := (⟨(1,[v24,v8,v1,v2,v3,v4,v5,v6]),by
  apply bound_root [v24,v8,v1,v2,v3,v4,v5,v6] bank34 coords34 8 6
  all_goals decide +kernel⟩ : Dead 8)
def coords35 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 72, 73, 74, 120, 121, 123, 124, 126, 127, 129, 132, 133, 134]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def bank35 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1940771754635664884056993281944730346544756493130988513476681772507974690115591085063, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1895284916636391488336907501899150727678951849903244744747546819721817026500535337, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024, 2035046683390697805641348513671306579090827733771752279562003516128675136909705541497129218]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d35 := (⟨(1,[v24,v7,v1,v2,v3,v4,v5,v6]),by
  apply bound_root [v24,v7,v1,v2,v3,v4,v5,v6] bank35 coords35 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d36 := deadLeaf 8 0 [v24,v8,v7,v1,v2,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d37 := deadLeaf 8 1 [v25,v2,v1,v8,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d38 := deadLeaf 7 0 [v26,v1,v3,v8,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d39 := deadLeaf 7 0 [v27,v25,v3,v1,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d40 := deadLeaf 7 0 [v27,v8,v3,v1,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d41 := deadLeaf 7 1 [v28,v3,v1,v8,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d42 := deadLeaf 7 0 [v28,v25,v3,v1,v8,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d43 := deadLeaf 7 0 [v28,v4,v3,v1,v8,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d44 := deadLeaf 7 0 [v29,v5,v3,v1,v8,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d45 := deadLeaf 7 0 [v30,v6,v3,v1,v8,v4,v5,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d46 := deadLeaf 7 0 [v31,v25,v3,v1,v8,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d47 := deadLeaf 7 0 [v32,v7,v3,v1,v8,v4,v5,v6]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d48 := deadLeaf 7 0 [v10,v1,v25,v8,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d49 := deadLeaf 7 1 [v16,v25,v1,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d50 := deadLeaf 7 0 [v16,v3,v25,v1,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d51 := deadLeaf 7 0 [v16,v8,v25,v1,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d52 := deadLeaf 7 0 [v33,v4,v25,v1,v8,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d53 := deadLeaf 7 0 [v34,v3,v25,v1,v8,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d54 := deadLeaf 7 0 [v35,v3,v25,v1,v8,v4,v5,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d55 := deadLeaf 7 0 [v36,v3,v25,v1,v8,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d56 := deadLeaf 7 0 [v0,v1,v25,v3,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d57 := deadLeaf 7 0 [v11,v1,v25,v3,v8,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d58 := deadLeaf 7 0 [v12,v1,v25,v3,v8,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d59 := deadLeaf 7 0 [v13,v1,v25,v3,v8,v4,v5,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d60 := deadLeaf 7 0 [v14,v1,v25,v3,v8,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d61 := deadLeaf 7 1 [v18,v25,v3,v1,v5,v6,v7]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d62 := deadLeaf 7 0 [v18,v8,v25,v3,v1,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d63 := deadLeaf 7 0 [v18,v4,v25,v3,v1,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d64 := deadLeaf 7 0 [v20,v5,v25,v3,v1,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d65 := deadLeaf 7 0 [v21,v6,v25,v3,v1,v4,v5,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d66 := deadLeaf 7 0 [v22,v8,v25,v3,v1,v4,v5,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d67 := deadLeaf 7 1 [v24,v25,v3,v1,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d68 := deadLeaf 7 0 [v24,v8,v25,v3,v1,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d69 := deadLeaf 7 0 [v24,v7,v25,v3,v1,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d70 := deadLeaf 7 0 [v37,v4,v25,v3,v1,v8,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d71 := deadLeaf 7 0 [v37,v5,v25,v3,v1,v8,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d72 := deadLeaf 7 0 [v38,v4,v25,v3,v1,v8,v5,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d73 := deadLeaf 7 0 [v38,v6,v25,v3,v1,v8,v5,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d74 := deadLeaf 7 0 [v39,v4,v25,v3,v1,v8,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d75 := deadLeaf 7 0 [v39,v7,v25,v3,v1,v8,v5,v6]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d76 := deadLeaf 7 0 [v40,v5,v25,v3,v1,v8,v4,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d77 := deadLeaf 7 0 [v40,v6,v25,v3,v1,v8,v4,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d78 := deadLeaf 7 0 [v41,v5,v25,v3,v1,v8,v4,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d79 := deadLeaf 7 0 [v41,v7,v25,v3,v1,v8,v4,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d80 := deadLeaf 7 0 [v42,v6,v25,v3,v1,v8,v4,v5]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d81 := deadLeaf 7 0 [v42,v7,v25,v3,v1,v8,v4,v5]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d82 := deadNode 7 1 [v25,v3,v1,v8,v4,v5,v6,v7] [d38,d39,d40,d41,d42,d43,d44,d45,d46,d47,d48,d49,d50,d51,d52,d53,d54,d55,d56,d57,d58,d59,d60,d61,d62,d63,d64,d65,d66,d67,d68,d69,d70,d71,d72,d73,d74,d75,d76,d77,d78,d79,d80,d81]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d83 := deadLeaf 8 0 [v25,v2,v3,v1,v8,v4,v5,v6,v7]
def coords84 : List ℕ := [1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 35, 36, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 110, 111, 113, 114, 115, 116, 117, 118, 119, 136, 137, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149]
def bank84 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 463055278737118965097190609000548820073035207083758098837785799523707956260871, 113050605160429434838181301024117194828314374671926087821007609967184711168, 31820918351794919167643924378523031536143256897235683686817280997412604347094984957100544, 2005215057982691054050196603601420291334024111274446975782385006794424741247470512564605953, 113050605160429434838181301025035234003549416998350391909781717461502697642]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d84 := (⟨(1,[v43,v4,v1,v8,v3,v5,v6,v7]),by
  apply bound_root [v43,v4,v1,v8,v3,v5,v6,v7] bank84 coords84 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d85 := deadLeaf 8 0 [v43,v2,v4,v1,v8,v3,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d86 := deadLeaf 8 0 [v44,v2,v4,v1,v8,v3,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d87 := deadLeaf 8 0 [v45,v2,v5,v1,v8,v3,v4,v6,v7]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords88 : List ℕ := [19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
def bank88 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2037035974437350305455651474009641647919994275859526360538468856737209820509273908576715200, 1989291048503363990705686401164080061489931562297692836200864592257257401253313330282752, 1897135780812794214399736513131474118075675583833986604390631100078845359993651968, 2035046683390697805641348513671306579090827733424357679871110055343227232322291769298396169, 1895284916636391488336907501899150727736153370334275394917038241762314876541290578]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d88 := (⟨(1,[v46,v5,v1,v8,v3,v4,v6,v7]),by
  apply bound_root [v46,v5,v1,v8,v3,v4,v6,v7] bank88 coords88 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d89 := deadLeaf 8 0 [v46,v2,v5,v1,v8,v3,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d90 := deadLeaf 8 0 [v47,v2,v6,v1,v8,v3,v4,v5,v7]
def coords91 : List ℕ := [19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
def bank91 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2035046683388848748949493055895648299314785910107172459807303270669441563481286511421489344, 1897135780812794214399736513131474118075675583833986604390631100078845359993651968, 2035046683390697805641348513671306579090827733424357679871110055343227232322291769298396169, 1989291048503363990705686401164080061489931562297692836200864592257257401253313330282752, 1895284916636391488336907501899150727736153370334275394917038241762314876541290578]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d91 := (⟨(1,[v48,v6,v1,v8,v3,v4,v5,v7]),by
  apply bound_root [v48,v6,v1,v8,v3,v4,v5,v7] bank91 coords91 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d92 := deadLeaf 8 0 [v48,v2,v6,v1,v8,v3,v4,v5,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d93 := deadLeaf 8 0 [v49,v2,v7,v1,v8,v3,v4,v5,v6]
def coords94 : List ℕ := [19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
def bank94 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2035046685284133665585884544232555801213936637754035651907774723858493195229165719606479058, 1897135780812794214399736513131474118075675583833986604390631100078845359993651968, 2035046683390697805641348513671306579090827733424357679871110055343227232322291769298396169, 1989291048503363990705686401164080061489931562297692836200864592257257401253313330282752]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d94 := (⟨(2,[v50,v1,v8,v3,v4,v5,v6]),by
  apply bound_root [v50,v1,v8,v3,v4,v5,v6] bank94 coords94 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d95 := deadLeaf 8 1 [v50,v2,v1,v8,v3,v4,v5,v6]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d96 := deadLeaf 8 1 [v50,v7,v1,v8,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d97 := deadLeaf 8 0 [v50,v2,v7,v1,v8,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d98 := deadLeaf 8 0 [v51,v3,v4,v1,v8,v2,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d99 := deadLeaf 8 0 [v33,v3,v4,v1,v8,v2,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d100 := deadLeaf 8 0 [v52,v3,v5,v1,v8,v2,v4,v6,v7]
def coords101 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 84, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 99, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 116, 117, 118, 119, 120, 121, 123, 124, 126, 127, 129, 131, 132, 133, 134]
def bank101 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 15906576683819449319569453799119559890583183836014124584504075169366221244670545996809984, 904183985400338180664252496005198311817019663629290388728146869912040113920, 1851768802099892594000389111821547805489923621006800558199501517466928070801415, 441711766143174064979536686369084080738009442594793308687559065346506880, 904183985505599050315393395014746623982282919948441373336063752449044858921, 2021129399650666636948876129349388950019986199336851473432944960342297452231453427872305666]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d101 := (⟨(1,[v34,v3,v1,v8,v2,v4,v6,v7]),by
  apply bound_root [v34,v3,v1,v8,v2,v4,v6,v7] bank101 coords101 8 7
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d102 := deadLeaf 8 0 [v34,v3,v5,v1,v8,v2,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d103 := deadLeaf 8 0 [v53,v3,v6,v1,v8,v2,v4,v5,v7]
def coords104 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 26, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 71, 72, 73, 74, 75, 76, 78, 79, 81, 82, 84, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 99, 101, 102, 103, 104, 105, 106, 108, 109, 111, 112, 114, 116, 117, 118, 119, 120, 121, 123, 124, 126, 127, 129, 131, 132, 133, 134]
def bank104 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2021129399650667541132861529687569614272482204532374335508385903006289920545495796900435714, 904183985400338180664252496005198311817019663629290388728146869912040113920, 1851768802099892594000389111821547805489923621006800558199501517466928070801415, 441711766143174064979536686369084080738009442594793308687559065346506880, 904183985505599050315393395014746623982282919948441373336063752449044858921, 15906576683818545135584053460938895638087178639096785036951789192175623014214405462688000]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d104 := (⟨(1,[v35,v3,v1,v8,v2,v4,v5,v7]),by
  apply bound_root [v35,v3,v1,v8,v2,v4,v5,v7] bank104 coords104 8 7
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d105 := deadLeaf 8 0 [v35,v3,v6,v1,v8,v2,v4,v5,v7]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords106 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 132, 133, 134]
def bank106 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2021121632769372913719904762959208470126375120132557363091651069180095065668161630151646208, 3533262770410094248929892019997571680505177043113685958025330479501271055, 2021121632769372913719904762959208470126375120312553317989130810009445499857067560548835473, 1942431778974992925321143041896365751314504249823523664497540685250217486388511638528, 15912401133334197555615604307127794559341957638124506473312035546762149289076836251224066]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d106 := (⟨(1,[v36,v3,v1,v8,v2,v4,v5,v6]),by
  apply bound_root [v36,v3,v1,v8,v2,v4,v5,v6] bank106 coords106 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d107 := deadLeaf 8 0 [v36,v3,v7,v1,v8,v2,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d108 := deadLeaf 8 0 [v54,v3,v7,v1,v8,v2,v4,v5,v6]
def coords109 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank109 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d109 := (⟨(1,[v37,v4,v1,v8,v2,v3,v6,v7]),by
  apply bound_root [v37,v4,v1,v8,v2,v3,v6,v7] bank109 coords109 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords110 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank110 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d110 := (⟨(1,[v37,v5,v1,v8,v2,v3,v6,v7]),by
  apply bound_root [v37,v5,v1,v8,v2,v3,v6,v7] bank110 coords110 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d111 := deadLeaf 8 0 [v37,v4,v5,v1,v8,v2,v3,v6,v7]
def coords112 : List ℕ := [34, 37, 43, 64, 67, 73, 124, 127, 133]
def bank112 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d112 := (⟨(1,[v38,v4,v1,v8,v2,v3,v5,v7]),by
  apply bound_root [v38,v4,v1,v8,v2,v3,v5,v7] bank112 coords112 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords113 : List ℕ := [34, 37, 43, 64, 67, 73, 124, 127, 133]
def bank113 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d113 := (⟨(1,[v38,v6,v1,v8,v2,v3,v5,v7]),by
  apply bound_root [v38,v6,v1,v8,v2,v3,v5,v7] bank113 coords113 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d114 := deadLeaf 8 0 [v38,v4,v6,v1,v8,v2,v3,v5,v7]
def coords115 : List ℕ := [1, 2, 3, 5, 6, 8, 9, 12, 13, 14, 16, 17, 18, 20, 21, 23, 24, 27, 28, 29, 31, 32, 33, 35, 36, 38, 39, 42, 43, 44, 46, 47, 48, 50, 51, 53, 54, 57, 58, 59, 61, 62, 63, 65, 66, 68, 69, 72, 73, 74, 136, 137, 138, 140, 141, 143, 144, 147, 148, 149]
def bank115 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1895284916636391488336907501899150727680347008938147931337046610503292583818602538, 1940771754635664884056993281944730346544756493130988513476681772507974690115591085063, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024, 2035046683390697805641348513671306579090827733770357120527100329539175346128229984179062017]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d115 := (⟨(1,[v39,v4,v1,v8,v2,v3,v5,v6]),by
  apply bound_root [v39,v4,v1,v8,v2,v3,v5,v6] bank115 coords115 8 6
  all_goals decide +kernel⟩ : Dead 8)
def coords116 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 72, 73, 74, 120, 121, 123, 124, 126, 127, 129, 132, 133, 134]
def bank116 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1895284916636391488336907501899150727678951849903244744747546819721817026500535337, 1940771754635664884056993281944730346544756493130988513476681772507974690115591085063, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024, 2035046683390697805641348513671306579090827733771752279562003516128675136909705541497129218]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d116 := (⟨(1,[v39,v7,v1,v8,v2,v3,v5,v6]),by
  apply bound_root [v39,v7,v1,v8,v2,v3,v5,v6] bank116 coords116 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d117 := deadLeaf 8 0 [v39,v4,v7,v1,v8,v2,v3,v5,v6]
def coords118 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 72, 73, 74, 120, 121, 123, 124, 126, 127, 129, 132, 133, 134]
def bank118 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2037035974439201169632054200072470659152317665155469615930596497264959174282087518114810242, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024, 1940771754635664884056993281944730346544756493130988513476681772507974690115591085063, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1895284916636391488336907501899150727678951849903244744747546819721817026500535337]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d118 := (⟨(1,[v40,v5,v1,v8,v2,v3,v4,v7]),by
  apply bound_root [v40,v5,v1,v8,v2,v3,v4,v7] bank118 coords118 8 6
  all_goals decide +kernel⟩ : Dead 8)
def coords119 : List ℕ := [19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
def bank119 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1989291048503363990705686401164080061489931562297692836200864592257257401253313330282752, 2035046683388848748949493055895648299314785910107172459807303270669441563481286511421489344, 1897135780812794214399736513131474118075675583833986604390631100078845359993651968, 2035046683390697805641348513671306579090827733424357679871110055343227232322291769298396169, 1895284916636391488336907501899150727736153370334275394917038241762314876541290578]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d119 := (⟨(1,[v40,v6,v1,v8,v2,v3,v4,v7]),by
  apply bound_root [v40,v6,v1,v8,v2,v3,v4,v7] bank119 coords119 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d120 := deadLeaf 8 0 [v40,v5,v6,v1,v8,v2,v3,v4,v7]
def coords121 : List ℕ := [20, 23, 27, 50, 53, 57, 140, 143, 147]
def bank121 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d121 := (⟨(1,[v41,v5,v1,v8,v2,v3,v4,v6]),by
  apply bound_root [v41,v5,v1,v8,v2,v3,v4,v6] bank121 coords121 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords122 : List ℕ := [20, 23, 27, 50, 53, 57, 140, 143, 147]
def bank122 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d122 := (⟨(1,[v41,v7,v1,v8,v2,v3,v4,v6]),by
  apply bound_root [v41,v7,v1,v8,v2,v3,v4,v6] bank122 coords122 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d123 := deadLeaf 8 0 [v41,v5,v7,v1,v8,v2,v3,v4,v6]
def coords124 : List ℕ := [35, 38, 43, 65, 68, 73, 140, 143, 148]
def bank124 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Hard
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d124 := (⟨(1,[v42,v6,v1,v8,v2,v3,v4,v5]),by
  apply bound_root [v42,v6,v1,v8,v2,v3,v4,v5] bank124 coords124 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords125 : List ℕ := [35, 38, 43, 65, 68, 73, 140, 143, 148]
def bank125 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d125 := (⟨(1,[v42,v7,v1,v8,v2,v3,v4,v5]),by
  apply bound_root [v42,v7,v1,v8,v2,v3,v4,v5] bank125 coords125 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d126 := deadLeaf 8 0 [v42,v6,v7,v1,v8,v2,v3,v4,v5]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d127 := deadNode 8 2 [v1,v8,v2,v3,v4,v5,v6,v7] [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23,d24,d25,d26,d27,d28,d29,d30,d31,d32,d33,d34,d35,d36,d37,d82,d83,d84,d85,d86,d87,d88,d89,d90,d91,d92,d93,d94,d95,d96,d97,d98,d99,d100,d101,d102,d103,d104,d105,d106,d107,d108,d109,d110,d111,d112,d113,d114,d115,d116,d117,d118,d119,d120,d121,d122,d123,d124,d125,d126]
end PEqualNP.Outside.V_meta_123631__k10_aux.Hard

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def v0 : W := 2037035976334486086268445688409378161051421627040135992365201183016655734687110704311861232
def v1 : W := 0
def v2 : W := 1897137590064134625926452717102753348371609944204713444717100813710758503763676160
def v3 : W := 2037035974437348496204257142589591142669125712646840665780205480777654735765026609821675520
def v4 : W := 62163507413635032874021846281362526378041469934549742955764347937062396012612714791057
def v5 : W := 57894277771594964781797949025331536919187331475203527794816256428552096845824
def v6 : W := 1897079694019623805969955192129609183126385405919575049114358362712581299777904642
def v7 : W := 2036973810929934862938176265628359808446455836704408215631986017855658409847894626937210148
def v8 : W := 828288892010148414508632648550419614656645704
def v9 : W := 2037035974437348496204311062482925443948715045294326306431427004637280486052578202419721215
def v10 : W := 46766625800258270939266337725565076226001871536143
def v11 : W := 1897137590064188545819787018382342681019095584855934968576726563998310096361721855
def v12 : W := 2036973812827072451235571666563096798525090352196001700893184685006444237367324093468606318
def v13 : W := 2037035976334428191990674093444596363102443062129017063304665245826586483506908154086551551
def v14 : W := 2037035974437406392248821882439422968921859210539550844716565400240022937050755406405492733
def v15 : W := 62165404551223330269422781018352605012556961528035004154431498722889915442079246187227
def v16 : W := 2037035976334486086268445688409378161051468392837647358625992034845748651212917091526751671
def v17 : W := 1897137590064134625926452717102800114997410202475652711054826378786984505635212303
def v18 : W := 2037035974437348496204257142589591142669172479272640924051144747115380300841252611693211663
def v19 : W := 43557472234441965424307564606143227527169
def v20 : W := 62163507413635032874021846281362526424808095691250541660588720238319907632471358800031
def v21 : W := 46766625146896187422636856360951607133853458628608
def v22 : W := 57894277771594964781797949025331537572549414991833009159429725520700509753359
def v23 : W := 87114944468883930848615129212286455054338
def v24 : W := 1897079694019623805969955192129655949752098549246045431521235312659595015194386447
def v25 : W := 174229888937767861697230258424572910108676
def v26 : W := 62165404551223330269422781018352604965790335902006622152933022694555097640650284759760
def v27 : W := 2036973812827072453002310891554812525549255951657041336650632388454296612219763894674492719
def v28 : W := 2036973810929934862938176265628359808446502603330034244013987516331686744665696055898637615
def v29 : W := 2037035974437348496204257142589591142669172479329788327622732605752071825604512526208857391
def v30 : W := 2037035974437348497971050287474641170972880644799925236284708838714199499497102525385901503
def v31 : W := 2036973810929992757215947860593141606395481168241806535158040083003120609314990754536854831
def v32 : W := 2036973812827014556957800071598315000576111786456332534989093681515196492249065069221487919
def v33 : W := 348459777875535723394460516849145820217352
def v34 : W := 2036973810929934862938176265628359808446502604157974676246260395116924932699266524735065967
def v35 : W := 2037035976334486086268391768516043859771879061018450609984918925494755549475785113585351680
def v36 : W := 1766793144885050028303708166712744476566136622586773876976643994072121344
def v37 : W := 62165404551223330215502887684051325423223128800017381532586478263999130127122406345873
def v38 : W := 1897137590064134627571907059142571836697521012371339724838494859296789300588321792
def v39 : W := 1897079694019569887722075232889838338314048793769522180940453327593644759455891456
def v40 : W := 1897137590064188544174332676342524193183946556354766312891005848829695044085689346
def v41 : W := 89205703136137145188981892313381329975642112
def v42 : W := 1897137590064134625926452717102753349110693133078724714036751569947796788444679752
def v43 : W := 62163507413633266080876961231334222669874750874239702825056774638588551477850651230208
def v44 : W := 2037035974437348497971050287474641170972833879365900975820336188350953209609561371885236369
def v45 : W := 2037035974437406390482028737554372940618151044005348446839406393927485767394692501967237120
def v46 : W := 356822812544548580755927569253525319902568448
def v47 : W := 2037035976334428190223880948559546334798734895416403259155231949136085529224082589697011714
def v48 : W := 713645625089097161511855138507050639805136896
def v49 : W := 2037035974437348496204257142589591142669125712761483932701256733774432245808395584673184328
def v50 : W := 62163507471529310645616811063160475403373006853737074430967875731878652441164811636881
def v51 : W := 62165404493329052497827816236554655987224596319955662530813462295425108593912492695699
def v52 : W := 62163507413635032874021846281362526378042298223441753104178856569710946432227371436761
def v53 : W := 1897137588297395400934736990078634514663304593251050252642153178969009851874750466
def v54 : W := 57894277771594964781797949025332365208079341623618036427464806848166753491528
def v55 : W := 1897079694019623805969955192129609183954674297929723463622991011263000914434550346
def v56 : W := 46767453740690503212145122963753109796470707964495
def v57 : W := 57894277771593319327455909206843211008119164848923406400770670397755272200192
def v58 : W := 2037035974437348496204311060837471101908896556968415238264800724515886440466547405595075583
def v59 : W := 1897137590064134627571907059142571836698174374454856354319859472765881449001229327
def v60 : W := 2037035976334486086268391770161498201811697549165950271879270915238185810435053250458713088
def v61 : W := 62165404551223330215504533138393365241711454711085548158866599658044716157919230991505
def v62 : W := 1897137590064188545819787018382342681509857624521392593012399894415725840910334978
def v63 : W := 44602851568068572594490946156690664987821056
def v64 : W := 2036973812827072453002310893200266867589027673357326376435257170099662322987993262537710884
def v65 : W := 1897137590064134627571907059142571837436604201245350994158145615533827585269325384
def v66 : W := 2037035974437348496204257142589591142669125712704162299240731107276043490786711097247429924
def v67 : W := 2037035974437348497971050287474641170972833878174342765374941782203595472243907239652001205
def v68 : W := 2036973812827014556957800071598315000576065019830793621551561066970016772560475926715114790
def v69 : W := 2036973810929934862938176265628359808446455837532697107642134432364291058398314241593855852
def v70 : W := 2036973812827072453002310891554812525549209185031415308268630889978268277401962465713065252
def v71 : W := 178411406272274290377963784626762659951284224
def v72 : W := 2036973810929934862938176265628359808446455836647086582171460391357269654826210139511455744
def v73 : W := 2036973810929992757215947860593141606395481168241327402963461221383453226104323179034055972
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d0 := deadLeaf 8 0 [v0,v1,v2,v3,v4,v5,v6,v7,v8]
def coords1 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank1 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d1 := (⟨(0,[v9,v1,v10,v3,v4,v5,v6,v7,v8]),by
  apply bound_root [v9,v1,v10,v3,v4,v5,v6,v7,v8] bank1 coords1 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d2 := deadLeaf 8 0 [v11,v1,v10,v2,v4,v5,v6,v7,v8]
def coords3 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank3 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d3 := (⟨(0,[v12,v1,v10,v2,v3,v5,v6,v7,v8]),by
  apply bound_root [v12,v1,v10,v2,v3,v5,v6,v7,v8] bank3 coords3 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d4 := deadLeaf 8 0 [v13,v1,v10,v2,v3,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d5 := deadLeaf 8 0 [v14,v1,v10,v2,v3,v4,v5,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d6 := deadLeaf 8 0 [v15,v1,v10,v2,v3,v4,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d7 := deadLeaf 8 0 [v16,v1,v10,v2,v3,v4,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d8 := deadLeaf 8 0 [v17,v10,v1,v3,v4,v5,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d9 := deadLeaf 8 0 [v17,v2,v1,v3,v4,v5,v6,v7,v8]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d10 := deadLeaf 8 0 [v18,v10,v1,v2,v4,v5,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d11 := deadLeaf 8 0 [v18,v3,v1,v2,v4,v5,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d12 := deadLeaf 8 0 [v19,v10,v1,v2,v3,v5,v6,v7,v8]
def coords13 : List ℕ := [30, 31, 32, 34, 35, 37, 38, 40, 43, 60, 61, 62, 64, 65, 67, 68, 70, 73, 75, 76, 77, 79, 80, 82, 83, 85, 88, 105, 106, 107, 109, 110, 112, 113, 115, 118, 120, 121, 122, 124, 125, 127, 128, 130, 133, 135, 136, 137, 139, 140, 142, 143, 145, 148]
def bank13 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2005269333192006103254997949783801833644267959960545886810292011841272180221127638308904495, 31828565713420582756717856206744997299186833493065894509076419822989941140298478160773248, 2005207289204722907760603424557002492270205679906357212663661727530280732246693569074692352, 31766643142017719282195640350997998221225311164496123329969140506117354836843894139389186, 462263731252098274578329185975122674960559967280616558455026023517358757357780]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d13 := (⟨(1,[v20,v1,v2,v3,v5,v6,v7,v8]),by
  apply bound_root [v20,v1,v2,v3,v5,v6,v7,v8] bank13 coords13 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d14 := deadLeaf 8 0 [v20,v10,v1,v2,v3,v5,v6,v7,v8]
def coords15 : List ℕ := [20, 23, 27, 50, 53, 57, 140, 143, 147]
def bank15 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d15 := (⟨(0,[v20,v4,v1,v2,v3,v5,v6,v7,v8]),by
  apply bound_root [v20,v4,v1,v2,v3,v5,v6,v7,v8] bank15 coords15 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d16 := deadLeaf 8 0 [v21,v10,v1,v2,v3,v4,v6,v7,v8]
def coords17 : List ℕ := [0, 1, 4, 7, 12, 13, 15, 16, 19, 22, 27, 28, 30, 31, 34, 37, 42, 43, 45, 46, 49, 52, 57, 58, 60, 61, 64, 67, 72, 73, 120, 121, 124, 127, 132, 133]
def bank17 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2005214940359697413024922579006235895638564211942510515555291734155172294840483501323400403, 31331363894272489807167648827105239329781490611574118066724138598643001370628869390011440, 31331363894272489807167648827105239329781489818658733230079760232928573898687126955152205, 489672080516183436355460576037026083122691972731177693909901683341667664618227256404130]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d17 := (⟨(1,[v22,v1,v2,v3,v4,v6,v7,v8]),by
  apply bound_root [v22,v1,v2,v3,v4,v6,v7,v8] bank17 coords17 8 5
  all_goals decide +kernel⟩ : Dead 8)
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d18 := deadLeaf 8 0 [v22,v10,v1,v2,v3,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d19 := deadLeaf 8 0 [v22,v5,v1,v2,v3,v4,v6,v7,v8]
def coords20 : List ℕ := [30, 34, 37, 43, 60, 64, 67, 73, 120, 124, 127, 133]
def bank20 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 29846680971933862069867336093910302726028839784762460382109054641091305157304816392243336, 29846680971933862069867336093910302726028840831410768366479634083834349420267916406257527]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d20 := (⟨(1,[v23,v1,v2,v3,v4,v5,v7,v8]),by
  apply bound_root [v23,v1,v2,v3,v4,v5,v7,v8] bank20 coords20 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d21 := deadLeaf 8 0 [v23,v10,v1,v2,v3,v4,v5,v7,v8]
def coords22 : List ℕ := [0, 4, 7, 12, 15, 19, 22, 27, 45, 49, 52, 57, 120, 124, 127, 132]
def bank22 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 29839849504556445301254411549141726323482255019462743566356865489378483037239804078622856, 29839849504556445301254411549141726323482256066111051550727444932121527300202904092637047, 2007196126829929640967191276860236434727986137599825199085413004422259772463133802090760328]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d22 := (⟨(0,[v23,v6,v1,v2,v3,v4,v5,v7,v8]),by
  apply bound_root [v23,v6,v1,v2,v3,v4,v5,v7,v8] bank22 coords22 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d23 := deadLeaf 8 0 [v24,v10,v1,v2,v3,v4,v5,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d24 := deadLeaf 8 0 [v25,v10,v1,v2,v3,v4,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d25 := deadLeaf 7 0 [v26,v1,v2,v3,v4,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d26 := deadLeaf 7 0 [v27,v28,v1,v3,v4,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d27 := deadLeaf 7 0 [v27,v2,v1,v3,v4,v5,v6,v8]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d28 := deadLeaf 7 0 [v29,v3,v1,v2,v4,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d29 := deadLeaf 7 0 [v19,v28,v1,v2,v3,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d30 := deadLeaf 7 0 [v30,v28,v1,v2,v3,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d31 := deadLeaf 7 0 [v30,v4,v1,v2,v3,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d32 := deadLeaf 7 0 [v21,v28,v1,v2,v3,v4,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d33 := deadLeaf 7 0 [v31,v5,v1,v2,v3,v4,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d34 := deadLeaf 7 0 [v23,v28,v1,v2,v3,v4,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d35 := deadLeaf 7 0 [v23,v6,v1,v2,v3,v4,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d36 := deadLeaf 7 0 [v32,v28,v1,v2,v3,v4,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d37 := deadLeaf 7 0 [v33,v28,v1,v2,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d38 := deadLeaf 7 0 [v34,v28,v1,v2,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d39 := deadLeaf 7 0 [v34,v8,v1,v2,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d40 := deadLeaf 7 0 [v9,v1,v28,v3,v4,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d41 := deadLeaf 7 0 [v11,v1,v28,v2,v4,v5,v6,v8]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d42 := deadLeaf 7 0 [v12,v1,v28,v2,v3,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d43 := deadLeaf 7 0 [v13,v1,v28,v2,v3,v4,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d44 := deadLeaf 7 0 [v14,v1,v28,v2,v3,v4,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d45 := deadLeaf 7 0 [v16,v1,v28,v2,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d46 := deadLeaf 7 0 [v35,v2,v28,v1,v4,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d47 := deadLeaf 7 0 [v35,v3,v28,v1,v4,v5,v6,v8]
def coords48 : List ℕ := [19, 22, 27, 49, 52, 57, 94, 97, 102, 124, 127, 132]
def bank48 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27856902240471604598542847020982949210960251103735360270918137515833359411862003879397668, 2009179074094014481669902841388395211840508142766093417894645151989731650272831150358677796]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d48 := (⟨(1,[v36,v28,v1,v3,v5,v6,v8]),by
  apply bound_root [v36,v28,v1,v3,v5,v6,v8] bank48 coords48 7 3
  all_goals decide +kernel⟩ : Dead 7)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d49 := deadLeaf 7 0 [v36,v2,v28,v1,v3,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d50 := deadLeaf 7 0 [v36,v4,v28,v1,v3,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d51 := deadLeaf 7 0 [v37,v2,v28,v1,v3,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d52 := deadLeaf 7 0 [v38,v2,v28,v1,v3,v4,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d53 := deadLeaf 7 0 [v38,v5,v28,v1,v3,v4,v6,v8]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d54 := deadLeaf 7 0 [v39,v2,v28,v1,v3,v4,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d55 := deadLeaf 7 1 [v40,v28,v1,v3,v4,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d56 := deadLeaf 7 0 [v40,v2,v28,v1,v3,v4,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d57 := deadLeaf 7 0 [v40,v6,v28,v1,v3,v4,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d58 := deadLeaf 7 0 [v41,v2,v28,v1,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d59 := deadLeaf 7 1 [v42,v28,v1,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d60 := deadLeaf 7 0 [v42,v2,v28,v1,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d61 := deadLeaf 7 0 [v42,v8,v28,v1,v3,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d62 := deadLeaf 7 0 [v43,v3,v28,v1,v2,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d63 := deadLeaf 7 0 [v44,v3,v28,v1,v2,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d64 := deadLeaf 7 0 [v45,v3,v28,v1,v2,v4,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d65 := deadLeaf 7 0 [v46,v3,v28,v1,v2,v4,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d66 := deadLeaf 7 0 [v47,v3,v28,v1,v2,v4,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d67 := deadLeaf 7 0 [v48,v3,v28,v1,v2,v4,v5,v6]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d68 := deadLeaf 7 0 [v49,v3,v28,v1,v2,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d69 := deadLeaf 7 0 [v49,v8,v28,v1,v2,v4,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d70 := deadLeaf 7 0 [v50,v4,v28,v1,v2,v3,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d71 := deadLeaf 7 0 [v50,v5,v28,v1,v2,v3,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d72 := deadLeaf 7 0 [v51,v4,v28,v1,v2,v3,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d73 := deadLeaf 7 0 [v51,v6,v28,v1,v2,v3,v5,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d74 := deadLeaf 7 0 [v52,v4,v28,v1,v2,v3,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d75 := deadLeaf 7 0 [v52,v8,v28,v1,v2,v3,v5,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d76 := deadLeaf 7 0 [v53,v5,v28,v1,v2,v3,v4,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d77 := deadLeaf 7 0 [v53,v6,v28,v1,v2,v3,v4,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d78 := deadLeaf 7 0 [v54,v5,v28,v1,v2,v3,v4,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d79 := deadLeaf 7 0 [v54,v8,v28,v1,v2,v3,v4,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d80 := deadLeaf 7 0 [v55,v6,v28,v1,v2,v3,v4,v5]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d81 := deadLeaf 7 0 [v55,v8,v28,v1,v2,v3,v4,v5]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d82 := deadNode 7 1 [v28,v1,v2,v3,v4,v5,v6,v8] [d25,d26,d27,d28,d29,d30,d31,d32,d33,d34,d35,d36,d37,d38,d39,d40,d41,d42,d43,d44,d45,d46,d47,d48,d49,d50,d51,d52,d53,d54,d55,d56,d57,d58,d59,d60,d61,d62,d63,d64,d65,d66,d67,d68,d69,d70,d71,d72,d73,d74,d75,d76,d77,d78,d79,d80,d81]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d83 := deadLeaf 8 0 [v28,v10,v1,v2,v3,v4,v5,v6,v8]
def coords84 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank84 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d84 := (⟨(0,[v28,v7,v1,v2,v3,v4,v5,v6,v8]),by
  apply bound_root [v28,v7,v1,v2,v3,v4,v5,v6,v8] bank84 coords84 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d85 := deadLeaf 8 0 [v33,v10,v1,v2,v3,v4,v5,v6,v7]
def coords86 : List ℕ := [0, 1, 3, 4, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19, 21, 22, 24, 27, 28, 29, 30, 31, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 54, 57, 58, 59, 60, 61, 63, 64, 66, 67, 69, 72, 73, 74, 120, 121, 123, 124, 126, 127, 129, 132, 133, 134]
def bank86 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1940771754635664884056993281944730346545582427279651199937665648650608220047886868055, 1895284916636391488336907501899150728871812824745469278769867937883418533447992192, 1895284916636391488336907501899150727678951849903244744747546819721817026500535337, 1989291048503363990705686401164080061489931383717336368592981136284037372381976617681024, 2035046683390697805641348513671306579090827733771752279562003516128675136909705541497129218]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d86 := (⟨(1,[v56,v1,v2,v3,v4,v5,v6,v7]),by
  apply bound_root [v56,v1,v2,v3,v4,v5,v6,v7] bank86 coords86 8 6
  all_goals decide +kernel⟩ : Dead 8)
def coords87 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank87 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d87 := (⟨(0,[v56,v10,v1,v2,v3,v4,v5,v6,v7]),by
  apply bound_root [v56,v10,v1,v2,v3,v4,v5,v6,v7] bank87 coords87 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords88 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank88 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d88 := (⟨(0,[v56,v8,v1,v2,v3,v4,v5,v6,v7]),by
  apply bound_root [v56,v8,v1,v2,v3,v4,v5,v6,v7] bank88 coords88 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d89 := deadLeaf 8 0 [v35,v2,v1,v10,v4,v5,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d90 := deadLeaf 8 0 [v35,v3,v1,v10,v4,v5,v6,v7,v8]
def coords91 : List ℕ := [19, 22, 27, 49, 52, 57, 94, 97, 102, 124, 127, 132]
def bank91 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27856902240471604598542847020982949210960251103735360270918137515833359411862003879397668, 2009179074094014481669902841388395211840508142766093417894645151989731650272831150358677796]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d91 := (⟨(1,[v36,v1,v10,v3,v5,v6,v7,v8]),by
  apply bound_root [v36,v1,v10,v3,v5,v6,v7,v8] bank91 coords91 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d92 := deadLeaf 8 0 [v36,v2,v1,v10,v3,v5,v6,v7,v8]
def coords93 : List ℕ := [20, 23, 25, 27, 50, 53, 55, 57, 95, 98, 100, 102, 140, 143, 145, 147]
def bank93 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 29839849504556445301254411549141726323482255019462743566356865489378483037239804078622856, 2007196126829929640967191276860236434727986137599825199085413004422259772463133802090760328, 29839849504556445301254411549141726323482256066111051550727444932121527300202904092637047]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d93 := (⟨(0,[v36,v4,v1,v10,v3,v5,v6,v7,v8]),by
  apply bound_root [v36,v4,v1,v10,v3,v5,v6,v7,v8] bank93 coords93 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d94 := deadLeaf 8 0 [v37,v2,v1,v10,v3,v5,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d95 := deadLeaf 8 0 [v57,v2,v1,v10,v3,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d96 := deadLeaf 7 0 [v58,v1,v10,v3,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d97 := deadLeaf 7 0 [v59,v38,v1,v3,v4,v6,v7,v8]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d98 := deadLeaf 7 0 [v59,v10,v1,v3,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d99 := deadLeaf 7 0 [v60,v3,v1,v10,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d100 := deadLeaf 7 0 [v36,v38,v1,v10,v3,v6,v7,v8]
def coords101 : List ℕ := [20, 23, 25, 27, 50, 53, 55, 57, 95, 98, 100, 102, 140, 143, 145, 147]
def bank101 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 29839849504556445301254411549141726323482255019462743566356865489378483037239804078622856, 29839849504556445301254411549141726323482256066111051550727444932121527300202904092637047]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d101 := (⟨(0,[v36,v4,v1,v10,v3,v6,v7,v8]),by
  apply bound_root [v36,v4,v1,v10,v3,v6,v7,v8] bank101 coords101 7 2
  all_goals decide +kernel⟩ : Dead 7)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d102 := deadLeaf 7 0 [v61,v38,v1,v10,v3,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d103 := deadLeaf 7 0 [v39,v38,v1,v10,v3,v4,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d104 := deadLeaf 7 0 [v62,v38,v1,v10,v3,v4,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d105 := deadLeaf 7 0 [v62,v6,v1,v10,v3,v4,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d106 := deadLeaf 7 0 [v63,v38,v1,v10,v3,v4,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d107 := deadLeaf 7 0 [v64,v7,v1,v10,v3,v4,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d108 := deadLeaf 7 0 [v41,v38,v1,v10,v3,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d109 := deadLeaf 7 0 [v65,v8,v1,v10,v3,v4,v6,v7]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d110 := deadLeaf 7 0 [v0,v1,v38,v3,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d111 := deadLeaf 7 0 [v11,v1,v38,v10,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d112 := deadLeaf 7 0 [v12,v1,v38,v10,v3,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d113 := deadLeaf 7 0 [v14,v1,v38,v10,v3,v4,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d114 := deadLeaf 7 0 [v15,v1,v38,v10,v3,v4,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d115 := deadLeaf 7 0 [v16,v1,v38,v10,v3,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d116 := deadLeaf 7 0 [v18,v10,v38,v1,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d117 := deadLeaf 7 0 [v18,v3,v38,v1,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d118 := deadLeaf 7 0 [v19,v10,v38,v1,v3,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d119 := deadLeaf 7 1 [v20,v38,v1,v3,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d120 := deadLeaf 7 0 [v20,v10,v38,v1,v3,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d121 := deadLeaf 7 0 [v20,v4,v38,v1,v3,v6,v7,v8]
def coords122 : List ℕ := [30, 34, 37, 43, 60, 64, 67, 73, 120, 124, 127, 133]
def bank122 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 29846680971933862069867336093910302726028839784762460382109054641091305157304816392243336, 29846680971933862069867336093910302726028840831410768366479634083834349420267916406257527]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d122 := (⟨(1,[v23,v38,v1,v3,v4,v7,v8]),by
  apply bound_root [v23,v38,v1,v3,v4,v7,v8] bank122 coords122 7 3
  all_goals decide +kernel⟩ : Dead 7)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d123 := deadLeaf 7 0 [v23,v10,v38,v1,v3,v4,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d124 := deadLeaf 7 0 [v23,v6,v38,v1,v3,v4,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d125 := deadLeaf 7 0 [v24,v10,v38,v1,v3,v4,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d126 := deadLeaf 7 0 [v28,v10,v38,v1,v3,v4,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d127 := deadLeaf 7 0 [v28,v7,v38,v1,v3,v4,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d128 := deadLeaf 7 0 [v56,v10,v38,v1,v3,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d129 := deadLeaf 7 0 [v56,v8,v38,v1,v3,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d130 := deadLeaf 7 0 [v43,v3,v38,v1,v10,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d131 := deadLeaf 7 0 [v44,v3,v38,v1,v10,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d132 := deadLeaf 7 0 [v46,v3,v38,v1,v10,v4,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d133 := deadLeaf 7 0 [v47,v3,v38,v1,v10,v4,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d134 := deadLeaf 7 0 [v66,v3,v38,v1,v10,v4,v6,v8]
def coords135 : List ℕ := [19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def bank135 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1897135780812794214399736513131474118304481665558109205068596788240836760156672932, 2037035974437350305455651474009641647919994275859526360538468856737209820509273908576715200, 2035046683390697805641348513671306579090827733424357679871110055343227232322291769298396169, 1895284916636391488336907501899150727736153370334275394917038241762314876541290578]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d135 := (⟨(1,[v49,v38,v1,v10,v4,v6,v7]),by
  apply bound_root [v49,v38,v1,v10,v4,v6,v7] bank135 coords135 7 5
  all_goals decide +kernel⟩ : Dead 7)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d136 := deadLeaf 7 0 [v49,v3,v38,v1,v10,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d137 := deadLeaf 7 0 [v49,v8,v38,v1,v10,v4,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d138 := deadLeaf 7 0 [v51,v4,v38,v1,v10,v3,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d139 := deadLeaf 7 0 [v51,v6,v38,v1,v10,v3,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d140 := deadLeaf 7 0 [v67,v4,v38,v1,v10,v3,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d141 := deadLeaf 7 0 [v67,v7,v38,v1,v10,v3,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d142 := deadLeaf 7 0 [v52,v4,v38,v1,v10,v3,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d143 := deadLeaf 7 0 [v52,v8,v38,v1,v10,v3,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d144 := deadLeaf 7 0 [v68,v6,v38,v1,v10,v3,v4,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d145 := deadLeaf 7 0 [v68,v7,v38,v1,v10,v3,v4,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d146 := deadLeaf 7 0 [v55,v6,v38,v1,v10,v3,v4,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d147 := deadLeaf 7 0 [v55,v8,v38,v1,v10,v3,v4,v7]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d148 := deadLeaf 7 0 [v69,v7,v38,v1,v10,v3,v4,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d149 := deadLeaf 7 0 [v69,v8,v38,v1,v10,v3,v4,v6]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d150 := deadNode 7 1 [v38,v1,v10,v3,v4,v6,v7,v8] [d96,d97,d98,d99,d100,d101,d102,d103,d104,d105,d106,d107,d108,d109,d110,d111,d112,d113,d114,d115,d116,d117,d118,d119,d120,d121,d122,d123,d124,d125,d126,d127,d128,d129,d130,d131,d132,d133,d134,d135,d136,d137,d138,d139,d140,d141,d142,d143,d144,d145,d146,d147,d148,d149]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d151 := deadLeaf 8 0 [v38,v2,v1,v10,v3,v4,v6,v7,v8]
def coords152 : List ℕ := [34, 37, 43, 64, 67, 73, 124, 127, 133]
def bank152 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d152 := (⟨(0,[v38,v5,v1,v10,v3,v4,v6,v7,v8]),by
  apply bound_root [v38,v5,v1,v10,v3,v4,v6,v7,v8] bank152 coords152 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d153 := deadLeaf 8 0 [v39,v2,v1,v10,v3,v4,v5,v7,v8]
def coords154 : List ℕ := [0, 1, 4, 7, 12, 13, 15, 16, 19, 22, 27, 28, 30, 31, 34, 37, 42, 43, 45, 46, 49, 52, 57, 58, 60, 61, 64, 67, 72, 73, 75, 76, 79, 82, 87, 88, 90, 91, 94, 97, 102, 103, 105, 106, 109, 112, 117, 118, 120, 121, 124, 127, 132, 133]
def bank154 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2037028325178592594401193004998649441603528950435348664797640860791992436309190740128966818, 29179606487803682866533436835251640509890641534246778869401240861695028117647555, 455931351371932544789584950550806564384967009249418183609847636344534728903728, 31331363894272491546401093569261468857657095116510978964896441818580448357713196916986701, 2005214940359697412997747056432139704552191155541767398372544276788335247661609069628687376]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d154 := (⟨(1,[v40,v1,v10,v3,v4,v5,v7,v8]),by
  apply bound_root [v40,v1,v10,v3,v4,v5,v7,v8] bank154 coords154 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d155 := deadLeaf 8 0 [v40,v2,v1,v10,v3,v4,v5,v7,v8]
def coords156 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank156 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d156 := (⟨(0,[v40,v6,v1,v10,v3,v4,v5,v7,v8]),by
  apply bound_root [v40,v6,v1,v10,v3,v4,v5,v7,v8] bank156 coords156 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d157 := deadLeaf 8 0 [v63,v2,v1,v10,v3,v4,v5,v6,v8]
def coords158 : List ℕ := [19, 20, 22, 23, 25, 27, 49, 50, 52, 53, 55, 57, 79, 80, 82, 83, 85, 87, 94, 95, 97, 98, 100, 102, 124, 125, 127, 128, 130, 132, 139, 140, 142, 143, 145, 147]
def bank158 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 31339132672703915709867942929483176038447092975791734663527071410289636214717004984723098, 31820916455120497460404643340028758694309326022913315203979750760654893691187111594690592, 489672080516183436355460576037026083122691315744144543547416751749713473580783524663621, 2005214940359697413024922579006235895638564212237021944208902503262437653615776148513490976]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d158 := (⟨(1,[v70,v1,v10,v3,v4,v5,v6,v8]),by
  apply bound_root [v70,v1,v10,v3,v4,v5,v6,v8] bank158 coords158 8 5
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d159 := deadLeaf 8 0 [v70,v2,v1,v10,v3,v4,v5,v6,v8]
def coords160 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank160 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d160 := (⟨(0,[v70,v7,v1,v10,v3,v4,v5,v6,v8]),by
  apply bound_root [v70,v7,v1,v10,v3,v4,v5,v6,v8] bank160 coords160 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d161 := deadLeaf 8 0 [v41,v2,v1,v10,v3,v4,v5,v6,v7]
def coords162 : List ℕ := [19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
def bank162 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2035046683388848748949493055895648299314785910871719610934249521715326911729891921722315492, 1897135780812794214399736513131474118075675583833986604390631100078845359993651968, 2035046683390697805641348513671306579090827733424357679871110055343227232322291769298396169, 1989291048503363990705686401164080061489931562297692836200864592257257401253313330282752, 1895284916636391488336907501899150727736153370334275394917038241762314876541290578]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d162 := (⟨(1,[v42,v1,v10,v3,v4,v5,v6,v7]),by
  apply bound_root [v42,v1,v10,v3,v4,v5,v6,v7] bank162 coords162 8 6
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d163 := deadLeaf 8 0 [v42,v2,v1,v10,v3,v4,v5,v6,v7]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords164 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank164 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d164 := (⟨(0,[v42,v8,v1,v10,v3,v4,v5,v6,v7]),by
  apply bound_root [v42,v8,v1,v10,v3,v4,v5,v6,v7] bank164 coords164 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d165 := deadLeaf 8 0 [v43,v3,v1,v10,v2,v5,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d166 := deadLeaf 8 0 [v44,v3,v1,v10,v2,v5,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d167 := deadLeaf 8 0 [v71,v3,v1,v10,v2,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d168 := deadLeaf 8 0 [v45,v3,v1,v10,v2,v4,v6,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d169 := deadLeaf 8 0 [v46,v3,v1,v10,v2,v4,v5,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d170 := deadLeaf 8 0 [v47,v3,v1,v10,v2,v4,v5,v7,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d171 := deadLeaf 8 0 [v72,v3,v1,v10,v2,v4,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d172 := deadLeaf 8 0 [v66,v3,v1,v10,v2,v4,v5,v6,v8]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d173 := deadLeaf 8 0 [v48,v3,v1,v10,v2,v4,v5,v6,v7]
def coords174 : List ℕ := [19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
def bank174 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1897135780812794214399736513131474118304481665558109205068596788240836760156672932, 2035046683388848748949493055895648299314785910107172459807303270669441563481286511421489344, 2035046683390697805641348513671306579090827733424357679871110055343227232322291769298396169, 1989291048503363990705686401164080061489931562297692836200864592257257401253313330282752, 1895284916636391488336907501899150727736153370334275394917038241762314876541290578]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d174 := (⟨(1,[v49,v1,v10,v2,v4,v5,v6,v7]),by
  apply bound_root [v49,v1,v10,v2,v4,v5,v6,v7] bank174 coords174 8 6
  all_goals decide +kernel⟩ : Dead 8)
def coords175 : List ℕ := [19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149]
def bank175 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1897135780812794214399736513131474118304481665558109205068596788240836760156672932, 1897135780812794214399736513131474118075675583833986604390631100078845359993651968, 2035046683388848748949493055895648299314785910107172459807303270669441563481286511421489344, 2035046683390697805641348513671306579090827733424357679871110055343227232322291769298396169, 1989291048503363990705686401164080061489931562297692836200864592257257401253313330282752, 1895284916636391488336907501899150727736153370334275394917038241762314876541290578]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d175 := (⟨(0,[v49,v3,v1,v10,v2,v4,v5,v6,v7]),by
  apply bound_root [v49,v3,v1,v10,v2,v4,v5,v6,v7] bank175 coords175 8 6
  all_goals decide +kernel⟩ : Dead 8)
def coords176 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank176 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d176 := (⟨(0,[v49,v8,v1,v10,v2,v4,v5,v6,v7]),by
  apply bound_root [v49,v8,v1,v10,v2,v4,v5,v6,v7] bank176 coords176 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords177 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank177 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d177 := (⟨(0,[v50,v4,v1,v10,v2,v3,v6,v7,v8]),by
  apply bound_root [v50,v4,v1,v10,v2,v3,v6,v7,v8] bank177 coords177 8 2
  all_goals decide +kernel⟩ : Dead 8)
def coords178 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank178 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d178 := (⟨(0,[v50,v5,v1,v10,v2,v3,v6,v7,v8]),by
  apply bound_root [v50,v5,v1,v10,v2,v3,v6,v7,v8] bank178 coords178 8 2
  all_goals decide +kernel⟩ : Dead 8)
def coords179 : List ℕ := [34, 37, 43, 64, 67, 73, 124, 127, 133]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def bank179 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d179 := (⟨(0,[v51,v4,v1,v10,v2,v3,v5,v7,v8]),by
  apply bound_root [v51,v4,v1,v10,v2,v3,v5,v7,v8] bank179 coords179 8 2
  all_goals decide +kernel⟩ : Dead 8)
def coords180 : List ℕ := [34, 37, 43, 64, 67, 73, 124, 127, 133]
def bank180 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d180 := (⟨(0,[v51,v6,v1,v10,v2,v3,v5,v7,v8]),by
  apply bound_root [v51,v6,v1,v10,v2,v3,v5,v7,v8] bank180 coords180 8 2
  all_goals decide +kernel⟩ : Dead 8)
def coords181 : List ℕ := [20, 23, 27, 50, 53, 57, 140, 143, 147]
def bank181 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d181 := (⟨(0,[v67,v4,v1,v10,v2,v3,v5,v6,v8]),by
  apply bound_root [v67,v4,v1,v10,v2,v3,v5,v6,v8] bank181 coords181 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords182 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank182 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d182 := (⟨(0,[v67,v7,v1,v10,v2,v3,v5,v6,v8]),by
  apply bound_root [v67,v7,v1,v10,v2,v3,v5,v6,v8] bank182 coords182 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d183 := deadLeaf 8 0 [v52,v4,v1,v10,v2,v3,v5,v6,v7]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d184 := deadLeaf 8 0 [v52,v8,v1,v10,v2,v3,v5,v6,v7]
def coords185 : List ℕ := [1, 12, 13, 16, 27, 28, 31, 42, 43, 46, 57, 58, 61, 72, 73]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def bank185 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 226724149470255768200354668588183298848069864188250070799419078311823875107295561750488210, 435171112226978441843291110533941072645047927079600496295341874810305804781750675870281, 1223355165176537040907102259528138688328068534]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d185 := (⟨(0,[v53,v5,v1,v10,v2,v3,v4,v7,v8]),by
  apply bound_root [v53,v5,v1,v10,v2,v3,v4,v7,v8] bank185 coords185 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords186 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank186 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d186 := (⟨(0,[v53,v6,v1,v10,v2,v3,v4,v7,v8]),by
  apply bound_root [v53,v6,v1,v10,v2,v3,v4,v7,v8] bank186 coords186 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords187 : List ℕ := [20, 23, 27, 50, 53, 57, 140, 143, 147]
def bank187 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d187 := (⟨(0,[v73,v5,v1,v10,v2,v3,v4,v6,v8]),by
  apply bound_root [v73,v5,v1,v10,v2,v3,v4,v6,v8] bank187 coords187 8 2
  all_goals decide +kernel⟩ : Dead 8)
def coords188 : List ℕ := [20, 23, 27, 50, 53, 57, 140, 143, 147]
def bank188 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d188 := (⟨(0,[v73,v7,v1,v10,v2,v3,v4,v6,v8]),by
  apply bound_root [v73,v7,v1,v10,v2,v3,v4,v6,v8] bank188 coords188 8 2
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d189 := deadLeaf 8 0 [v54,v5,v1,v10,v2,v3,v4,v6,v7]
def coords190 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank190 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d190 := (⟨(0,[v54,v8,v1,v10,v2,v3,v4,v6,v7]),by
  apply bound_root [v54,v8,v1,v10,v2,v3,v4,v6,v7] bank190 coords190 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords191 : List ℕ := [35, 38, 43, 65, 68, 73, 140, 143, 148]
def bank191 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d191 := (⟨(0,[v68,v6,v1,v10,v2,v3,v4,v5,v8]),by
  apply bound_root [v68,v6,v1,v10,v2,v3,v4,v5,v8] bank191 coords191 8 2
  all_goals decide +kernel⟩ : Dead 8)
def coords192 : List ℕ := [35, 38, 43, 65, 68, 73, 140, 143, 148]
def bank192 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d192 := (⟨(0,[v68,v7,v1,v10,v2,v3,v4,v5,v8]),by
  apply bound_root [v68,v7,v1,v10,v2,v3,v4,v5,v8] bank192 coords192 8 2
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d193 := deadLeaf 8 0 [v55,v6,v1,v10,v2,v3,v4,v5,v7]
def coords194 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank194 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d194 := (⟨(0,[v55,v8,v1,v10,v2,v3,v4,v5,v7]),by
  apply bound_root [v55,v8,v1,v10,v2,v3,v4,v5,v7] bank194 coords194 8 3
  all_goals decide +kernel⟩ : Dead 8)
def coords195 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank195 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d195 := (⟨(0,[v69,v7,v1,v10,v2,v3,v4,v5,v6]),by
  apply bound_root [v69,v7,v1,v10,v2,v3,v4,v5,v6] bank195 coords195 8 3
  all_goals decide +kernel⟩ : Dead 8)
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.Extra
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords196 : List ℕ := [19, 22, 27, 49, 52, 57, 124, 127, 132]
def bank196 : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 27904602415540905291348571074101070699335183039160300767755854599585240438790833008953636, 27904602415540905291348571074101070699335182835267773238333014448401530517434384954275547, 2009131373918945180977097117335277090352133210830668477397807434905979769245902321229121828]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d196 := (⟨(0,[v69,v8,v1,v10,v2,v3,v4,v5,v6]),by
  apply bound_root [v69,v8,v1,v10,v2,v3,v4,v5,v6] bank196 coords196 8 3
  all_goals decide +kernel⟩ : Dead 8)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
def d197 := deadNode 8 1 [v1,v10,v2,v3,v4,v5,v6,v7,v8] [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23,d24,d82,d83,d84,d85,d86,d87,d88,d89,d90,d91,d92,d93,d94,d95,d150,d151,d152,d153,d154,d155,d156,d157,d158,d159,d160,d161,d162,d163,d164,d165,d166,d167,d168,d169,d170,d171,d172,d173,d174,d175,d176,d177,d178,d179,d180,d181,d182,d183,d184,d185,d186,d187,d188,d189,d190,d191,d192,d193,d194,d195,d196]
end PEqualNP.Outside.V_meta_123631__k10_aux.Extra

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M0
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [67, 68, 69, 70, 71, 73, 74, 82, 83, 84, 85, 86, 88, 89, 112, 113, 114, 115, 116, 118, 119, 127, 128, 129, 130, 131, 133, 134, 142, 143, 144, 145, 146, 148, 149]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 252640204103524411881717755044658480584331837677440975359053802427051052780907996601500551, 1782406600702070399415247123403735736131481112523838529016473278452927251631066789515234328, 1782421900168165917336842209575310648978539509066669514213707108103822163254744875133845633, 252640324571761384463777558872781117693363792340858171834962134581335607260670436273819680, 1973751594558784467825919961286394379565091426783924743053638178568712403333677513344266]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root0.toFinset := by
  apply bound_root root0 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M0

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M1
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [67, 68, 69, 70, 71, 73, 74, 82, 83, 84, 85, 86, 88, 89, 112, 113, 114, 115, 116, 118, 119, 127, 128, 129, 130, 131, 133, 134, 142, 143, 144, 145, 146, 148, 149]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 252640204103524411881717755044658480584331837677440975359053802427051052780907996601500551, 1989171528891274971480809960983944335655443464656746260613368474402995351361920066662496, 1782421900168165917336842209575310648978539509066669514213707108103822163254744875133845633, 252640324571761384463777558872781117693363792340858171834962134581335607260670436273819680, 1973751594558784467825919961286394379565091426783924743053638178568712403333677513344266]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root1.toFinset := by
  apply bound_root root1 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M1

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M3
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [67, 68, 69, 70, 71, 73, 74, 82, 83, 84, 85, 86, 88, 89, 112, 113, 114, 115, 116, 118, 119, 127, 128, 129, 130, 131, 133, 134, 142, 143, 144, 145, 146, 148, 149]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1782406600702070399415247123403735736131481112523838529016473278452927251631066789515234328, 1989171528891274971480809960983944335655443464656746260613368474402995351361920066662496, 1782421900168165917336842209575310648978539509066669514213707108103822163254744875133845633, 252640324571761384463777558872781117693363792340858171834962134581335607260670436273819680, 1973751594558784467825919961286394379565091426783924743053638178568712403333677513344266]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root3.toFinset := by
  apply bound_root root3 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M3

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M4
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [34, 35, 36, 40, 41, 43, 44, 79, 80, 81, 85, 86, 88, 89, 109, 110, 111, 115, 116, 118, 119, 124, 125, 126, 130, 131, 133, 134, 139, 140, 141, 145, 146, 148, 149]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1782406600702070399415247123403735736131481112523838529016473278452927251631066789515234328, 1989171528891274971480809960983944335655443464656746260613368474402995351361920066662496, 1782421900168165917336842209575310648978539509066669514213707108103822163254744875133845633, 252640324571761384463777558872781117693363792340858171834962134581335607260670436273819680, 1973751594558784467825919961286394379565091426783924743053638178568712403333677513344266]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root4.toFinset := by
  apply bound_root root4 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M4

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M5
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [0, 2, 3, 10, 11, 12, 14, 75, 77, 78, 85, 86, 87, 89, 90, 92, 93, 100, 101, 102, 104, 120, 122, 123, 130, 131, 132, 134, 135, 137, 138, 145, 146, 147, 149]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1782406600702070399415247123403735736131481112523838529016473278452927251631066789515234328, 1989171528891274971480809960983944335655443464656746260613368474402995351361920066662496, 1782421900168165917336842209575310648978539509066669514213707108103822163254744875133845633, 252640324571761384463777558872781117693363792340858171834962134581335607260670436273819680, 1973751594558784467825919961286394379565091426783924743053638178568712403333677513344266]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root5.toFinset := by
  apply bound_root root5 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M5

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M6
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [67, 68, 69, 70, 71, 73, 74, 82, 83, 84, 85, 86, 88, 89, 112, 113, 114, 115, 116, 118, 119, 127, 128, 129, 130, 131, 133, 134, 142, 143, 144, 145, 146, 148, 149]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 252640204103524411881717755044658480584331837677440975359053802427051052780907996601500551, 1782406600702070399415247123403735736131481112523838529016473278452927251631066789515234328, 1989171528891274971480809960983944335655443464656746260613368474402995351361920066662496, 1782421900168165917336842209575310648978539509066669514213707108103822163254744875133845633, 252640324571761384463777558872781117693363792340858171834962134581335607260670436273819680, 1973751594558784467825919961286394379565091426783924743053638178568712403333677513344266]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root6.toFinset := by
  apply bound_root root6 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M6

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M7
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [67, 68, 69, 70, 71, 73, 74, 82, 83, 84, 85, 86, 88, 89, 112, 113, 114, 115, 116, 118, 119, 127, 128, 129, 130, 131, 133, 134, 142, 143, 144, 145, 146, 148, 149]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 252640204103524411881717755044658480584331837677440975359053802427051052780907996601500551, 1782406600702070399415247123403735736131481112523838529016473278452927251631066789515234328, 1989171528891274971480809960983944335655443464656746260613368474402995351361920066662496, 1782421900168165917336842209575310648978539509066669514213707108103822163254744875133845633, 252640324571761384463777558872781117693363792340858171834962134581335607260670436273819680, 1973751594558784467825919961286394379565091426783924743053638178568712403333677513344266]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root7.toFinset := by
  apply bound_root root7 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M7

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M8
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [115, 118, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1629628781067588869014756550727502528841174715123048692869707010291276502403935383131084117, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root8.toFinset := by
  apply bound_root root8 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M8

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M9
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [115, 118, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root9.toFinset := by
  apply bound_root root9 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M9

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M10
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [1, 2, 5, 8, 12, 13, 16, 17, 20, 23, 27, 28, 31, 32, 35, 38, 42, 43, 46, 47, 50, 53, 57, 58, 61, 62, 65, 68, 72, 73, 136, 137, 140, 143, 147, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2005207289233439347658729524934735317106015419529996309212628885431523079855892446428541123, 31331363894272489807167648827105239329781490611574118066724138598643001370628869390011440, 2005214940359697413024922579006235895638564211874546339712150787438111058200031351971841040, 489672080516183436355460576037026083122691950076452412862919444321255451134177472551009]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root10.toFinset := by
  apply bound_root root10 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M10

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M11
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [68, 73, 143, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root11.toFinset := by
  apply bound_root root11 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M11

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M12
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [35, 43, 140, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root12.toFinset := by
  apply bound_root root12 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M12

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M13
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [2, 12, 137, 147]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root13.toFinset := by
  apply bound_root root13 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M13

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M14
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [115, 118, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1629628781067588869014756550727502528841174715123048692869707010291276502403935383131084117, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root14.toFinset := by
  apply bound_root root14 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M14

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M15
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [115, 118, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1629628781067588869014756550727502528841174715123048692869707010291276502403935383131084117, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root15.toFinset := by
  apply bound_root root15 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M15

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M16
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [115, 118, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root16.toFinset := by
  apply bound_root root16 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M16

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M17
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [34, 35, 37, 38, 40, 43, 64, 65, 67, 68, 70, 73, 79, 80, 82, 83, 85, 88, 109, 110, 112, 113, 115, 118, 124, 125, 127, 128, 130, 133, 139, 140, 142, 143, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 7768778431425902700294102377936708665603225097177276588257894422298956482027381130256, 31820916455120497460404643340028758694309326022913315203979750760654893691187111594690592, 489672080516183436355460576037026083122691315744144543547416751749713473580783524663621, 31331363894272489807167648827105239329781490113170161883690529340193932673979774145242778]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root17.toFinset := by
  apply bound_root root17 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M17

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M18
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [68, 73, 143, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root18.toFinset := by
  apply bound_root root18 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M18

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M19
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [35, 43, 140, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root19.toFinset := by
  apply bound_root root19 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M19

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M20
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [1, 2, 10, 12, 13, 91, 92, 100, 102, 103, 106, 107, 115, 117, 118, 136, 137, 145, 147, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1973440706829409447477625920576109769682056697613041744524388190804250899879270643912544388, 1927129378941716326994538419189951253618535970575935404786102959560109857580646333702936, 2035048624162452441306232570664588523821174278526850251515613806220947854102920099770147080, 1927129378941716326994538419189951253618535141851468672293268796684385661099599401785542]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root20.toFinset := by
  apply bound_root root20 bank coords 9 5
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M20

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M21
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [115, 118, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1629628781067588869014756550727502528841174715123048692869707010291276502403935383131084117, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root21.toFinset := by
  apply bound_root root21 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M21

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M22
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [100, 102, 145, 147]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1629628781067588869014756550727502528841174715123048692869707010291276502403935383131084117, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root22.toFinset := by
  apply bound_root root22 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M22

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M23
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [100, 102, 145, 147]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root23.toFinset := by
  apply bound_root root23 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M23

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M24
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [19, 20, 22, 23, 25, 27, 49, 50, 52, 53, 55, 57, 79, 80, 82, 83, 85, 87, 94, 95, 97, 98, 100, 102, 124, 125, 127, 128, 130, 132, 139, 140, 142, 143, 145, 147]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 7768778431425902700294102377936708665603225097177276588257894422298956482027381130256, 31820916455120497460404643340028758694309326022913315203979750760654893691187111594690592, 489672080516183436355460576037026083122691315744144543547416751749713473580783524663621, 31331363894272489807167648827105239329781490113170161883690529340193932673979774145242778]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root24.toFinset := by
  apply bound_root root24 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M24

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M25
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [53, 57, 143, 147]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root25.toFinset := by
  apply bound_root root25 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M25

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M26
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [20, 27, 140, 147]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root26.toFinset := by
  apply bound_root root26 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M26

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M27
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [2, 12, 137, 147]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root27.toFinset := by
  apply bound_root root27 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M27

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M28
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [100, 102, 145, 147]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1629628781067588869014756550727502528841174715123048692869707010291276502403935383131084117, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root28.toFinset := by
  apply bound_root root28 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M28

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M29
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [67, 73, 127, 133]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1629628781067588869014756550727502528841174715123048692869707010291276502403935383131084117, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root29.toFinset := by
  apply bound_root root29 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M29

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M30
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [85, 88, 115, 118, 130, 133, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1557733393667548183617046702901289181980534653588040119155412533137350335656415679054785194, 383442066133550322121119188406471183256746992633215982266966285396939159065334876255988394, 23965129133346895132569949275404448953546686385420806401453780685594294777231492257240405]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root30.toFinset := by
  apply bound_root root30 bank coords 9 4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M30

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M31
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [0, 1, 4, 7, 12, 13, 15, 16, 19, 22, 27, 28, 30, 31, 34, 37, 42, 43, 45, 46, 49, 52, 57, 58, 60, 61, 64, 67, 72, 73, 120, 121, 124, 127, 132, 133]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 2005207289233439347658729524934735317106015419529996309212628885431523079855892446428541123, 31331363894272489807167648827105239329781490611574118066724138598643001370628869390011440, 2005214940359697413024922579006235895638564211874546339712150787438111058200031351971841040, 489672080516183436355460576037026083122691972731177693909901683341667664618227256404130]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root31.toFinset := by
  apply bound_root root31 bank coords 9 6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M31

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M32
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [67, 73, 127, 133]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root32.toFinset := by
  apply bound_root root32 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M32

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M33
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [34, 43, 124, 133]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root33.toFinset := by
  apply bound_root root33 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M33

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M34
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [0, 12, 120, 132]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root34.toFinset := by
  apply bound_root root34 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M34

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M35
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [67, 73, 127, 133]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1629628781067588869014756550727502528841174715123048692869707010291276502403935383131084117, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root35.toFinset := by
  apply bound_root root35 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M35

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M36
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [115, 118, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 1629628781067588869014756550727502528841174715123048692869707010291276502403935383131084117, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root36.toFinset := by
  apply bound_root root36 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M36

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M37
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [115, 118, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root37.toFinset := by
  apply bound_root root37 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M37

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M39
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [68, 73, 143, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root39.toFinset := by
  apply bound_root root39 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M39

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M40
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [35, 43, 140, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root40.toFinset := by
  apply bound_root root40 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M40

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M41
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [2, 12, 137, 147]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 407407195266897217253689137681875632210293678542887557766433439063104797359401323052313258, 1629628781067588869014756550727502528841174715598797923771693637310705158887100428591999658, 407407195266897217253689137681875632210293678067138326864446812043676140876236277591397717]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root41.toFinset := by
  apply bound_root root41 bank coords 9 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M41

namespace PEqualNP.Outside.V_meta_123631__k10_aux.M42
open PEqualNP.Outside.V_meta_123631__k10_aux.Minor
def coords : List ℕ := [67, 68, 70, 73, 82, 83, 85, 88, 112, 113, 115, 118, 127, 128, 130, 133, 142, 143, 145, 148]
def bank : List W := [0, 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375, 29839422641678188288947691651973438765706368856732586221969848345059905879147032387728179, 2005215029533008955788435064108640861117726837559506613830904608914009278924474023118390340, 1981524159798942191062932648763861168035187249697050583265992095312114959715650677278856, 477547322511545068046166768352090541496480424234808965767554005901472813379726199019868433, 1557623689907836131454219689329039279632131321930639979153272781841428055427843182987610248, 1864963915104886768059230728248339922856647500487305715313661611480430955767324175918694]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem floor : ¬ live cleanOps goal 9 root42.toFinset := by
  apply bound_root root42 bank coords 9 5
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
end PEqualNP.Outside.V_meta_123631__k10_aux.M42

namespace PEqualNP.Outside.V_meta_123631__k10_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 24000 in
set_option maxHeartbeats 200000000 in
theorem exactLower (C : Circuit) (ok : FanInTwo C) (rep : PEqualNP.Represents.Represents A C) : 10 ≤ C.size := by
  classical
  by_contra! small
  have lift {a b : ℕ} (le : a ≤ b) (run : build cleanOps goal a inputs.toFinset) : build cleanOps goal b inputs.toFinset := by
    induction le with
    | refl => exact run
    | step _ ih => exact Or.inl ih
  obtain ⟨stock,sub,hl⟩ := compress (lift (show C.size ≤ 9 by omega) (get_build C ok rep))
  let ws := inputs.filter (· ∈ stock)
  have eq : ws.toFinset = stock := by
    ext v
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun h => List.mem_toFinset.mp (sub h)
  have hnd : ws.Nodup := inputs_nodup.filter _
  have run : live cleanOps goal 9 ws.toFinset := eq.symm ▸ hl
  have sz := live_card run
  rw [List.toFinset_card_of_nodup hnd] at sz
  let f := fun xs : List W => decide (xs.length ≤ 10) && (cuts xs == -1) && dirOK xs
  have hm : ws ∈ inputs.sublists.filter f :=
    List.mem_filter.mpr ⟨List.mem_sublists.mpr (List.filter_sublist ..),by simp [f,sz,cuts_full (clean_basic run),dirOK_live run]⟩
  have casesEq : inputs.sublists.filter f = [root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10,root11,root12,root13,root14,root15,root16,root17,root18,root19,root20,root21,root22,root23,root24,root25,root26,root27,root28,root29,root30,root31,root32,root33,root34,root35,root36,root37,root38,root39,root40,root41,root42] := by decide +kernel
  rw [casesEq] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42
  · rw [h0] at run
    exact M0.floor run
  · rw [h1] at run
    exact M1.floor run
  · rw [h2] at run
    exact Hard.d127.property run
  · rw [h3] at run
    exact M3.floor run
  · rw [h4] at run
    exact M4.floor run
  · rw [h5] at run
    exact M5.floor run
  · rw [h6] at run
    exact M6.floor run
  · rw [h7] at run
    exact M7.floor run
  · rw [h8] at run
    exact M8.floor run
  · rw [h9] at run
    exact M9.floor run
  · rw [h10] at run
    exact M10.floor run
  · rw [h11] at run
    exact M11.floor run
  · rw [h12] at run
    exact M12.floor run
  · rw [h13] at run
    exact M13.floor run
  · rw [h14] at run
    exact M14.floor run
  · rw [h15] at run
    exact M15.floor run
  · rw [h16] at run
    exact M16.floor run
  · rw [h17] at run
    exact M17.floor run
  · rw [h18] at run
    exact M18.floor run
  · rw [h19] at run
    exact M19.floor run
  · rw [h20] at run
    exact M20.floor run
  · rw [h21] at run
    exact M21.floor run
  · rw [h22] at run
    exact M22.floor run
  · rw [h23] at run
    exact M23.floor run
  · rw [h24] at run
    exact M24.floor run
  · rw [h25] at run
    exact M25.floor run
  · rw [h26] at run
    exact M26.floor run
  · rw [h27] at run
    exact M27.floor run
  · rw [h28] at run
    exact M28.floor run
  · rw [h29] at run
    exact M29.floor run
  · rw [h30] at run
    exact M30.floor run
  · rw [h31] at run
    exact M31.floor run
  · rw [h32] at run
    exact M32.floor run
  · rw [h33] at run
    exact M33.floor run
  · rw [h34] at run
    exact M34.floor run
  · rw [h35] at run
    exact M35.floor run
  · rw [h36] at run
    exact M36.floor run
  · rw [h37] at run
    exact M37.floor run
  · rw [h38] at run
    exact Extra.d197.property run
  · rw [h39] at run
    exact M39.floor run
  · rw [h40] at run
    exact M40.floor run
  · rw [h41] at run
    exact M41.floor run
  · rw [h42] at run
    exact M42.floor run
end PEqualNP.Outside.V_meta_123631__k10_aux

theorem PEqualNP.Outside.V_meta_123631__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672898 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672898 (5 * i.val + j.val)) C →
  10 ≤ C.size) :=
  ⟨PEqualNP.Outside.V_meta_123631__k10_aux.Witness.upper,fun C ok _ rep => PEqualNP.Outside.V_meta_123631__k10_aux.exactLower C ok rep⟩
