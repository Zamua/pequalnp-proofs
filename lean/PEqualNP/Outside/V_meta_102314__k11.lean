import PEqualNP.Defs

-- The live-wire completeness proof follows the Apache-2.0 development in L_meta_15189 and V_meta_77159.
namespace PEqualNP.Outside.V_meta_102314__k11_aux.Signed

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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

abbrev W := BitVec 1324

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 662 := ((x >>> 662) ^^^ x).setWidth 662
def cuts (ws : List W) : BitVec 662 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 662) ++ (0 : BitVec 662)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

def differs (i : Fin 662) (w : W) : Prop :=
  w.getLsbD (662+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 662) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra fail
  have ha : ¬ differs i a := fun h => fail (.inl h)
  have hb : ¬ differs i b := fun h => fail (.inr h)
  apply hd
  unfold differs at ha hb
  have ha' : a.getLsbD (662 + i.val) = a.getLsbD i.val := Classical.byContradiction ha
  have hb' : b.getLsbD (662 + i.val) = b.getLsbD i.val := Classical.byContradiction hb
  have hi : 662+i.val < 1324 := by omega
  have hi' : i.val < 1324 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha', hb']

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 662) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

set_option maxRecDepth 100000 in
theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 662)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

set_option maxRecDepth 100000 in
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  grind

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  ((ops a b).filter (fun w => w ∉ a :: b :: r)).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

set_option maxRecDepth 100000 in
theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (fresh : z ∉ a :: b :: r) (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_filter.mpr ⟨List.mem_toFinset.mp hz,decide_eq_true fresh⟩, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

set_option maxRecDepth 100000 in
theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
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
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) (fun hz => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hz))) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

set_option maxRecDepth 100000 in
theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 1324 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 1324)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 1324) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 1324) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 1324) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change ((0 : BitVec 1324))[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 100000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def Fk (x : Fin 7 → Bool) : Bool := (((268435406 * 2^50 + 914793542729472) * 2^50 + 277076930199552) : ℕ).testBit (tableIndex x)

set_option maxRecDepth 100000 in
theorem bound_from_search (inputs : List W) (width : inputs.length = 7)
    (nd : inputs.Nodup) (reject : search 9 inputs = false)
    (sample : ∀ k : Fin 1324, Fk (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) :
    9 < binaryCost gs := by
  by_contra hnot
  have low : binaryCost gs ≤ 9 := Nat.le_of_not_lt hnot
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 1324) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 7) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs, o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a c : ℕ} (h : a ≤ c) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t c inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 9 inputs nd (lift low run)))

abbrev State := ℕ × List W

def branches (extra : ℕ) (a b : W) (r : List W) : List State :=
  ((ops a b).filter (fun w => w ∉ a :: b :: r)).flatMap fun w =>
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
  apply congrArg (List.any ((ops a b).filter (fun w => w ∉ a :: b :: r)))
  funext w
  simp only [List.any_append, any_guard]
  generalize (extra != 0) = b₁
  cases b₁ <;> simp [Bool.or_assoc, Bool.and_assoc]

def children (extra : ℕ) (ws : List W) : List State :=
  (pairs ws).flatMap fun (a,b,r) => branches extra a b r

theorem optimized_layer (k e : ℕ) (ws : List W) :
    optimized (k+1) e ws = ((ws == [goal] || ws == [~~~goal]) ||
      (children e ws).any (fun x => optimized k x.1 x.2)) := by
  simp only [optimized, children, List.any_flatMap]
  apply congrArg (fun z => (ws == [goal] || ws == [~~~goal]) || z)
  apply congrArg (List.any (pairs ws))
  funext ⟨a,b,r⟩
  exact branch_eq ..

theorem reject_of_children {k e : ℕ} {ws : List W} {layer : List State}
    (stop : (ws == [goal] || ws == [~~~goal]) = false)
    (split : children e ws = layer)
    (reject : (layer.any fun s => optimized k s.1 s.2) = false) :
    optimized (k+1) e ws = false := by rw [optimized_layer, stop, split, reject]; rfl



abbrev Rejected (k : ℕ) := {s : State // optimized k s.1 s.2 = false}

def leaf (k e : ℕ) (ws : List W) (check : optimized k e ws = false := by decide +kernel) :
    Rejected k := ⟨(e,ws),check⟩

theorem reject_list (k : ℕ) (xs : List (Rejected k)) :
    ((xs.map Subtype.val).any fun s => optimized k s.1 s.2) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.any_cons,x.property,ih,Bool.false_or]

def node (k e : ℕ) (ws : List W) (xs : List (Rejected k))
    (stop : (ws == [goal] || ws == [~~~goal]) = false := by decide +kernel)
    (split : children e ws = xs.map Subtype.val := by decide +kernel) : Rejected (k+1) :=
  ⟨(e,ws),reject_of_children stop split (reject_list k xs)⟩


def w1 : W := ((((((((((((((((((((((((((13566944 * 2^50 + 825805114563617) * 2^50 + 1047314808475393) * 2^50 + 208910294451676) * 2^50 + 36625257828940) * 2^50 + 663847574768606) * 2^50 + 74486612293380) * 2^50 + 137989900148879) * 2^50 + 552098324999968) * 2^50 + 1021891795867247) * 2^50 + 1088444605103588) * 2^50 + 73527575460828) * 2^50 + 581602846787875) * 2^50 + 1046428334198000) * 2^50 + 272953225756735) * 2^50 + 844972546846720) * 2^50 + 1056079845784576) * 2^50 + 1124800932085744) * 2^50 + 8522956288) * 2^50 + 1124801468694559) * 2^50 + 1055599747956720) * 2^50 + 4396972769791) * 2^50 + 985162955358207) * 2^50 + 1125899905794303) * 2^50 + 1108308794474499) * 2^50 + 1124800663642112) * 2^50 + 1099494850560)
def w2 : W := ((((((((((((((((((((((((((15729003 * 2^50 + 3722215488) * 2^50 + 1086145958053662) * 2^50 + 449229804) * 2^50 + 833438466507751) * 2^50 + 982821191683567) * 2^50 + 542076548807614) * 2^50 + 853292015810514) * 2^50 + 35365449496117) * 2^50 + 552234240607557) * 2^50 + 148397284788232) * 2^50 + 141732639337966) * 2^50 + 979682578731329) * 2^50 + 347243382562560) * 2^50 + 281200099852224) * 2^50 + 549747425280) * 2^50 + 1125350152077311) * 2^50 + 1125899370102783) * 2^50 + 1125899906711552) * 2^50 + 1125898833100831) * 2^50 + 1125831187398655) * 2^50 + 1121501860332031) * 2^50 + 1125899370037240) * 2^50 + 4294967040) * 2^50 + 1073741823) * 2^50 + 1125899638407168) * 2^50 + 1099511627775)
def w0 : W := w1 &&& w2
def w3 : W := ((((((((((((((((((((((((((15952896 * 2^50 + 4025413366) * 2^50 + 282575029535598) * 2^50 + 365772299832054) * 2^50 + 979216574194821) * 2^50 + 86790408482944) * 2^50 + 140772120821215) * 2^50 + 491464116158720) * 2^50 + 71795379108550) * 2^50 + 556953478572423) * 2^50 + 1098942405385934) * 2^50 + 541518100705014) * 2^50 + 1052402185248244) * 2^50 + 36297377124351) * 2^50 + 844424931180543) * 2^50 + 1125350151028736) * 2^50 + 1125899905794048) * 2^50 + 1125899906711552) * 2^50 + 8589934591) * 2^50 + 31) * 2^50 + 1125899906809856) * 2^50 + 511) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125898833100803) * 2^50 + 1125899906842623) * 2^50 + 1124800395214848)
def w4 : W := ((((((((((((((((((((((((((6141885 * 2^50 + 976069972721664) * 2^50 + 18262265267) * 2^50 + 694023185977344) * 2^50 + 1099813668616) * 2^50 + 104967922507511) * 2^50 + 835489233510408) * 2^50 + 17733989204484) * 2^50 + 143418825014648) * 2^50 + 842173965159945) * 2^50 + 290535274983280) * 2^50 + 834580264210681) * 2^50 + 69099542962683) * 2^50 + 778376277651455) * 2^50 + 1125899905794048) * 2^50 + 0) * 2^50 + 1125899906842623) * 2^50 + 0) * 2^50 + 8589934591) * 2^50 + 1125899906842592) * 2^50 + 0) * 2^50 + 511) * 2^50 + 1125899906777088) * 2^50 + 4294967295) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623)
def w5 : W := ((((((((((((((((((((((((((16194791 * 2^50 + 63900338156666) * 2^50 + 538659716059136) * 2^50 + 128) * 2^50 + 70385926144014) * 2^50 + 87444590682360) * 2^50 + 272814191705631) * 2^50 + 632236105664480) * 2^50 + 554156003704832) * 2^50 + 1055539753648141) * 2^50 + 580262898421695) * 2^50 + 277025118986370) * 2^50 + 35597763182976) * 2^50 + 846624457101311) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 0) * 2^50 + 0) * 2^50 + 8589934591) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842112) * 2^50 + 0) * 2^50 + 4294967295) * 2^50 + 1125899906842620) * 2^50 + 0) * 2^50 + 0)
def w6 : W := ((((((((((((((((((((((((((11459286 * 2^50 + 1053190321339261) * 2^50 + 551918312614597) * 2^50 + 1015703422921979) * 2^50 + 138434786031631) * 2^50 + 985162418487296) * 2^50 + 2268288008208) * 2^50 + 35467844125704) * 2^50 + 285325146456448) * 2^50 + 845524443885582) * 2^50 + 17321537040447) * 2^50 + 848806064176899) * 2^50 + 1056628556692994) * 2^50 + 1121562526224383) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125891316908032) * 2^50 + 0) * 2^50 + 0) * 2^50 + 0) * 2^50 + 0) * 2^50 + 4294967295) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623)
def w7 : W := ((((((((((((((((((((((((((582424 * 2^50 + 1057592797496193) * 2^50 + 569579251698937) * 2^50 + 1095083487104771) * 2^50 + 987327614746608) * 2^50 + 17833108705027) * 2^50 + 848686594752736) * 2^50 + 211638934370319) * 2^50 + 567345854513663) * 2^50 + 2182107660272) * 2^50 + 0) * 2^50 + 0) * 2^50 + 549788844035) * 2^50 + 68182609919) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125899906842623) * 2^50 + 1125895611875328) * 2^50 + 0) * 2^50 + 0) * 2^50 + 0)
def w8 : W := w1 ||| w2
def w9 : W := w1 &&& ~~~w2
def w10 : W := w2 &&& ~~~w1
def w11 : W := w0 &&& ~~~w1
def w12 : W := w1 &&& w3
def w13 : W := w3 &&& ~~~w1
def w14 : W := w0 &&& w3
def w15 : W := w12 ||| w2
def w16 : W := w9 &&& w3
def w17 : W := w2 &&& ~~~w12
def w18 : W := w12 &&& w4
def w19 : W := w12 ||| w4
def w20 : W := w12 &&& ~~~w4
def w21 : W := w4 &&& ~~~w12
def w22 : W := w12 &&& w5
def w23 : W := w12 ||| w5
def w24 : W := w12 &&& ~~~w5
def w25 : W := w5 &&& ~~~w12
def w26 : W := w12 &&& w6
def w27 : W := w12 ||| w6
def w28 : W := w12 &&& ~~~w6
def w29 : W := w6 &&& ~~~w12
def w30 : W := w12 &&& w7
def w31 : W := w12 ||| w7
def w32 : W := w12 &&& ~~~w7
def w33 : W := w7 &&& ~~~w12
def w34 : W := w2 &&& w3
def w35 : W := w2 ||| w3
def w36 : W := w3 &&& ~~~w2
def w37 : W := w2 &&& ~~~w3
def w38 : W := w3 &&& w4
def w39 : W := w3 ||| w4
def w40 : W := w3 &&& ~~~w4
def w41 : W := w4 &&& ~~~w3
def w42 : W := w3 &&& w5
def w43 : W := w3 ||| w5
def w44 : W := w3 &&& ~~~w5
def w45 : W := w5 &&& ~~~w3
def w46 : W := w3 &&& w6
def w47 : W := w3 ||| w6
def w48 : W := w3 &&& ~~~w6
def w49 : W := w6 &&& ~~~w3
def w50 : W := w3 &&& w7
def w51 : W := w3 ||| w7
def w52 : W := w3 &&& ~~~w7
def w53 : W := w7 &&& ~~~w3
def w54 : W := w2 &&& w4
def w55 : W := w2 ||| w4
def w56 : W := w2 &&& ~~~w4
def w57 : W := w4 &&& ~~~w2
def w58 : W := w2 &&& w5
def w59 : W := w2 ||| w5
def w60 : W := w2 &&& ~~~w5
def w61 : W := w5 &&& ~~~w2
def w62 : W := w2 &&& w6
def w63 : W := w2 ||| w6
def w64 : W := w2 &&& ~~~w6
def w65 : W := w6 &&& ~~~w2
def w66 : W := w2 &&& w7
def w67 : W := w2 ||| w7
def w68 : W := w2 &&& ~~~w7
def w69 : W := w7 &&& ~~~w2
def w70 : W := w4 &&& w5
def w71 : W := w4 ||| w5
def w72 : W := w4 &&& ~~~w5
def w73 : W := w5 &&& ~~~w4
def w74 : W := w4 &&& w6
def w75 : W := w4 ||| w6
def w76 : W := w4 &&& ~~~w6
def w77 : W := w6 &&& ~~~w4
def w78 : W := w4 &&& w7
def w79 : W := w4 ||| w7
def w80 : W := w4 &&& ~~~w7
def w81 : W := w7 &&& ~~~w4
def w82 : W := w5 &&& w6
def w83 : W := w5 ||| w6
def w84 : W := w5 &&& ~~~w6
def w85 : W := w6 &&& ~~~w5
def w86 : W := w5 &&& w7
def w87 : W := w5 ||| w7
def w88 : W := w5 &&& ~~~w7
def w89 : W := w7 &&& ~~~w5
def w90 : W := w6 &&& w7
def w91 : W := w6 ||| w7
def w92 : W := w6 &&& ~~~w7
def w93 : W := w7 &&& ~~~w6
def w94 : W := w1 &&& ~~~w3
def w95 : W := w1 ||| w3
def w96 : W := w1 &&& w4
def w97 : W := w1 ||| w4
def w98 : W := w1 &&& ~~~w4
def w99 : W := w4 &&& ~~~w1
def w100 : W := w1 &&& w5
def w101 : W := w1 ||| w5
def w102 : W := w1 &&& ~~~w5
def w103 : W := w5 &&& ~~~w1
def w104 : W := w1 &&& w6
def w105 : W := w1 ||| w6
def w106 : W := w1 &&& ~~~w6
def w107 : W := w6 &&& ~~~w1
def w108 : W := w1 &&& w7
def w109 : W := w1 ||| w7
def w110 : W := w1 &&& ~~~w7
def w111 : W := w7 &&& ~~~w1
def w112 : W := w10 &&& w3
def w113 : W := w13 ||| w2
def w114 : W := w3 &&& ~~~w8
def w115 : W := w2 &&& ~~~w13
def w116 : W := w13 &&& w4
def w117 : W := w13 ||| w4
def w118 : W := w13 &&& ~~~w4
def w119 : W := w4 &&& ~~~w13
def w120 : W := w13 &&& w5
def w121 : W := w13 ||| w5
def w122 : W := w13 &&& ~~~w5
def w123 : W := w5 &&& ~~~w13
def w124 : W := w13 &&& w6
def w125 : W := w13 ||| w6
def w126 : W := w13 &&& ~~~w6
def w127 : W := w6 &&& ~~~w13
def w128 : W := w13 &&& w7
def w129 : W := w13 ||| w7
def w130 : W := w13 &&& ~~~w7
def w131 : W := w7 &&& ~~~w13
def w132 : W := w97 &&& w2
def w133 : W := w8 ||| w4
def w134 : W := w97 &&& ~~~w2
def w135 : W := w10 &&& ~~~w4
def w136 : W := w19 &&& w3
def w137 : W := w95 ||| w4
def w138 : W := w97 &&& ~~~w3
def w139 : W := w97 &&& w5
def w140 : W := w97 ||| w5
def w141 : W := w97 &&& ~~~w5
def w142 : W := w5 &&& ~~~w97
def w143 : W := w97 &&& w6
def w144 : W := w97 ||| w6
def w145 : W := w97 &&& ~~~w6
def w146 : W := w6 &&& ~~~w97
def w147 : W := w97 &&& w7
def w148 : W := w97 ||| w7
def w149 : W := w97 &&& ~~~w7
def w150 : W := w7 &&& ~~~w97
def w151 : W := w101 &&& w2
def w152 : W := w8 ||| w5
def w153 : W := w101 &&& ~~~w2
def w154 : W := w10 &&& ~~~w5
def w155 : W := w23 &&& w3
def w156 : W := w95 ||| w5
def w157 : W := w101 &&& ~~~w3
def w158 : W := w101 &&& w4
def w159 : W := w101 &&& ~~~w4
def w160 : W := w99 &&& ~~~w5
def w161 : W := w101 &&& w6
def w162 : W := w101 ||| w6
def w163 : W := w101 &&& ~~~w6
def w164 : W := w6 &&& ~~~w101
def w165 : W := w101 &&& w7
def w166 : W := w101 ||| w7
def w167 : W := w101 &&& ~~~w7
def w168 : W := w7 &&& ~~~w101
def w169 : W := w0 &&& ~~~w5
def w170 : W := w102 ||| w2
def w171 : W := w9 &&& ~~~w5
def w172 : W := w2 &&& ~~~w102
def w173 : W := w102 ||| w3
def w174 : W := w94 &&& ~~~w5
def w175 : W := w3 &&& ~~~w24
def w176 : W := w96 &&& ~~~w5
def w177 : W := w102 ||| w4
def w178 : W := w98 &&& ~~~w5
def w179 : W := w4 &&& ~~~w102
def w180 : W := w102 &&& w6
def w181 : W := w102 ||| w6
def w182 : W := w102 &&& ~~~w6
def w183 : W := w6 &&& ~~~w102
def w184 : W := w102 &&& w7
def w185 : W := w102 ||| w7
def w186 : W := w102 &&& ~~~w7
def w187 : W := w7 &&& ~~~w102
def w188 : W := w0 &&& ~~~w6
def w189 : W := w106 ||| w2
def w190 : W := w9 &&& ~~~w6
def w191 : W := w2 &&& ~~~w106
def w192 : W := w106 ||| w3
def w193 : W := w94 &&& ~~~w6
def w194 : W := w3 &&& ~~~w28
def w195 : W := w96 &&& ~~~w6
def w196 : W := w106 ||| w4
def w197 : W := w98 &&& ~~~w6
def w198 : W := w4 &&& ~~~w106
def w199 : W := w100 &&& ~~~w6
def w200 : W := w106 ||| w5
def w201 : W := w5 &&& ~~~w106
def w202 : W := w106 &&& w7
def w203 : W := w106 ||| w7
def w204 : W := w106 &&& ~~~w7
def w205 : W := w7 &&& ~~~w106
def w206 : W := w0 &&& w7
def w207 : W := w108 ||| w2
def w208 : W := w9 &&& w7
def w209 : W := w2 &&& ~~~w108
def w210 : W := w108 ||| w3
def w211 : W := w94 &&& w7
def w212 : W := w3 &&& ~~~w30
def w213 : W := w96 &&& w7
def w214 : W := w108 ||| w4
def w215 : W := w98 &&& w7
def w216 : W := w4 &&& ~~~w108
def w217 : W := w100 &&& w7
def w218 : W := w108 ||| w5
def w219 : W := w5 &&& ~~~w108
def w220 : W := w104 &&& w7
def w221 : W := w108 ||| w6
def w222 : W := w6 &&& ~~~w108
def w223 : W := w10 &&& w7
def w224 : W := w111 ||| w2
def w225 : W := w7 &&& ~~~w8
def w226 : W := w2 &&& ~~~w111
def w227 : W := w111 ||| w3
def w228 : W := w7 &&& ~~~w95
def w229 : W := w3 &&& ~~~w33
def w230 : W := w99 &&& w7
def w231 : W := w111 ||| w4
def w232 : W := w4 &&& ~~~w111
def w233 : W := w103 &&& w7
def w234 : W := w111 ||| w5
def w235 : W := w5 &&& ~~~w111
def w236 : W := w107 &&& w7
def w237 : W := w111 ||| w6
def w238 : W := w7 &&& ~~~w105
def w239 : W := w6 &&& ~~~w111
def w240 : W := w15 &&& w1
def w241 : W := w8 ||| w3
def w242 : W := w35 &&& ~~~w1
def w243 : W := w9 &&& ~~~w3
def w244 : W := w35 &&& w4
def w245 : W := w35 ||| w4
def w246 : W := w35 &&& ~~~w4
def w247 : W := w4 &&& ~~~w35
def w248 : W := w35 &&& w5
def w249 : W := w35 ||| w5
def w250 : W := w35 &&& ~~~w5
def w251 : W := w5 &&& ~~~w35
def w252 : W := w35 &&& w6
def w253 : W := w35 ||| w6
def w254 : W := w35 &&& ~~~w6
def w255 : W := w6 &&& ~~~w35
def w256 : W := w35 &&& w7
def w257 : W := w35 ||| w7
def w258 : W := w35 &&& ~~~w7
def w259 : W := w7 &&& ~~~w35
def w260 : W := w0 &&& w5
def w261 : W := w58 ||| w1
def w262 : W := w10 &&& w5
def w263 : W := w1 &&& ~~~w58
def w264 : W := w34 &&& w5
def w265 : W := w58 ||| w3
def w266 : W := w37 &&& w5
def w267 : W := w3 &&& ~~~w58
def w268 : W := w54 &&& w5
def w269 : W := w58 ||| w4
def w270 : W := w56 &&& w5
def w271 : W := w4 &&& ~~~w58
def w272 : W := w58 &&& w6
def w273 : W := w58 ||| w6
def w274 : W := w58 &&& ~~~w6
def w275 : W := w6 &&& ~~~w58
def w276 : W := w58 &&& w7
def w277 : W := w58 ||| w7
def w278 : W := w58 &&& ~~~w7
def w279 : W := w7 &&& ~~~w58
def w280 : W := w0 &&& w6
def w281 : W := w62 ||| w1
def w282 : W := w10 &&& w6
def w283 : W := w1 &&& ~~~w191
def w284 : W := w34 &&& w6
def w285 : W := w62 ||| w3
def w286 : W := w37 &&& w6
def w287 : W := w3 &&& ~~~w62
def w288 : W := w54 &&& w6
def w289 : W := w62 ||| w4
def w290 : W := w56 &&& w6
def w291 : W := w4 &&& ~~~w62
def w292 : W := w62 ||| w5
def w293 : W := w60 &&& w6
def w294 : W := w5 &&& ~~~w62
def w295 : W := w62 &&& w7
def w296 : W := w62 ||| w7
def w297 : W := w62 &&& ~~~w7
def w298 : W := w7 &&& ~~~w62
def w299 : W := w207 &&& w1
def w300 : W := w8 ||| w7
def w301 : W := w67 &&& ~~~w1
def w302 : W := w9 &&& ~~~w7
def w303 : W := w67 &&& w3
def w304 : W := w67 &&& ~~~w3
def w305 : W := w36 &&& ~~~w7
def w306 : W := w67 &&& w4
def w307 : W := w55 ||| w7
def w308 : W := w67 &&& ~~~w4
def w309 : W := w57 &&& ~~~w7
def w310 : W := w67 &&& w5
def w311 : W := w59 ||| w7
def w312 : W := w67 &&& ~~~w5
def w313 : W := w61 &&& ~~~w7
def w314 : W := w67 &&& w6
def w315 : W := w63 ||| w7
def w316 : W := w67 &&& ~~~w6
def w317 : W := w65 &&& ~~~w7
def w318 : W := w0 &&& ~~~w7
def w319 : W := w68 ||| w1
def w320 : W := w10 &&& ~~~w7
def w321 : W := w1 &&& ~~~w209
def w322 : W := w34 &&& ~~~w7
def w323 : W := w68 ||| w3
def w324 : W := w37 &&& ~~~w7
def w325 : W := w3 &&& ~~~w68
def w326 : W := w54 &&& ~~~w7
def w327 : W := w68 ||| w4
def w328 : W := w56 &&& ~~~w7
def w329 : W := w4 &&& ~~~w68
def w330 : W := w68 ||| w5
def w331 : W := w60 &&& ~~~w7
def w332 : W := w5 &&& ~~~w68
def w333 : W := w68 ||| w6
def w334 : W := w64 &&& ~~~w7
def w335 : W := w6 &&& ~~~w68
def w336 : W := w38 ||| w1
def w337 : W := w1 &&& ~~~w18
def w338 : W := w34 &&& w4
def w339 : W := w38 ||| w2
def w340 : W := w36 &&& w4
def w341 : W := w2 &&& ~~~w38
def w342 : W := w38 &&& w5
def w343 : W := w38 ||| w5
def w344 : W := w38 &&& ~~~w5
def w345 : W := w5 &&& ~~~w38
def w346 : W := w38 &&& w6
def w347 : W := w38 ||| w6
def w348 : W := w38 &&& ~~~w6
def w349 : W := w6 &&& ~~~w38
def w350 : W := w38 &&& w7
def w351 : W := w38 ||| w7
def w352 : W := w38 &&& ~~~w7
def w353 : W := w7 &&& ~~~w38
def w354 : W := w94 &&& w4
def w355 : W := w41 ||| w1
def w356 : W := w4 &&& ~~~w95
def w357 : W := w1 &&& ~~~w21
def w358 : W := w37 &&& w4
def w359 : W := w41 ||| w2
def w360 : W := w2 &&& ~~~w41
def w361 : W := w41 &&& w5
def w362 : W := w41 ||| w5
def w363 : W := w41 &&& ~~~w5
def w364 : W := w5 &&& ~~~w41
def w365 : W := w41 &&& w6
def w366 : W := w41 ||| w6
def w367 : W := w41 &&& ~~~w6
def w368 : W := w6 &&& ~~~w41
def w369 : W := w41 &&& w7
def w370 : W := w41 ||| w7
def w371 : W := w41 &&& ~~~w7
def w372 : W := w7 &&& ~~~w41
def w373 : W := w42 ||| w1
def w374 : W := w1 &&& ~~~w22
def w375 : W := w42 ||| w2
def w376 : W := w36 &&& w5
def w377 : W := w2 &&& ~~~w42
def w378 : W := w42 ||| w4
def w379 : W := w40 &&& w5
def w380 : W := w4 &&& ~~~w42
def w381 : W := w42 &&& w6
def w382 : W := w42 ||| w6
def w383 : W := w42 &&& ~~~w6
def w384 : W := w6 &&& ~~~w42
def w385 : W := w42 &&& w7
def w386 : W := w42 ||| w7
def w387 : W := w42 &&& ~~~w7
def w388 : W := w7 &&& ~~~w42
def w389 : W := w23 &&& w1
def w390 : W := w43 &&& ~~~w1
def w391 : W := w43 &&& w2
def w392 : W := w43 &&& ~~~w2
def w393 : W := w37 &&& ~~~w5
def w394 : W := w43 &&& w4
def w395 : W := w39 ||| w5
def w396 : W := w43 &&& ~~~w4
def w397 : W := w43 &&& w6
def w398 : W := w43 ||| w6
def w399 : W := w43 &&& ~~~w6
def w400 : W := w6 &&& ~~~w43
def w401 : W := w43 &&& w7
def w402 : W := w43 ||| w7
def w403 : W := w43 &&& ~~~w7
def w404 : W := w7 &&& ~~~w43
def w405 : W := w44 ||| w1
def w406 : W := w1 &&& ~~~w24
def w407 : W := w34 &&& ~~~w5
def w408 : W := w44 ||| w2
def w409 : W := w36 &&& ~~~w5
def w410 : W := w2 &&& ~~~w44
def w411 : W := w44 ||| w4
def w412 : W := w40 &&& ~~~w5
def w413 : W := w4 &&& ~~~w44
def w414 : W := w44 &&& w6
def w415 : W := w44 ||| w6
def w416 : W := w44 &&& ~~~w6
def w417 : W := w6 &&& ~~~w44
def w418 : W := w44 &&& w7
def w419 : W := w44 ||| w7
def w420 : W := w44 &&& ~~~w7
def w421 : W := w7 &&& ~~~w44
def w422 : W := w27 &&& w1
def w423 : W := w95 ||| w6
def w424 : W := w47 &&& ~~~w1
def w425 : W := w47 &&& w2
def w426 : W := w47 &&& ~~~w2
def w427 : W := w37 &&& ~~~w6
def w428 : W := w47 &&& w4
def w429 : W := w39 ||| w6
def w430 : W := w47 &&& ~~~w4
def w431 : W := w47 &&& w5
def w432 : W := w47 &&& ~~~w5
def w433 : W := w45 &&& ~~~w6
def w434 : W := w47 &&& w7
def w435 : W := w47 ||| w7
def w436 : W := w47 &&& ~~~w7
def w437 : W := w7 &&& ~~~w47
def w438 : W := w50 ||| w1
def w439 : W := w1 &&& ~~~w30
def w440 : W := w34 &&& w7
def w441 : W := w50 ||| w2
def w442 : W := w36 &&& w7
def w443 : W := w2 &&& ~~~w50
def w444 : W := w50 ||| w4
def w445 : W := w40 &&& w7
def w446 : W := w4 &&& ~~~w50
def w447 : W := w50 ||| w5
def w448 : W := w5 &&& ~~~w50
def w449 : W := w46 &&& w7
def w450 : W := w50 ||| w6
def w451 : W := w48 &&& w7
def w452 : W := w6 &&& ~~~w50
def w453 : W := w31 &&& w1
def w454 : W := w95 ||| w7
def w455 : W := w51 &&& ~~~w1
def w456 : W := w94 &&& ~~~w7
def w457 : W := w51 &&& w2
def w458 : W := w51 &&& ~~~w2
def w459 : W := w51 &&& w4
def w460 : W := w39 ||| w7
def w461 : W := w51 &&& ~~~w4
def w462 : W := w51 &&& w5
def w463 : W := w51 &&& ~~~w5
def w464 : W := w45 &&& ~~~w7
def w465 : W := w51 &&& w6
def w466 : W := w51 &&& ~~~w6
def w467 : W := w49 &&& ~~~w7
def w468 : W := w52 ||| w1
def w469 : W := w1 &&& ~~~w32
def w470 : W := w52 ||| w2
def w471 : W := w2 &&& ~~~w52
def w472 : W := w52 ||| w4
def w473 : W := w40 &&& ~~~w7
def w474 : W := w4 &&& ~~~w52
def w475 : W := w52 ||| w5
def w476 : W := w5 &&& ~~~w52
def w477 : W := w46 &&& ~~~w7
def w478 : W := w52 ||| w6
def w479 : W := w48 &&& ~~~w7
def w480 : W := w6 &&& ~~~w52
def w481 : W := w53 ||| w1
def w482 : W := w1 &&& ~~~w33
def w483 : W := w37 &&& w7
def w484 : W := w53 ||| w2
def w485 : W := w2 &&& ~~~w53
def w486 : W := w53 ||| w4
def w487 : W := w7 &&& ~~~w39
def w488 : W := w4 &&& ~~~w53
def w489 : W := w45 &&& w7
def w490 : W := w53 ||| w5
def w491 : W := w5 &&& ~~~w53
def w492 : W := w49 &&& w7
def w493 : W := w53 ||| w6
def w494 : W := w6 &&& ~~~w53
def w495 : W := w98 &&& w5
def w496 : W := w142 ||| w1
def w497 : W := w1 &&& ~~~w73
def w498 : W := w73 ||| w2
def w499 : W := w5 &&& ~~~w55
def w500 : W := w2 &&& ~~~w73
def w501 : W := w73 ||| w3
def w502 : W := w5 &&& ~~~w39
def w503 : W := w3 &&& ~~~w73
def w504 : W := w73 &&& w6
def w505 : W := w73 ||| w6
def w506 : W := w73 &&& ~~~w6
def w507 : W := w6 &&& ~~~w73
def w508 : W := w73 &&& w7
def w509 : W := w73 ||| w7
def w510 : W := w73 &&& ~~~w7
def w511 : W := w7 &&& ~~~w73
def w512 : W := w96 &&& w6
def w513 : W := w143 ||| w1
def w514 : W := w99 &&& w6
def w515 : W := w1 &&& ~~~w74
def w516 : W := w74 ||| w2
def w517 : W := w57 &&& w6
def w518 : W := w2 &&& ~~~w74
def w519 : W := w74 ||| w3
def w520 : W := w3 &&& ~~~w74
def w521 : W := w70 &&& w6
def w522 : W := w74 ||| w5
def w523 : W := w72 &&& w6
def w524 : W := w5 &&& ~~~w74
def w525 : W := w74 &&& w7
def w526 : W := w74 ||| w7
def w527 : W := w74 &&& ~~~w7
def w528 : W := w7 &&& ~~~w74
def w529 : W := w79 &&& w1
def w530 : W := w148 &&& ~~~w1
def w531 : W := w98 &&& ~~~w7
def w532 : W := w79 &&& w2
def w533 : W := w79 &&& ~~~w2
def w534 : W := w79 &&& w3
def w535 : W := w79 &&& ~~~w3
def w536 : W := w79 &&& w5
def w537 : W := w71 ||| w7
def w538 : W := w79 &&& ~~~w5
def w539 : W := w79 &&& w6
def w540 : W := w75 ||| w7
def w541 : W := w79 &&& ~~~w6
def w542 : W := w77 &&& ~~~w7
def w543 : W := w96 &&& ~~~w7
def w544 : W := w149 ||| w1
def w545 : W := w99 &&& ~~~w7
def w546 : W := w1 &&& ~~~w80
def w547 : W := w80 ||| w2
def w548 : W := w2 &&& ~~~w80
def w549 : W := w80 ||| w3
def w550 : W := w3 &&& ~~~w80
def w551 : W := w70 &&& ~~~w7
def w552 : W := w80 ||| w5
def w553 : W := w72 &&& ~~~w7
def w554 : W := w5 &&& ~~~w80
def w555 : W := w80 ||| w6
def w556 : W := w76 &&& ~~~w7
def w557 : W := w6 &&& ~~~w80
def w558 : W := w84 ||| w1
def w559 : W := w103 &&& ~~~w6
def w560 : W := w1 &&& ~~~w199
def w561 : W := w84 ||| w2
def w562 : W := w61 &&& ~~~w6
def w563 : W := w2 &&& ~~~w84
def w564 : W := w84 ||| w3
def w565 : W := w3 &&& ~~~w84
def w566 : W := w70 &&& ~~~w6
def w567 : W := w84 ||| w4
def w568 : W := w4 &&& ~~~w84
def w569 : W := w84 &&& w7
def w570 : W := w84 ||| w7
def w571 : W := w84 &&& ~~~w7
def w572 : W := w7 &&& ~~~w84
def w573 : W := w86 ||| w1
def w574 : W := w1 &&& ~~~w86
def w575 : W := w86 ||| w2
def w576 : W := w61 &&& w7
def w577 : W := w2 &&& ~~~w86
def w578 : W := w86 ||| w3
def w579 : W := w3 &&& ~~~w86
def w580 : W := w70 &&& w7
def w581 : W := w86 ||| w4
def w582 : W := w4 &&& ~~~w86
def w583 : W := w82 &&& w7
def w584 : W := w86 ||| w6
def w585 : W := w6 &&& ~~~w86
def w586 : W := w89 ||| w1
def w587 : W := w1 &&& ~~~w89
def w588 : W := w60 &&& w7
def w589 : W := w89 ||| w2
def w590 : W := w7 &&& ~~~w59
def w591 : W := w2 &&& ~~~w89
def w592 : W := w89 ||| w3
def w593 : W := w3 &&& ~~~w89
def w594 : W := w72 &&& w7
def w595 : W := w89 ||| w4
def w596 : W := w7 &&& ~~~w71
def w597 : W := w4 &&& ~~~w89
def w598 : W := w85 &&& w7
def w599 : W := w89 ||| w6
def w600 : W := w7 &&& ~~~w83
def w601 : W := w6 &&& ~~~w89
def w602 : W := w1 &&& ~~~w204
def w603 : W := w105 ||| w7
def w604 : W := w91 &&& ~~~w1
def w605 : W := w91 &&& w2
def w606 : W := w91 &&& ~~~w2
def w607 : W := w91 &&& w3
def w608 : W := w91 &&& ~~~w3
def w609 : W := w91 &&& w4
def w610 : W := w91 &&& ~~~w4
def w611 : W := w91 &&& w5
def w612 : W := w83 ||| w7
def w613 : W := w91 &&& ~~~w5
def w614 : W := w104 &&& ~~~w7
def w615 : W := w92 ||| w1
def w616 : W := w107 &&& ~~~w7
def w617 : W := w203 &&& w1
def w618 : W := w92 ||| w2
def w619 : W := w2 &&& ~~~w92
def w620 : W := w92 ||| w3
def w621 : W := w3 &&& ~~~w92
def w622 : W := w92 ||| w4
def w623 : W := w4 &&& ~~~w92
def w624 : W := w82 &&& ~~~w7
def w625 : W := w92 ||| w5
def w626 : W := w85 &&& ~~~w7
def w627 : W := w5 &&& ~~~w92
def c1 := leaf 8 1 [w0,w1,w2,w3,w4,w5,w6,w7]
def c2 := leaf 8 1 [w8,w1,w2,w3,w4,w5,w6,w7]
def c3 := leaf 8 1 [w9,w1,w2,w3,w4,w5,w6,w7]
def c4 := leaf 8 1 [w10,w1,w2,w3,w4,w5,w6,w7]
def c6 := leaf 7 0 [w11,w12,w3,w2,w4,w5,w6,w7]
def c7 := leaf 7 1 [w13,w12,w2,w4,w5,w6,w7]
def c8 := leaf 7 1 [w13,w3,w2,w4,w5,w6,w7]
def c9 := leaf 7 0 [w13,w12,w3,w2,w4,w5,w6,w7]
def c10 := leaf 7 0 [w14,w12,w2,w3,w4,w5,w6,w7]
def c11 := leaf 7 1 [w15,w12,w3,w4,w5,w6,w7]
def c12 := leaf 7 0 [w15,w12,w2,w3,w4,w5,w6,w7]
def c13 := leaf 7 0 [w16,w12,w2,w3,w4,w5,w6,w7]
def c14 := leaf 7 1 [w17,w12,w3,w4,w5,w6,w7]
def c15 := leaf 7 0 [w17,w12,w2,w3,w4,w5,w6,w7]
def c16 := leaf 7 0 [w18,w12,w4,w3,w2,w5,w6,w7]
def c17 := leaf 7 0 [w19,w12,w4,w3,w2,w5,w6,w7]
def c18 := leaf 7 0 [w20,w12,w4,w3,w2,w5,w6,w7]
def c19 := leaf 7 0 [w21,w12,w4,w3,w2,w5,w6,w7]
def c20 := leaf 7 0 [w22,w12,w5,w3,w2,w4,w6,w7]
def c21 := leaf 7 2 [w23,w3,w2,w4,w6,w7]
def c22 := leaf 7 1 [w23,w12,w3,w2,w4,w6,w7]
def c23 := leaf 7 1 [w23,w5,w3,w2,w4,w6,w7]
def c24 := leaf 7 0 [w23,w12,w5,w3,w2,w4,w6,w7]
def c25 := leaf 7 1 [w24,w5,w3,w2,w4,w6,w7]
def c26 := leaf 7 0 [w24,w12,w5,w3,w2,w4,w6,w7]
def c27 := leaf 7 1 [w25,w12,w3,w2,w4,w6,w7]
def c28 := leaf 7 0 [w25,w12,w5,w3,w2,w4,w6,w7]
def c29 := leaf 7 0 [w26,w12,w6,w3,w2,w4,w5,w7]
def c30 := leaf 7 0 [w27,w12,w6,w3,w2,w4,w5,w7]
def c31 := leaf 7 0 [w28,w12,w6,w3,w2,w4,w5,w7]
def c32 := leaf 7 0 [w29,w12,w6,w3,w2,w4,w5,w7]
def c33 := leaf 7 1 [w30,w7,w3,w2,w4,w5,w6]
def c34 := leaf 7 0 [w30,w12,w7,w3,w2,w4,w5,w6]
def c35 := leaf 7 0 [w31,w12,w7,w3,w2,w4,w5,w6]
def c36 := leaf 7 0 [w32,w12,w7,w3,w2,w4,w5,w6]
def c37 := leaf 7 1 [w33,w7,w3,w2,w4,w5,w6]
def c38 := leaf 7 0 [w33,w12,w7,w3,w2,w4,w5,w6]
def c39 := leaf 7 0 [w34,w3,w2,w12,w4,w5,w6,w7]
def c40 := leaf 7 0 [w35,w3,w2,w12,w4,w5,w6,w7]
def c41 := leaf 7 0 [w36,w3,w2,w12,w4,w5,w6,w7]
def c42 := leaf 7 0 [w37,w3,w2,w12,w4,w5,w6,w7]
def c43 := leaf 7 1 [w38,w4,w12,w2,w5,w6,w7]
def c44 := leaf 7 0 [w38,w3,w4,w12,w2,w5,w6,w7]
def c45 := leaf 7 0 [w39,w3,w4,w12,w2,w5,w6,w7]
def c46 := leaf 7 0 [w40,w3,w4,w12,w2,w5,w6,w7]
def c47 := leaf 7 1 [w41,w4,w12,w2,w5,w6,w7]
def c48 := leaf 7 0 [w41,w3,w4,w12,w2,w5,w6,w7]
def c49 := leaf 7 0 [w42,w3,w5,w12,w2,w4,w6,w7]
def c50 := leaf 7 0 [w43,w3,w5,w12,w2,w4,w6,w7]
def c51 := leaf 7 0 [w44,w3,w5,w12,w2,w4,w6,w7]
def c52 := leaf 7 0 [w45,w3,w5,w12,w2,w4,w6,w7]
def c53 := leaf 7 0 [w46,w3,w6,w12,w2,w4,w5,w7]
def c54 := leaf 7 0 [w47,w3,w6,w12,w2,w4,w5,w7]
def c55 := leaf 7 0 [w48,w3,w6,w12,w2,w4,w5,w7]
def c56 := leaf 7 0 [w49,w3,w6,w12,w2,w4,w5,w7]
def c57 := leaf 7 0 [w50,w3,w7,w12,w2,w4,w5,w6]
def c58 := leaf 7 0 [w51,w3,w7,w12,w2,w4,w5,w6]
def c59 := leaf 7 0 [w52,w3,w7,w12,w2,w4,w5,w6]
def c60 := leaf 7 0 [w53,w3,w7,w12,w2,w4,w5,w6]
def c61 := leaf 7 0 [w54,w2,w4,w12,w3,w5,w6,w7]
def c62 := leaf 7 0 [w55,w2,w4,w12,w3,w5,w6,w7]
def c63 := leaf 7 0 [w56,w2,w4,w12,w3,w5,w6,w7]
def c64 := leaf 7 0 [w57,w2,w4,w12,w3,w5,w6,w7]
def c65 := leaf 7 0 [w58,w2,w5,w12,w3,w4,w6,w7]
def c66 := leaf 7 0 [w59,w2,w5,w12,w3,w4,w6,w7]
def c67 := leaf 7 0 [w60,w2,w5,w12,w3,w4,w6,w7]
def c68 := leaf 7 0 [w61,w2,w5,w12,w3,w4,w6,w7]
def c69 := leaf 7 0 [w62,w2,w6,w12,w3,w4,w5,w7]
def c70 := leaf 7 0 [w63,w2,w6,w12,w3,w4,w5,w7]
def c71 := leaf 7 0 [w64,w2,w6,w12,w3,w4,w5,w7]
def c72 := leaf 7 0 [w65,w2,w6,w12,w3,w4,w5,w7]
def c73 := leaf 7 0 [w66,w2,w7,w12,w3,w4,w5,w6]
def c74 := leaf 7 0 [w67,w2,w7,w12,w3,w4,w5,w6]
def c75 := leaf 7 0 [w68,w2,w7,w12,w3,w4,w5,w6]
def c76 := leaf 7 0 [w69,w2,w7,w12,w3,w4,w5,w6]
def c77 := leaf 7 0 [w70,w4,w5,w12,w3,w2,w6,w7]
def c78 := leaf 7 0 [w71,w4,w5,w12,w3,w2,w6,w7]
def c79 := leaf 7 0 [w72,w4,w5,w12,w3,w2,w6,w7]
def c80 := leaf 7 0 [w73,w4,w5,w12,w3,w2,w6,w7]
def c81 := leaf 7 0 [w74,w4,w6,w12,w3,w2,w5,w7]
def c82 := leaf 7 0 [w75,w4,w6,w12,w3,w2,w5,w7]
def c83 := leaf 7 0 [w76,w4,w6,w12,w3,w2,w5,w7]
def c84 := leaf 7 0 [w77,w4,w6,w12,w3,w2,w5,w7]
def c85 := leaf 7 0 [w78,w4,w7,w12,w3,w2,w5,w6]
def c86 := leaf 7 0 [w79,w4,w7,w12,w3,w2,w5,w6]
def c87 := leaf 7 0 [w80,w4,w7,w12,w3,w2,w5,w6]
def c88 := leaf 7 0 [w81,w4,w7,w12,w3,w2,w5,w6]
def c89 := leaf 7 0 [w82,w5,w6,w12,w3,w2,w4,w7]
def c90 := leaf 7 0 [w83,w5,w6,w12,w3,w2,w4,w7]
def c91 := leaf 7 0 [w84,w5,w6,w12,w3,w2,w4,w7]
def c92 := leaf 7 0 [w85,w5,w6,w12,w3,w2,w4,w7]
def c93 := leaf 7 1 [w86,w7,w12,w3,w2,w4,w6]
def c94 := leaf 7 0 [w86,w5,w7,w12,w3,w2,w4,w6]
def c95 := leaf 7 0 [w87,w5,w7,w12,w3,w2,w4,w6]
def c96 := leaf 7 0 [w88,w5,w7,w12,w3,w2,w4,w6]
def c97 := leaf 7 1 [w89,w7,w12,w3,w2,w4,w6]
def c98 := leaf 7 0 [w89,w5,w7,w12,w3,w2,w4,w6]
def c99 := leaf 7 0 [w90,w6,w7,w12,w3,w2,w4,w5]
def c100 := leaf 7 0 [w91,w6,w7,w12,w3,w2,w4,w5]
def c101 := leaf 7 0 [w92,w6,w7,w12,w3,w2,w4,w5]
def c102 := leaf 7 0 [w93,w6,w7,w12,w3,w2,w4,w5]
def c5 := node 7 2 [w12,w3,w2,w4,w5,w6,w7] [c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55,c56,c57,c58,c59,c60,c61,c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c79,c80,c81,c82,c83,c84,c85,c86,c87,c88,c89,c90,c91,c92,c93,c94,c95,c96,c97,c98,c99,c100,c101,c102]
def c104 := leaf 7 0 [w11,w1,w3,w2,w4,w5,w6,w7]
def c105 := leaf 7 0 [w94,w12,w3,w2,w4,w5,w6,w7]
def c106 := leaf 7 0 [w94,w1,w3,w2,w4,w5,w6,w7]
def c107 := leaf 7 0 [w11,w3,w1,w2,w4,w5,w6,w7]
def c108 := leaf 7 0 [w13,w12,w1,w2,w4,w5,w6,w7]
def c109 := leaf 7 0 [w13,w3,w1,w2,w4,w5,w6,w7]
def c110 := leaf 7 0 [w14,w2,w1,w3,w4,w5,w6,w7]
def c111 := leaf 7 1 [w15,w1,w3,w4,w5,w6,w7]
def c112 := leaf 7 0 [w15,w12,w1,w3,w4,w5,w6,w7]
def c113 := leaf 7 0 [w15,w2,w1,w3,w4,w5,w6,w7]
def c114 := leaf 7 0 [w16,w2,w1,w3,w4,w5,w6,w7]
def c115 := leaf 7 1 [w17,w1,w3,w4,w5,w6,w7]
def c116 := leaf 7 0 [w17,w12,w1,w3,w4,w5,w6,w7]
def c117 := leaf 7 0 [w17,w2,w1,w3,w4,w5,w6,w7]
def c118 := leaf 7 0 [w18,w4,w1,w3,w2,w5,w6,w7]
def c119 := leaf 7 0 [w19,w4,w1,w3,w2,w5,w6,w7]
def c120 := leaf 7 0 [w20,w4,w1,w3,w2,w5,w6,w7]
def c121 := leaf 7 0 [w21,w4,w1,w3,w2,w5,w6,w7]
def c122 := leaf 7 0 [w22,w5,w1,w3,w2,w4,w6,w7]
def c123 := leaf 7 1 [w23,w1,w3,w2,w4,w6,w7]
def c124 := leaf 7 0 [w23,w12,w1,w3,w2,w4,w6,w7]
def c125 := leaf 7 0 [w23,w5,w1,w3,w2,w4,w6,w7]
def c126 := leaf 7 0 [w24,w5,w1,w3,w2,w4,w6,w7]
def c127 := leaf 7 1 [w25,w1,w3,w2,w4,w6,w7]
def c128 := leaf 7 0 [w25,w12,w1,w3,w2,w4,w6,w7]
def c129 := leaf 7 0 [w25,w5,w1,w3,w2,w4,w6,w7]
def c130 := leaf 7 0 [w26,w6,w1,w3,w2,w4,w5,w7]
def c131 := leaf 7 0 [w27,w6,w1,w3,w2,w4,w5,w7]
def c132 := leaf 7 0 [w28,w6,w1,w3,w2,w4,w5,w7]
def c133 := leaf 7 0 [w29,w6,w1,w3,w2,w4,w5,w7]
def c134 := leaf 7 0 [w30,w7,w1,w3,w2,w4,w5,w6]
def c135 := leaf 7 0 [w31,w7,w1,w3,w2,w4,w5,w6]
def c136 := leaf 7 0 [w32,w7,w1,w3,w2,w4,w5,w6]
def c137 := leaf 7 0 [w33,w7,w1,w3,w2,w4,w5,w6]
def c138 := leaf 7 0 [w95,w1,w12,w2,w4,w5,w6,w7]
def c139 := leaf 7 0 [w95,w3,w12,w2,w4,w5,w6,w7]
def c140 := leaf 7 0 [w94,w3,w12,w2,w4,w5,w6,w7]
def c141 := leaf 7 0 [w13,w1,w12,w2,w4,w5,w6,w7]
def c142 := leaf 7 0 [w13,w3,w12,w2,w4,w5,w6,w7]
def c143 := leaf 7 0 [w0,w2,w12,w3,w4,w5,w6,w7]
def c144 := leaf 7 0 [w8,w2,w12,w3,w4,w5,w6,w7]
def c145 := leaf 7 0 [w9,w2,w12,w3,w4,w5,w6,w7]
def c146 := leaf 7 0 [w10,w2,w12,w3,w4,w5,w6,w7]
def c147 := leaf 7 0 [w96,w4,w12,w3,w2,w5,w6,w7]
def c148 := leaf 7 0 [w97,w4,w12,w3,w2,w5,w6,w7]
def c149 := leaf 7 0 [w98,w4,w12,w3,w2,w5,w6,w7]
def c150 := leaf 7 0 [w99,w4,w12,w3,w2,w5,w6,w7]
def c151 := leaf 7 0 [w100,w5,w12,w3,w2,w4,w6,w7]
def c152 := leaf 7 0 [w101,w5,w12,w3,w2,w4,w6,w7]
def c153 := leaf 7 0 [w102,w5,w12,w3,w2,w4,w6,w7]
def c154 := leaf 7 0 [w103,w5,w12,w3,w2,w4,w6,w7]
def c155 := leaf 7 0 [w104,w6,w12,w3,w2,w4,w5,w7]
def c156 := leaf 7 0 [w105,w6,w12,w3,w2,w4,w5,w7]
def c157 := leaf 7 0 [w106,w6,w12,w3,w2,w4,w5,w7]
def c158 := leaf 7 0 [w107,w6,w12,w3,w2,w4,w5,w7]
def c159 := leaf 7 0 [w108,w7,w12,w3,w2,w4,w5,w6]
def c160 := leaf 7 0 [w109,w7,w12,w3,w2,w4,w5,w6]
def c161 := leaf 7 0 [w110,w7,w12,w3,w2,w4,w5,w6]
def c162 := leaf 7 0 [w111,w7,w12,w3,w2,w4,w5,w6]
def c163 := leaf 7 0 [w38,w4,w12,w1,w2,w5,w6,w7]
def c164 := leaf 7 0 [w41,w4,w12,w1,w2,w5,w6,w7]
def c165 := leaf 7 0 [w86,w7,w12,w1,w3,w2,w4,w6]
def c166 := leaf 7 0 [w89,w7,w12,w1,w3,w2,w4,w6]
def c103 := node 7 1 [w12,w1,w3,w2,w4,w5,w6,w7] [c6,c104,c105,c106,c107,c108,c109,c110,c111,c112,c113,c114,c115,c116,c117,c118,c119,c120,c121,c122,c123,c124,c125,c126,c127,c128,c129,c130,c131,c132,c133,c134,c135,c136,c137,c138,c139,c140,c7,c141,c142,c143,c144,c145,c146,c147,c148,c149,c150,c151,c152,c153,c154,c155,c156,c157,c158,c159,c160,c161,c162,c163,c164,c165,c166]
def c167 := leaf 8 1 [w95,w1,w3,w2,w4,w5,w6,w7]
def c168 := leaf 8 1 [w94,w1,w3,w2,w4,w5,w6,w7]
def c170 := leaf 7 0 [w11,w13,w3,w2,w4,w5,w6,w7]
def c171 := leaf 7 1 [w12,w13,w2,w4,w5,w6,w7]
def c172 := leaf 7 1 [w12,w3,w2,w4,w5,w6,w7]
def c173 := leaf 7 0 [w12,w13,w3,w2,w4,w5,w6,w7]
def c174 := leaf 7 0 [w112,w13,w2,w3,w4,w5,w6,w7]
def c175 := leaf 7 0 [w113,w13,w2,w3,w4,w5,w6,w7]
def c176 := leaf 7 0 [w114,w13,w2,w3,w4,w5,w6,w7]
def c177 := leaf 7 0 [w115,w13,w2,w3,w4,w5,w6,w7]
def c178 := leaf 7 0 [w116,w13,w4,w3,w2,w5,w6,w7]
def c179 := leaf 7 0 [w117,w13,w4,w3,w2,w5,w6,w7]
def c180 := leaf 7 0 [w118,w13,w4,w3,w2,w5,w6,w7]
def c181 := leaf 7 0 [w119,w13,w4,w3,w2,w5,w6,w7]
def c182 := leaf 7 0 [w120,w13,w5,w3,w2,w4,w6,w7]
def c183 := leaf 7 1 [w121,w5,w3,w2,w4,w6,w7]
def c184 := leaf 7 0 [w121,w13,w5,w3,w2,w4,w6,w7]
def c185 := leaf 7 1 [w122,w5,w3,w2,w4,w6,w7]
def c186 := leaf 7 0 [w122,w13,w5,w3,w2,w4,w6,w7]
def c187 := leaf 7 0 [w123,w13,w5,w3,w2,w4,w6,w7]
def c188 := leaf 7 0 [w124,w13,w6,w3,w2,w4,w5,w7]
def c189 := leaf 7 0 [w125,w13,w6,w3,w2,w4,w5,w7]
def c190 := leaf 7 0 [w126,w13,w6,w3,w2,w4,w5,w7]
def c191 := leaf 7 0 [w127,w13,w6,w3,w2,w4,w5,w7]
def c192 := leaf 7 1 [w128,w7,w3,w2,w4,w5,w6]
def c193 := leaf 7 0 [w128,w13,w7,w3,w2,w4,w5,w6]
def c194 := leaf 7 0 [w129,w13,w7,w3,w2,w4,w5,w6]
def c195 := leaf 7 0 [w130,w13,w7,w3,w2,w4,w5,w6]
def c196 := leaf 7 1 [w131,w7,w3,w2,w4,w5,w6]
def c197 := leaf 7 0 [w131,w13,w7,w3,w2,w4,w5,w6]
def c198 := leaf 7 0 [w34,w3,w2,w13,w4,w5,w6,w7]
def c199 := leaf 7 0 [w35,w3,w2,w13,w4,w5,w6,w7]
def c200 := leaf 7 0 [w36,w3,w2,w13,w4,w5,w6,w7]
def c201 := leaf 7 0 [w37,w3,w2,w13,w4,w5,w6,w7]
def c202 := leaf 7 0 [w38,w3,w4,w13,w2,w5,w6,w7]
def c203 := leaf 7 0 [w39,w3,w4,w13,w2,w5,w6,w7]
def c204 := leaf 7 0 [w40,w3,w4,w13,w2,w5,w6,w7]
def c205 := leaf 7 0 [w41,w3,w4,w13,w2,w5,w6,w7]
def c206 := leaf 7 0 [w42,w3,w5,w13,w2,w4,w6,w7]
def c207 := leaf 7 0 [w43,w3,w5,w13,w2,w4,w6,w7]
def c208 := leaf 7 0 [w44,w3,w5,w13,w2,w4,w6,w7]
def c209 := leaf 7 0 [w45,w3,w5,w13,w2,w4,w6,w7]
def c210 := leaf 7 0 [w46,w3,w6,w13,w2,w4,w5,w7]
def c211 := leaf 7 0 [w47,w3,w6,w13,w2,w4,w5,w7]
def c212 := leaf 7 0 [w48,w3,w6,w13,w2,w4,w5,w7]
def c213 := leaf 7 0 [w49,w3,w6,w13,w2,w4,w5,w7]
def c214 := leaf 7 0 [w50,w3,w7,w13,w2,w4,w5,w6]
def c215 := leaf 7 0 [w51,w3,w7,w13,w2,w4,w5,w6]
def c216 := leaf 7 0 [w52,w3,w7,w13,w2,w4,w5,w6]
def c217 := leaf 7 0 [w53,w3,w7,w13,w2,w4,w5,w6]
def c218 := leaf 7 0 [w54,w2,w4,w13,w3,w5,w6,w7]
def c219 := leaf 7 0 [w55,w2,w4,w13,w3,w5,w6,w7]
def c220 := leaf 7 0 [w56,w2,w4,w13,w3,w5,w6,w7]
def c221 := leaf 7 0 [w57,w2,w4,w13,w3,w5,w6,w7]
def c222 := leaf 7 0 [w58,w2,w5,w13,w3,w4,w6,w7]
def c223 := leaf 7 0 [w59,w2,w5,w13,w3,w4,w6,w7]
def c224 := leaf 7 0 [w60,w2,w5,w13,w3,w4,w6,w7]
def c225 := leaf 7 0 [w61,w2,w5,w13,w3,w4,w6,w7]
def c226 := leaf 7 0 [w62,w2,w6,w13,w3,w4,w5,w7]
def c227 := leaf 7 0 [w63,w2,w6,w13,w3,w4,w5,w7]
def c228 := leaf 7 0 [w64,w2,w6,w13,w3,w4,w5,w7]
def c229 := leaf 7 0 [w65,w2,w6,w13,w3,w4,w5,w7]
def c230 := leaf 7 0 [w66,w2,w7,w13,w3,w4,w5,w6]
def c231 := leaf 7 0 [w67,w2,w7,w13,w3,w4,w5,w6]
def c232 := leaf 7 0 [w68,w2,w7,w13,w3,w4,w5,w6]
def c233 := leaf 7 0 [w69,w2,w7,w13,w3,w4,w5,w6]
def c234 := leaf 7 0 [w70,w4,w5,w13,w3,w2,w6,w7]
def c235 := leaf 7 0 [w71,w4,w5,w13,w3,w2,w6,w7]
def c236 := leaf 7 0 [w72,w4,w5,w13,w3,w2,w6,w7]
def c237 := leaf 7 0 [w73,w4,w5,w13,w3,w2,w6,w7]
def c238 := leaf 7 0 [w74,w4,w6,w13,w3,w2,w5,w7]
def c239 := leaf 7 0 [w75,w4,w6,w13,w3,w2,w5,w7]
def c240 := leaf 7 0 [w76,w4,w6,w13,w3,w2,w5,w7]
def c241 := leaf 7 0 [w77,w4,w6,w13,w3,w2,w5,w7]
def c242 := leaf 7 0 [w78,w4,w7,w13,w3,w2,w5,w6]
def c243 := leaf 7 0 [w79,w4,w7,w13,w3,w2,w5,w6]
def c244 := leaf 7 0 [w80,w4,w7,w13,w3,w2,w5,w6]
def c245 := leaf 7 0 [w81,w4,w7,w13,w3,w2,w5,w6]
def c246 := leaf 7 0 [w82,w5,w6,w13,w3,w2,w4,w7]
def c247 := leaf 7 0 [w83,w5,w6,w13,w3,w2,w4,w7]
def c248 := leaf 7 0 [w84,w5,w6,w13,w3,w2,w4,w7]
def c249 := leaf 7 0 [w85,w5,w6,w13,w3,w2,w4,w7]
def c250 := leaf 7 1 [w86,w7,w13,w3,w2,w4,w6]
def c251 := leaf 7 0 [w86,w5,w7,w13,w3,w2,w4,w6]
def c252 := leaf 7 0 [w87,w5,w7,w13,w3,w2,w4,w6]
def c253 := leaf 7 0 [w88,w5,w7,w13,w3,w2,w4,w6]
def c254 := leaf 7 1 [w89,w7,w13,w3,w2,w4,w6]
def c255 := leaf 7 0 [w89,w5,w7,w13,w3,w2,w4,w6]
def c256 := leaf 7 0 [w90,w6,w7,w13,w3,w2,w4,w5]
def c257 := leaf 7 0 [w91,w6,w7,w13,w3,w2,w4,w5]
def c258 := leaf 7 0 [w92,w6,w7,w13,w3,w2,w4,w5]
def c259 := leaf 7 0 [w93,w6,w7,w13,w3,w2,w4,w5]
def c169 := node 7 2 [w13,w3,w2,w4,w5,w6,w7] [c170,c171,c172,c173,c174,c175,c176,c177,c178,c179,c180,c181,c182,c183,c184,c185,c186,c187,c188,c189,c190,c191,c192,c193,c194,c195,c196,c197,c198,c199,c200,c201,c202,c203,c204,c205,c206,c207,c208,c209,c210,c211,c212,c213,c214,c215,c216,c217,c218,c219,c220,c221,c222,c223,c224,c225,c226,c227,c228,c229,c230,c231,c232,c233,c234,c235,c236,c237,c238,c239,c240,c241,c242,c243,c244,c245,c246,c247,c248,c249,c250,c251,c252,c253,c254,c255,c256,c257,c258,c259]
def c260 := leaf 8 1 [w13,w1,w3,w2,w4,w5,w6,w7]
def c261 := leaf 8 1 [w96,w1,w4,w2,w3,w5,w6,w7]
def c263 := leaf 7 0 [w99,w97,w4,w2,w3,w5,w6,w7]
def c264 := leaf 7 0 [w99,w1,w4,w2,w3,w5,w6,w7]
def c265 := leaf 7 0 [w11,w1,w4,w2,w3,w5,w6,w7]
def c266 := leaf 7 0 [w98,w97,w1,w2,w3,w5,w6,w7]
def c267 := leaf 7 0 [w98,w4,w1,w2,w3,w5,w6,w7]
def c268 := leaf 7 0 [w11,w4,w1,w2,w3,w5,w6,w7]
def c269 := leaf 7 0 [w132,w2,w1,w4,w3,w5,w6,w7]
def c270 := leaf 7 0 [w133,w2,w1,w4,w3,w5,w6,w7]
def c271 := leaf 7 0 [w134,w2,w1,w4,w3,w5,w6,w7]
def c272 := leaf 7 0 [w135,w2,w1,w4,w3,w5,w6,w7]
def c273 := leaf 7 1 [w136,w1,w4,w2,w5,w6,w7]
def c274 := leaf 7 0 [w136,w97,w1,w4,w2,w5,w6,w7]
def c275 := leaf 7 0 [w136,w3,w1,w4,w2,w5,w6,w7]
def c276 := leaf 7 0 [w137,w3,w1,w4,w2,w5,w6,w7]
def c277 := leaf 7 1 [w138,w1,w4,w2,w5,w6,w7]
def c278 := leaf 7 0 [w138,w97,w1,w4,w2,w5,w6,w7]
def c279 := leaf 7 0 [w138,w3,w1,w4,w2,w5,w6,w7]
def c280 := leaf 7 0 [w118,w3,w1,w4,w2,w5,w6,w7]
def c281 := leaf 7 0 [w139,w5,w1,w4,w2,w3,w6,w7]
def c282 := leaf 7 0 [w140,w5,w1,w4,w2,w3,w6,w7]
def c283 := leaf 7 0 [w141,w5,w1,w4,w2,w3,w6,w7]
def c284 := leaf 7 0 [w142,w5,w1,w4,w2,w3,w6,w7]
def c285 := leaf 7 0 [w143,w6,w1,w4,w2,w3,w5,w7]
def c286 := leaf 7 0 [w144,w6,w1,w4,w2,w3,w5,w7]
def c287 := leaf 7 0 [w145,w6,w1,w4,w2,w3,w5,w7]
def c288 := leaf 7 0 [w146,w6,w1,w4,w2,w3,w5,w7]
def c289 := leaf 7 0 [w147,w7,w1,w4,w2,w3,w5,w6]
def c290 := leaf 7 0 [w148,w7,w1,w4,w2,w3,w5,w6]
def c291 := leaf 7 0 [w149,w7,w1,w4,w2,w3,w5,w6]
def c292 := leaf 7 0 [w150,w7,w1,w4,w2,w3,w5,w6]
def c293 := leaf 7 0 [w96,w1,w97,w2,w3,w5,w6,w7]
def c294 := leaf 7 0 [w96,w4,w97,w2,w3,w5,w6,w7]
def c295 := leaf 7 0 [w98,w1,w97,w2,w3,w5,w6,w7]
def c296 := leaf 7 0 [w99,w4,w97,w2,w3,w5,w6,w7]
def c297 := leaf 7 0 [w8,w2,w97,w4,w3,w5,w6,w7]
def c298 := leaf 7 0 [w9,w2,w97,w4,w3,w5,w6,w7]
def c299 := leaf 7 0 [w12,w3,w97,w4,w2,w5,w6,w7]
def c300 := leaf 7 0 [w13,w3,w97,w4,w2,w5,w6,w7]
def c301 := leaf 7 0 [w101,w5,w97,w4,w2,w3,w6,w7]
def c302 := leaf 7 0 [w102,w5,w97,w4,w2,w3,w6,w7]
def c303 := leaf 7 0 [w105,w6,w97,w4,w2,w3,w5,w7]
def c304 := leaf 7 0 [w106,w6,w97,w4,w2,w3,w5,w7]
def c305 := leaf 7 0 [w108,w7,w97,w4,w2,w3,w5,w6]
def c306 := leaf 7 0 [w111,w7,w97,w4,w2,w3,w5,w6]
def c307 := leaf 7 0 [w74,w6,w97,w1,w2,w3,w5,w7]
def c308 := leaf 7 0 [w77,w6,w97,w1,w2,w3,w5,w7]
def c309 := leaf 7 0 [w79,w7,w97,w1,w2,w3,w5,w6]
def c310 := leaf 7 0 [w80,w7,w97,w1,w2,w3,w5,w6]
def c311 := leaf 7 0 [w86,w7,w97,w1,w4,w2,w3,w6]
def c312 := leaf 7 0 [w89,w7,w97,w1,w4,w2,w3,w6]
def c262 := node 7 1 [w97,w1,w4,w2,w3,w5,w6,w7] [c263,c264,c265,c266,c267,c268,c269,c270,c271,c272,c273,c274,c275,c276,c277,c278,c279,c280,c281,c282,c283,c284,c285,c286,c287,c288,c289,c290,c291,c292,c293,c294,c295,c296,c297,c298,c299,c300,c301,c302,c303,c304,c305,c306,c307,c308,c309,c310,c311,c312]
def c313 := leaf 8 1 [w98,w1,w4,w2,w3,w5,w6,w7]
def c314 := leaf 8 1 [w99,w1,w4,w2,w3,w5,w6,w7]
def c315 := leaf 8 1 [w100,w1,w5,w2,w3,w4,w6,w7]
def c317 := leaf 7 1 [w102,w101,w2,w3,w4,w6,w7]
def c318 := leaf 7 1 [w102,w5,w2,w3,w4,w6,w7]
def c319 := leaf 7 0 [w102,w101,w5,w2,w3,w4,w6,w7]
def c320 := leaf 7 0 [w11,w101,w5,w2,w3,w4,w6,w7]
def c321 := leaf 7 0 [w151,w101,w2,w5,w3,w4,w6,w7]
def c322 := leaf 7 0 [w152,w101,w2,w5,w3,w4,w6,w7]
def c323 := leaf 7 0 [w153,w101,w2,w5,w3,w4,w6,w7]
def c324 := leaf 7 0 [w154,w101,w2,w5,w3,w4,w6,w7]
def c325 := leaf 7 1 [w155,w3,w5,w2,w4,w6,w7]
def c326 := leaf 7 0 [w155,w101,w3,w5,w2,w4,w6,w7]
def c327 := leaf 7 0 [w156,w101,w3,w5,w2,w4,w6,w7]
def c328 := leaf 7 0 [w157,w101,w3,w5,w2,w4,w6,w7]
def c329 := leaf 7 1 [w122,w3,w5,w2,w4,w6,w7]
def c330 := leaf 7 0 [w122,w101,w3,w5,w2,w4,w6,w7]
def c331 := leaf 7 0 [w158,w101,w4,w5,w2,w3,w6,w7]
def c332 := leaf 7 0 [w140,w101,w4,w5,w2,w3,w6,w7]
def c333 := leaf 7 0 [w159,w101,w4,w5,w2,w3,w6,w7]
def c334 := leaf 7 0 [w160,w101,w4,w5,w2,w3,w6,w7]
def c335 := leaf 7 0 [w161,w101,w6,w5,w2,w3,w4,w7]
def c336 := leaf 7 0 [w162,w101,w6,w5,w2,w3,w4,w7]
def c337 := leaf 7 0 [w163,w101,w6,w5,w2,w3,w4,w7]
def c338 := leaf 7 0 [w164,w101,w6,w5,w2,w3,w4,w7]
def c339 := leaf 7 1 [w165,w7,w5,w2,w3,w4,w6]
def c340 := leaf 7 0 [w165,w101,w7,w5,w2,w3,w4,w6]
def c341 := leaf 7 0 [w166,w101,w7,w5,w2,w3,w4,w6]
def c342 := leaf 7 0 [w167,w101,w7,w5,w2,w3,w4,w6]
def c343 := leaf 7 1 [w168,w7,w5,w2,w3,w4,w6]
def c344 := leaf 7 0 [w168,w101,w7,w5,w2,w3,w4,w6]
def c345 := leaf 7 0 [w58,w5,w2,w101,w3,w4,w6,w7]
def c346 := leaf 7 0 [w59,w5,w2,w101,w3,w4,w6,w7]
def c347 := leaf 7 0 [w61,w5,w2,w101,w3,w4,w6,w7]
def c348 := leaf 7 0 [w60,w5,w2,w101,w3,w4,w6,w7]
def c349 := leaf 7 0 [w42,w5,w3,w101,w2,w4,w6,w7]
def c350 := leaf 7 1 [w43,w3,w101,w2,w4,w6,w7]
def c351 := leaf 7 0 [w43,w5,w3,w101,w2,w4,w6,w7]
def c352 := leaf 7 1 [w45,w3,w101,w2,w4,w6,w7]
def c353 := leaf 7 0 [w45,w5,w3,w101,w2,w4,w6,w7]
def c354 := leaf 7 0 [w44,w5,w3,w101,w2,w4,w6,w7]
def c355 := leaf 7 0 [w70,w5,w4,w101,w2,w3,w6,w7]
def c356 := leaf 7 0 [w71,w5,w4,w101,w2,w3,w6,w7]
def c357 := leaf 7 0 [w73,w5,w4,w101,w2,w3,w6,w7]
def c358 := leaf 7 0 [w72,w5,w4,w101,w2,w3,w6,w7]
def c359 := leaf 7 0 [w82,w5,w6,w101,w2,w3,w4,w7]
def c360 := leaf 7 0 [w83,w5,w6,w101,w2,w3,w4,w7]
def c361 := leaf 7 0 [w84,w5,w6,w101,w2,w3,w4,w7]
def c362 := leaf 7 0 [w85,w5,w6,w101,w2,w3,w4,w7]
def c363 := leaf 7 1 [w86,w7,w101,w2,w3,w4,w6]
def c364 := leaf 7 0 [w86,w5,w7,w101,w2,w3,w4,w6]
def c365 := leaf 7 0 [w87,w5,w7,w101,w2,w3,w4,w6]
def c366 := leaf 7 0 [w88,w5,w7,w101,w2,w3,w4,w6]
def c367 := leaf 7 1 [w89,w7,w101,w2,w3,w4,w6]
def c368 := leaf 7 0 [w89,w5,w7,w101,w2,w3,w4,w6]
def c369 := leaf 7 0 [w34,w2,w3,w101,w5,w4,w6,w7]
def c370 := leaf 7 0 [w35,w2,w3,w101,w5,w4,w6,w7]
def c371 := leaf 7 0 [w37,w2,w3,w101,w5,w4,w6,w7]
def c372 := leaf 7 0 [w36,w2,w3,w101,w5,w4,w6,w7]
def c373 := leaf 7 0 [w54,w2,w4,w101,w5,w3,w6,w7]
def c374 := leaf 7 0 [w55,w2,w4,w101,w5,w3,w6,w7]
def c375 := leaf 7 0 [w56,w2,w4,w101,w5,w3,w6,w7]
def c376 := leaf 7 0 [w57,w2,w4,w101,w5,w3,w6,w7]
def c377 := leaf 7 0 [w62,w2,w6,w101,w5,w3,w4,w7]
def c378 := leaf 7 0 [w63,w2,w6,w101,w5,w3,w4,w7]
def c379 := leaf 7 0 [w64,w2,w6,w101,w5,w3,w4,w7]
def c380 := leaf 7 0 [w65,w2,w6,w101,w5,w3,w4,w7]
def c381 := leaf 7 0 [w66,w2,w7,w101,w5,w3,w4,w6]
def c382 := leaf 7 0 [w67,w2,w7,w101,w5,w3,w4,w6]
def c383 := leaf 7 0 [w68,w2,w7,w101,w5,w3,w4,w6]
def c384 := leaf 7 0 [w69,w2,w7,w101,w5,w3,w4,w6]
def c385 := leaf 7 0 [w38,w3,w4,w101,w5,w2,w6,w7]
def c386 := leaf 7 0 [w39,w3,w4,w101,w5,w2,w6,w7]
def c387 := leaf 7 0 [w40,w3,w4,w101,w5,w2,w6,w7]
def c388 := leaf 7 0 [w41,w3,w4,w101,w5,w2,w6,w7]
def c389 := leaf 7 0 [w46,w3,w6,w101,w5,w2,w4,w7]
def c390 := leaf 7 0 [w47,w3,w6,w101,w5,w2,w4,w7]
def c391 := leaf 7 0 [w48,w3,w6,w101,w5,w2,w4,w7]
def c392 := leaf 7 0 [w49,w3,w6,w101,w5,w2,w4,w7]
def c393 := leaf 7 0 [w50,w3,w7,w101,w5,w2,w4,w6]
def c394 := leaf 7 0 [w51,w3,w7,w101,w5,w2,w4,w6]
def c395 := leaf 7 0 [w52,w3,w7,w101,w5,w2,w4,w6]
def c396 := leaf 7 0 [w53,w3,w7,w101,w5,w2,w4,w6]
def c397 := leaf 7 0 [w74,w4,w6,w101,w5,w2,w3,w7]
def c398 := leaf 7 0 [w75,w4,w6,w101,w5,w2,w3,w7]
def c399 := leaf 7 0 [w76,w4,w6,w101,w5,w2,w3,w7]
def c400 := leaf 7 0 [w77,w4,w6,w101,w5,w2,w3,w7]
def c401 := leaf 7 0 [w78,w4,w7,w101,w5,w2,w3,w6]
def c402 := leaf 7 0 [w79,w4,w7,w101,w5,w2,w3,w6]
def c403 := leaf 7 0 [w80,w4,w7,w101,w5,w2,w3,w6]
def c404 := leaf 7 0 [w81,w4,w7,w101,w5,w2,w3,w6]
def c405 := leaf 7 0 [w90,w6,w7,w101,w5,w2,w3,w4]
def c406 := leaf 7 0 [w91,w6,w7,w101,w5,w2,w3,w4]
def c407 := leaf 7 0 [w92,w6,w7,w101,w5,w2,w3,w4]
def c408 := leaf 7 0 [w93,w6,w7,w101,w5,w2,w3,w4]
def c316 := node 7 2 [w101,w5,w2,w3,w4,w6,w7] [c317,c318,c319,c320,c321,c322,c323,c324,c325,c326,c327,c328,c329,c330,c331,c332,c333,c334,c335,c336,c337,c338,c339,c340,c341,c342,c343,c344,c345,c346,c347,c348,c349,c350,c351,c352,c353,c354,c355,c356,c357,c358,c359,c360,c361,c362,c363,c364,c365,c366,c367,c368,c369,c370,c371,c372,c373,c374,c375,c376,c377,c378,c379,c380,c381,c382,c383,c384,c385,c386,c387,c388,c389,c390,c391,c392,c393,c394,c395,c396,c397,c398,c399,c400,c401,c402,c403,c404,c405,c406,c407,c408]
def c409 := leaf 8 1 [w101,w1,w5,w2,w3,w4,w6,w7]
def c411 := leaf 7 0 [w11,w102,w5,w2,w3,w4,w6,w7]
def c412 := leaf 7 1 [w101,w102,w2,w3,w4,w6,w7]
def c413 := leaf 7 1 [w101,w5,w2,w3,w4,w6,w7]
def c414 := leaf 7 0 [w101,w102,w5,w2,w3,w4,w6,w7]
def c415 := leaf 7 0 [w169,w102,w2,w5,w3,w4,w6,w7]
def c416 := leaf 7 0 [w170,w102,w2,w5,w3,w4,w6,w7]
def c417 := leaf 7 0 [w171,w102,w2,w5,w3,w4,w6,w7]
def c418 := leaf 7 0 [w172,w102,w2,w5,w3,w4,w6,w7]
def c419 := leaf 7 1 [w24,w3,w5,w2,w4,w6,w7]
def c420 := leaf 7 0 [w24,w102,w3,w5,w2,w4,w6,w7]
def c421 := leaf 7 0 [w173,w102,w3,w5,w2,w4,w6,w7]
def c422 := leaf 7 0 [w174,w102,w3,w5,w2,w4,w6,w7]
def c423 := leaf 7 1 [w175,w3,w5,w2,w4,w6,w7]
def c424 := leaf 7 0 [w175,w102,w3,w5,w2,w4,w6,w7]
def c425 := leaf 7 0 [w176,w102,w4,w5,w2,w3,w6,w7]
def c426 := leaf 7 0 [w177,w102,w4,w5,w2,w3,w6,w7]
def c427 := leaf 7 0 [w178,w102,w4,w5,w2,w3,w6,w7]
def c428 := leaf 7 0 [w179,w102,w4,w5,w2,w3,w6,w7]
def c429 := leaf 7 0 [w180,w102,w6,w5,w2,w3,w4,w7]
def c430 := leaf 7 0 [w181,w102,w6,w5,w2,w3,w4,w7]
def c431 := leaf 7 0 [w182,w102,w6,w5,w2,w3,w4,w7]
def c432 := leaf 7 0 [w183,w102,w6,w5,w2,w3,w4,w7]
def c433 := leaf 7 1 [w184,w7,w5,w2,w3,w4,w6]
def c434 := leaf 7 0 [w184,w102,w7,w5,w2,w3,w4,w6]
def c435 := leaf 7 0 [w185,w102,w7,w5,w2,w3,w4,w6]
def c436 := leaf 7 0 [w186,w102,w7,w5,w2,w3,w4,w6]
def c437 := leaf 7 1 [w187,w7,w5,w2,w3,w4,w6]
def c438 := leaf 7 0 [w187,w102,w7,w5,w2,w3,w4,w6]
def c439 := leaf 7 0 [w58,w5,w2,w102,w3,w4,w6,w7]
def c440 := leaf 7 0 [w59,w5,w2,w102,w3,w4,w6,w7]
def c441 := leaf 7 0 [w61,w5,w2,w102,w3,w4,w6,w7]
def c442 := leaf 7 0 [w60,w5,w2,w102,w3,w4,w6,w7]
def c443 := leaf 7 0 [w42,w5,w3,w102,w2,w4,w6,w7]
def c444 := leaf 7 0 [w43,w5,w3,w102,w2,w4,w6,w7]
def c445 := leaf 7 0 [w45,w5,w3,w102,w2,w4,w6,w7]
def c446 := leaf 7 0 [w44,w5,w3,w102,w2,w4,w6,w7]
def c447 := leaf 7 0 [w70,w5,w4,w102,w2,w3,w6,w7]
def c448 := leaf 7 0 [w71,w5,w4,w102,w2,w3,w6,w7]
def c449 := leaf 7 0 [w73,w5,w4,w102,w2,w3,w6,w7]
def c450 := leaf 7 0 [w72,w5,w4,w102,w2,w3,w6,w7]
def c451 := leaf 7 0 [w82,w5,w6,w102,w2,w3,w4,w7]
def c452 := leaf 7 0 [w83,w5,w6,w102,w2,w3,w4,w7]
def c453 := leaf 7 0 [w84,w5,w6,w102,w2,w3,w4,w7]
def c454 := leaf 7 0 [w85,w5,w6,w102,w2,w3,w4,w7]
def c455 := leaf 7 1 [w86,w7,w102,w2,w3,w4,w6]
def c456 := leaf 7 0 [w86,w5,w7,w102,w2,w3,w4,w6]
def c457 := leaf 7 0 [w87,w5,w7,w102,w2,w3,w4,w6]
def c458 := leaf 7 0 [w88,w5,w7,w102,w2,w3,w4,w6]
def c459 := leaf 7 1 [w89,w7,w102,w2,w3,w4,w6]
def c460 := leaf 7 0 [w89,w5,w7,w102,w2,w3,w4,w6]
def c461 := leaf 7 0 [w34,w2,w3,w102,w5,w4,w6,w7]
def c462 := leaf 7 0 [w35,w2,w3,w102,w5,w4,w6,w7]
def c463 := leaf 7 0 [w37,w2,w3,w102,w5,w4,w6,w7]
def c464 := leaf 7 0 [w36,w2,w3,w102,w5,w4,w6,w7]
def c465 := leaf 7 0 [w54,w2,w4,w102,w5,w3,w6,w7]
def c466 := leaf 7 0 [w55,w2,w4,w102,w5,w3,w6,w7]
def c467 := leaf 7 0 [w56,w2,w4,w102,w5,w3,w6,w7]
def c468 := leaf 7 0 [w57,w2,w4,w102,w5,w3,w6,w7]
def c469 := leaf 7 0 [w62,w2,w6,w102,w5,w3,w4,w7]
def c470 := leaf 7 0 [w63,w2,w6,w102,w5,w3,w4,w7]
def c471 := leaf 7 0 [w64,w2,w6,w102,w5,w3,w4,w7]
def c472 := leaf 7 0 [w65,w2,w6,w102,w5,w3,w4,w7]
def c473 := leaf 7 0 [w66,w2,w7,w102,w5,w3,w4,w6]
def c474 := leaf 7 0 [w67,w2,w7,w102,w5,w3,w4,w6]
def c475 := leaf 7 0 [w68,w2,w7,w102,w5,w3,w4,w6]
def c476 := leaf 7 0 [w69,w2,w7,w102,w5,w3,w4,w6]
def c477 := leaf 7 0 [w38,w3,w4,w102,w5,w2,w6,w7]
def c478 := leaf 7 0 [w39,w3,w4,w102,w5,w2,w6,w7]
def c479 := leaf 7 0 [w40,w3,w4,w102,w5,w2,w6,w7]
def c480 := leaf 7 0 [w41,w3,w4,w102,w5,w2,w6,w7]
def c481 := leaf 7 0 [w46,w3,w6,w102,w5,w2,w4,w7]
def c482 := leaf 7 0 [w47,w3,w6,w102,w5,w2,w4,w7]
def c483 := leaf 7 0 [w48,w3,w6,w102,w5,w2,w4,w7]
def c484 := leaf 7 0 [w49,w3,w6,w102,w5,w2,w4,w7]
def c485 := leaf 7 0 [w50,w3,w7,w102,w5,w2,w4,w6]
def c486 := leaf 7 0 [w51,w3,w7,w102,w5,w2,w4,w6]
def c487 := leaf 7 0 [w52,w3,w7,w102,w5,w2,w4,w6]
def c488 := leaf 7 0 [w53,w3,w7,w102,w5,w2,w4,w6]
def c489 := leaf 7 0 [w74,w4,w6,w102,w5,w2,w3,w7]
def c490 := leaf 7 0 [w75,w4,w6,w102,w5,w2,w3,w7]
def c491 := leaf 7 0 [w76,w4,w6,w102,w5,w2,w3,w7]
def c492 := leaf 7 0 [w77,w4,w6,w102,w5,w2,w3,w7]
def c493 := leaf 7 0 [w78,w4,w7,w102,w5,w2,w3,w6]
def c494 := leaf 7 0 [w79,w4,w7,w102,w5,w2,w3,w6]
def c495 := leaf 7 0 [w80,w4,w7,w102,w5,w2,w3,w6]
def c496 := leaf 7 0 [w81,w4,w7,w102,w5,w2,w3,w6]
def c497 := leaf 7 0 [w90,w6,w7,w102,w5,w2,w3,w4]
def c498 := leaf 7 0 [w91,w6,w7,w102,w5,w2,w3,w4]
def c499 := leaf 7 0 [w92,w6,w7,w102,w5,w2,w3,w4]
def c500 := leaf 7 0 [w93,w6,w7,w102,w5,w2,w3,w4]
def c410 := node 7 2 [w102,w5,w2,w3,w4,w6,w7] [c411,c412,c413,c414,c415,c416,c417,c418,c419,c420,c421,c422,c423,c424,c425,c426,c427,c428,c429,c430,c431,c432,c433,c434,c435,c436,c437,c438,c439,c440,c441,c442,c443,c444,c445,c446,c447,c448,c449,c450,c451,c452,c453,c454,c455,c456,c457,c458,c459,c460,c461,c462,c463,c464,c465,c466,c467,c468,c469,c470,c471,c472,c473,c474,c475,c476,c477,c478,c479,c480,c481,c482,c483,c484,c485,c486,c487,c488,c489,c490,c491,c492,c493,c494,c495,c496,c497,c498,c499,c500]
def c501 := leaf 8 1 [w102,w1,w5,w2,w3,w4,w6,w7]
def c502 := leaf 8 1 [w103,w1,w5,w2,w3,w4,w6,w7]
def c503 := leaf 8 1 [w104,w1,w6,w2,w3,w4,w5,w7]
def c504 := leaf 8 1 [w105,w1,w6,w2,w3,w4,w5,w7]
def c506 := leaf 7 0 [w11,w1,w6,w2,w3,w4,w5,w7]
def c507 := leaf 7 0 [w104,w106,w6,w2,w3,w4,w5,w7]
def c508 := leaf 7 0 [w104,w1,w6,w2,w3,w4,w5,w7]
def c509 := leaf 7 0 [w11,w6,w1,w2,w3,w4,w5,w7]
def c510 := leaf 7 0 [w105,w106,w1,w2,w3,w4,w5,w7]
def c511 := leaf 7 0 [w105,w6,w1,w2,w3,w4,w5,w7]
def c512 := leaf 7 0 [w188,w2,w1,w6,w3,w4,w5,w7]
def c513 := leaf 7 1 [w189,w1,w6,w3,w4,w5,w7]
def c514 := leaf 7 0 [w189,w106,w1,w6,w3,w4,w5,w7]
def c515 := leaf 7 0 [w189,w2,w1,w6,w3,w4,w5,w7]
def c516 := leaf 7 0 [w190,w2,w1,w6,w3,w4,w5,w7]
def c517 := leaf 7 1 [w191,w1,w6,w3,w4,w5,w7]
def c518 := leaf 7 0 [w191,w106,w1,w6,w3,w4,w5,w7]
def c519 := leaf 7 0 [w191,w2,w1,w6,w3,w4,w5,w7]
def c520 := leaf 7 0 [w28,w3,w1,w6,w2,w4,w5,w7]
def c521 := leaf 7 0 [w192,w3,w1,w6,w2,w4,w5,w7]
def c522 := leaf 7 0 [w193,w3,w1,w6,w2,w4,w5,w7]
def c523 := leaf 7 0 [w194,w3,w1,w6,w2,w4,w5,w7]
def c524 := leaf 7 0 [w195,w4,w1,w6,w2,w3,w5,w7]
def c525 := leaf 7 1 [w196,w1,w6,w2,w3,w5,w7]
def c526 := leaf 7 0 [w196,w106,w1,w6,w2,w3,w5,w7]
def c527 := leaf 7 0 [w196,w4,w1,w6,w2,w3,w5,w7]
def c528 := leaf 7 0 [w197,w4,w1,w6,w2,w3,w5,w7]
def c529 := leaf 7 1 [w198,w1,w6,w2,w3,w5,w7]
def c530 := leaf 7 0 [w198,w106,w1,w6,w2,w3,w5,w7]
def c531 := leaf 7 0 [w198,w4,w1,w6,w2,w3,w5,w7]
def c532 := leaf 7 0 [w199,w5,w1,w6,w2,w3,w4,w7]
def c533 := leaf 7 0 [w200,w5,w1,w6,w2,w3,w4,w7]
def c534 := leaf 7 0 [w182,w5,w1,w6,w2,w3,w4,w7]
def c535 := leaf 7 0 [w201,w5,w1,w6,w2,w3,w4,w7]
def c536 := leaf 7 0 [w202,w7,w1,w6,w2,w3,w4,w5]
def c537 := leaf 7 0 [w203,w7,w1,w6,w2,w3,w4,w5]
def c538 := leaf 7 0 [w204,w7,w1,w6,w2,w3,w4,w5]
def c539 := leaf 7 0 [w205,w7,w1,w6,w2,w3,w4,w5]
def c540 := leaf 7 0 [w104,w6,w106,w2,w3,w4,w5,w7]
def c541 := leaf 7 0 [w105,w1,w106,w2,w3,w4,w5,w7]
def c542 := leaf 7 0 [w107,w1,w106,w2,w3,w4,w5,w7]
def c543 := leaf 7 0 [w107,w6,w106,w2,w3,w4,w5,w7]
def c544 := leaf 7 0 [w8,w2,w106,w6,w3,w4,w5,w7]
def c545 := leaf 7 0 [w9,w2,w106,w6,w3,w4,w5,w7]
def c546 := leaf 7 0 [w12,w3,w106,w6,w2,w4,w5,w7]
def c547 := leaf 7 0 [w13,w3,w106,w6,w2,w4,w5,w7]
def c548 := leaf 7 0 [w97,w4,w106,w6,w2,w3,w5,w7]
def c549 := leaf 7 0 [w98,w4,w106,w6,w2,w3,w5,w7]
def c550 := leaf 7 0 [w101,w5,w106,w6,w2,w3,w4,w7]
def c551 := leaf 7 0 [w102,w5,w106,w6,w2,w3,w4,w7]
def c552 := leaf 7 0 [w108,w7,w106,w6,w2,w3,w4,w5]
def c553 := leaf 7 0 [w111,w7,w106,w6,w2,w3,w4,w5]
def c554 := leaf 7 0 [w86,w7,w106,w1,w6,w2,w3,w4]
def c555 := leaf 7 0 [w89,w7,w106,w1,w6,w2,w3,w4]
def c505 := node 7 1 [w106,w1,w6,w2,w3,w4,w5,w7] [c506,c507,c508,c509,c510,c511,c512,c513,c514,c515,c516,c517,c518,c519,c520,c521,c522,c523,c524,c525,c526,c527,c528,c529,c530,c531,c532,c533,c534,c535,c536,c537,c538,c539,c540,c541,c542,c543,c544,c545,c546,c547,c548,c549,c550,c551,c552,c553,c554,c555]
def c556 := leaf 8 1 [w107,w1,w6,w2,w3,w4,w5,w7]
def c558 := leaf 7 0 [w11,w108,w7,w2,w3,w4,w5,w6]
def c559 := leaf 7 1 [w111,w108,w2,w3,w4,w5,w6]
def c560 := leaf 7 1 [w111,w7,w2,w3,w4,w5,w6]
def c561 := leaf 7 0 [w111,w108,w7,w2,w3,w4,w5,w6]
def c562 := leaf 7 0 [w206,w108,w2,w7,w3,w4,w5,w6]
def c563 := leaf 7 0 [w207,w108,w2,w7,w3,w4,w5,w6]
def c564 := leaf 7 0 [w208,w108,w2,w7,w3,w4,w5,w6]
def c565 := leaf 7 0 [w209,w108,w2,w7,w3,w4,w5,w6]
def c566 := leaf 7 1 [w30,w3,w7,w2,w4,w5,w6]
def c567 := leaf 7 0 [w30,w108,w3,w7,w2,w4,w5,w6]
def c568 := leaf 7 0 [w210,w108,w3,w7,w2,w4,w5,w6]
def c569 := leaf 7 0 [w211,w108,w3,w7,w2,w4,w5,w6]
def c570 := leaf 7 1 [w212,w3,w7,w2,w4,w5,w6]
def c571 := leaf 7 0 [w212,w108,w3,w7,w2,w4,w5,w6]
def c572 := leaf 7 0 [w213,w108,w4,w7,w2,w3,w5,w6]
def c573 := leaf 7 1 [w214,w108,w7,w2,w3,w5,w6]
def c574 := leaf 7 0 [w214,w108,w4,w7,w2,w3,w5,w6]
def c575 := leaf 7 0 [w215,w108,w4,w7,w2,w3,w5,w6]
def c576 := leaf 7 1 [w216,w108,w7,w2,w3,w5,w6]
def c577 := leaf 7 0 [w216,w108,w4,w7,w2,w3,w5,w6]
def c578 := leaf 7 0 [w217,w108,w5,w7,w2,w3,w4,w6]
def c579 := leaf 7 1 [w218,w5,w7,w2,w3,w4,w6]
def c580 := leaf 7 0 [w218,w108,w5,w7,w2,w3,w4,w6]
def c581 := leaf 7 1 [w184,w5,w7,w2,w3,w4,w6]
def c582 := leaf 7 0 [w184,w108,w5,w7,w2,w3,w4,w6]
def c583 := leaf 7 0 [w219,w108,w5,w7,w2,w3,w4,w6]
def c584 := leaf 7 0 [w220,w108,w6,w7,w2,w3,w4,w5]
def c585 := leaf 7 0 [w221,w108,w6,w7,w2,w3,w4,w5]
def c586 := leaf 7 0 [w202,w108,w6,w7,w2,w3,w4,w5]
def c587 := leaf 7 0 [w222,w108,w6,w7,w2,w3,w4,w5]
def c588 := leaf 7 0 [w66,w7,w2,w108,w3,w4,w5,w6]
def c589 := leaf 7 0 [w67,w7,w2,w108,w3,w4,w5,w6]
def c590 := leaf 7 0 [w69,w7,w2,w108,w3,w4,w5,w6]
def c591 := leaf 7 0 [w68,w7,w2,w108,w3,w4,w5,w6]
def c592 := leaf 7 0 [w50,w7,w3,w108,w2,w4,w5,w6]
def c593 := leaf 7 0 [w51,w7,w3,w108,w2,w4,w5,w6]
def c594 := leaf 7 0 [w53,w7,w3,w108,w2,w4,w5,w6]
def c595 := leaf 7 0 [w52,w7,w3,w108,w2,w4,w5,w6]
def c596 := leaf 7 0 [w78,w7,w4,w108,w2,w3,w5,w6]
def c597 := leaf 7 0 [w79,w7,w4,w108,w2,w3,w5,w6]
def c598 := leaf 7 0 [w81,w7,w4,w108,w2,w3,w5,w6]
def c599 := leaf 7 0 [w80,w7,w4,w108,w2,w3,w5,w6]
def c600 := leaf 7 1 [w86,w7,w108,w2,w3,w4,w6]
def c601 := leaf 7 0 [w86,w7,w5,w108,w2,w3,w4,w6]
def c602 := leaf 7 0 [w87,w7,w5,w108,w2,w3,w4,w6]
def c603 := leaf 7 1 [w89,w7,w108,w2,w3,w4,w6]
def c604 := leaf 7 0 [w89,w7,w5,w108,w2,w3,w4,w6]
def c605 := leaf 7 0 [w88,w7,w5,w108,w2,w3,w4,w6]
def c606 := leaf 7 0 [w90,w7,w6,w108,w2,w3,w4,w5]
def c607 := leaf 7 0 [w91,w7,w6,w108,w2,w3,w4,w5]
def c608 := leaf 7 0 [w93,w7,w6,w108,w2,w3,w4,w5]
def c609 := leaf 7 0 [w92,w7,w6,w108,w2,w3,w4,w5]
def c610 := leaf 7 0 [w34,w2,w3,w108,w7,w4,w5,w6]
def c611 := leaf 7 0 [w35,w2,w3,w108,w7,w4,w5,w6]
def c612 := leaf 7 0 [w37,w2,w3,w108,w7,w4,w5,w6]
def c613 := leaf 7 0 [w36,w2,w3,w108,w7,w4,w5,w6]
def c614 := leaf 7 0 [w54,w2,w4,w108,w7,w3,w5,w6]
def c615 := leaf 7 0 [w55,w2,w4,w108,w7,w3,w5,w6]
def c616 := leaf 7 0 [w56,w2,w4,w108,w7,w3,w5,w6]
def c617 := leaf 7 0 [w57,w2,w4,w108,w7,w3,w5,w6]
def c618 := leaf 7 0 [w58,w2,w5,w108,w7,w3,w4,w6]
def c619 := leaf 7 0 [w59,w2,w5,w108,w7,w3,w4,w6]
def c620 := leaf 7 0 [w60,w2,w5,w108,w7,w3,w4,w6]
def c621 := leaf 7 0 [w61,w2,w5,w108,w7,w3,w4,w6]
def c622 := leaf 7 0 [w62,w2,w6,w108,w7,w3,w4,w5]
def c623 := leaf 7 0 [w63,w2,w6,w108,w7,w3,w4,w5]
def c624 := leaf 7 0 [w64,w2,w6,w108,w7,w3,w4,w5]
def c625 := leaf 7 0 [w65,w2,w6,w108,w7,w3,w4,w5]
def c626 := leaf 7 0 [w38,w3,w4,w108,w7,w2,w5,w6]
def c627 := leaf 7 0 [w39,w3,w4,w108,w7,w2,w5,w6]
def c628 := leaf 7 0 [w40,w3,w4,w108,w7,w2,w5,w6]
def c629 := leaf 7 0 [w41,w3,w4,w108,w7,w2,w5,w6]
def c630 := leaf 7 0 [w42,w3,w5,w108,w7,w2,w4,w6]
def c631 := leaf 7 0 [w43,w3,w5,w108,w7,w2,w4,w6]
def c632 := leaf 7 0 [w44,w3,w5,w108,w7,w2,w4,w6]
def c633 := leaf 7 0 [w45,w3,w5,w108,w7,w2,w4,w6]
def c634 := leaf 7 0 [w46,w3,w6,w108,w7,w2,w4,w5]
def c635 := leaf 7 0 [w47,w3,w6,w108,w7,w2,w4,w5]
def c636 := leaf 7 0 [w48,w3,w6,w108,w7,w2,w4,w5]
def c637 := leaf 7 0 [w49,w3,w6,w108,w7,w2,w4,w5]
def c638 := leaf 7 0 [w70,w4,w5,w108,w7,w2,w3,w6]
def c639 := leaf 7 0 [w71,w4,w5,w108,w7,w2,w3,w6]
def c640 := leaf 7 0 [w72,w4,w5,w108,w7,w2,w3,w6]
def c641 := leaf 7 0 [w73,w4,w5,w108,w7,w2,w3,w6]
def c642 := leaf 7 0 [w74,w4,w6,w108,w7,w2,w3,w5]
def c643 := leaf 7 0 [w75,w4,w6,w108,w7,w2,w3,w5]
def c644 := leaf 7 0 [w76,w4,w6,w108,w7,w2,w3,w5]
def c645 := leaf 7 0 [w77,w4,w6,w108,w7,w2,w3,w5]
def c646 := leaf 7 0 [w82,w5,w6,w108,w7,w2,w3,w4]
def c647 := leaf 7 0 [w83,w5,w6,w108,w7,w2,w3,w4]
def c648 := leaf 7 0 [w84,w5,w6,w108,w7,w2,w3,w4]
def c649 := leaf 7 0 [w85,w5,w6,w108,w7,w2,w3,w4]
def c557 := node 7 2 [w108,w7,w2,w3,w4,w5,w6] [c558,c559,c560,c561,c562,c563,c564,c565,c566,c567,c568,c569,c570,c571,c572,c573,c574,c575,c576,c577,c578,c579,c580,c581,c582,c583,c584,c585,c586,c587,c588,c589,c590,c591,c592,c593,c594,c595,c596,c597,c598,c599,c600,c601,c602,c603,c604,c605,c606,c607,c608,c609,c610,c611,c612,c613,c614,c615,c616,c617,c618,c619,c620,c621,c622,c623,c624,c625,c626,c627,c628,c629,c630,c631,c632,c633,c634,c635,c636,c637,c638,c639,c640,c641,c642,c643,c644,c645,c646,c647,c648,c649]
def c651 := leaf 7 0 [w11,w1,w7,w2,w3,w4,w5,w6]
def c652 := leaf 7 0 [w110,w108,w7,w2,w3,w4,w5,w6]
def c653 := leaf 7 0 [w110,w1,w7,w2,w3,w4,w5,w6]
def c654 := leaf 7 0 [w11,w7,w1,w2,w3,w4,w5,w6]
def c655 := leaf 7 0 [w111,w108,w1,w2,w3,w4,w5,w6]
def c656 := leaf 7 0 [w111,w7,w1,w2,w3,w4,w5,w6]
def c657 := leaf 7 0 [w206,w2,w1,w7,w3,w4,w5,w6]
def c658 := leaf 7 0 [w207,w2,w1,w7,w3,w4,w5,w6]
def c659 := leaf 7 0 [w208,w2,w1,w7,w3,w4,w5,w6]
def c660 := leaf 7 0 [w209,w2,w1,w7,w3,w4,w5,w6]
def c661 := leaf 7 0 [w30,w3,w1,w7,w2,w4,w5,w6]
def c662 := leaf 7 0 [w210,w3,w1,w7,w2,w4,w5,w6]
def c663 := leaf 7 0 [w211,w3,w1,w7,w2,w4,w5,w6]
def c664 := leaf 7 0 [w212,w3,w1,w7,w2,w4,w5,w6]
def c665 := leaf 7 0 [w213,w4,w1,w7,w2,w3,w5,w6]
def c666 := leaf 7 1 [w214,w1,w7,w2,w3,w5,w6]
def c667 := leaf 7 0 [w214,w108,w1,w7,w2,w3,w5,w6]
def c668 := leaf 7 0 [w214,w4,w1,w7,w2,w3,w5,w6]
def c669 := leaf 7 0 [w215,w4,w1,w7,w2,w3,w5,w6]
def c670 := leaf 7 1 [w216,w1,w7,w2,w3,w5,w6]
def c671 := leaf 7 0 [w216,w108,w1,w7,w2,w3,w5,w6]
def c672 := leaf 7 0 [w216,w4,w1,w7,w2,w3,w5,w6]
def c673 := leaf 7 0 [w217,w5,w1,w7,w2,w3,w4,w6]
def c674 := leaf 7 0 [w218,w5,w1,w7,w2,w3,w4,w6]
def c675 := leaf 7 0 [w184,w5,w1,w7,w2,w3,w4,w6]
def c676 := leaf 7 0 [w219,w5,w1,w7,w2,w3,w4,w6]
def c677 := leaf 7 0 [w220,w6,w1,w7,w2,w3,w4,w5]
def c678 := leaf 7 0 [w221,w6,w1,w7,w2,w3,w4,w5]
def c679 := leaf 7 0 [w202,w6,w1,w7,w2,w3,w4,w5]
def c680 := leaf 7 0 [w222,w6,w1,w7,w2,w3,w4,w5]
def c681 := leaf 7 0 [w109,w1,w108,w2,w3,w4,w5,w6]
def c682 := leaf 7 0 [w109,w7,w108,w2,w3,w4,w5,w6]
def c683 := leaf 7 0 [w110,w7,w108,w2,w3,w4,w5,w6]
def c684 := leaf 7 0 [w111,w1,w108,w2,w3,w4,w5,w6]
def c685 := leaf 7 0 [w111,w7,w108,w2,w3,w4,w5,w6]
def c686 := leaf 7 0 [w0,w2,w108,w7,w3,w4,w5,w6]
def c687 := leaf 7 0 [w8,w2,w108,w7,w3,w4,w5,w6]
def c688 := leaf 7 0 [w9,w2,w108,w7,w3,w4,w5,w6]
def c689 := leaf 7 0 [w10,w2,w108,w7,w3,w4,w5,w6]
def c690 := leaf 7 0 [w12,w3,w108,w7,w2,w4,w5,w6]
def c691 := leaf 7 0 [w95,w3,w108,w7,w2,w4,w5,w6]
def c692 := leaf 7 0 [w94,w3,w108,w7,w2,w4,w5,w6]
def c693 := leaf 7 0 [w13,w3,w108,w7,w2,w4,w5,w6]
def c694 := leaf 7 0 [w96,w4,w108,w7,w2,w3,w5,w6]
def c695 := leaf 7 0 [w97,w4,w108,w7,w2,w3,w5,w6]
def c696 := leaf 7 0 [w98,w4,w108,w7,w2,w3,w5,w6]
def c697 := leaf 7 0 [w99,w4,w108,w7,w2,w3,w5,w6]
def c698 := leaf 7 0 [w100,w5,w108,w7,w2,w3,w4,w6]
def c699 := leaf 7 0 [w101,w5,w108,w7,w2,w3,w4,w6]
def c700 := leaf 7 0 [w102,w5,w108,w7,w2,w3,w4,w6]
def c701 := leaf 7 0 [w103,w5,w108,w7,w2,w3,w4,w6]
def c702 := leaf 7 0 [w104,w6,w108,w7,w2,w3,w4,w5]
def c703 := leaf 7 0 [w105,w6,w108,w7,w2,w3,w4,w5]
def c704 := leaf 7 0 [w106,w6,w108,w7,w2,w3,w4,w5]
def c705 := leaf 7 0 [w107,w6,w108,w7,w2,w3,w4,w5]
def c706 := leaf 7 0 [w86,w7,w108,w1,w2,w3,w4,w6]
def c707 := leaf 7 0 [w89,w7,w108,w1,w2,w3,w4,w6]
def c650 := node 7 1 [w108,w1,w7,w2,w3,w4,w5,w6] [c558,c651,c652,c653,c654,c655,c656,c657,c658,c659,c660,c661,c662,c663,c664,c665,c666,c667,c668,c669,c670,c671,c672,c673,c674,c675,c676,c677,c678,c679,c680,c681,c682,c683,c559,c684,c685,c686,c687,c688,c689,c690,c691,c692,c693,c694,c695,c696,c697,c698,c699,c700,c701,c702,c703,c704,c705,c706,c707]
def c708 := leaf 8 1 [w109,w1,w7,w2,w3,w4,w5,w6]
def c709 := leaf 8 1 [w110,w1,w7,w2,w3,w4,w5,w6]
def c711 := leaf 7 0 [w11,w111,w7,w2,w3,w4,w5,w6]
def c712 := leaf 7 1 [w108,w111,w2,w3,w4,w5,w6]
def c713 := leaf 7 1 [w108,w7,w2,w3,w4,w5,w6]
def c714 := leaf 7 0 [w108,w111,w7,w2,w3,w4,w5,w6]
def c715 := leaf 7 0 [w223,w111,w2,w7,w3,w4,w5,w6]
def c716 := leaf 7 0 [w224,w111,w2,w7,w3,w4,w5,w6]
def c717 := leaf 7 0 [w225,w111,w2,w7,w3,w4,w5,w6]
def c718 := leaf 7 0 [w226,w111,w2,w7,w3,w4,w5,w6]
def c719 := leaf 7 1 [w128,w3,w7,w2,w4,w5,w6]
def c720 := leaf 7 0 [w128,w111,w3,w7,w2,w4,w5,w6]
def c721 := leaf 7 0 [w227,w111,w3,w7,w2,w4,w5,w6]
def c722 := leaf 7 0 [w228,w111,w3,w7,w2,w4,w5,w6]
def c723 := leaf 7 1 [w229,w3,w7,w2,w4,w5,w6]
def c724 := leaf 7 0 [w229,w111,w3,w7,w2,w4,w5,w6]
def c725 := leaf 7 0 [w230,w111,w4,w7,w2,w3,w5,w6]
def c726 := leaf 7 0 [w231,w111,w4,w7,w2,w3,w5,w6]
def c727 := leaf 7 0 [w150,w111,w4,w7,w2,w3,w5,w6]
def c728 := leaf 7 0 [w232,w111,w4,w7,w2,w3,w5,w6]
def c729 := leaf 7 0 [w233,w111,w5,w7,w2,w3,w4,w6]
def c730 := leaf 7 1 [w234,w5,w7,w2,w3,w4,w6]
def c731 := leaf 7 0 [w234,w111,w5,w7,w2,w3,w4,w6]
def c732 := leaf 7 1 [w168,w5,w7,w2,w3,w4,w6]
def c733 := leaf 7 0 [w168,w111,w5,w7,w2,w3,w4,w6]
def c734 := leaf 7 0 [w235,w111,w5,w7,w2,w3,w4,w6]
def c735 := leaf 7 0 [w236,w111,w6,w7,w2,w3,w4,w5]
def c736 := leaf 7 0 [w237,w111,w6,w7,w2,w3,w4,w5]
def c737 := leaf 7 0 [w238,w111,w6,w7,w2,w3,w4,w5]
def c738 := leaf 7 0 [w239,w111,w6,w7,w2,w3,w4,w5]
def c739 := leaf 7 0 [w66,w7,w2,w111,w3,w4,w5,w6]
def c740 := leaf 7 0 [w67,w7,w2,w111,w3,w4,w5,w6]
def c741 := leaf 7 0 [w69,w7,w2,w111,w3,w4,w5,w6]
def c742 := leaf 7 0 [w68,w7,w2,w111,w3,w4,w5,w6]
def c743 := leaf 7 0 [w50,w7,w3,w111,w2,w4,w5,w6]
def c744 := leaf 7 0 [w51,w7,w3,w111,w2,w4,w5,w6]
def c745 := leaf 7 0 [w53,w7,w3,w111,w2,w4,w5,w6]
def c746 := leaf 7 0 [w52,w7,w3,w111,w2,w4,w5,w6]
def c747 := leaf 7 0 [w78,w7,w4,w111,w2,w3,w5,w6]
def c748 := leaf 7 0 [w79,w7,w4,w111,w2,w3,w5,w6]
def c749 := leaf 7 0 [w81,w7,w4,w111,w2,w3,w5,w6]
def c750 := leaf 7 0 [w80,w7,w4,w111,w2,w3,w5,w6]
def c751 := leaf 7 1 [w86,w7,w111,w2,w3,w4,w6]
def c752 := leaf 7 0 [w86,w7,w5,w111,w2,w3,w4,w6]
def c753 := leaf 7 0 [w87,w7,w5,w111,w2,w3,w4,w6]
def c754 := leaf 7 1 [w89,w7,w111,w2,w3,w4,w6]
def c755 := leaf 7 0 [w89,w7,w5,w111,w2,w3,w4,w6]
def c756 := leaf 7 0 [w88,w7,w5,w111,w2,w3,w4,w6]
def c757 := leaf 7 0 [w90,w7,w6,w111,w2,w3,w4,w5]
def c758 := leaf 7 0 [w91,w7,w6,w111,w2,w3,w4,w5]
def c759 := leaf 7 0 [w93,w7,w6,w111,w2,w3,w4,w5]
def c760 := leaf 7 0 [w92,w7,w6,w111,w2,w3,w4,w5]
def c761 := leaf 7 0 [w34,w2,w3,w111,w7,w4,w5,w6]
def c762 := leaf 7 0 [w35,w2,w3,w111,w7,w4,w5,w6]
def c763 := leaf 7 0 [w37,w2,w3,w111,w7,w4,w5,w6]
def c764 := leaf 7 0 [w36,w2,w3,w111,w7,w4,w5,w6]
def c765 := leaf 7 0 [w54,w2,w4,w111,w7,w3,w5,w6]
def c766 := leaf 7 0 [w55,w2,w4,w111,w7,w3,w5,w6]
def c767 := leaf 7 0 [w56,w2,w4,w111,w7,w3,w5,w6]
def c768 := leaf 7 0 [w57,w2,w4,w111,w7,w3,w5,w6]
def c769 := leaf 7 0 [w58,w2,w5,w111,w7,w3,w4,w6]
def c770 := leaf 7 0 [w59,w2,w5,w111,w7,w3,w4,w6]
def c771 := leaf 7 0 [w60,w2,w5,w111,w7,w3,w4,w6]
def c772 := leaf 7 0 [w61,w2,w5,w111,w7,w3,w4,w6]
def c773 := leaf 7 0 [w62,w2,w6,w111,w7,w3,w4,w5]
def c774 := leaf 7 0 [w63,w2,w6,w111,w7,w3,w4,w5]
def c775 := leaf 7 0 [w64,w2,w6,w111,w7,w3,w4,w5]
def c776 := leaf 7 0 [w65,w2,w6,w111,w7,w3,w4,w5]
def c777 := leaf 7 0 [w38,w3,w4,w111,w7,w2,w5,w6]
def c778 := leaf 7 0 [w39,w3,w4,w111,w7,w2,w5,w6]
def c779 := leaf 7 0 [w40,w3,w4,w111,w7,w2,w5,w6]
def c780 := leaf 7 0 [w41,w3,w4,w111,w7,w2,w5,w6]
def c781 := leaf 7 0 [w42,w3,w5,w111,w7,w2,w4,w6]
def c782 := leaf 7 0 [w43,w3,w5,w111,w7,w2,w4,w6]
def c783 := leaf 7 0 [w44,w3,w5,w111,w7,w2,w4,w6]
def c784 := leaf 7 0 [w45,w3,w5,w111,w7,w2,w4,w6]
def c785 := leaf 7 0 [w46,w3,w6,w111,w7,w2,w4,w5]
def c786 := leaf 7 0 [w47,w3,w6,w111,w7,w2,w4,w5]
def c787 := leaf 7 0 [w48,w3,w6,w111,w7,w2,w4,w5]
def c788 := leaf 7 0 [w49,w3,w6,w111,w7,w2,w4,w5]
def c789 := leaf 7 0 [w70,w4,w5,w111,w7,w2,w3,w6]
def c790 := leaf 7 0 [w71,w4,w5,w111,w7,w2,w3,w6]
def c791 := leaf 7 0 [w72,w4,w5,w111,w7,w2,w3,w6]
def c792 := leaf 7 0 [w73,w4,w5,w111,w7,w2,w3,w6]
def c793 := leaf 7 0 [w74,w4,w6,w111,w7,w2,w3,w5]
def c794 := leaf 7 0 [w75,w4,w6,w111,w7,w2,w3,w5]
def c795 := leaf 7 0 [w76,w4,w6,w111,w7,w2,w3,w5]
def c796 := leaf 7 0 [w77,w4,w6,w111,w7,w2,w3,w5]
def c797 := leaf 7 0 [w82,w5,w6,w111,w7,w2,w3,w4]
def c798 := leaf 7 0 [w83,w5,w6,w111,w7,w2,w3,w4]
def c799 := leaf 7 0 [w84,w5,w6,w111,w7,w2,w3,w4]
def c800 := leaf 7 0 [w85,w5,w6,w111,w7,w2,w3,w4]
def c710 := node 7 2 [w111,w7,w2,w3,w4,w5,w6] [c711,c712,c713,c714,c715,c716,c717,c718,c719,c720,c721,c722,c723,c724,c725,c726,c727,c728,c729,c730,c731,c732,c733,c734,c735,c736,c737,c738,c739,c740,c741,c742,c743,c744,c745,c746,c747,c748,c749,c750,c751,c752,c753,c754,c755,c756,c757,c758,c759,c760,c761,c762,c763,c764,c765,c766,c767,c768,c769,c770,c771,c772,c773,c774,c775,c776,c777,c778,c779,c780,c781,c782,c783,c784,c785,c786,c787,c788,c789,c790,c791,c792,c793,c794,c795,c796,c797,c798,c799,c800]
def c801 := leaf 8 1 [w111,w1,w7,w2,w3,w4,w5,w6]
def c802 := leaf 8 1 [w34,w2,w3,w1,w4,w5,w6,w7]
def c804 := leaf 7 0 [w36,w35,w3,w1,w4,w5,w6,w7]
def c805 := leaf 7 0 [w36,w2,w3,w1,w4,w5,w6,w7]
def c806 := leaf 7 0 [w11,w2,w3,w1,w4,w5,w6,w7]
def c807 := leaf 7 0 [w37,w35,w2,w1,w4,w5,w6,w7]
def c808 := leaf 7 0 [w37,w3,w2,w1,w4,w5,w6,w7]
def c809 := leaf 7 0 [w11,w3,w2,w1,w4,w5,w6,w7]
def c810 := leaf 7 1 [w240,w2,w3,w4,w5,w6,w7]
def c811 := leaf 7 0 [w240,w35,w2,w3,w4,w5,w6,w7]
def c812 := leaf 7 0 [w240,w1,w2,w3,w4,w5,w6,w7]
def c813 := leaf 7 0 [w241,w1,w2,w3,w4,w5,w6,w7]
def c814 := leaf 7 1 [w242,w2,w3,w4,w5,w6,w7]
def c815 := leaf 7 0 [w242,w35,w2,w3,w4,w5,w6,w7]
def c816 := leaf 7 0 [w242,w1,w2,w3,w4,w5,w6,w7]
def c817 := leaf 7 0 [w243,w1,w2,w3,w4,w5,w6,w7]
def c818 := leaf 7 1 [w244,w2,w3,w1,w5,w6,w7]
def c819 := leaf 7 0 [w244,w35,w2,w3,w1,w5,w6,w7]
def c820 := leaf 7 0 [w244,w4,w2,w3,w1,w5,w6,w7]
def c821 := leaf 7 0 [w245,w4,w2,w3,w1,w5,w6,w7]
def c822 := leaf 7 1 [w246,w2,w3,w1,w5,w6,w7]
def c823 := leaf 7 0 [w246,w35,w2,w3,w1,w5,w6,w7]
def c824 := leaf 7 0 [w246,w4,w2,w3,w1,w5,w6,w7]
def c825 := leaf 7 0 [w247,w4,w2,w3,w1,w5,w6,w7]
def c826 := leaf 7 0 [w248,w5,w2,w3,w1,w4,w6,w7]
def c827 := leaf 7 0 [w249,w5,w2,w3,w1,w4,w6,w7]
def c828 := leaf 7 0 [w250,w5,w2,w3,w1,w4,w6,w7]
def c829 := leaf 7 0 [w251,w5,w2,w3,w1,w4,w6,w7]
def c830 := leaf 7 1 [w252,w2,w3,w1,w4,w5,w7]
def c831 := leaf 7 0 [w252,w35,w2,w3,w1,w4,w5,w7]
def c832 := leaf 7 0 [w252,w6,w2,w3,w1,w4,w5,w7]
def c833 := leaf 7 0 [w253,w6,w2,w3,w1,w4,w5,w7]
def c834 := leaf 7 1 [w254,w2,w3,w1,w4,w5,w7]
def c835 := leaf 7 0 [w254,w35,w2,w3,w1,w4,w5,w7]
def c836 := leaf 7 0 [w254,w6,w2,w3,w1,w4,w5,w7]
def c837 := leaf 7 0 [w255,w6,w2,w3,w1,w4,w5,w7]
def c838 := leaf 7 0 [w256,w7,w2,w3,w1,w4,w5,w6]
def c839 := leaf 7 0 [w257,w7,w2,w3,w1,w4,w5,w6]
def c840 := leaf 7 0 [w258,w7,w2,w3,w1,w4,w5,w6]
def c841 := leaf 7 0 [w259,w7,w2,w3,w1,w4,w5,w6]
def c842 := leaf 7 0 [w34,w2,w35,w1,w4,w5,w6,w7]
def c843 := leaf 7 0 [w34,w3,w35,w1,w4,w5,w6,w7]
def c844 := leaf 7 0 [w37,w2,w35,w1,w4,w5,w6,w7]
def c845 := leaf 7 0 [w36,w3,w35,w1,w4,w5,w6,w7]
def c846 := leaf 7 0 [w8,w1,w35,w3,w4,w5,w6,w7]
def c847 := leaf 7 0 [w10,w1,w35,w3,w4,w5,w6,w7]
def c848 := leaf 7 0 [w59,w5,w35,w3,w1,w4,w6,w7]
def c849 := leaf 7 0 [w60,w5,w35,w3,w1,w4,w6,w7]
def c850 := leaf 7 0 [w66,w7,w35,w3,w1,w4,w5,w6]
def c851 := leaf 7 0 [w69,w7,w35,w3,w1,w4,w5,w6]
def c852 := leaf 7 0 [w12,w3,w35,w2,w4,w5,w6,w7]
def c853 := leaf 7 0 [w13,w3,w35,w2,w4,w5,w6,w7]
def c854 := leaf 7 0 [w43,w5,w35,w2,w1,w4,w6,w7]
def c855 := leaf 7 0 [w44,w5,w35,w2,w1,w4,w6,w7]
def c856 := leaf 7 0 [w47,w6,w35,w2,w1,w4,w5,w7]
def c857 := leaf 7 0 [w48,w6,w35,w2,w1,w4,w5,w7]
def c858 := leaf 7 0 [w50,w7,w35,w2,w1,w4,w5,w6]
def c859 := leaf 7 0 [w53,w7,w35,w2,w1,w4,w5,w6]
def c860 := leaf 7 0 [w101,w5,w35,w2,w3,w4,w6,w7]
def c861 := leaf 7 0 [w102,w5,w35,w2,w3,w4,w6,w7]
def c862 := leaf 7 0 [w108,w7,w35,w2,w3,w4,w5,w6]
def c863 := leaf 7 0 [w111,w7,w35,w2,w3,w4,w5,w6]
def c864 := leaf 7 0 [w86,w7,w35,w2,w3,w1,w4,w6]
def c865 := leaf 7 0 [w89,w7,w35,w2,w3,w1,w4,w6]
def c803 := node 7 1 [w35,w2,w3,w1,w4,w5,w6,w7] [c804,c805,c806,c807,c808,c809,c810,c811,c812,c813,c814,c815,c816,c817,c818,c819,c820,c821,c822,c823,c824,c825,c826,c827,c828,c829,c830,c831,c832,c833,c834,c835,c836,c837,c838,c839,c840,c841,c842,c843,c844,c845,c846,c847,c848,c849,c850,c851,c852,c853,c854,c855,c856,c857,c858,c859,c860,c861,c862,c863,c864,c865]
def c866 := leaf 8 1 [w37,w2,w3,w1,w4,w5,w6,w7]
def c867 := leaf 8 1 [w36,w2,w3,w1,w4,w5,w6,w7]
def c868 := leaf 8 1 [w54,w2,w4,w1,w3,w5,w6,w7]
def c869 := leaf 8 1 [w55,w2,w4,w1,w3,w5,w6,w7]
def c870 := leaf 8 1 [w56,w2,w4,w1,w3,w5,w6,w7]
def c871 := leaf 8 1 [w57,w2,w4,w1,w3,w5,w6,w7]
def c873 := leaf 7 0 [w11,w2,w5,w1,w3,w4,w6,w7]
def c874 := leaf 7 0 [w60,w58,w5,w1,w3,w4,w6,w7]
def c875 := leaf 7 0 [w60,w2,w5,w1,w3,w4,w6,w7]
def c876 := leaf 7 0 [w11,w5,w2,w1,w3,w4,w6,w7]
def c877 := leaf 7 0 [w61,w58,w2,w1,w3,w4,w6,w7]
def c878 := leaf 7 0 [w61,w5,w2,w1,w3,w4,w6,w7]
def c879 := leaf 7 0 [w260,w1,w2,w5,w3,w4,w6,w7]
def c880 := leaf 7 1 [w261,w2,w5,w3,w4,w6,w7]
def c881 := leaf 7 0 [w261,w58,w2,w5,w3,w4,w6,w7]
def c882 := leaf 7 0 [w261,w1,w2,w5,w3,w4,w6,w7]
def c883 := leaf 7 0 [w262,w1,w2,w5,w3,w4,w6,w7]
def c884 := leaf 7 1 [w263,w2,w5,w3,w4,w6,w7]
def c885 := leaf 7 0 [w263,w58,w2,w5,w3,w4,w6,w7]
def c886 := leaf 7 0 [w263,w1,w2,w5,w3,w4,w6,w7]
def c887 := leaf 7 0 [w264,w3,w2,w5,w1,w4,w6,w7]
def c888 := leaf 7 1 [w265,w2,w5,w1,w4,w6,w7]
def c889 := leaf 7 0 [w265,w58,w2,w5,w1,w4,w6,w7]
def c890 := leaf 7 0 [w265,w3,w2,w5,w1,w4,w6,w7]
def c891 := leaf 7 0 [w266,w3,w2,w5,w1,w4,w6,w7]
def c892 := leaf 7 1 [w267,w2,w5,w1,w4,w6,w7]
def c893 := leaf 7 0 [w267,w58,w2,w5,w1,w4,w6,w7]
def c894 := leaf 7 0 [w267,w3,w2,w5,w1,w4,w6,w7]
def c895 := leaf 7 0 [w268,w4,w2,w5,w1,w3,w6,w7]
def c896 := leaf 7 0 [w269,w4,w2,w5,w1,w3,w6,w7]
def c897 := leaf 7 0 [w270,w4,w2,w5,w1,w3,w6,w7]
def c898 := leaf 7 0 [w271,w4,w2,w5,w1,w3,w6,w7]
def c899 := leaf 7 0 [w272,w6,w2,w5,w1,w3,w4,w7]
def c900 := leaf 7 0 [w273,w6,w2,w5,w1,w3,w4,w7]
def c901 := leaf 7 0 [w274,w6,w2,w5,w1,w3,w4,w7]
def c902 := leaf 7 0 [w275,w6,w2,w5,w1,w3,w4,w7]
def c903 := leaf 7 0 [w276,w7,w2,w5,w1,w3,w4,w6]
def c904 := leaf 7 0 [w277,w7,w2,w5,w1,w3,w4,w6]
def c905 := leaf 7 0 [w278,w7,w2,w5,w1,w3,w4,w6]
def c906 := leaf 7 0 [w279,w7,w2,w5,w1,w3,w4,w6]
def c907 := leaf 7 0 [w59,w2,w58,w1,w3,w4,w6,w7]
def c908 := leaf 7 0 [w59,w5,w58,w1,w3,w4,w6,w7]
def c909 := leaf 7 0 [w60,w5,w58,w1,w3,w4,w6,w7]
def c910 := leaf 7 0 [w61,w2,w58,w1,w3,w4,w6,w7]
def c911 := leaf 7 0 [w101,w5,w58,w2,w3,w4,w6,w7]
def c912 := leaf 7 0 [w102,w5,w58,w2,w3,w4,w6,w7]
def c913 := leaf 7 0 [w86,w7,w58,w2,w1,w3,w4,w6]
def c914 := leaf 7 0 [w89,w7,w58,w2,w1,w3,w4,w6]
def c915 := leaf 7 0 [w12,w3,w58,w2,w5,w4,w6,w7]
def c916 := leaf 7 0 [w13,w3,w58,w2,w5,w4,w6,w7]
def c917 := leaf 7 0 [w108,w7,w58,w2,w5,w3,w4,w6]
def c918 := leaf 7 0 [w111,w7,w58,w2,w5,w3,w4,w6]
def c872 := node 7 1 [w58,w2,w5,w1,w3,w4,w6,w7] [c873,c874,c875,c876,c877,c878,c879,c880,c881,c882,c883,c884,c885,c886,c887,c888,c889,c890,c891,c892,c893,c894,c895,c896,c897,c898,c899,c900,c901,c902,c903,c904,c905,c906,c907,c908,c909,c910,c911,c912,c913,c914,c915,c916,c917,c918]
def c919 := leaf 8 1 [w59,w2,w5,w1,w3,w4,w6,w7]
def c920 := leaf 8 1 [w60,w2,w5,w1,w3,w4,w6,w7]
def c921 := leaf 8 1 [w61,w2,w5,w1,w3,w4,w6,w7]
def c923 := leaf 7 0 [w11,w2,w6,w1,w3,w4,w5,w7]
def c924 := leaf 7 0 [w64,w62,w6,w1,w3,w4,w5,w7]
def c925 := leaf 7 0 [w64,w2,w6,w1,w3,w4,w5,w7]
def c926 := leaf 7 0 [w11,w6,w2,w1,w3,w4,w5,w7]
def c927 := leaf 7 0 [w65,w62,w2,w1,w3,w4,w5,w7]
def c928 := leaf 7 0 [w65,w6,w2,w1,w3,w4,w5,w7]
def c929 := leaf 7 0 [w280,w1,w2,w6,w3,w4,w5,w7]
def c930 := leaf 7 1 [w281,w2,w6,w3,w4,w5,w7]
def c931 := leaf 7 0 [w281,w62,w2,w6,w3,w4,w5,w7]
def c932 := leaf 7 0 [w281,w1,w2,w6,w3,w4,w5,w7]
def c933 := leaf 7 0 [w282,w1,w2,w6,w3,w4,w5,w7]
def c934 := leaf 7 1 [w283,w2,w6,w3,w4,w5,w7]
def c935 := leaf 7 0 [w283,w62,w2,w6,w3,w4,w5,w7]
def c936 := leaf 7 0 [w283,w1,w2,w6,w3,w4,w5,w7]
def c937 := leaf 7 0 [w284,w3,w2,w6,w1,w4,w5,w7]
def c938 := leaf 7 1 [w285,w2,w6,w1,w4,w5,w7]
def c939 := leaf 7 0 [w285,w62,w2,w6,w1,w4,w5,w7]
def c940 := leaf 7 0 [w285,w3,w2,w6,w1,w4,w5,w7]
def c941 := leaf 7 0 [w286,w3,w2,w6,w1,w4,w5,w7]
def c942 := leaf 7 1 [w287,w2,w6,w1,w4,w5,w7]
def c943 := leaf 7 0 [w287,w62,w2,w6,w1,w4,w5,w7]
def c944 := leaf 7 0 [w287,w3,w2,w6,w1,w4,w5,w7]
def c945 := leaf 7 0 [w288,w4,w2,w6,w1,w3,w5,w7]
def c946 := leaf 7 0 [w289,w4,w2,w6,w1,w3,w5,w7]
def c947 := leaf 7 0 [w290,w4,w2,w6,w1,w3,w5,w7]
def c948 := leaf 7 0 [w291,w4,w2,w6,w1,w3,w5,w7]
def c949 := leaf 7 0 [w272,w5,w2,w6,w1,w3,w4,w7]
def c950 := leaf 7 1 [w292,w2,w6,w1,w3,w4,w7]
def c951 := leaf 7 0 [w292,w62,w2,w6,w1,w3,w4,w7]
def c952 := leaf 7 0 [w292,w5,w2,w6,w1,w3,w4,w7]
def c953 := leaf 7 0 [w293,w5,w2,w6,w1,w3,w4,w7]
def c954 := leaf 7 1 [w294,w2,w6,w1,w3,w4,w7]
def c955 := leaf 7 0 [w294,w62,w2,w6,w1,w3,w4,w7]
def c956 := leaf 7 0 [w294,w5,w2,w6,w1,w3,w4,w7]
def c957 := leaf 7 0 [w295,w7,w2,w6,w1,w3,w4,w5]
def c958 := leaf 7 0 [w296,w7,w2,w6,w1,w3,w4,w5]
def c959 := leaf 7 0 [w297,w7,w2,w6,w1,w3,w4,w5]
def c960 := leaf 7 0 [w298,w7,w2,w6,w1,w3,w4,w5]
def c961 := leaf 7 0 [w63,w2,w62,w1,w3,w4,w5,w7]
def c962 := leaf 7 0 [w63,w6,w62,w1,w3,w4,w5,w7]
def c963 := leaf 7 0 [w64,w6,w62,w1,w3,w4,w5,w7]
def c964 := leaf 7 0 [w65,w2,w62,w1,w3,w4,w5,w7]
def c965 := leaf 7 0 [w8,w1,w62,w6,w3,w4,w5,w7]
def c966 := leaf 7 0 [w10,w1,w62,w6,w3,w4,w5,w7]
def c967 := leaf 7 0 [w34,w3,w62,w6,w1,w4,w5,w7]
def c968 := leaf 7 0 [w36,w3,w62,w6,w1,w4,w5,w7]
def c969 := leaf 7 0 [w54,w4,w62,w6,w1,w3,w5,w7]
def c970 := leaf 7 0 [w57,w4,w62,w6,w1,w3,w5,w7]
def c971 := leaf 7 0 [w59,w5,w62,w6,w1,w3,w4,w7]
def c972 := leaf 7 0 [w60,w5,w62,w6,w1,w3,w4,w7]
def c973 := leaf 7 0 [w66,w7,w62,w6,w1,w3,w4,w5]
def c974 := leaf 7 0 [w69,w7,w62,w6,w1,w3,w4,w5]
def c975 := leaf 7 0 [w46,w3,w62,w2,w1,w4,w5,w7]
def c976 := leaf 7 0 [w48,w3,w62,w2,w1,w4,w5,w7]
def c977 := leaf 7 0 [w74,w4,w62,w2,w1,w3,w5,w7]
def c978 := leaf 7 0 [w76,w4,w62,w2,w1,w3,w5,w7]
def c979 := leaf 7 0 [w12,w3,w62,w2,w6,w4,w5,w7]
def c980 := leaf 7 0 [w13,w3,w62,w2,w6,w4,w5,w7]
def c981 := leaf 7 0 [w101,w5,w62,w2,w6,w3,w4,w7]
def c982 := leaf 7 0 [w102,w5,w62,w2,w6,w3,w4,w7]
def c983 := leaf 7 0 [w108,w7,w62,w2,w6,w3,w4,w5]
def c984 := leaf 7 0 [w111,w7,w62,w2,w6,w3,w4,w5]
def c985 := leaf 7 0 [w86,w7,w62,w2,w6,w1,w3,w4]
def c986 := leaf 7 0 [w89,w7,w62,w2,w6,w1,w3,w4]
def c922 := node 7 1 [w62,w2,w6,w1,w3,w4,w5,w7] [c923,c924,c925,c926,c927,c928,c929,c930,c931,c932,c933,c934,c935,c936,c937,c938,c939,c940,c941,c942,c943,c944,c945,c946,c947,c948,c949,c950,c951,c952,c953,c954,c955,c956,c957,c958,c959,c960,c961,c962,c963,c964,c965,c966,c967,c968,c969,c970,c971,c972,c973,c974,c975,c976,c977,c978,c979,c980,c981,c982,c983,c984,c985,c986]
def c987 := leaf 8 1 [w63,w2,w6,w1,w3,w4,w5,w7]
def c988 := leaf 8 1 [w64,w2,w6,w1,w3,w4,w5,w7]
def c989 := leaf 8 1 [w65,w2,w6,w1,w3,w4,w5,w7]
def c990 := leaf 8 1 [w66,w2,w7,w1,w3,w4,w5,w6]
def c992 := leaf 7 0 [w69,w67,w7,w1,w3,w4,w5,w6]
def c993 := leaf 7 0 [w69,w2,w7,w1,w3,w4,w5,w6]
def c994 := leaf 7 0 [w11,w2,w7,w1,w3,w4,w5,w6]
def c995 := leaf 7 0 [w68,w67,w2,w1,w3,w4,w5,w6]
def c996 := leaf 7 0 [w68,w7,w2,w1,w3,w4,w5,w6]
def c997 := leaf 7 0 [w11,w7,w2,w1,w3,w4,w5,w6]
def c998 := leaf 7 1 [w299,w2,w7,w3,w4,w5,w6]
def c999 := leaf 7 0 [w299,w67,w2,w7,w3,w4,w5,w6]
def c1000 := leaf 7 0 [w299,w1,w2,w7,w3,w4,w5,w6]
def c1001 := leaf 7 0 [w300,w1,w2,w7,w3,w4,w5,w6]
def c1002 := leaf 7 1 [w301,w2,w7,w3,w4,w5,w6]
def c1003 := leaf 7 0 [w301,w67,w2,w7,w3,w4,w5,w6]
def c1004 := leaf 7 0 [w301,w1,w2,w7,w3,w4,w5,w6]
def c1005 := leaf 7 0 [w302,w1,w2,w7,w3,w4,w5,w6]
def c1006 := leaf 7 0 [w303,w3,w2,w7,w1,w4,w5,w6]
def c1007 := leaf 7 0 [w257,w3,w2,w7,w1,w4,w5,w6]
def c1008 := leaf 7 0 [w304,w3,w2,w7,w1,w4,w5,w6]
def c1009 := leaf 7 0 [w305,w3,w2,w7,w1,w4,w5,w6]
def c1010 := leaf 7 0 [w306,w4,w2,w7,w1,w3,w5,w6]
def c1011 := leaf 7 0 [w307,w4,w2,w7,w1,w3,w5,w6]
def c1012 := leaf 7 0 [w308,w4,w2,w7,w1,w3,w5,w6]
def c1013 := leaf 7 0 [w309,w4,w2,w7,w1,w3,w5,w6]
def c1014 := leaf 7 1 [w310,w2,w7,w1,w3,w4,w6]
def c1015 := leaf 7 0 [w310,w67,w2,w7,w1,w3,w4,w6]
def c1016 := leaf 7 0 [w310,w5,w2,w7,w1,w3,w4,w6]
def c1017 := leaf 7 0 [w311,w5,w2,w7,w1,w3,w4,w6]
def c1018 := leaf 7 1 [w312,w2,w7,w1,w3,w4,w6]
def c1019 := leaf 7 0 [w312,w67,w2,w7,w1,w3,w4,w6]
def c1020 := leaf 7 0 [w312,w5,w2,w7,w1,w3,w4,w6]
def c1021 := leaf 7 0 [w313,w5,w2,w7,w1,w3,w4,w6]
def c1022 := leaf 7 0 [w314,w6,w2,w7,w1,w3,w4,w5]
def c1023 := leaf 7 0 [w315,w6,w2,w7,w1,w3,w4,w5]
def c1024 := leaf 7 0 [w316,w6,w2,w7,w1,w3,w4,w5]
def c1025 := leaf 7 0 [w317,w6,w2,w7,w1,w3,w4,w5]
def c1026 := leaf 7 0 [w66,w2,w67,w1,w3,w4,w5,w6]
def c1027 := leaf 7 0 [w66,w7,w67,w1,w3,w4,w5,w6]
def c1028 := leaf 7 0 [w68,w2,w67,w1,w3,w4,w5,w6]
def c1029 := leaf 7 0 [w69,w7,w67,w1,w3,w4,w5,w6]
def c1030 := leaf 7 0 [w59,w5,w67,w7,w1,w3,w4,w6]
def c1031 := leaf 7 0 [w60,w5,w67,w7,w1,w3,w4,w6]
def c1032 := leaf 7 0 [w108,w7,w67,w2,w3,w4,w5,w6]
def c1033 := leaf 7 0 [w111,w7,w67,w2,w3,w4,w5,w6]
def c1034 := leaf 7 0 [w86,w7,w67,w2,w1,w3,w4,w6]
def c1035 := leaf 7 0 [w89,w7,w67,w2,w1,w3,w4,w6]
def c1036 := leaf 7 0 [w12,w3,w67,w2,w7,w4,w5,w6]
def c1037 := leaf 7 0 [w13,w3,w67,w2,w7,w4,w5,w6]
def c1038 := leaf 7 0 [w101,w5,w67,w2,w7,w3,w4,w6]
def c1039 := leaf 7 0 [w102,w5,w67,w2,w7,w3,w4,w6]
def c991 := node 7 1 [w67,w2,w7,w1,w3,w4,w5,w6] [c992,c993,c994,c995,c996,c997,c998,c999,c1000,c1001,c1002,c1003,c1004,c1005,c1006,c1007,c1008,c1009,c1010,c1011,c1012,c1013,c1014,c1015,c1016,c1017,c1018,c1019,c1020,c1021,c1022,c1023,c1024,c1025,c1026,c1027,c1028,c1029,c1030,c1031,c1032,c1033,c1034,c1035,c1036,c1037,c1038,c1039]
def c1041 := leaf 7 0 [w66,w68,w7,w1,w3,w4,w5,w6]
def c1042 := leaf 7 0 [w66,w2,w7,w1,w3,w4,w5,w6]
def c1043 := leaf 7 0 [w67,w68,w2,w1,w3,w4,w5,w6]
def c1044 := leaf 7 0 [w67,w7,w2,w1,w3,w4,w5,w6]
def c1045 := leaf 7 0 [w318,w1,w2,w7,w3,w4,w5,w6]
def c1046 := leaf 7 1 [w319,w2,w7,w3,w4,w5,w6]
def c1047 := leaf 7 0 [w319,w68,w2,w7,w3,w4,w5,w6]
def c1048 := leaf 7 0 [w319,w1,w2,w7,w3,w4,w5,w6]
def c1049 := leaf 7 0 [w320,w1,w2,w7,w3,w4,w5,w6]
def c1050 := leaf 7 1 [w321,w2,w7,w3,w4,w5,w6]
def c1051 := leaf 7 0 [w321,w68,w2,w7,w3,w4,w5,w6]
def c1052 := leaf 7 0 [w321,w1,w2,w7,w3,w4,w5,w6]
def c1053 := leaf 7 0 [w322,w3,w2,w7,w1,w4,w5,w6]
def c1054 := leaf 7 1 [w323,w2,w7,w1,w4,w5,w6]
def c1055 := leaf 7 0 [w323,w68,w2,w7,w1,w4,w5,w6]
def c1056 := leaf 7 0 [w323,w3,w2,w7,w1,w4,w5,w6]
def c1057 := leaf 7 0 [w324,w3,w2,w7,w1,w4,w5,w6]
def c1058 := leaf 7 1 [w325,w2,w7,w1,w4,w5,w6]
def c1059 := leaf 7 0 [w325,w68,w2,w7,w1,w4,w5,w6]
def c1060 := leaf 7 0 [w325,w3,w2,w7,w1,w4,w5,w6]
def c1061 := leaf 7 0 [w326,w4,w2,w7,w1,w3,w5,w6]
def c1062 := leaf 7 0 [w327,w4,w2,w7,w1,w3,w5,w6]
def c1063 := leaf 7 0 [w328,w4,w2,w7,w1,w3,w5,w6]
def c1064 := leaf 7 0 [w329,w4,w2,w7,w1,w3,w5,w6]
def c1065 := leaf 7 0 [w278,w5,w2,w7,w1,w3,w4,w6]
def c1066 := leaf 7 1 [w330,w2,w7,w1,w3,w4,w6]
def c1067 := leaf 7 0 [w330,w68,w2,w7,w1,w3,w4,w6]
def c1068 := leaf 7 0 [w330,w5,w2,w7,w1,w3,w4,w6]
def c1069 := leaf 7 0 [w331,w5,w2,w7,w1,w3,w4,w6]
def c1070 := leaf 7 1 [w332,w2,w7,w1,w3,w4,w6]
def c1071 := leaf 7 0 [w332,w68,w2,w7,w1,w3,w4,w6]
def c1072 := leaf 7 0 [w332,w5,w2,w7,w1,w3,w4,w6]
def c1073 := leaf 7 0 [w297,w6,w2,w7,w1,w3,w4,w5]
def c1074 := leaf 7 0 [w333,w6,w2,w7,w1,w3,w4,w5]
def c1075 := leaf 7 0 [w334,w6,w2,w7,w1,w3,w4,w5]
def c1076 := leaf 7 0 [w335,w6,w2,w7,w1,w3,w4,w5]
def c1077 := leaf 7 0 [w66,w7,w68,w1,w3,w4,w5,w6]
def c1078 := leaf 7 0 [w67,w2,w68,w1,w3,w4,w5,w6]
def c1079 := leaf 7 0 [w69,w2,w68,w1,w3,w4,w5,w6]
def c1080 := leaf 7 0 [w69,w7,w68,w1,w3,w4,w5,w6]
def c1081 := leaf 7 0 [w59,w5,w68,w7,w1,w3,w4,w6]
def c1082 := leaf 7 0 [w60,w5,w68,w7,w1,w3,w4,w6]
def c1083 := leaf 7 0 [w108,w7,w68,w2,w3,w4,w5,w6]
def c1084 := leaf 7 0 [w111,w7,w68,w2,w3,w4,w5,w6]
def c1085 := leaf 7 0 [w86,w7,w68,w2,w1,w3,w4,w6]
def c1086 := leaf 7 0 [w89,w7,w68,w2,w1,w3,w4,w6]
def c1087 := leaf 7 0 [w12,w3,w68,w2,w7,w4,w5,w6]
def c1088 := leaf 7 0 [w13,w3,w68,w2,w7,w4,w5,w6]
def c1089 := leaf 7 0 [w101,w5,w68,w2,w7,w3,w4,w6]
def c1090 := leaf 7 0 [w102,w5,w68,w2,w7,w3,w4,w6]
def c1040 := node 7 1 [w68,w2,w7,w1,w3,w4,w5,w6] [c994,c1041,c1042,c997,c1043,c1044,c1045,c1046,c1047,c1048,c1049,c1050,c1051,c1052,c1053,c1054,c1055,c1056,c1057,c1058,c1059,c1060,c1061,c1062,c1063,c1064,c1065,c1066,c1067,c1068,c1069,c1070,c1071,c1072,c1073,c1074,c1075,c1076,c1077,c1078,c1079,c1080,c1081,c1082,c1083,c1084,c1085,c1086,c1087,c1088,c1089,c1090]
def c1091 := leaf 8 1 [w69,w2,w7,w1,w3,w4,w5,w6]
def c1093 := leaf 7 0 [w11,w3,w4,w1,w2,w5,w6,w7]
def c1094 := leaf 7 0 [w40,w38,w4,w1,w2,w5,w6,w7]
def c1095 := leaf 7 0 [w40,w3,w4,w1,w2,w5,w6,w7]
def c1096 := leaf 7 0 [w11,w4,w3,w1,w2,w5,w6,w7]
def c1097 := leaf 7 0 [w41,w38,w3,w1,w2,w5,w6,w7]
def c1098 := leaf 7 0 [w41,w4,w3,w1,w2,w5,w6,w7]
def c1099 := leaf 7 0 [w18,w1,w3,w4,w2,w5,w6,w7]
def c1100 := leaf 7 0 [w336,w1,w3,w4,w2,w5,w6,w7]
def c1101 := leaf 7 0 [w116,w1,w3,w4,w2,w5,w6,w7]
def c1102 := leaf 7 0 [w337,w1,w3,w4,w2,w5,w6,w7]
def c1103 := leaf 7 0 [w338,w2,w3,w4,w1,w5,w6,w7]
def c1104 := leaf 7 0 [w339,w2,w3,w4,w1,w5,w6,w7]
def c1105 := leaf 7 0 [w340,w2,w3,w4,w1,w5,w6,w7]
def c1106 := leaf 7 0 [w341,w2,w3,w4,w1,w5,w6,w7]
def c1107 := leaf 7 0 [w342,w5,w3,w4,w1,w2,w6,w7]
def c1108 := leaf 7 0 [w343,w5,w3,w4,w1,w2,w6,w7]
def c1109 := leaf 7 0 [w344,w5,w3,w4,w1,w2,w6,w7]
def c1110 := leaf 7 0 [w345,w5,w3,w4,w1,w2,w6,w7]
def c1111 := leaf 7 0 [w346,w6,w3,w4,w1,w2,w5,w7]
def c1112 := leaf 7 0 [w347,w6,w3,w4,w1,w2,w5,w7]
def c1113 := leaf 7 0 [w348,w6,w3,w4,w1,w2,w5,w7]
def c1114 := leaf 7 0 [w349,w6,w3,w4,w1,w2,w5,w7]
def c1115 := leaf 7 0 [w350,w7,w3,w4,w1,w2,w5,w6]
def c1116 := leaf 7 0 [w351,w7,w3,w4,w1,w2,w5,w6]
def c1117 := leaf 7 0 [w352,w7,w3,w4,w1,w2,w5,w6]
def c1118 := leaf 7 0 [w353,w7,w3,w4,w1,w2,w5,w6]
def c1119 := leaf 7 0 [w39,w3,w38,w1,w2,w5,w6,w7]
def c1120 := leaf 7 0 [w39,w4,w38,w1,w2,w5,w6,w7]
def c1121 := leaf 7 0 [w40,w4,w38,w1,w2,w5,w6,w7]
def c1122 := leaf 7 0 [w41,w3,w38,w1,w2,w5,w6,w7]
def c1123 := leaf 7 1 [w12,w38,w4,w2,w5,w6,w7]
def c1124 := leaf 7 0 [w12,w3,w38,w4,w2,w5,w6,w7]
def c1125 := leaf 7 0 [w12,w1,w38,w4,w2,w5,w6,w7]
def c1126 := leaf 7 0 [w13,w3,w38,w4,w2,w5,w6,w7]
def c1127 := leaf 7 0 [w94,w1,w38,w4,w2,w5,w6,w7]
def c1128 := leaf 7 0 [w43,w5,w38,w4,w1,w2,w6,w7]
def c1129 := leaf 7 0 [w44,w5,w38,w4,w1,w2,w6,w7]
def c1130 := leaf 7 0 [w50,w7,w38,w4,w1,w2,w5,w6]
def c1131 := leaf 7 0 [w53,w7,w38,w4,w1,w2,w5,w6]
def c1132 := leaf 7 0 [w54,w2,w38,w3,w1,w5,w6,w7]
def c1133 := leaf 7 0 [w56,w2,w38,w3,w1,w5,w6,w7]
def c1134 := leaf 7 0 [w74,w6,w38,w3,w1,w2,w5,w7]
def c1135 := leaf 7 0 [w77,w6,w38,w3,w1,w2,w5,w7]
def c1136 := leaf 7 0 [w79,w7,w38,w3,w1,w2,w5,w6]
def c1137 := leaf 7 0 [w80,w7,w38,w3,w1,w2,w5,w6]
def c1138 := leaf 7 0 [w101,w5,w38,w3,w4,w2,w6,w7]
def c1139 := leaf 7 0 [w102,w5,w38,w3,w4,w2,w6,w7]
def c1140 := leaf 7 0 [w108,w7,w38,w3,w4,w2,w5,w6]
def c1141 := leaf 7 0 [w111,w7,w38,w3,w4,w2,w5,w6]
def c1142 := leaf 7 0 [w86,w7,w38,w3,w4,w1,w2,w6]
def c1143 := leaf 7 0 [w89,w7,w38,w3,w4,w1,w2,w6]
def c1092 := node 7 1 [w38,w3,w4,w1,w2,w5,w6,w7] [c1093,c1094,c1095,c1096,c1097,c1098,c1099,c1100,c1101,c1102,c1103,c1104,c1105,c1106,c1107,c1108,c1109,c1110,c1111,c1112,c1113,c1114,c1115,c1116,c1117,c1118,c1119,c1120,c1121,c1122,c1123,c1124,c1125,c1126,c1127,c1128,c1129,c1130,c1131,c1132,c1133,c1134,c1135,c1136,c1137,c1138,c1139,c1140,c1141,c1142,c1143]
def c1144 := leaf 8 1 [w39,w3,w4,w1,w2,w5,w6,w7]
def c1145 := leaf 8 1 [w40,w3,w4,w1,w2,w5,w6,w7]
def c1147 := leaf 7 0 [w39,w41,w4,w1,w2,w5,w6,w7]
def c1148 := leaf 7 0 [w39,w3,w4,w1,w2,w5,w6,w7]
def c1149 := leaf 7 0 [w38,w41,w3,w1,w2,w5,w6,w7]
def c1150 := leaf 7 0 [w38,w4,w3,w1,w2,w5,w6,w7]
def c1151 := leaf 7 0 [w354,w1,w3,w4,w2,w5,w6,w7]
def c1152 := leaf 7 1 [w355,w3,w4,w2,w5,w6,w7]
def c1153 := leaf 7 0 [w355,w41,w3,w4,w2,w5,w6,w7]
def c1154 := leaf 7 0 [w355,w1,w3,w4,w2,w5,w6,w7]
def c1155 := leaf 7 0 [w356,w1,w3,w4,w2,w5,w6,w7]
def c1156 := leaf 7 1 [w357,w3,w4,w2,w5,w6,w7]
def c1157 := leaf 7 0 [w357,w41,w3,w4,w2,w5,w6,w7]
def c1158 := leaf 7 0 [w357,w1,w3,w4,w2,w5,w6,w7]
def c1159 := leaf 7 0 [w358,w2,w3,w4,w1,w5,w6,w7]
def c1160 := leaf 7 0 [w359,w2,w3,w4,w1,w5,w6,w7]
def c1161 := leaf 7 0 [w247,w2,w3,w4,w1,w5,w6,w7]
def c1162 := leaf 7 0 [w360,w2,w3,w4,w1,w5,w6,w7]
def c1163 := leaf 7 0 [w361,w5,w3,w4,w1,w2,w6,w7]
def c1164 := leaf 7 0 [w362,w5,w3,w4,w1,w2,w6,w7]
def c1165 := leaf 7 0 [w363,w5,w3,w4,w1,w2,w6,w7]
def c1166 := leaf 7 0 [w364,w5,w3,w4,w1,w2,w6,w7]
def c1167 := leaf 7 0 [w365,w6,w3,w4,w1,w2,w5,w7]
def c1168 := leaf 7 0 [w366,w6,w3,w4,w1,w2,w5,w7]
def c1169 := leaf 7 0 [w367,w6,w3,w4,w1,w2,w5,w7]
def c1170 := leaf 7 0 [w368,w6,w3,w4,w1,w2,w5,w7]
def c1171 := leaf 7 0 [w369,w7,w3,w4,w1,w2,w5,w6]
def c1172 := leaf 7 0 [w370,w7,w3,w4,w1,w2,w5,w6]
def c1173 := leaf 7 0 [w371,w7,w3,w4,w1,w2,w5,w6]
def c1174 := leaf 7 0 [w372,w7,w3,w4,w1,w2,w5,w6]
def c1175 := leaf 7 0 [w38,w3,w41,w1,w2,w5,w6,w7]
def c1176 := leaf 7 0 [w39,w4,w41,w1,w2,w5,w6,w7]
def c1177 := leaf 7 0 [w40,w3,w41,w1,w2,w5,w6,w7]
def c1178 := leaf 7 0 [w40,w4,w41,w1,w2,w5,w6,w7]
def c1179 := leaf 7 1 [w12,w41,w4,w2,w5,w6,w7]
def c1180 := leaf 7 0 [w12,w3,w41,w4,w2,w5,w6,w7]
def c1181 := leaf 7 0 [w12,w1,w41,w4,w2,w5,w6,w7]
def c1182 := leaf 7 0 [w13,w3,w41,w4,w2,w5,w6,w7]
def c1183 := leaf 7 0 [w94,w1,w41,w4,w2,w5,w6,w7]
def c1184 := leaf 7 0 [w43,w5,w41,w4,w1,w2,w6,w7]
def c1185 := leaf 7 0 [w44,w5,w41,w4,w1,w2,w6,w7]
def c1186 := leaf 7 0 [w50,w7,w41,w4,w1,w2,w5,w6]
def c1187 := leaf 7 0 [w53,w7,w41,w4,w1,w2,w5,w6]
def c1188 := leaf 7 0 [w101,w5,w41,w3,w4,w2,w6,w7]
def c1189 := leaf 7 0 [w102,w5,w41,w3,w4,w2,w6,w7]
def c1190 := leaf 7 0 [w108,w7,w41,w3,w4,w2,w5,w6]
def c1191 := leaf 7 0 [w111,w7,w41,w3,w4,w2,w5,w6]
def c1192 := leaf 7 0 [w86,w7,w41,w3,w4,w1,w2,w6]
def c1193 := leaf 7 0 [w89,w7,w41,w3,w4,w1,w2,w6]
def c1146 := node 7 1 [w41,w3,w4,w1,w2,w5,w6,w7] [c1093,c1147,c1148,c1096,c1149,c1150,c1151,c1152,c1153,c1154,c1155,c1156,c1157,c1158,c1159,c1160,c1161,c1162,c1163,c1164,c1165,c1166,c1167,c1168,c1169,c1170,c1171,c1172,c1173,c1174,c1175,c1176,c1177,c1178,c1179,c1180,c1181,c1182,c1183,c1184,c1185,c1186,c1187,c1188,c1189,c1190,c1191,c1192,c1193]
def c1195 := leaf 7 0 [w11,w3,w5,w1,w2,w4,w6,w7]
def c1196 := leaf 7 0 [w44,w42,w5,w1,w2,w4,w6,w7]
def c1197 := leaf 7 0 [w44,w3,w5,w1,w2,w4,w6,w7]
def c1198 := leaf 7 0 [w11,w5,w3,w1,w2,w4,w6,w7]
def c1199 := leaf 7 0 [w45,w42,w3,w1,w2,w4,w6,w7]
def c1200 := leaf 7 0 [w45,w5,w3,w1,w2,w4,w6,w7]
def c1201 := leaf 7 0 [w22,w1,w3,w5,w2,w4,w6,w7]
def c1202 := leaf 7 1 [w373,w3,w5,w2,w4,w6,w7]
def c1203 := leaf 7 0 [w373,w42,w3,w5,w2,w4,w6,w7]
def c1204 := leaf 7 0 [w373,w1,w3,w5,w2,w4,w6,w7]
def c1205 := leaf 7 0 [w120,w1,w3,w5,w2,w4,w6,w7]
def c1206 := leaf 7 1 [w374,w3,w5,w2,w4,w6,w7]
def c1207 := leaf 7 0 [w374,w42,w3,w5,w2,w4,w6,w7]
def c1208 := leaf 7 0 [w374,w1,w3,w5,w2,w4,w6,w7]
def c1209 := leaf 7 0 [w264,w2,w3,w5,w1,w4,w6,w7]
def c1210 := leaf 7 1 [w375,w3,w5,w1,w4,w6,w7]
def c1211 := leaf 7 0 [w375,w42,w3,w5,w1,w4,w6,w7]
def c1212 := leaf 7 0 [w375,w2,w3,w5,w1,w4,w6,w7]
def c1213 := leaf 7 0 [w376,w2,w3,w5,w1,w4,w6,w7]
def c1214 := leaf 7 1 [w377,w3,w5,w1,w4,w6,w7]
def c1215 := leaf 7 0 [w377,w42,w3,w5,w1,w4,w6,w7]
def c1216 := leaf 7 0 [w377,w2,w3,w5,w1,w4,w6,w7]
def c1217 := leaf 7 0 [w342,w4,w3,w5,w1,w2,w6,w7]
def c1218 := leaf 7 0 [w378,w4,w3,w5,w1,w2,w6,w7]
def c1219 := leaf 7 0 [w379,w4,w3,w5,w1,w2,w6,w7]
def c1220 := leaf 7 0 [w380,w4,w3,w5,w1,w2,w6,w7]
def c1221 := leaf 7 0 [w381,w6,w3,w5,w1,w2,w4,w7]
def c1222 := leaf 7 0 [w382,w6,w3,w5,w1,w2,w4,w7]
def c1223 := leaf 7 0 [w383,w6,w3,w5,w1,w2,w4,w7]
def c1224 := leaf 7 0 [w384,w6,w3,w5,w1,w2,w4,w7]
def c1225 := leaf 7 0 [w385,w7,w3,w5,w1,w2,w4,w6]
def c1226 := leaf 7 0 [w386,w7,w3,w5,w1,w2,w4,w6]
def c1227 := leaf 7 0 [w387,w7,w3,w5,w1,w2,w4,w6]
def c1228 := leaf 7 0 [w388,w7,w3,w5,w1,w2,w4,w6]
def c1229 := leaf 7 0 [w43,w3,w42,w1,w2,w4,w6,w7]
def c1230 := leaf 7 0 [w43,w5,w42,w1,w2,w4,w6,w7]
def c1231 := leaf 7 0 [w44,w5,w42,w1,w2,w4,w6,w7]
def c1232 := leaf 7 0 [w45,w3,w42,w1,w2,w4,w6,w7]
def c1233 := leaf 7 0 [w12,w3,w42,w5,w2,w4,w6,w7]
def c1234 := leaf 7 0 [w13,w3,w42,w5,w2,w4,w6,w7]
def c1235 := leaf 7 0 [w101,w5,w42,w3,w2,w4,w6,w7]
def c1236 := leaf 7 0 [w102,w5,w42,w3,w2,w4,w6,w7]
def c1237 := leaf 7 0 [w86,w7,w42,w3,w1,w2,w4,w6]
def c1238 := leaf 7 0 [w89,w7,w42,w3,w1,w2,w4,w6]
def c1239 := leaf 7 0 [w108,w7,w42,w3,w5,w2,w4,w6]
def c1240 := leaf 7 0 [w111,w7,w42,w3,w5,w2,w4,w6]
def c1194 := node 7 1 [w42,w3,w5,w1,w2,w4,w6,w7] [c1195,c1196,c1197,c1198,c1199,c1200,c1201,c1202,c1203,c1204,c1205,c1206,c1207,c1208,c1209,c1210,c1211,c1212,c1213,c1214,c1215,c1216,c1217,c1218,c1219,c1220,c1221,c1222,c1223,c1224,c1225,c1226,c1227,c1228,c1229,c1230,c1231,c1232,c1233,c1234,c1235,c1236,c1237,c1238,c1239,c1240]
def c1242 := leaf 7 0 [w45,w43,w5,w1,w2,w4,w6,w7]
def c1243 := leaf 7 0 [w45,w3,w5,w1,w2,w4,w6,w7]
def c1244 := leaf 7 0 [w44,w43,w3,w1,w2,w4,w6,w7]
def c1245 := leaf 7 0 [w44,w5,w3,w1,w2,w4,w6,w7]
def c1246 := leaf 7 1 [w389,w3,w5,w2,w4,w6,w7]
def c1247 := leaf 7 0 [w389,w43,w3,w5,w2,w4,w6,w7]
def c1248 := leaf 7 0 [w389,w1,w3,w5,w2,w4,w6,w7]
def c1249 := leaf 7 0 [w156,w1,w3,w5,w2,w4,w6,w7]
def c1250 := leaf 7 1 [w390,w3,w5,w2,w4,w6,w7]
def c1251 := leaf 7 0 [w390,w43,w3,w5,w2,w4,w6,w7]
def c1252 := leaf 7 0 [w390,w1,w3,w5,w2,w4,w6,w7]
def c1253 := leaf 7 0 [w174,w1,w3,w5,w2,w4,w6,w7]
def c1254 := leaf 7 0 [w391,w2,w3,w5,w1,w4,w6,w7]
def c1255 := leaf 7 0 [w249,w2,w3,w5,w1,w4,w6,w7]
def c1256 := leaf 7 0 [w392,w2,w3,w5,w1,w4,w6,w7]
def c1257 := leaf 7 0 [w393,w2,w3,w5,w1,w4,w6,w7]
def c1258 := leaf 7 0 [w394,w4,w3,w5,w1,w2,w6,w7]
def c1259 := leaf 7 0 [w395,w4,w3,w5,w1,w2,w6,w7]
def c1260 := leaf 7 0 [w396,w4,w3,w5,w1,w2,w6,w7]
def c1261 := leaf 7 0 [w363,w4,w3,w5,w1,w2,w6,w7]
def c1262 := leaf 7 0 [w397,w6,w3,w5,w1,w2,w4,w7]
def c1263 := leaf 7 0 [w398,w6,w3,w5,w1,w2,w4,w7]
def c1264 := leaf 7 0 [w399,w6,w3,w5,w1,w2,w4,w7]
def c1265 := leaf 7 0 [w400,w6,w3,w5,w1,w2,w4,w7]
def c1266 := leaf 7 0 [w401,w7,w3,w5,w1,w2,w4,w6]
def c1267 := leaf 7 0 [w402,w7,w3,w5,w1,w2,w4,w6]
def c1268 := leaf 7 0 [w403,w7,w3,w5,w1,w2,w4,w6]
def c1269 := leaf 7 0 [w404,w7,w3,w5,w1,w2,w4,w6]
def c1270 := leaf 7 0 [w42,w3,w43,w1,w2,w4,w6,w7]
def c1271 := leaf 7 0 [w42,w5,w43,w1,w2,w4,w6,w7]
def c1272 := leaf 7 0 [w44,w3,w43,w1,w2,w4,w6,w7]
def c1273 := leaf 7 0 [w45,w5,w43,w1,w2,w4,w6,w7]
def c1274 := leaf 7 0 [w12,w3,w43,w5,w2,w4,w6,w7]
def c1275 := leaf 7 0 [w13,w3,w43,w5,w2,w4,w6,w7]
def c1276 := leaf 7 0 [w35,w2,w43,w5,w1,w4,w6,w7]
def c1277 := leaf 7 0 [w36,w2,w43,w5,w1,w4,w6,w7]
def c1278 := leaf 7 0 [w38,w4,w43,w5,w1,w2,w6,w7]
def c1279 := leaf 7 0 [w41,w4,w43,w5,w1,w2,w6,w7]
def c1280 := leaf 7 0 [w46,w6,w43,w5,w1,w2,w4,w7]
def c1281 := leaf 7 0 [w49,w6,w43,w5,w1,w2,w4,w7]
def c1282 := leaf 7 0 [w51,w7,w43,w5,w1,w2,w4,w6]
def c1283 := leaf 7 0 [w52,w7,w43,w5,w1,w2,w4,w6]
def c1284 := leaf 7 1 [w101,w43,w3,w2,w4,w6,w7]
def c1285 := leaf 7 0 [w101,w5,w43,w3,w2,w4,w6,w7]
def c1286 := leaf 7 0 [w101,w1,w43,w3,w2,w4,w6,w7]
def c1287 := leaf 7 0 [w103,w1,w43,w3,w2,w4,w6,w7]
def c1288 := leaf 7 0 [w102,w5,w43,w3,w2,w4,w6,w7]
def c1289 := leaf 7 0 [w86,w7,w43,w3,w1,w2,w4,w6]
def c1290 := leaf 7 0 [w89,w7,w43,w3,w1,w2,w4,w6]
def c1291 := leaf 7 0 [w108,w7,w43,w3,w5,w2,w4,w6]
def c1292 := leaf 7 0 [w111,w7,w43,w3,w5,w2,w4,w6]
def c1241 := node 7 1 [w43,w3,w5,w1,w2,w4,w6,w7] [c1242,c1243,c1195,c1244,c1245,c1198,c1246,c1247,c1248,c1249,c1250,c1251,c1252,c1253,c1254,c1255,c1256,c1257,c1258,c1259,c1260,c1261,c1262,c1263,c1264,c1265,c1266,c1267,c1268,c1269,c1270,c1271,c1272,c1273,c1274,c1275,c1276,c1277,c1278,c1279,c1280,c1281,c1282,c1283,c1284,c1285,c1286,c1287,c1288,c1289,c1290,c1291,c1292]
def c1294 := leaf 7 0 [w42,w44,w5,w1,w2,w4,w6,w7]
def c1295 := leaf 7 0 [w42,w3,w5,w1,w2,w4,w6,w7]
def c1296 := leaf 7 0 [w43,w44,w3,w1,w2,w4,w6,w7]
def c1297 := leaf 7 0 [w43,w5,w3,w1,w2,w4,w6,w7]
def c1298 := leaf 7 0 [w24,w44,w3,w5,w2,w4,w6,w7]
def c1299 := leaf 7 0 [w24,w1,w3,w5,w2,w4,w6,w7]
def c1300 := leaf 7 0 [w405,w1,w3,w5,w2,w4,w6,w7]
def c1301 := leaf 7 0 [w122,w44,w3,w5,w2,w4,w6,w7]
def c1302 := leaf 7 0 [w122,w1,w3,w5,w2,w4,w6,w7]
def c1303 := leaf 7 0 [w406,w1,w3,w5,w2,w4,w6,w7]
def c1304 := leaf 7 0 [w407,w2,w3,w5,w1,w4,w6,w7]
def c1305 := leaf 7 0 [w408,w2,w3,w5,w1,w4,w6,w7]
def c1306 := leaf 7 0 [w409,w2,w3,w5,w1,w4,w6,w7]
def c1307 := leaf 7 0 [w410,w2,w3,w5,w1,w4,w6,w7]
def c1308 := leaf 7 0 [w344,w4,w3,w5,w1,w2,w6,w7]
def c1309 := leaf 7 0 [w411,w4,w3,w5,w1,w2,w6,w7]
def c1310 := leaf 7 0 [w412,w4,w3,w5,w1,w2,w6,w7]
def c1311 := leaf 7 0 [w413,w4,w3,w5,w1,w2,w6,w7]
def c1312 := leaf 7 0 [w414,w6,w3,w5,w1,w2,w4,w7]
def c1313 := leaf 7 0 [w415,w6,w3,w5,w1,w2,w4,w7]
def c1314 := leaf 7 0 [w416,w6,w3,w5,w1,w2,w4,w7]
def c1315 := leaf 7 0 [w417,w6,w3,w5,w1,w2,w4,w7]
def c1316 := leaf 7 0 [w418,w7,w3,w5,w1,w2,w4,w6]
def c1317 := leaf 7 0 [w419,w7,w3,w5,w1,w2,w4,w6]
def c1318 := leaf 7 0 [w420,w7,w3,w5,w1,w2,w4,w6]
def c1319 := leaf 7 0 [w421,w7,w3,w5,w1,w2,w4,w6]
def c1320 := leaf 7 0 [w42,w5,w44,w1,w2,w4,w6,w7]
def c1321 := leaf 7 0 [w43,w3,w44,w1,w2,w4,w6,w7]
def c1322 := leaf 7 0 [w45,w3,w44,w1,w2,w4,w6,w7]
def c1323 := leaf 7 0 [w45,w5,w44,w1,w2,w4,w6,w7]
def c1324 := leaf 7 0 [w12,w3,w44,w5,w2,w4,w6,w7]
def c1325 := leaf 7 0 [w13,w3,w44,w5,w2,w4,w6,w7]
def c1326 := leaf 7 0 [w35,w2,w44,w5,w1,w4,w6,w7]
def c1327 := leaf 7 0 [w36,w2,w44,w5,w1,w4,w6,w7]
def c1328 := leaf 7 0 [w38,w4,w44,w5,w1,w2,w6,w7]
def c1329 := leaf 7 0 [w41,w4,w44,w5,w1,w2,w6,w7]
def c1330 := leaf 7 0 [w46,w6,w44,w5,w1,w2,w4,w7]
def c1331 := leaf 7 0 [w49,w6,w44,w5,w1,w2,w4,w7]
def c1332 := leaf 7 0 [w51,w7,w44,w5,w1,w2,w4,w6]
def c1333 := leaf 7 0 [w52,w7,w44,w5,w1,w2,w4,w6]
def c1334 := leaf 7 0 [w101,w5,w44,w3,w2,w4,w6,w7]
def c1335 := leaf 7 0 [w102,w5,w44,w3,w2,w4,w6,w7]
def c1336 := leaf 7 0 [w86,w7,w44,w3,w1,w2,w4,w6]
def c1337 := leaf 7 0 [w89,w7,w44,w3,w1,w2,w4,w6]
def c1338 := leaf 7 0 [w108,w7,w44,w3,w5,w2,w4,w6]
def c1339 := leaf 7 0 [w111,w7,w44,w3,w5,w2,w4,w6]
def c1293 := node 7 1 [w44,w3,w5,w1,w2,w4,w6,w7] [c1195,c1294,c1295,c1198,c1296,c1297,c419,c1298,c1299,c1300,c329,c1301,c1302,c1303,c1304,c1305,c1306,c1307,c1308,c1309,c1310,c1311,c1312,c1313,c1314,c1315,c1316,c1317,c1318,c1319,c1320,c1321,c1322,c1323,c1324,c1325,c1326,c1327,c1328,c1329,c1330,c1331,c1332,c1333,c1334,c1335,c1336,c1337,c1338,c1339]
def c1340 := leaf 8 1 [w45,w3,w5,w1,w2,w4,w6,w7]
def c1341 := leaf 8 1 [w46,w3,w6,w1,w2,w4,w5,w7]
def c1343 := leaf 7 0 [w49,w47,w6,w1,w2,w4,w5,w7]
def c1344 := leaf 7 0 [w49,w3,w6,w1,w2,w4,w5,w7]
def c1345 := leaf 7 0 [w11,w3,w6,w1,w2,w4,w5,w7]
def c1346 := leaf 7 0 [w48,w47,w3,w1,w2,w4,w5,w7]
def c1347 := leaf 7 0 [w48,w6,w3,w1,w2,w4,w5,w7]
def c1348 := leaf 7 0 [w11,w6,w3,w1,w2,w4,w5,w7]
def c1349 := leaf 7 1 [w422,w3,w6,w2,w4,w5,w7]
def c1350 := leaf 7 0 [w422,w47,w3,w6,w2,w4,w5,w7]
def c1351 := leaf 7 0 [w422,w1,w3,w6,w2,w4,w5,w7]
def c1352 := leaf 7 0 [w423,w1,w3,w6,w2,w4,w5,w7]
def c1353 := leaf 7 1 [w424,w3,w6,w2,w4,w5,w7]
def c1354 := leaf 7 0 [w424,w47,w3,w6,w2,w4,w5,w7]
def c1355 := leaf 7 0 [w424,w1,w3,w6,w2,w4,w5,w7]
def c1356 := leaf 7 0 [w193,w1,w3,w6,w2,w4,w5,w7]
def c1357 := leaf 7 1 [w425,w3,w6,w1,w4,w5,w7]
def c1358 := leaf 7 0 [w425,w47,w3,w6,w1,w4,w5,w7]
def c1359 := leaf 7 0 [w425,w2,w3,w6,w1,w4,w5,w7]
def c1360 := leaf 7 0 [w253,w2,w3,w6,w1,w4,w5,w7]
def c1361 := leaf 7 1 [w426,w3,w6,w1,w4,w5,w7]
def c1362 := leaf 7 0 [w426,w47,w3,w6,w1,w4,w5,w7]
def c1363 := leaf 7 0 [w426,w2,w3,w6,w1,w4,w5,w7]
def c1364 := leaf 7 0 [w427,w2,w3,w6,w1,w4,w5,w7]
def c1365 := leaf 7 1 [w428,w3,w6,w1,w2,w5,w7]
def c1366 := leaf 7 0 [w428,w47,w3,w6,w1,w2,w5,w7]
def c1367 := leaf 7 0 [w428,w4,w3,w6,w1,w2,w5,w7]
def c1368 := leaf 7 0 [w429,w4,w3,w6,w1,w2,w5,w7]
def c1369 := leaf 7 1 [w430,w3,w6,w1,w2,w5,w7]
def c1370 := leaf 7 0 [w430,w47,w3,w6,w1,w2,w5,w7]
def c1371 := leaf 7 0 [w430,w4,w3,w6,w1,w2,w5,w7]
def c1372 := leaf 7 0 [w367,w4,w3,w6,w1,w2,w5,w7]
def c1373 := leaf 7 0 [w431,w5,w3,w6,w1,w2,w4,w7]
def c1374 := leaf 7 0 [w398,w5,w3,w6,w1,w2,w4,w7]
def c1375 := leaf 7 0 [w432,w5,w3,w6,w1,w2,w4,w7]
def c1376 := leaf 7 0 [w433,w5,w3,w6,w1,w2,w4,w7]
def c1377 := leaf 7 0 [w434,w7,w3,w6,w1,w2,w4,w5]
def c1378 := leaf 7 0 [w435,w7,w3,w6,w1,w2,w4,w5]
def c1379 := leaf 7 0 [w436,w7,w3,w6,w1,w2,w4,w5]
def c1380 := leaf 7 0 [w437,w7,w3,w6,w1,w2,w4,w5]
def c1381 := leaf 7 0 [w46,w3,w47,w1,w2,w4,w5,w7]
def c1382 := leaf 7 0 [w46,w6,w47,w1,w2,w4,w5,w7]
def c1383 := leaf 7 0 [w48,w3,w47,w1,w2,w4,w5,w7]
def c1384 := leaf 7 0 [w49,w6,w47,w1,w2,w4,w5,w7]
def c1385 := leaf 7 0 [w12,w3,w47,w6,w2,w4,w5,w7]
def c1386 := leaf 7 0 [w13,w3,w47,w6,w2,w4,w5,w7]
def c1387 := leaf 7 0 [w35,w2,w47,w6,w1,w4,w5,w7]
def c1388 := leaf 7 0 [w36,w2,w47,w6,w1,w4,w5,w7]
def c1389 := leaf 7 0 [w101,w5,w47,w3,w6,w2,w4,w7]
def c1390 := leaf 7 0 [w102,w5,w47,w3,w6,w2,w4,w7]
def c1391 := leaf 7 0 [w108,w7,w47,w3,w6,w2,w4,w5]
def c1392 := leaf 7 0 [w111,w7,w47,w3,w6,w2,w4,w5]
def c1393 := leaf 7 0 [w86,w7,w47,w3,w6,w1,w2,w4]
def c1394 := leaf 7 0 [w89,w7,w47,w3,w6,w1,w2,w4]
def c1342 := node 7 1 [w47,w3,w6,w1,w2,w4,w5,w7] [c1343,c1344,c1345,c1346,c1347,c1348,c1349,c1350,c1351,c1352,c1353,c1354,c1355,c1356,c1357,c1358,c1359,c1360,c1361,c1362,c1363,c1364,c1365,c1366,c1367,c1368,c1369,c1370,c1371,c1372,c1373,c1374,c1375,c1376,c1377,c1378,c1379,c1380,c1381,c1382,c1383,c1384,c1385,c1386,c1387,c1388,c1389,c1390,c1391,c1392,c1393,c1394]
def c1395 := leaf 8 1 [w48,w3,w6,w1,w2,w4,w5,w7]
def c1396 := leaf 8 1 [w49,w3,w6,w1,w2,w4,w5,w7]
def c1398 := leaf 7 0 [w11,w3,w7,w1,w2,w4,w5,w6]
def c1399 := leaf 7 0 [w52,w50,w7,w1,w2,w4,w5,w6]
def c1400 := leaf 7 0 [w52,w3,w7,w1,w2,w4,w5,w6]
def c1401 := leaf 7 0 [w11,w7,w3,w1,w2,w4,w5,w6]
def c1402 := leaf 7 0 [w53,w50,w3,w1,w2,w4,w5,w6]
def c1403 := leaf 7 0 [w53,w7,w3,w1,w2,w4,w5,w6]
def c1404 := leaf 7 0 [w30,w50,w3,w7,w2,w4,w5,w6]
def c1405 := leaf 7 0 [w30,w1,w3,w7,w2,w4,w5,w6]
def c1406 := leaf 7 0 [w438,w1,w3,w7,w2,w4,w5,w6]
def c1407 := leaf 7 0 [w128,w50,w3,w7,w2,w4,w5,w6]
def c1408 := leaf 7 0 [w128,w1,w3,w7,w2,w4,w5,w6]
def c1409 := leaf 7 0 [w439,w1,w3,w7,w2,w4,w5,w6]
def c1410 := leaf 7 0 [w440,w2,w3,w7,w1,w4,w5,w6]
def c1411 := leaf 7 0 [w441,w2,w3,w7,w1,w4,w5,w6]
def c1412 := leaf 7 0 [w442,w2,w3,w7,w1,w4,w5,w6]
def c1413 := leaf 7 0 [w443,w2,w3,w7,w1,w4,w5,w6]
def c1414 := leaf 7 0 [w350,w4,w3,w7,w1,w2,w5,w6]
def c1415 := leaf 7 0 [w444,w4,w3,w7,w1,w2,w5,w6]
def c1416 := leaf 7 0 [w445,w4,w3,w7,w1,w2,w5,w6]
def c1417 := leaf 7 0 [w446,w4,w3,w7,w1,w2,w5,w6]
def c1418 := leaf 7 0 [w385,w5,w3,w7,w1,w2,w4,w6]
def c1419 := leaf 7 0 [w447,w5,w3,w7,w1,w2,w4,w6]
def c1420 := leaf 7 0 [w418,w5,w3,w7,w1,w2,w4,w6]
def c1421 := leaf 7 0 [w448,w5,w3,w7,w1,w2,w4,w6]
def c1422 := leaf 7 0 [w449,w6,w3,w7,w1,w2,w4,w5]
def c1423 := leaf 7 0 [w450,w6,w3,w7,w1,w2,w4,w5]
def c1424 := leaf 7 0 [w451,w6,w3,w7,w1,w2,w4,w5]
def c1425 := leaf 7 0 [w452,w6,w3,w7,w1,w2,w4,w5]
def c1426 := leaf 7 0 [w51,w3,w50,w1,w2,w4,w5,w6]
def c1427 := leaf 7 0 [w51,w7,w50,w1,w2,w4,w5,w6]
def c1428 := leaf 7 0 [w52,w7,w50,w1,w2,w4,w5,w6]
def c1429 := leaf 7 0 [w53,w3,w50,w1,w2,w4,w5,w6]
def c1430 := leaf 7 0 [w12,w3,w50,w7,w2,w4,w5,w6]
def c1431 := leaf 7 0 [w13,w3,w50,w7,w2,w4,w5,w6]
def c1432 := leaf 7 0 [w35,w2,w50,w7,w1,w4,w5,w6]
def c1433 := leaf 7 0 [w36,w2,w50,w7,w1,w4,w5,w6]
def c1434 := leaf 7 0 [w38,w4,w50,w7,w1,w2,w5,w6]
def c1435 := leaf 7 0 [w41,w4,w50,w7,w1,w2,w5,w6]
def c1436 := leaf 7 0 [w46,w6,w50,w7,w1,w2,w4,w5]
def c1437 := leaf 7 0 [w49,w6,w50,w7,w1,w2,w4,w5]
def c1438 := leaf 7 0 [w108,w7,w50,w3,w2,w4,w5,w6]
def c1439 := leaf 7 0 [w111,w7,w50,w3,w2,w4,w5,w6]
def c1440 := leaf 7 0 [w86,w7,w50,w3,w1,w2,w4,w6]
def c1441 := leaf 7 0 [w89,w7,w50,w3,w1,w2,w4,w6]
def c1442 := leaf 7 0 [w101,w5,w50,w3,w7,w2,w4,w6]
def c1443 := leaf 7 0 [w102,w5,w50,w3,w7,w2,w4,w6]
def c1397 := node 7 1 [w50,w3,w7,w1,w2,w4,w5,w6] [c1398,c1399,c1400,c1401,c1402,c1403,c566,c1404,c1405,c1406,c719,c1407,c1408,c1409,c1410,c1411,c1412,c1413,c1414,c1415,c1416,c1417,c1418,c1419,c1420,c1421,c1422,c1423,c1424,c1425,c1426,c1427,c1428,c1429,c1430,c1431,c1432,c1433,c1434,c1435,c1436,c1437,c1438,c1439,c1440,c1441,c1442,c1443]
def c1445 := leaf 7 0 [w53,w51,w7,w1,w2,w4,w5,w6]
def c1446 := leaf 7 0 [w53,w3,w7,w1,w2,w4,w5,w6]
def c1447 := leaf 7 0 [w52,w51,w3,w1,w2,w4,w5,w6]
def c1448 := leaf 7 0 [w52,w7,w3,w1,w2,w4,w5,w6]
def c1449 := leaf 7 1 [w453,w3,w7,w2,w4,w5,w6]
def c1450 := leaf 7 0 [w453,w51,w3,w7,w2,w4,w5,w6]
def c1451 := leaf 7 0 [w453,w1,w3,w7,w2,w4,w5,w6]
def c1452 := leaf 7 0 [w454,w1,w3,w7,w2,w4,w5,w6]
def c1453 := leaf 7 1 [w455,w3,w7,w2,w4,w5,w6]
def c1454 := leaf 7 0 [w455,w51,w3,w7,w2,w4,w5,w6]
def c1455 := leaf 7 0 [w455,w1,w3,w7,w2,w4,w5,w6]
def c1456 := leaf 7 0 [w456,w1,w3,w7,w2,w4,w5,w6]
def c1457 := leaf 7 0 [w457,w2,w3,w7,w1,w4,w5,w6]
def c1458 := leaf 7 0 [w257,w2,w3,w7,w1,w4,w5,w6]
def c1459 := leaf 7 0 [w458,w2,w3,w7,w1,w4,w5,w6]
def c1460 := leaf 7 0 [w324,w2,w3,w7,w1,w4,w5,w6]
def c1461 := leaf 7 0 [w459,w4,w3,w7,w1,w2,w5,w6]
def c1462 := leaf 7 0 [w460,w4,w3,w7,w1,w2,w5,w6]
def c1463 := leaf 7 0 [w461,w4,w3,w7,w1,w2,w5,w6]
def c1464 := leaf 7 0 [w371,w4,w3,w7,w1,w2,w5,w6]
def c1465 := leaf 7 1 [w462,w3,w7,w1,w2,w4,w6]
def c1466 := leaf 7 0 [w462,w51,w3,w7,w1,w2,w4,w6]
def c1467 := leaf 7 0 [w462,w5,w3,w7,w1,w2,w4,w6]
def c1468 := leaf 7 0 [w402,w5,w3,w7,w1,w2,w4,w6]
def c1469 := leaf 7 1 [w463,w3,w7,w1,w2,w4,w6]
def c1470 := leaf 7 0 [w463,w51,w3,w7,w1,w2,w4,w6]
def c1471 := leaf 7 0 [w463,w5,w3,w7,w1,w2,w4,w6]
def c1472 := leaf 7 0 [w464,w5,w3,w7,w1,w2,w4,w6]
def c1473 := leaf 7 0 [w465,w6,w3,w7,w1,w2,w4,w5]
def c1474 := leaf 7 0 [w435,w6,w3,w7,w1,w2,w4,w5]
def c1475 := leaf 7 0 [w466,w6,w3,w7,w1,w2,w4,w5]
def c1476 := leaf 7 0 [w467,w6,w3,w7,w1,w2,w4,w5]
def c1477 := leaf 7 0 [w50,w3,w51,w1,w2,w4,w5,w6]
def c1478 := leaf 7 0 [w50,w7,w51,w1,w2,w4,w5,w6]
def c1479 := leaf 7 0 [w52,w3,w51,w1,w2,w4,w5,w6]
def c1480 := leaf 7 0 [w53,w7,w51,w1,w2,w4,w5,w6]
def c1481 := leaf 7 0 [w12,w3,w51,w7,w2,w4,w5,w6]
def c1482 := leaf 7 0 [w13,w3,w51,w7,w2,w4,w5,w6]
def c1483 := leaf 7 0 [w43,w5,w51,w7,w1,w2,w4,w6]
def c1484 := leaf 7 0 [w44,w5,w51,w7,w1,w2,w4,w6]
def c1485 := leaf 7 0 [w108,w7,w51,w3,w2,w4,w5,w6]
def c1486 := leaf 7 0 [w111,w7,w51,w3,w2,w4,w5,w6]
def c1487 := leaf 7 0 [w86,w7,w51,w3,w1,w2,w4,w6]
def c1488 := leaf 7 0 [w89,w7,w51,w3,w1,w2,w4,w6]
def c1489 := leaf 7 0 [w101,w5,w51,w3,w7,w2,w4,w6]
def c1490 := leaf 7 0 [w102,w5,w51,w3,w7,w2,w4,w6]
def c1444 := node 7 1 [w51,w3,w7,w1,w2,w4,w5,w6] [c1445,c1446,c1398,c1447,c1448,c1401,c1449,c1450,c1451,c1452,c1453,c1454,c1455,c1456,c1457,c1458,c1459,c1460,c1461,c1462,c1463,c1464,c1465,c1466,c1467,c1468,c1469,c1470,c1471,c1472,c1473,c1474,c1475,c1476,c1477,c1478,c1479,c1480,c1481,c1482,c1483,c1484,c1485,c1486,c1487,c1488,c1489,c1490]
def c1492 := leaf 7 0 [w50,w52,w7,w1,w2,w4,w5,w6]
def c1493 := leaf 7 0 [w50,w3,w7,w1,w2,w4,w5,w6]
def c1494 := leaf 7 0 [w51,w52,w3,w1,w2,w4,w5,w6]
def c1495 := leaf 7 0 [w51,w7,w3,w1,w2,w4,w5,w6]
def c1496 := leaf 7 0 [w32,w1,w3,w7,w2,w4,w5,w6]
def c1497 := leaf 7 1 [w468,w3,w7,w2,w4,w5,w6]
def c1498 := leaf 7 0 [w468,w52,w3,w7,w2,w4,w5,w6]
def c1499 := leaf 7 0 [w468,w1,w3,w7,w2,w4,w5,w6]
def c1500 := leaf 7 0 [w130,w1,w3,w7,w2,w4,w5,w6]
def c1501 := leaf 7 1 [w469,w3,w7,w2,w4,w5,w6]
def c1502 := leaf 7 0 [w469,w52,w3,w7,w2,w4,w5,w6]
def c1503 := leaf 7 0 [w469,w1,w3,w7,w2,w4,w5,w6]
def c1504 := leaf 7 0 [w322,w2,w3,w7,w1,w4,w5,w6]
def c1505 := leaf 7 1 [w470,w3,w7,w1,w4,w5,w6]
def c1506 := leaf 7 0 [w470,w52,w3,w7,w1,w4,w5,w6]
def c1507 := leaf 7 0 [w470,w2,w3,w7,w1,w4,w5,w6]
def c1508 := leaf 7 0 [w305,w2,w3,w7,w1,w4,w5,w6]
def c1509 := leaf 7 1 [w471,w3,w7,w1,w4,w5,w6]
def c1510 := leaf 7 0 [w471,w52,w3,w7,w1,w4,w5,w6]
def c1511 := leaf 7 0 [w471,w2,w3,w7,w1,w4,w5,w6]
def c1512 := leaf 7 0 [w352,w4,w3,w7,w1,w2,w5,w6]
def c1513 := leaf 7 0 [w472,w4,w3,w7,w1,w2,w5,w6]
def c1514 := leaf 7 0 [w473,w4,w3,w7,w1,w2,w5,w6]
def c1515 := leaf 7 0 [w474,w4,w3,w7,w1,w2,w5,w6]
def c1516 := leaf 7 0 [w387,w5,w3,w7,w1,w2,w4,w6]
def c1517 := leaf 7 1 [w475,w3,w7,w1,w2,w4,w6]
def c1518 := leaf 7 0 [w475,w52,w3,w7,w1,w2,w4,w6]
def c1519 := leaf 7 0 [w475,w5,w3,w7,w1,w2,w4,w6]
def c1520 := leaf 7 0 [w420,w5,w3,w7,w1,w2,w4,w6]
def c1521 := leaf 7 1 [w476,w3,w7,w1,w2,w4,w6]
def c1522 := leaf 7 0 [w476,w52,w3,w7,w1,w2,w4,w6]
def c1523 := leaf 7 0 [w476,w5,w3,w7,w1,w2,w4,w6]
def c1524 := leaf 7 0 [w477,w6,w3,w7,w1,w2,w4,w5]
def c1525 := leaf 7 0 [w478,w6,w3,w7,w1,w2,w4,w5]
def c1526 := leaf 7 0 [w479,w6,w3,w7,w1,w2,w4,w5]
def c1527 := leaf 7 0 [w480,w6,w3,w7,w1,w2,w4,w5]
def c1528 := leaf 7 0 [w50,w7,w52,w1,w2,w4,w5,w6]
def c1529 := leaf 7 0 [w51,w3,w52,w1,w2,w4,w5,w6]
def c1530 := leaf 7 0 [w53,w3,w52,w1,w2,w4,w5,w6]
def c1531 := leaf 7 0 [w53,w7,w52,w1,w2,w4,w5,w6]
def c1532 := leaf 7 0 [w12,w3,w52,w7,w2,w4,w5,w6]
def c1533 := leaf 7 0 [w13,w3,w52,w7,w2,w4,w5,w6]
def c1534 := leaf 7 0 [w43,w5,w52,w7,w1,w2,w4,w6]
def c1535 := leaf 7 0 [w44,w5,w52,w7,w1,w2,w4,w6]
def c1536 := leaf 7 0 [w108,w7,w52,w3,w2,w4,w5,w6]
def c1537 := leaf 7 0 [w111,w7,w52,w3,w2,w4,w5,w6]
def c1538 := leaf 7 0 [w86,w7,w52,w3,w1,w2,w4,w6]
def c1539 := leaf 7 0 [w89,w7,w52,w3,w1,w2,w4,w6]
def c1540 := leaf 7 0 [w101,w5,w52,w3,w7,w2,w4,w6]
def c1541 := leaf 7 0 [w102,w5,w52,w3,w7,w2,w4,w6]
def c1491 := node 7 1 [w52,w3,w7,w1,w2,w4,w5,w6] [c1398,c1492,c1493,c1401,c1494,c1495,c1496,c1497,c1498,c1499,c1500,c1501,c1502,c1503,c1504,c1505,c1506,c1507,c1508,c1509,c1510,c1511,c1512,c1513,c1514,c1515,c1516,c1517,c1518,c1519,c1520,c1521,c1522,c1523,c1524,c1525,c1526,c1527,c1528,c1529,c1530,c1531,c1532,c1533,c1534,c1535,c1536,c1537,c1538,c1539,c1540,c1541]
def c1543 := leaf 7 0 [w51,w53,w7,w1,w2,w4,w5,w6]
def c1544 := leaf 7 0 [w51,w3,w7,w1,w2,w4,w5,w6]
def c1545 := leaf 7 0 [w50,w53,w3,w1,w2,w4,w5,w6]
def c1546 := leaf 7 0 [w50,w7,w3,w1,w2,w4,w5,w6]
def c1547 := leaf 7 0 [w211,w1,w3,w7,w2,w4,w5,w6]
def c1548 := leaf 7 1 [w481,w3,w7,w2,w4,w5,w6]
def c1549 := leaf 7 0 [w481,w53,w3,w7,w2,w4,w5,w6]
def c1550 := leaf 7 0 [w481,w1,w3,w7,w2,w4,w5,w6]
def c1551 := leaf 7 0 [w228,w1,w3,w7,w2,w4,w5,w6]
def c1552 := leaf 7 1 [w482,w3,w7,w2,w4,w5,w6]
def c1553 := leaf 7 0 [w482,w53,w3,w7,w2,w4,w5,w6]
def c1554 := leaf 7 0 [w482,w1,w3,w7,w2,w4,w5,w6]
def c1555 := leaf 7 0 [w483,w2,w3,w7,w1,w4,w5,w6]
def c1556 := leaf 7 0 [w484,w2,w3,w7,w1,w4,w5,w6]
def c1557 := leaf 7 0 [w259,w2,w3,w7,w1,w4,w5,w6]
def c1558 := leaf 7 0 [w485,w2,w3,w7,w1,w4,w5,w6]
def c1559 := leaf 7 0 [w369,w4,w3,w7,w1,w2,w5,w6]
def c1560 := leaf 7 1 [w486,w3,w7,w1,w2,w5,w6]
def c1561 := leaf 7 0 [w486,w53,w3,w7,w1,w2,w5,w6]
def c1562 := leaf 7 0 [w486,w4,w3,w7,w1,w2,w5,w6]
def c1563 := leaf 7 0 [w487,w4,w3,w7,w1,w2,w5,w6]
def c1564 := leaf 7 1 [w488,w3,w7,w1,w2,w5,w6]
def c1565 := leaf 7 0 [w488,w53,w3,w7,w1,w2,w5,w6]
def c1566 := leaf 7 0 [w488,w4,w3,w7,w1,w2,w5,w6]
def c1567 := leaf 7 0 [w489,w5,w3,w7,w1,w2,w4,w6]
def c1568 := leaf 7 0 [w490,w5,w3,w7,w1,w2,w4,w6]
def c1569 := leaf 7 0 [w404,w5,w3,w7,w1,w2,w4,w6]
def c1570 := leaf 7 0 [w491,w5,w3,w7,w1,w2,w4,w6]
def c1571 := leaf 7 0 [w492,w6,w3,w7,w1,w2,w4,w5]
def c1572 := leaf 7 0 [w493,w6,w3,w7,w1,w2,w4,w5]
def c1573 := leaf 7 0 [w437,w6,w3,w7,w1,w2,w4,w5]
def c1574 := leaf 7 0 [w494,w6,w3,w7,w1,w2,w4,w5]
def c1575 := leaf 7 0 [w50,w3,w53,w1,w2,w4,w5,w6]
def c1576 := leaf 7 0 [w51,w7,w53,w1,w2,w4,w5,w6]
def c1577 := leaf 7 0 [w52,w3,w53,w1,w2,w4,w5,w6]
def c1578 := leaf 7 0 [w52,w7,w53,w1,w2,w4,w5,w6]
def c1579 := leaf 7 0 [w12,w3,w53,w7,w2,w4,w5,w6]
def c1580 := leaf 7 0 [w13,w3,w53,w7,w2,w4,w5,w6]
def c1581 := leaf 7 0 [w35,w2,w53,w7,w1,w4,w5,w6]
def c1582 := leaf 7 0 [w36,w2,w53,w7,w1,w4,w5,w6]
def c1583 := leaf 7 0 [w38,w4,w53,w7,w1,w2,w5,w6]
def c1584 := leaf 7 0 [w41,w4,w53,w7,w1,w2,w5,w6]
def c1585 := leaf 7 0 [w46,w6,w53,w7,w1,w2,w4,w5]
def c1586 := leaf 7 0 [w49,w6,w53,w7,w1,w2,w4,w5]
def c1587 := leaf 7 0 [w108,w7,w53,w3,w2,w4,w5,w6]
def c1588 := leaf 7 0 [w111,w7,w53,w3,w2,w4,w5,w6]
def c1589 := leaf 7 0 [w86,w7,w53,w3,w1,w2,w4,w6]
def c1590 := leaf 7 0 [w89,w7,w53,w3,w1,w2,w4,w6]
def c1591 := leaf 7 0 [w101,w5,w53,w3,w7,w2,w4,w6]
def c1592 := leaf 7 0 [w102,w5,w53,w3,w7,w2,w4,w6]
def c1542 := node 7 1 [w53,w3,w7,w1,w2,w4,w5,w6] [c1398,c1543,c1544,c1401,c1545,c1546,c1547,c1548,c1549,c1550,c1551,c1552,c1553,c1554,c1555,c1556,c1557,c1558,c1559,c1560,c1561,c1562,c1563,c1564,c1565,c1566,c1567,c1568,c1569,c1570,c1571,c1572,c1573,c1574,c1575,c1576,c1577,c1578,c1579,c1580,c1581,c1582,c1583,c1584,c1585,c1586,c1587,c1588,c1589,c1590,c1591,c1592]
def c1593 := leaf 8 1 [w70,w4,w5,w1,w2,w3,w6,w7]
def c1594 := leaf 8 1 [w71,w4,w5,w1,w2,w3,w6,w7]
def c1595 := leaf 8 1 [w72,w4,w5,w1,w2,w3,w6,w7]
def c1597 := leaf 7 0 [w11,w4,w5,w1,w2,w3,w6,w7]
def c1598 := leaf 7 0 [w71,w73,w5,w1,w2,w3,w6,w7]
def c1599 := leaf 7 0 [w71,w4,w5,w1,w2,w3,w6,w7]
def c1600 := leaf 7 0 [w11,w5,w4,w1,w2,w3,w6,w7]
def c1601 := leaf 7 0 [w70,w73,w4,w1,w2,w3,w6,w7]
def c1602 := leaf 7 0 [w70,w5,w4,w1,w2,w3,w6,w7]
def c1603 := leaf 7 0 [w495,w1,w4,w5,w2,w3,w6,w7]
def c1604 := leaf 7 1 [w496,w4,w5,w2,w3,w6,w7]
def c1605 := leaf 7 0 [w496,w73,w4,w5,w2,w3,w6,w7]
def c1606 := leaf 7 0 [w496,w1,w4,w5,w2,w3,w6,w7]
def c1607 := leaf 7 0 [w142,w1,w4,w5,w2,w3,w6,w7]
def c1608 := leaf 7 1 [w497,w4,w5,w2,w3,w6,w7]
def c1609 := leaf 7 0 [w497,w73,w4,w5,w2,w3,w6,w7]
def c1610 := leaf 7 0 [w497,w1,w4,w5,w2,w3,w6,w7]
def c1611 := leaf 7 0 [w270,w2,w4,w5,w1,w3,w6,w7]
def c1612 := leaf 7 1 [w498,w4,w5,w1,w3,w6,w7]
def c1613 := leaf 7 0 [w498,w73,w4,w5,w1,w3,w6,w7]
def c1614 := leaf 7 0 [w498,w2,w4,w5,w1,w3,w6,w7]
def c1615 := leaf 7 0 [w499,w2,w4,w5,w1,w3,w6,w7]
def c1616 := leaf 7 1 [w500,w4,w5,w1,w3,w6,w7]
def c1617 := leaf 7 0 [w500,w73,w4,w5,w1,w3,w6,w7]
def c1618 := leaf 7 0 [w500,w2,w4,w5,w1,w3,w6,w7]
def c1619 := leaf 7 0 [w379,w3,w4,w5,w1,w2,w6,w7]
def c1620 := leaf 7 1 [w501,w4,w5,w1,w2,w6,w7]
def c1621 := leaf 7 0 [w501,w73,w4,w5,w1,w2,w6,w7]
def c1622 := leaf 7 0 [w501,w3,w4,w5,w1,w2,w6,w7]
def c1623 := leaf 7 0 [w502,w3,w4,w5,w1,w2,w6,w7]
def c1624 := leaf 7 1 [w503,w4,w5,w1,w2,w6,w7]
def c1625 := leaf 7 0 [w503,w73,w4,w5,w1,w2,w6,w7]
def c1626 := leaf 7 0 [w503,w3,w4,w5,w1,w2,w6,w7]
def c1627 := leaf 7 0 [w504,w6,w4,w5,w1,w2,w3,w7]
def c1628 := leaf 7 1 [w505,w4,w5,w1,w2,w3,w7]
def c1629 := leaf 7 0 [w505,w73,w4,w5,w1,w2,w3,w7]
def c1630 := leaf 7 0 [w505,w6,w4,w5,w1,w2,w3,w7]
def c1631 := leaf 7 0 [w506,w6,w4,w5,w1,w2,w3,w7]
def c1632 := leaf 7 1 [w507,w4,w5,w1,w2,w3,w7]
def c1633 := leaf 7 0 [w507,w73,w4,w5,w1,w2,w3,w7]
def c1634 := leaf 7 0 [w507,w6,w4,w5,w1,w2,w3,w7]
def c1635 := leaf 7 0 [w508,w7,w4,w5,w1,w2,w3,w6]
def c1636 := leaf 7 0 [w509,w7,w4,w5,w1,w2,w3,w6]
def c1637 := leaf 7 0 [w510,w7,w4,w5,w1,w2,w3,w6]
def c1638 := leaf 7 0 [w511,w7,w4,w5,w1,w2,w3,w6]
def c1639 := leaf 7 0 [w70,w4,w73,w1,w2,w3,w6,w7]
def c1640 := leaf 7 0 [w71,w5,w73,w1,w2,w3,w6,w7]
def c1641 := leaf 7 0 [w72,w4,w73,w1,w2,w3,w6,w7]
def c1642 := leaf 7 0 [w72,w5,w73,w1,w2,w3,w6,w7]
def c1643 := leaf 7 0 [w101,w5,w73,w4,w2,w3,w6,w7]
def c1644 := leaf 7 0 [w102,w5,w73,w4,w2,w3,w6,w7]
def c1645 := leaf 7 0 [w86,w7,w73,w4,w1,w2,w3,w6]
def c1646 := leaf 7 0 [w89,w7,w73,w4,w1,w2,w3,w6]
def c1647 := leaf 7 0 [w12,w3,w73,w4,w5,w2,w6,w7]
def c1648 := leaf 7 0 [w13,w3,w73,w4,w5,w2,w6,w7]
def c1649 := leaf 7 0 [w108,w7,w73,w4,w5,w2,w3,w6]
def c1650 := leaf 7 0 [w111,w7,w73,w4,w5,w2,w3,w6]
def c1596 := node 7 1 [w73,w4,w5,w1,w2,w3,w6,w7] [c1597,c1598,c1599,c1600,c1601,c1602,c1603,c1604,c1605,c1606,c1607,c1608,c1609,c1610,c1611,c1612,c1613,c1614,c1615,c1616,c1617,c1618,c1619,c1620,c1621,c1622,c1623,c1624,c1625,c1626,c1627,c1628,c1629,c1630,c1631,c1632,c1633,c1634,c1635,c1636,c1637,c1638,c1639,c1640,c1641,c1642,c1643,c1644,c1645,c1646,c1647,c1648,c1649,c1650]
def c1652 := leaf 7 0 [w11,w4,w6,w1,w2,w3,w5,w7]
def c1653 := leaf 7 0 [w76,w74,w6,w1,w2,w3,w5,w7]
def c1654 := leaf 7 0 [w76,w4,w6,w1,w2,w3,w5,w7]
def c1655 := leaf 7 0 [w11,w6,w4,w1,w2,w3,w5,w7]
def c1656 := leaf 7 0 [w77,w74,w4,w1,w2,w3,w5,w7]
def c1657 := leaf 7 0 [w77,w6,w4,w1,w2,w3,w5,w7]
def c1658 := leaf 7 0 [w512,w1,w4,w6,w2,w3,w5,w7]
def c1659 := leaf 7 1 [w513,w4,w6,w2,w3,w5,w7]
def c1660 := leaf 7 0 [w513,w74,w4,w6,w2,w3,w5,w7]
def c1661 := leaf 7 0 [w513,w1,w4,w6,w2,w3,w5,w7]
def c1662 := leaf 7 0 [w514,w1,w4,w6,w2,w3,w5,w7]
def c1663 := leaf 7 1 [w515,w4,w6,w2,w3,w5,w7]
def c1664 := leaf 7 0 [w515,w74,w4,w6,w2,w3,w5,w7]
def c1665 := leaf 7 0 [w515,w1,w4,w6,w2,w3,w5,w7]
def c1666 := leaf 7 0 [w288,w2,w4,w6,w1,w3,w5,w7]
def c1667 := leaf 7 0 [w516,w2,w4,w6,w1,w3,w5,w7]
def c1668 := leaf 7 0 [w517,w2,w4,w6,w1,w3,w5,w7]
def c1669 := leaf 7 0 [w518,w2,w4,w6,w1,w3,w5,w7]
def c1670 := leaf 7 0 [w346,w3,w4,w6,w1,w2,w5,w7]
def c1671 := leaf 7 0 [w519,w3,w4,w6,w1,w2,w5,w7]
def c1672 := leaf 7 0 [w365,w3,w4,w6,w1,w2,w5,w7]
def c1673 := leaf 7 0 [w520,w3,w4,w6,w1,w2,w5,w7]
def c1674 := leaf 7 0 [w521,w5,w4,w6,w1,w2,w3,w7]
def c1675 := leaf 7 0 [w522,w5,w4,w6,w1,w2,w3,w7]
def c1676 := leaf 7 0 [w523,w5,w4,w6,w1,w2,w3,w7]
def c1677 := leaf 7 0 [w524,w5,w4,w6,w1,w2,w3,w7]
def c1678 := leaf 7 0 [w525,w7,w4,w6,w1,w2,w3,w5]
def c1679 := leaf 7 0 [w526,w7,w4,w6,w1,w2,w3,w5]
def c1680 := leaf 7 0 [w527,w7,w4,w6,w1,w2,w3,w5]
def c1681 := leaf 7 0 [w528,w7,w4,w6,w1,w2,w3,w5]
def c1682 := leaf 7 0 [w75,w4,w74,w1,w2,w3,w5,w7]
def c1683 := leaf 7 0 [w75,w6,w74,w1,w2,w3,w5,w7]
def c1684 := leaf 7 0 [w76,w6,w74,w1,w2,w3,w5,w7]
def c1685 := leaf 7 0 [w77,w4,w74,w1,w2,w3,w5,w7]
def c1686 := leaf 7 0 [w97,w1,w74,w6,w2,w3,w5,w7]
def c1687 := leaf 7 0 [w99,w1,w74,w6,w2,w3,w5,w7]
def c1688 := leaf 7 0 [w54,w2,w74,w6,w1,w3,w5,w7]
def c1689 := leaf 7 0 [w56,w2,w74,w6,w1,w3,w5,w7]
def c1690 := leaf 7 0 [w38,w3,w74,w6,w1,w2,w5,w7]
def c1691 := leaf 7 0 [w40,w3,w74,w6,w1,w2,w5,w7]
def c1692 := leaf 7 0 [w71,w5,w74,w6,w1,w2,w3,w7]
def c1693 := leaf 7 0 [w72,w5,w74,w6,w1,w2,w3,w7]
def c1694 := leaf 7 0 [w78,w7,w74,w6,w1,w2,w3,w5]
def c1695 := leaf 7 0 [w81,w7,w74,w6,w1,w2,w3,w5]
def c1696 := leaf 7 0 [w62,w2,w74,w4,w1,w3,w5,w7]
def c1697 := leaf 7 0 [w64,w2,w74,w4,w1,w3,w5,w7]
def c1698 := leaf 7 0 [w83,w5,w74,w4,w1,w2,w3,w7]
def c1699 := leaf 7 0 [w85,w5,w74,w4,w1,w2,w3,w7]
def c1700 := leaf 7 0 [w90,w7,w74,w4,w1,w2,w3,w5]
def c1701 := leaf 7 0 [w93,w7,w74,w4,w1,w2,w3,w5]
def c1702 := leaf 7 0 [w12,w3,w74,w4,w6,w2,w5,w7]
def c1703 := leaf 7 0 [w13,w3,w74,w4,w6,w2,w5,w7]
def c1704 := leaf 7 0 [w101,w5,w74,w4,w6,w2,w3,w7]
def c1705 := leaf 7 0 [w102,w5,w74,w4,w6,w2,w3,w7]
def c1706 := leaf 7 0 [w108,w7,w74,w4,w6,w2,w3,w5]
def c1707 := leaf 7 0 [w111,w7,w74,w4,w6,w2,w3,w5]
def c1708 := leaf 7 0 [w86,w7,w74,w4,w6,w1,w2,w3]
def c1709 := leaf 7 0 [w89,w7,w74,w4,w6,w1,w2,w3]
def c1651 := node 7 1 [w74,w4,w6,w1,w2,w3,w5,w7] [c1652,c1653,c1654,c1655,c1656,c1657,c1658,c1659,c1660,c1661,c1662,c1663,c1664,c1665,c1666,c1667,c1668,c1669,c1670,c1671,c1672,c1673,c1674,c1675,c1676,c1677,c1678,c1679,c1680,c1681,c1682,c1683,c1684,c1685,c1686,c1687,c1688,c1689,c1690,c1691,c1692,c1693,c1694,c1695,c1696,c1697,c1698,c1699,c1700,c1701,c1702,c1703,c1704,c1705,c1706,c1707,c1708,c1709]
def c1710 := leaf 8 1 [w75,w4,w6,w1,w2,w3,w5,w7]
def c1711 := leaf 8 1 [w76,w4,w6,w1,w2,w3,w5,w7]
def c1712 := leaf 8 1 [w77,w4,w6,w1,w2,w3,w5,w7]
def c1713 := leaf 8 1 [w78,w4,w7,w1,w2,w3,w5,w6]
def c1715 := leaf 7 0 [w81,w79,w7,w1,w2,w3,w5,w6]
def c1716 := leaf 7 0 [w81,w4,w7,w1,w2,w3,w5,w6]
def c1717 := leaf 7 0 [w11,w4,w7,w1,w2,w3,w5,w6]
def c1718 := leaf 7 0 [w80,w79,w4,w1,w2,w3,w5,w6]
def c1719 := leaf 7 0 [w80,w7,w4,w1,w2,w3,w5,w6]
def c1720 := leaf 7 0 [w11,w7,w4,w1,w2,w3,w5,w6]
def c1721 := leaf 7 1 [w529,w4,w7,w2,w3,w5,w6]
def c1722 := leaf 7 0 [w529,w79,w4,w7,w2,w3,w5,w6]
def c1723 := leaf 7 0 [w529,w1,w4,w7,w2,w3,w5,w6]
def c1724 := leaf 7 0 [w148,w1,w4,w7,w2,w3,w5,w6]
def c1725 := leaf 7 1 [w530,w4,w7,w2,w3,w5,w6]
def c1726 := leaf 7 0 [w530,w79,w4,w7,w2,w3,w5,w6]
def c1727 := leaf 7 0 [w530,w1,w4,w7,w2,w3,w5,w6]
def c1728 := leaf 7 0 [w531,w1,w4,w7,w2,w3,w5,w6]
def c1729 := leaf 7 1 [w532,w4,w7,w1,w3,w5,w6]
def c1730 := leaf 7 0 [w532,w79,w4,w7,w1,w3,w5,w6]
def c1731 := leaf 7 0 [w532,w2,w4,w7,w1,w3,w5,w6]
def c1732 := leaf 7 0 [w307,w2,w4,w7,w1,w3,w5,w6]
def c1733 := leaf 7 1 [w533,w4,w7,w1,w3,w5,w6]
def c1734 := leaf 7 0 [w533,w79,w4,w7,w1,w3,w5,w6]
def c1735 := leaf 7 0 [w533,w2,w4,w7,w1,w3,w5,w6]
def c1736 := leaf 7 0 [w328,w2,w4,w7,w1,w3,w5,w6]
def c1737 := leaf 7 1 [w534,w4,w7,w1,w2,w5,w6]
def c1738 := leaf 7 0 [w534,w79,w4,w7,w1,w2,w5,w6]
def c1739 := leaf 7 0 [w534,w3,w4,w7,w1,w2,w5,w6]
def c1740 := leaf 7 0 [w460,w3,w4,w7,w1,w2,w5,w6]
def c1741 := leaf 7 1 [w535,w4,w7,w1,w2,w5,w6]
def c1742 := leaf 7 0 [w535,w79,w4,w7,w1,w2,w5,w6]
def c1743 := leaf 7 0 [w535,w3,w4,w7,w1,w2,w5,w6]
def c1744 := leaf 7 0 [w473,w3,w4,w7,w1,w2,w5,w6]
def c1745 := leaf 7 1 [w536,w4,w7,w1,w2,w3,w6]
def c1746 := leaf 7 0 [w536,w79,w4,w7,w1,w2,w3,w6]
def c1747 := leaf 7 0 [w536,w5,w4,w7,w1,w2,w3,w6]
def c1748 := leaf 7 0 [w537,w5,w4,w7,w1,w2,w3,w6]
def c1749 := leaf 7 1 [w538,w4,w7,w1,w2,w3,w6]
def c1750 := leaf 7 0 [w538,w79,w4,w7,w1,w2,w3,w6]
def c1751 := leaf 7 0 [w538,w5,w4,w7,w1,w2,w3,w6]
def c1752 := leaf 7 0 [w510,w5,w4,w7,w1,w2,w3,w6]
def c1753 := leaf 7 1 [w539,w4,w7,w1,w2,w3,w5]
def c1754 := leaf 7 0 [w539,w79,w4,w7,w1,w2,w3,w5]
def c1755 := leaf 7 0 [w539,w6,w4,w7,w1,w2,w3,w5]
def c1756 := leaf 7 0 [w540,w6,w4,w7,w1,w2,w3,w5]
def c1757 := leaf 7 1 [w541,w4,w7,w1,w2,w3,w5]
def c1758 := leaf 7 0 [w541,w79,w4,w7,w1,w2,w3,w5]
def c1759 := leaf 7 0 [w541,w6,w4,w7,w1,w2,w3,w5]
def c1760 := leaf 7 0 [w542,w6,w4,w7,w1,w2,w3,w5]
def c1761 := leaf 7 0 [w78,w4,w79,w1,w2,w3,w5,w6]
def c1762 := leaf 7 0 [w78,w7,w79,w1,w2,w3,w5,w6]
def c1763 := leaf 7 0 [w80,w4,w79,w1,w2,w3,w5,w6]
def c1764 := leaf 7 0 [w81,w7,w79,w1,w2,w3,w5,w6]
def c1765 := leaf 7 0 [w97,w1,w79,w7,w2,w3,w5,w6]
def c1766 := leaf 7 0 [w99,w1,w79,w7,w2,w3,w5,w6]
def c1767 := leaf 7 0 [w38,w3,w79,w7,w1,w2,w5,w6]
def c1768 := leaf 7 0 [w40,w3,w79,w7,w1,w2,w5,w6]
def c1769 := leaf 7 0 [w71,w5,w79,w7,w1,w2,w3,w6]
def c1770 := leaf 7 0 [w72,w5,w79,w7,w1,w2,w3,w6]
def c1771 := leaf 7 0 [w108,w7,w79,w4,w2,w3,w5,w6]
def c1772 := leaf 7 0 [w111,w7,w79,w4,w2,w3,w5,w6]
def c1773 := leaf 7 0 [w86,w7,w79,w4,w1,w2,w3,w6]
def c1774 := leaf 7 0 [w89,w7,w79,w4,w1,w2,w3,w6]
def c1775 := leaf 7 0 [w12,w3,w79,w4,w7,w2,w5,w6]
def c1776 := leaf 7 0 [w13,w3,w79,w4,w7,w2,w5,w6]
def c1777 := leaf 7 0 [w101,w5,w79,w4,w7,w2,w3,w6]
def c1778 := leaf 7 0 [w102,w5,w79,w4,w7,w2,w3,w6]
def c1714 := node 7 1 [w79,w4,w7,w1,w2,w3,w5,w6] [c1715,c1716,c1717,c1718,c1719,c1720,c1721,c1722,c1723,c1724,c1725,c1726,c1727,c1728,c1729,c1730,c1731,c1732,c1733,c1734,c1735,c1736,c1737,c1738,c1739,c1740,c1741,c1742,c1743,c1744,c1745,c1746,c1747,c1748,c1749,c1750,c1751,c1752,c1753,c1754,c1755,c1756,c1757,c1758,c1759,c1760,c1761,c1762,c1763,c1764,c1765,c1766,c1767,c1768,c1769,c1770,c1771,c1772,c1773,c1774,c1775,c1776,c1777,c1778]
def c1780 := leaf 7 0 [w78,w80,w7,w1,w2,w3,w5,w6]
def c1781 := leaf 7 0 [w78,w4,w7,w1,w2,w3,w5,w6]
def c1782 := leaf 7 0 [w79,w80,w4,w1,w2,w3,w5,w6]
def c1783 := leaf 7 0 [w79,w7,w4,w1,w2,w3,w5,w6]
def c1784 := leaf 7 0 [w543,w1,w4,w7,w2,w3,w5,w6]
def c1785 := leaf 7 1 [w544,w4,w7,w2,w3,w5,w6]
def c1786 := leaf 7 0 [w544,w80,w4,w7,w2,w3,w5,w6]
def c1787 := leaf 7 0 [w544,w1,w4,w7,w2,w3,w5,w6]
def c1788 := leaf 7 0 [w545,w1,w4,w7,w2,w3,w5,w6]
def c1789 := leaf 7 1 [w546,w4,w7,w2,w3,w5,w6]
def c1790 := leaf 7 0 [w546,w80,w4,w7,w2,w3,w5,w6]
def c1791 := leaf 7 0 [w546,w1,w4,w7,w2,w3,w5,w6]
def c1792 := leaf 7 0 [w326,w2,w4,w7,w1,w3,w5,w6]
def c1793 := leaf 7 0 [w547,w2,w4,w7,w1,w3,w5,w6]
def c1794 := leaf 7 0 [w309,w2,w4,w7,w1,w3,w5,w6]
def c1795 := leaf 7 0 [w548,w2,w4,w7,w1,w3,w5,w6]
def c1796 := leaf 7 0 [w352,w3,w4,w7,w1,w2,w5,w6]
def c1797 := leaf 7 0 [w549,w3,w4,w7,w1,w2,w5,w6]
def c1798 := leaf 7 0 [w371,w3,w4,w7,w1,w2,w5,w6]
def c1799 := leaf 7 0 [w550,w3,w4,w7,w1,w2,w5,w6]
def c1800 := leaf 7 0 [w551,w5,w4,w7,w1,w2,w3,w6]
def c1801 := leaf 7 1 [w552,w4,w7,w1,w2,w3,w6]
def c1802 := leaf 7 0 [w552,w80,w4,w7,w1,w2,w3,w6]
def c1803 := leaf 7 0 [w552,w5,w4,w7,w1,w2,w3,w6]
def c1804 := leaf 7 0 [w553,w5,w4,w7,w1,w2,w3,w6]
def c1805 := leaf 7 1 [w554,w4,w7,w1,w2,w3,w6]
def c1806 := leaf 7 0 [w554,w80,w4,w7,w1,w2,w3,w6]
def c1807 := leaf 7 0 [w554,w5,w4,w7,w1,w2,w3,w6]
def c1808 := leaf 7 0 [w527,w6,w4,w7,w1,w2,w3,w5]
def c1809 := leaf 7 0 [w555,w6,w4,w7,w1,w2,w3,w5]
def c1810 := leaf 7 0 [w556,w6,w4,w7,w1,w2,w3,w5]
def c1811 := leaf 7 0 [w557,w6,w4,w7,w1,w2,w3,w5]
def c1812 := leaf 7 0 [w78,w7,w80,w1,w2,w3,w5,w6]
def c1813 := leaf 7 0 [w79,w4,w80,w1,w2,w3,w5,w6]
def c1814 := leaf 7 0 [w81,w4,w80,w1,w2,w3,w5,w6]
def c1815 := leaf 7 0 [w81,w7,w80,w1,w2,w3,w5,w6]
def c1816 := leaf 7 0 [w97,w1,w80,w7,w2,w3,w5,w6]
def c1817 := leaf 7 0 [w99,w1,w80,w7,w2,w3,w5,w6]
def c1818 := leaf 7 0 [w38,w3,w80,w7,w1,w2,w5,w6]
def c1819 := leaf 7 0 [w40,w3,w80,w7,w1,w2,w5,w6]
def c1820 := leaf 7 0 [w71,w5,w80,w7,w1,w2,w3,w6]
def c1821 := leaf 7 0 [w72,w5,w80,w7,w1,w2,w3,w6]
def c1822 := leaf 7 0 [w108,w7,w80,w4,w2,w3,w5,w6]
def c1823 := leaf 7 0 [w111,w7,w80,w4,w2,w3,w5,w6]
def c1824 := leaf 7 0 [w86,w7,w80,w4,w1,w2,w3,w6]
def c1825 := leaf 7 0 [w89,w7,w80,w4,w1,w2,w3,w6]
def c1826 := leaf 7 0 [w12,w3,w80,w4,w7,w2,w5,w6]
def c1827 := leaf 7 0 [w13,w3,w80,w4,w7,w2,w5,w6]
def c1828 := leaf 7 0 [w101,w5,w80,w4,w7,w2,w3,w6]
def c1829 := leaf 7 0 [w102,w5,w80,w4,w7,w2,w3,w6]
def c1779 := node 7 1 [w80,w4,w7,w1,w2,w3,w5,w6] [c1717,c1780,c1781,c1720,c1782,c1783,c1784,c1785,c1786,c1787,c1788,c1789,c1790,c1791,c1792,c1793,c1794,c1795,c1796,c1797,c1798,c1799,c1800,c1801,c1802,c1803,c1804,c1805,c1806,c1807,c1808,c1809,c1810,c1811,c1812,c1813,c1814,c1815,c1816,c1817,c1818,c1819,c1820,c1821,c1822,c1823,c1824,c1825,c1826,c1827,c1828,c1829]
def c1830 := leaf 8 1 [w81,w4,w7,w1,w2,w3,w5,w6]
def c1831 := leaf 8 1 [w82,w5,w6,w1,w2,w3,w4,w7]
def c1832 := leaf 8 1 [w83,w5,w6,w1,w2,w3,w4,w7]
def c1834 := leaf 7 0 [w11,w5,w6,w1,w2,w3,w4,w7]
def c1835 := leaf 7 0 [w82,w84,w6,w1,w2,w3,w4,w7]
def c1836 := leaf 7 0 [w82,w5,w6,w1,w2,w3,w4,w7]
def c1837 := leaf 7 0 [w11,w6,w5,w1,w2,w3,w4,w7]
def c1838 := leaf 7 0 [w83,w84,w5,w1,w2,w3,w4,w7]
def c1839 := leaf 7 0 [w83,w6,w5,w1,w2,w3,w4,w7]
def c1840 := leaf 7 0 [w199,w1,w5,w6,w2,w3,w4,w7]
def c1841 := leaf 7 1 [w558,w5,w6,w2,w3,w4,w7]
def c1842 := leaf 7 0 [w558,w84,w5,w6,w2,w3,w4,w7]
def c1843 := leaf 7 0 [w558,w1,w5,w6,w2,w3,w4,w7]
def c1844 := leaf 7 0 [w559,w1,w5,w6,w2,w3,w4,w7]
def c1845 := leaf 7 1 [w560,w5,w6,w2,w3,w4,w7]
def c1846 := leaf 7 0 [w560,w84,w5,w6,w2,w3,w4,w7]
def c1847 := leaf 7 0 [w560,w1,w5,w6,w2,w3,w4,w7]
def c1848 := leaf 7 0 [w274,w2,w5,w6,w1,w3,w4,w7]
def c1849 := leaf 7 1 [w561,w5,w6,w1,w3,w4,w7]
def c1850 := leaf 7 0 [w561,w84,w5,w6,w1,w3,w4,w7]
def c1851 := leaf 7 0 [w561,w2,w5,w6,w1,w3,w4,w7]
def c1852 := leaf 7 0 [w562,w2,w5,w6,w1,w3,w4,w7]
def c1853 := leaf 7 1 [w563,w5,w6,w1,w3,w4,w7]
def c1854 := leaf 7 0 [w563,w84,w5,w6,w1,w3,w4,w7]
def c1855 := leaf 7 0 [w563,w2,w5,w6,w1,w3,w4,w7]
def c1856 := leaf 7 0 [w383,w3,w5,w6,w1,w2,w4,w7]
def c1857 := leaf 7 1 [w564,w5,w6,w1,w2,w4,w7]
def c1858 := leaf 7 0 [w564,w84,w5,w6,w1,w2,w4,w7]
def c1859 := leaf 7 0 [w564,w3,w5,w6,w1,w2,w4,w7]
def c1860 := leaf 7 0 [w433,w3,w5,w6,w1,w2,w4,w7]
def c1861 := leaf 7 1 [w565,w5,w6,w1,w2,w4,w7]
def c1862 := leaf 7 0 [w565,w84,w5,w6,w1,w2,w4,w7]
def c1863 := leaf 7 0 [w565,w3,w5,w6,w1,w2,w4,w7]
def c1864 := leaf 7 0 [w566,w4,w5,w6,w1,w2,w3,w7]
def c1865 := leaf 7 1 [w567,w5,w6,w1,w2,w3,w7]
def c1866 := leaf 7 0 [w567,w84,w5,w6,w1,w2,w3,w7]
def c1867 := leaf 7 0 [w567,w4,w5,w6,w1,w2,w3,w7]
def c1868 := leaf 7 0 [w506,w4,w5,w6,w1,w2,w3,w7]
def c1869 := leaf 7 1 [w568,w5,w6,w1,w2,w3,w7]
def c1870 := leaf 7 0 [w568,w84,w5,w6,w1,w2,w3,w7]
def c1871 := leaf 7 0 [w568,w4,w5,w6,w1,w2,w3,w7]
def c1872 := leaf 7 0 [w569,w7,w5,w6,w1,w2,w3,w4]
def c1873 := leaf 7 0 [w570,w7,w5,w6,w1,w2,w3,w4]
def c1874 := leaf 7 0 [w571,w7,w5,w6,w1,w2,w3,w4]
def c1875 := leaf 7 0 [w572,w7,w5,w6,w1,w2,w3,w4]
def c1876 := leaf 7 0 [w82,w6,w84,w1,w2,w3,w4,w7]
def c1877 := leaf 7 0 [w83,w5,w84,w1,w2,w3,w4,w7]
def c1878 := leaf 7 0 [w85,w5,w84,w1,w2,w3,w4,w7]
def c1879 := leaf 7 0 [w85,w6,w84,w1,w2,w3,w4,w7]
def c1880 := leaf 7 0 [w101,w5,w84,w6,w2,w3,w4,w7]
def c1881 := leaf 7 0 [w102,w5,w84,w6,w2,w3,w4,w7]
def c1882 := leaf 7 0 [w59,w2,w84,w6,w1,w3,w4,w7]
def c1883 := leaf 7 0 [w61,w2,w84,w6,w1,w3,w4,w7]
def c1884 := leaf 7 0 [w86,w7,w84,w6,w1,w2,w3,w4]
def c1885 := leaf 7 0 [w89,w7,w84,w6,w1,w2,w3,w4]
def c1886 := leaf 7 0 [w12,w3,w84,w5,w6,w2,w4,w7]
def c1887 := leaf 7 0 [w13,w3,w84,w5,w6,w2,w4,w7]
def c1888 := leaf 7 0 [w108,w7,w84,w5,w6,w2,w3,w4]
def c1889 := leaf 7 0 [w111,w7,w84,w5,w6,w2,w3,w4]
def c1833 := node 7 1 [w84,w5,w6,w1,w2,w3,w4,w7] [c1834,c1835,c1836,c1837,c1838,c1839,c1840,c1841,c1842,c1843,c1844,c1845,c1846,c1847,c1848,c1849,c1850,c1851,c1852,c1853,c1854,c1855,c1856,c1857,c1858,c1859,c1860,c1861,c1862,c1863,c1864,c1865,c1866,c1867,c1868,c1869,c1870,c1871,c1872,c1873,c1874,c1875,c1876,c1877,c1878,c1879,c1880,c1881,c1882,c1883,c1884,c1885,c1886,c1887,c1888,c1889]
def c1890 := leaf 8 1 [w85,w5,w6,w1,w2,w3,w4,w7]
def c1892 := leaf 7 0 [w11,w86,w7,w1,w2,w3,w4,w6]
def c1893 := leaf 7 1 [w89,w86,w1,w2,w3,w4,w6]
def c1894 := leaf 7 1 [w89,w7,w1,w2,w3,w4,w6]
def c1895 := leaf 7 0 [w89,w86,w7,w1,w2,w3,w4,w6]
def c1896 := leaf 7 0 [w217,w86,w1,w7,w2,w3,w4,w6]
def c1897 := leaf 7 1 [w573,w86,w7,w2,w3,w4,w6]
def c1898 := leaf 7 0 [w573,w86,w1,w7,w2,w3,w4,w6]
def c1899 := leaf 7 0 [w233,w86,w1,w7,w2,w3,w4,w6]
def c1900 := leaf 7 1 [w574,w86,w7,w2,w3,w4,w6]
def c1901 := leaf 7 0 [w574,w86,w1,w7,w2,w3,w4,w6]
def c1902 := leaf 7 0 [w276,w86,w2,w7,w1,w3,w4,w6]
def c1903 := leaf 7 1 [w575,w86,w7,w1,w3,w4,w6]
def c1904 := leaf 7 0 [w575,w86,w2,w7,w1,w3,w4,w6]
def c1905 := leaf 7 0 [w576,w86,w2,w7,w1,w3,w4,w6]
def c1906 := leaf 7 1 [w577,w86,w7,w1,w3,w4,w6]
def c1907 := leaf 7 0 [w577,w86,w2,w7,w1,w3,w4,w6]
def c1908 := leaf 7 0 [w385,w86,w3,w7,w1,w2,w4,w6]
def c1909 := leaf 7 1 [w578,w86,w7,w1,w2,w4,w6]
def c1910 := leaf 7 0 [w578,w86,w3,w7,w1,w2,w4,w6]
def c1911 := leaf 7 0 [w489,w86,w3,w7,w1,w2,w4,w6]
def c1912 := leaf 7 1 [w579,w86,w7,w1,w2,w4,w6]
def c1913 := leaf 7 0 [w579,w86,w3,w7,w1,w2,w4,w6]
def c1914 := leaf 7 0 [w580,w86,w4,w7,w1,w2,w3,w6]
def c1915 := leaf 7 1 [w581,w86,w7,w1,w2,w3,w6]
def c1916 := leaf 7 0 [w581,w86,w4,w7,w1,w2,w3,w6]
def c1917 := leaf 7 0 [w508,w86,w4,w7,w1,w2,w3,w6]
def c1918 := leaf 7 1 [w582,w86,w7,w1,w2,w3,w6]
def c1919 := leaf 7 0 [w582,w86,w4,w7,w1,w2,w3,w6]
def c1920 := leaf 7 0 [w583,w86,w6,w7,w1,w2,w3,w4]
def c1921 := leaf 7 1 [w584,w86,w7,w1,w2,w3,w4]
def c1922 := leaf 7 0 [w584,w86,w6,w7,w1,w2,w3,w4]
def c1923 := leaf 7 0 [w569,w86,w6,w7,w1,w2,w3,w4]
def c1924 := leaf 7 1 [w585,w86,w7,w1,w2,w3,w4]
def c1925 := leaf 7 0 [w585,w86,w6,w7,w1,w2,w3,w4]
def c1926 := leaf 7 1 [w108,w7,w86,w2,w3,w4,w6]
def c1927 := leaf 7 0 [w108,w7,w1,w86,w2,w3,w4,w6]
def c1928 := leaf 7 0 [w109,w7,w1,w86,w2,w3,w4,w6]
def c1929 := leaf 7 1 [w111,w7,w86,w2,w3,w4,w6]
def c1930 := leaf 7 0 [w111,w7,w1,w86,w2,w3,w4,w6]
def c1931 := leaf 7 0 [w110,w7,w1,w86,w2,w3,w4,w6]
def c1932 := leaf 7 0 [w66,w7,w2,w86,w1,w3,w4,w6]
def c1933 := leaf 7 0 [w67,w7,w2,w86,w1,w3,w4,w6]
def c1934 := leaf 7 0 [w69,w7,w2,w86,w1,w3,w4,w6]
def c1935 := leaf 7 0 [w68,w7,w2,w86,w1,w3,w4,w6]
def c1936 := leaf 7 0 [w50,w7,w3,w86,w1,w2,w4,w6]
def c1937 := leaf 7 0 [w51,w7,w3,w86,w1,w2,w4,w6]
def c1938 := leaf 7 0 [w53,w7,w3,w86,w1,w2,w4,w6]
def c1939 := leaf 7 0 [w52,w7,w3,w86,w1,w2,w4,w6]
def c1940 := leaf 7 0 [w78,w7,w4,w86,w1,w2,w3,w6]
def c1941 := leaf 7 0 [w79,w7,w4,w86,w1,w2,w3,w6]
def c1942 := leaf 7 0 [w81,w7,w4,w86,w1,w2,w3,w6]
def c1943 := leaf 7 0 [w80,w7,w4,w86,w1,w2,w3,w6]
def c1944 := leaf 7 0 [w90,w7,w6,w86,w1,w2,w3,w4]
def c1945 := leaf 7 0 [w91,w7,w6,w86,w1,w2,w3,w4]
def c1946 := leaf 7 0 [w93,w7,w6,w86,w1,w2,w3,w4]
def c1947 := leaf 7 0 [w92,w7,w6,w86,w1,w2,w3,w4]
def c1948 := leaf 7 0 [w0,w1,w2,w86,w7,w3,w4,w6]
def c1949 := leaf 7 0 [w8,w1,w2,w86,w7,w3,w4,w6]
def c1950 := leaf 7 0 [w9,w1,w2,w86,w7,w3,w4,w6]
def c1951 := leaf 7 0 [w10,w1,w2,w86,w7,w3,w4,w6]
def c1952 := leaf 7 1 [w12,w3,w86,w7,w2,w4,w6]
def c1953 := leaf 7 0 [w12,w1,w3,w86,w7,w2,w4,w6]
def c1954 := leaf 7 0 [w95,w1,w3,w86,w7,w2,w4,w6]
def c1955 := leaf 7 0 [w94,w1,w3,w86,w7,w2,w4,w6]
def c1956 := leaf 7 1 [w13,w3,w86,w7,w2,w4,w6]
def c1957 := leaf 7 0 [w13,w1,w3,w86,w7,w2,w4,w6]
def c1958 := leaf 7 0 [w96,w1,w4,w86,w7,w2,w3,w6]
def c1959 := leaf 7 0 [w97,w1,w4,w86,w7,w2,w3,w6]
def c1960 := leaf 7 0 [w98,w1,w4,w86,w7,w2,w3,w6]
def c1961 := leaf 7 0 [w99,w1,w4,w86,w7,w2,w3,w6]
def c1962 := leaf 7 0 [w104,w1,w6,w86,w7,w2,w3,w4]
def c1963 := leaf 7 0 [w105,w1,w6,w86,w7,w2,w3,w4]
def c1964 := leaf 7 0 [w106,w1,w6,w86,w7,w2,w3,w4]
def c1965 := leaf 7 0 [w107,w1,w6,w86,w7,w2,w3,w4]
def c1966 := leaf 7 0 [w34,w2,w3,w86,w7,w1,w4,w6]
def c1967 := leaf 7 0 [w35,w2,w3,w86,w7,w1,w4,w6]
def c1968 := leaf 7 0 [w37,w2,w3,w86,w7,w1,w4,w6]
def c1969 := leaf 7 0 [w36,w2,w3,w86,w7,w1,w4,w6]
def c1970 := leaf 7 0 [w54,w2,w4,w86,w7,w1,w3,w6]
def c1971 := leaf 7 0 [w55,w2,w4,w86,w7,w1,w3,w6]
def c1972 := leaf 7 0 [w56,w2,w4,w86,w7,w1,w3,w6]
def c1973 := leaf 7 0 [w57,w2,w4,w86,w7,w1,w3,w6]
def c1974 := leaf 7 0 [w62,w2,w6,w86,w7,w1,w3,w4]
def c1975 := leaf 7 0 [w63,w2,w6,w86,w7,w1,w3,w4]
def c1976 := leaf 7 0 [w64,w2,w6,w86,w7,w1,w3,w4]
def c1977 := leaf 7 0 [w65,w2,w6,w86,w7,w1,w3,w4]
def c1978 := leaf 7 0 [w38,w3,w4,w86,w7,w1,w2,w6]
def c1979 := leaf 7 0 [w39,w3,w4,w86,w7,w1,w2,w6]
def c1980 := leaf 7 0 [w40,w3,w4,w86,w7,w1,w2,w6]
def c1981 := leaf 7 0 [w41,w3,w4,w86,w7,w1,w2,w6]
def c1982 := leaf 7 0 [w46,w3,w6,w86,w7,w1,w2,w4]
def c1983 := leaf 7 0 [w47,w3,w6,w86,w7,w1,w2,w4]
def c1984 := leaf 7 0 [w48,w3,w6,w86,w7,w1,w2,w4]
def c1985 := leaf 7 0 [w49,w3,w6,w86,w7,w1,w2,w4]
def c1986 := leaf 7 0 [w74,w4,w6,w86,w7,w1,w2,w3]
def c1987 := leaf 7 0 [w75,w4,w6,w86,w7,w1,w2,w3]
def c1988 := leaf 7 0 [w76,w4,w6,w86,w7,w1,w2,w3]
def c1989 := leaf 7 0 [w77,w4,w6,w86,w7,w1,w2,w3]
def c1891 := node 7 2 [w86,w7,w1,w2,w3,w4,w6] [c1892,c1893,c1894,c1895,c1896,c1897,c1898,c1899,c1900,c1901,c1902,c1903,c1904,c1905,c1906,c1907,c1908,c1909,c1910,c1911,c1912,c1913,c1914,c1915,c1916,c1917,c1918,c1919,c1920,c1921,c1922,c1923,c1924,c1925,c1926,c1927,c1928,c1929,c1930,c1931,c1932,c1933,c1934,c1935,c1936,c1937,c1938,c1939,c1940,c1941,c1942,c1943,c1944,c1945,c1946,c1947,c1948,c1949,c1950,c1951,c1952,c1953,c1954,c1955,c1956,c1957,c1958,c1959,c1960,c1961,c1962,c1963,c1964,c1965,c1966,c1967,c1968,c1969,c1970,c1971,c1972,c1973,c1974,c1975,c1976,c1977,c1978,c1979,c1980,c1981,c1982,c1983,c1984,c1985,c1986,c1987,c1988,c1989]
def c1991 := leaf 7 0 [w11,w5,w7,w1,w2,w3,w4,w6]
def c1992 := leaf 7 0 [w88,w86,w7,w1,w2,w3,w4,w6]
def c1993 := leaf 7 0 [w88,w5,w7,w1,w2,w3,w4,w6]
def c1994 := leaf 7 0 [w11,w7,w5,w1,w2,w3,w4,w6]
def c1995 := leaf 7 0 [w89,w86,w5,w1,w2,w3,w4,w6]
def c1996 := leaf 7 0 [w89,w7,w5,w1,w2,w3,w4,w6]
def c1997 := leaf 7 0 [w217,w1,w5,w7,w2,w3,w4,w6]
def c1998 := leaf 7 1 [w573,w5,w7,w2,w3,w4,w6]
def c1999 := leaf 7 0 [w573,w86,w5,w7,w2,w3,w4,w6]
def c2000 := leaf 7 0 [w573,w1,w5,w7,w2,w3,w4,w6]
def c2001 := leaf 7 0 [w233,w1,w5,w7,w2,w3,w4,w6]
def c2002 := leaf 7 1 [w574,w5,w7,w2,w3,w4,w6]
def c2003 := leaf 7 0 [w574,w86,w5,w7,w2,w3,w4,w6]
def c2004 := leaf 7 0 [w574,w1,w5,w7,w2,w3,w4,w6]
def c2005 := leaf 7 0 [w276,w2,w5,w7,w1,w3,w4,w6]
def c2006 := leaf 7 1 [w575,w5,w7,w1,w3,w4,w6]
def c2007 := leaf 7 0 [w575,w86,w5,w7,w1,w3,w4,w6]
def c2008 := leaf 7 0 [w575,w2,w5,w7,w1,w3,w4,w6]
def c2009 := leaf 7 0 [w576,w2,w5,w7,w1,w3,w4,w6]
def c2010 := leaf 7 1 [w577,w5,w7,w1,w3,w4,w6]
def c2011 := leaf 7 0 [w577,w86,w5,w7,w1,w3,w4,w6]
def c2012 := leaf 7 0 [w577,w2,w5,w7,w1,w3,w4,w6]
def c2013 := leaf 7 0 [w385,w3,w5,w7,w1,w2,w4,w6]
def c2014 := leaf 7 1 [w578,w5,w7,w1,w2,w4,w6]
def c2015 := leaf 7 0 [w578,w86,w5,w7,w1,w2,w4,w6]
def c2016 := leaf 7 0 [w578,w3,w5,w7,w1,w2,w4,w6]
def c2017 := leaf 7 0 [w489,w3,w5,w7,w1,w2,w4,w6]
def c2018 := leaf 7 1 [w579,w5,w7,w1,w2,w4,w6]
def c2019 := leaf 7 0 [w579,w86,w5,w7,w1,w2,w4,w6]
def c2020 := leaf 7 0 [w579,w3,w5,w7,w1,w2,w4,w6]
def c2021 := leaf 7 0 [w580,w4,w5,w7,w1,w2,w3,w6]
def c2022 := leaf 7 1 [w581,w5,w7,w1,w2,w3,w6]
def c2023 := leaf 7 0 [w581,w86,w5,w7,w1,w2,w3,w6]
def c2024 := leaf 7 0 [w581,w4,w5,w7,w1,w2,w3,w6]
def c2025 := leaf 7 0 [w508,w4,w5,w7,w1,w2,w3,w6]
def c2026 := leaf 7 1 [w582,w5,w7,w1,w2,w3,w6]
def c2027 := leaf 7 0 [w582,w86,w5,w7,w1,w2,w3,w6]
def c2028 := leaf 7 0 [w582,w4,w5,w7,w1,w2,w3,w6]
def c2029 := leaf 7 0 [w583,w6,w5,w7,w1,w2,w3,w4]
def c2030 := leaf 7 1 [w584,w5,w7,w1,w2,w3,w4]
def c2031 := leaf 7 0 [w584,w86,w5,w7,w1,w2,w3,w4]
def c2032 := leaf 7 0 [w584,w6,w5,w7,w1,w2,w3,w4]
def c2033 := leaf 7 0 [w569,w6,w5,w7,w1,w2,w3,w4]
def c2034 := leaf 7 1 [w585,w5,w7,w1,w2,w3,w4]
def c2035 := leaf 7 0 [w585,w86,w5,w7,w1,w2,w3,w4]
def c2036 := leaf 7 0 [w585,w6,w5,w7,w1,w2,w3,w4]
def c2037 := leaf 7 0 [w87,w5,w86,w1,w2,w3,w4,w6]
def c2038 := leaf 7 0 [w87,w7,w86,w1,w2,w3,w4,w6]
def c2039 := leaf 7 0 [w88,w7,w86,w1,w2,w3,w4,w6]
def c2040 := leaf 7 0 [w89,w5,w86,w1,w2,w3,w4,w6]
def c2041 := leaf 7 0 [w89,w7,w86,w1,w2,w3,w4,w6]
def c2042 := leaf 7 0 [w100,w1,w86,w7,w2,w3,w4,w6]
def c2043 := leaf 7 1 [w101,w86,w7,w2,w3,w4,w6]
def c2044 := leaf 7 0 [w101,w5,w86,w7,w2,w3,w4,w6]
def c2045 := leaf 7 0 [w101,w1,w86,w7,w2,w3,w4,w6]
def c2046 := leaf 7 0 [w103,w1,w86,w7,w2,w3,w4,w6]
def c2047 := leaf 7 1 [w102,w86,w7,w2,w3,w4,w6]
def c2048 := leaf 7 0 [w102,w5,w86,w7,w2,w3,w4,w6]
def c2049 := leaf 7 0 [w102,w1,w86,w7,w2,w3,w4,w6]
def c2050 := leaf 7 0 [w58,w2,w86,w7,w1,w3,w4,w6]
def c2051 := leaf 7 0 [w59,w2,w86,w7,w1,w3,w4,w6]
def c2052 := leaf 7 0 [w61,w2,w86,w7,w1,w3,w4,w6]
def c2053 := leaf 7 0 [w60,w2,w86,w7,w1,w3,w4,w6]
def c2054 := leaf 7 0 [w42,w3,w86,w7,w1,w2,w4,w6]
def c2055 := leaf 7 0 [w43,w3,w86,w7,w1,w2,w4,w6]
def c2056 := leaf 7 0 [w45,w3,w86,w7,w1,w2,w4,w6]
def c2057 := leaf 7 0 [w44,w3,w86,w7,w1,w2,w4,w6]
def c2058 := leaf 7 0 [w70,w4,w86,w7,w1,w2,w3,w6]
def c2059 := leaf 7 0 [w71,w4,w86,w7,w1,w2,w3,w6]
def c2060 := leaf 7 0 [w73,w4,w86,w7,w1,w2,w3,w6]
def c2061 := leaf 7 0 [w72,w4,w86,w7,w1,w2,w3,w6]
def c2062 := leaf 7 0 [w82,w6,w86,w7,w1,w2,w3,w4]
def c2063 := leaf 7 0 [w83,w6,w86,w7,w1,w2,w3,w4]
def c2064 := leaf 7 0 [w84,w6,w86,w7,w1,w2,w3,w4]
def c2065 := leaf 7 0 [w85,w6,w86,w7,w1,w2,w3,w4]
def c2066 := leaf 7 0 [w108,w7,w86,w5,w2,w3,w4,w6]
def c2067 := leaf 7 0 [w111,w7,w86,w5,w2,w3,w4,w6]
def c2068 := leaf 7 0 [w12,w3,w86,w5,w7,w2,w4,w6]
def c2069 := leaf 7 0 [w13,w3,w86,w5,w7,w2,w4,w6]
def c1990 := node 7 1 [w86,w5,w7,w1,w2,w3,w4,w6] [c1892,c1991,c1992,c1993,c1994,c1995,c1996,c1997,c1998,c1999,c2000,c2001,c2002,c2003,c2004,c2005,c2006,c2007,c2008,c2009,c2010,c2011,c2012,c2013,c2014,c2015,c2016,c2017,c2018,c2019,c2020,c2021,c2022,c2023,c2024,c2025,c2026,c2027,c2028,c2029,c2030,c2031,c2032,c2033,c2034,c2035,c2036,c2037,c2038,c2039,c1893,c2040,c2041,c2042,c2043,c2044,c2045,c2046,c2047,c2048,c2049,c2050,c2051,c2052,c2053,c2054,c2055,c2056,c2057,c2058,c2059,c2060,c2061,c2062,c2063,c2064,c2065,c2066,c2067,c2068,c2069]
def c2070 := leaf 8 1 [w87,w5,w7,w1,w2,w3,w4,w6]
def c2071 := leaf 8 1 [w88,w5,w7,w1,w2,w3,w4,w6]
def c2073 := leaf 7 0 [w11,w89,w7,w1,w2,w3,w4,w6]
def c2074 := leaf 7 1 [w86,w89,w1,w2,w3,w4,w6]
def c2075 := leaf 7 1 [w86,w7,w1,w2,w3,w4,w6]
def c2076 := leaf 7 0 [w86,w89,w7,w1,w2,w3,w4,w6]
def c2077 := leaf 7 1 [w184,w89,w7,w2,w3,w4,w6]
def c2078 := leaf 7 0 [w184,w89,w1,w7,w2,w3,w4,w6]
def c2079 := leaf 7 0 [w586,w89,w1,w7,w2,w3,w4,w6]
def c2080 := leaf 7 1 [w168,w89,w7,w2,w3,w4,w6]
def c2081 := leaf 7 0 [w168,w89,w1,w7,w2,w3,w4,w6]
def c2082 := leaf 7 0 [w587,w89,w1,w7,w2,w3,w4,w6]
def c2083 := leaf 7 0 [w588,w89,w2,w7,w1,w3,w4,w6]
def c2084 := leaf 7 0 [w589,w89,w2,w7,w1,w3,w4,w6]
def c2085 := leaf 7 0 [w590,w89,w2,w7,w1,w3,w4,w6]
def c2086 := leaf 7 0 [w591,w89,w2,w7,w1,w3,w4,w6]
def c2087 := leaf 7 0 [w418,w89,w3,w7,w1,w2,w4,w6]
def c2088 := leaf 7 0 [w592,w89,w3,w7,w1,w2,w4,w6]
def c2089 := leaf 7 0 [w404,w89,w3,w7,w1,w2,w4,w6]
def c2090 := leaf 7 0 [w593,w89,w3,w7,w1,w2,w4,w6]
def c2091 := leaf 7 0 [w594,w89,w4,w7,w1,w2,w3,w6]
def c2092 := leaf 7 0 [w595,w89,w4,w7,w1,w2,w3,w6]
def c2093 := leaf 7 0 [w596,w89,w4,w7,w1,w2,w3,w6]
def c2094 := leaf 7 0 [w597,w89,w4,w7,w1,w2,w3,w6]
def c2095 := leaf 7 0 [w598,w89,w6,w7,w1,w2,w3,w4]
def c2096 := leaf 7 0 [w599,w89,w6,w7,w1,w2,w3,w4]
def c2097 := leaf 7 0 [w600,w89,w6,w7,w1,w2,w3,w4]
def c2098 := leaf 7 0 [w601,w89,w6,w7,w1,w2,w3,w4]
def c2099 := leaf 7 1 [w108,w7,w89,w2,w3,w4,w6]
def c2100 := leaf 7 0 [w108,w7,w1,w89,w2,w3,w4,w6]
def c2101 := leaf 7 0 [w109,w7,w1,w89,w2,w3,w4,w6]
def c2102 := leaf 7 1 [w111,w7,w89,w2,w3,w4,w6]
def c2103 := leaf 7 0 [w111,w7,w1,w89,w2,w3,w4,w6]
def c2104 := leaf 7 0 [w110,w7,w1,w89,w2,w3,w4,w6]
def c2105 := leaf 7 0 [w66,w7,w2,w89,w1,w3,w4,w6]
def c2106 := leaf 7 0 [w67,w7,w2,w89,w1,w3,w4,w6]
def c2107 := leaf 7 0 [w69,w7,w2,w89,w1,w3,w4,w6]
def c2108 := leaf 7 0 [w68,w7,w2,w89,w1,w3,w4,w6]
def c2109 := leaf 7 0 [w50,w7,w3,w89,w1,w2,w4,w6]
def c2110 := leaf 7 0 [w51,w7,w3,w89,w1,w2,w4,w6]
def c2111 := leaf 7 0 [w53,w7,w3,w89,w1,w2,w4,w6]
def c2112 := leaf 7 0 [w52,w7,w3,w89,w1,w2,w4,w6]
def c2113 := leaf 7 0 [w78,w7,w4,w89,w1,w2,w3,w6]
def c2114 := leaf 7 0 [w79,w7,w4,w89,w1,w2,w3,w6]
def c2115 := leaf 7 0 [w81,w7,w4,w89,w1,w2,w3,w6]
def c2116 := leaf 7 0 [w80,w7,w4,w89,w1,w2,w3,w6]
def c2117 := leaf 7 0 [w90,w7,w6,w89,w1,w2,w3,w4]
def c2118 := leaf 7 0 [w91,w7,w6,w89,w1,w2,w3,w4]
def c2119 := leaf 7 0 [w93,w7,w6,w89,w1,w2,w3,w4]
def c2120 := leaf 7 0 [w92,w7,w6,w89,w1,w2,w3,w4]
def c2121 := leaf 7 0 [w0,w1,w2,w89,w7,w3,w4,w6]
def c2122 := leaf 7 0 [w8,w1,w2,w89,w7,w3,w4,w6]
def c2123 := leaf 7 0 [w9,w1,w2,w89,w7,w3,w4,w6]
def c2124 := leaf 7 0 [w10,w1,w2,w89,w7,w3,w4,w6]
def c2125 := leaf 7 1 [w12,w3,w89,w7,w2,w4,w6]
def c2126 := leaf 7 0 [w12,w1,w3,w89,w7,w2,w4,w6]
def c2127 := leaf 7 0 [w95,w1,w3,w89,w7,w2,w4,w6]
def c2128 := leaf 7 0 [w94,w1,w3,w89,w7,w2,w4,w6]
def c2129 := leaf 7 1 [w13,w3,w89,w7,w2,w4,w6]
def c2130 := leaf 7 0 [w13,w1,w3,w89,w7,w2,w4,w6]
def c2131 := leaf 7 0 [w96,w1,w4,w89,w7,w2,w3,w6]
def c2132 := leaf 7 0 [w97,w1,w4,w89,w7,w2,w3,w6]
def c2133 := leaf 7 0 [w98,w1,w4,w89,w7,w2,w3,w6]
def c2134 := leaf 7 0 [w99,w1,w4,w89,w7,w2,w3,w6]
def c2135 := leaf 7 0 [w104,w1,w6,w89,w7,w2,w3,w4]
def c2136 := leaf 7 0 [w105,w1,w6,w89,w7,w2,w3,w4]
def c2137 := leaf 7 0 [w106,w1,w6,w89,w7,w2,w3,w4]
def c2138 := leaf 7 0 [w107,w1,w6,w89,w7,w2,w3,w4]
def c2139 := leaf 7 0 [w34,w2,w3,w89,w7,w1,w4,w6]
def c2140 := leaf 7 0 [w35,w2,w3,w89,w7,w1,w4,w6]
def c2141 := leaf 7 0 [w37,w2,w3,w89,w7,w1,w4,w6]
def c2142 := leaf 7 0 [w36,w2,w3,w89,w7,w1,w4,w6]
def c2143 := leaf 7 0 [w54,w2,w4,w89,w7,w1,w3,w6]
def c2144 := leaf 7 0 [w55,w2,w4,w89,w7,w1,w3,w6]
def c2145 := leaf 7 0 [w56,w2,w4,w89,w7,w1,w3,w6]
def c2146 := leaf 7 0 [w57,w2,w4,w89,w7,w1,w3,w6]
def c2147 := leaf 7 0 [w62,w2,w6,w89,w7,w1,w3,w4]
def c2148 := leaf 7 0 [w63,w2,w6,w89,w7,w1,w3,w4]
def c2149 := leaf 7 0 [w64,w2,w6,w89,w7,w1,w3,w4]
def c2150 := leaf 7 0 [w65,w2,w6,w89,w7,w1,w3,w4]
def c2151 := leaf 7 0 [w38,w3,w4,w89,w7,w1,w2,w6]
def c2152 := leaf 7 0 [w39,w3,w4,w89,w7,w1,w2,w6]
def c2153 := leaf 7 0 [w40,w3,w4,w89,w7,w1,w2,w6]
def c2154 := leaf 7 0 [w41,w3,w4,w89,w7,w1,w2,w6]
def c2155 := leaf 7 0 [w46,w3,w6,w89,w7,w1,w2,w4]
def c2156 := leaf 7 0 [w47,w3,w6,w89,w7,w1,w2,w4]
def c2157 := leaf 7 0 [w48,w3,w6,w89,w7,w1,w2,w4]
def c2158 := leaf 7 0 [w49,w3,w6,w89,w7,w1,w2,w4]
def c2159 := leaf 7 0 [w74,w4,w6,w89,w7,w1,w2,w3]
def c2160 := leaf 7 0 [w75,w4,w6,w89,w7,w1,w2,w3]
def c2161 := leaf 7 0 [w76,w4,w6,w89,w7,w1,w2,w3]
def c2162 := leaf 7 0 [w77,w4,w6,w89,w7,w1,w2,w3]
def c2072 := node 7 2 [w89,w7,w1,w2,w3,w4,w6] [c2073,c2074,c2075,c2076,c2077,c2078,c2079,c2080,c2081,c2082,c2083,c2084,c2085,c2086,c2087,c2088,c2089,c2090,c2091,c2092,c2093,c2094,c2095,c2096,c2097,c2098,c2099,c2100,c2101,c2102,c2103,c2104,c2105,c2106,c2107,c2108,c2109,c2110,c2111,c2112,c2113,c2114,c2115,c2116,c2117,c2118,c2119,c2120,c2121,c2122,c2123,c2124,c2125,c2126,c2127,c2128,c2129,c2130,c2131,c2132,c2133,c2134,c2135,c2136,c2137,c2138,c2139,c2140,c2141,c2142,c2143,c2144,c2145,c2146,c2147,c2148,c2149,c2150,c2151,c2152,c2153,c2154,c2155,c2156,c2157,c2158,c2159,c2160,c2161,c2162]
def c2164 := leaf 7 0 [w87,w89,w7,w1,w2,w3,w4,w6]
def c2165 := leaf 7 0 [w87,w5,w7,w1,w2,w3,w4,w6]
def c2166 := leaf 7 0 [w86,w89,w5,w1,w2,w3,w4,w6]
def c2167 := leaf 7 0 [w86,w7,w5,w1,w2,w3,w4,w6]
def c2168 := leaf 7 0 [w184,w89,w5,w7,w2,w3,w4,w6]
def c2169 := leaf 7 0 [w184,w1,w5,w7,w2,w3,w4,w6]
def c2170 := leaf 7 0 [w586,w1,w5,w7,w2,w3,w4,w6]
def c2171 := leaf 7 0 [w168,w89,w5,w7,w2,w3,w4,w6]
def c2172 := leaf 7 0 [w168,w1,w5,w7,w2,w3,w4,w6]
def c2173 := leaf 7 0 [w587,w1,w5,w7,w2,w3,w4,w6]
def c2174 := leaf 7 0 [w588,w2,w5,w7,w1,w3,w4,w6]
def c2175 := leaf 7 0 [w589,w2,w5,w7,w1,w3,w4,w6]
def c2176 := leaf 7 0 [w590,w2,w5,w7,w1,w3,w4,w6]
def c2177 := leaf 7 0 [w591,w2,w5,w7,w1,w3,w4,w6]
def c2178 := leaf 7 0 [w418,w3,w5,w7,w1,w2,w4,w6]
def c2179 := leaf 7 0 [w592,w3,w5,w7,w1,w2,w4,w6]
def c2180 := leaf 7 0 [w404,w3,w5,w7,w1,w2,w4,w6]
def c2181 := leaf 7 0 [w593,w3,w5,w7,w1,w2,w4,w6]
def c2182 := leaf 7 0 [w594,w4,w5,w7,w1,w2,w3,w6]
def c2183 := leaf 7 0 [w595,w4,w5,w7,w1,w2,w3,w6]
def c2184 := leaf 7 0 [w596,w4,w5,w7,w1,w2,w3,w6]
def c2185 := leaf 7 0 [w597,w4,w5,w7,w1,w2,w3,w6]
def c2186 := leaf 7 0 [w598,w6,w5,w7,w1,w2,w3,w4]
def c2187 := leaf 7 0 [w599,w6,w5,w7,w1,w2,w3,w4]
def c2188 := leaf 7 0 [w600,w6,w5,w7,w1,w2,w3,w4]
def c2189 := leaf 7 0 [w601,w6,w5,w7,w1,w2,w3,w4]
def c2190 := leaf 7 0 [w86,w5,w89,w1,w2,w3,w4,w6]
def c2191 := leaf 7 0 [w86,w7,w89,w1,w2,w3,w4,w6]
def c2192 := leaf 7 0 [w87,w7,w89,w1,w2,w3,w4,w6]
def c2193 := leaf 7 0 [w88,w5,w89,w1,w2,w3,w4,w6]
def c2194 := leaf 7 0 [w88,w7,w89,w1,w2,w3,w4,w6]
def c2195 := leaf 7 0 [w100,w1,w89,w7,w2,w3,w4,w6]
def c2196 := leaf 7 1 [w101,w89,w7,w2,w3,w4,w6]
def c2197 := leaf 7 0 [w101,w5,w89,w7,w2,w3,w4,w6]
def c2198 := leaf 7 0 [w101,w1,w89,w7,w2,w3,w4,w6]
def c2199 := leaf 7 0 [w103,w1,w89,w7,w2,w3,w4,w6]
def c2200 := leaf 7 1 [w102,w89,w7,w2,w3,w4,w6]
def c2201 := leaf 7 0 [w102,w5,w89,w7,w2,w3,w4,w6]
def c2202 := leaf 7 0 [w102,w1,w89,w7,w2,w3,w4,w6]
def c2203 := leaf 7 0 [w58,w2,w89,w7,w1,w3,w4,w6]
def c2204 := leaf 7 0 [w59,w2,w89,w7,w1,w3,w4,w6]
def c2205 := leaf 7 0 [w61,w2,w89,w7,w1,w3,w4,w6]
def c2206 := leaf 7 0 [w60,w2,w89,w7,w1,w3,w4,w6]
def c2207 := leaf 7 0 [w42,w3,w89,w7,w1,w2,w4,w6]
def c2208 := leaf 7 0 [w43,w3,w89,w7,w1,w2,w4,w6]
def c2209 := leaf 7 0 [w45,w3,w89,w7,w1,w2,w4,w6]
def c2210 := leaf 7 0 [w44,w3,w89,w7,w1,w2,w4,w6]
def c2211 := leaf 7 0 [w70,w4,w89,w7,w1,w2,w3,w6]
def c2212 := leaf 7 0 [w71,w4,w89,w7,w1,w2,w3,w6]
def c2213 := leaf 7 0 [w73,w4,w89,w7,w1,w2,w3,w6]
def c2214 := leaf 7 0 [w72,w4,w89,w7,w1,w2,w3,w6]
def c2215 := leaf 7 0 [w82,w6,w89,w7,w1,w2,w3,w4]
def c2216 := leaf 7 0 [w83,w6,w89,w7,w1,w2,w3,w4]
def c2217 := leaf 7 0 [w84,w6,w89,w7,w1,w2,w3,w4]
def c2218 := leaf 7 0 [w85,w6,w89,w7,w1,w2,w3,w4]
def c2219 := leaf 7 0 [w108,w7,w89,w5,w2,w3,w4,w6]
def c2220 := leaf 7 0 [w111,w7,w89,w5,w2,w3,w4,w6]
def c2221 := leaf 7 0 [w12,w3,w89,w5,w7,w2,w4,w6]
def c2222 := leaf 7 0 [w13,w3,w89,w5,w7,w2,w4,w6]
def c2163 := node 7 1 [w89,w5,w7,w1,w2,w3,w4,w6] [c2073,c1991,c2164,c2165,c1994,c2166,c2167,c581,c2168,c2169,c2170,c732,c2171,c2172,c2173,c2174,c2175,c2176,c2177,c2178,c2179,c2180,c2181,c2182,c2183,c2184,c2185,c2186,c2187,c2188,c2189,c2074,c2190,c2191,c2192,c2193,c2194,c2195,c2196,c2197,c2198,c2199,c2200,c2201,c2202,c2203,c2204,c2205,c2206,c2207,c2208,c2209,c2210,c2211,c2212,c2213,c2214,c2215,c2216,c2217,c2218,c2219,c2220,c2221,c2222]
def c2223 := leaf 8 1 [w90,w6,w7,w1,w2,w3,w4,w5]
def c2225 := leaf 7 0 [w93,w91,w7,w1,w2,w3,w4,w5]
def c2226 := leaf 7 0 [w93,w6,w7,w1,w2,w3,w4,w5]
def c2227 := leaf 7 0 [w11,w6,w7,w1,w2,w3,w4,w5]
def c2228 := leaf 7 0 [w92,w91,w6,w1,w2,w3,w4,w5]
def c2229 := leaf 7 0 [w92,w7,w6,w1,w2,w3,w4,w5]
def c2230 := leaf 7 0 [w11,w7,w6,w1,w2,w3,w4,w5]
def c2231 := leaf 7 1 [w602,w6,w7,w2,w3,w4,w5]
def c2232 := leaf 7 0 [w602,w91,w6,w7,w2,w3,w4,w5]
def c2233 := leaf 7 0 [w602,w1,w6,w7,w2,w3,w4,w5]
def c2234 := leaf 7 0 [w603,w1,w6,w7,w2,w3,w4,w5]
def c2235 := leaf 7 1 [w604,w6,w7,w2,w3,w4,w5]
def c2236 := leaf 7 0 [w604,w91,w6,w7,w2,w3,w4,w5]
def c2237 := leaf 7 0 [w604,w1,w6,w7,w2,w3,w4,w5]
def c2238 := leaf 7 0 [w204,w1,w6,w7,w2,w3,w4,w5]
def c2239 := leaf 7 1 [w605,w6,w7,w1,w3,w4,w5]
def c2240 := leaf 7 0 [w605,w91,w6,w7,w1,w3,w4,w5]
def c2241 := leaf 7 0 [w605,w2,w6,w7,w1,w3,w4,w5]
def c2242 := leaf 7 0 [w315,w2,w6,w7,w1,w3,w4,w5]
def c2243 := leaf 7 1 [w606,w6,w7,w1,w3,w4,w5]
def c2244 := leaf 7 0 [w606,w91,w6,w7,w1,w3,w4,w5]
def c2245 := leaf 7 0 [w606,w2,w6,w7,w1,w3,w4,w5]
def c2246 := leaf 7 0 [w334,w2,w6,w7,w1,w3,w4,w5]
def c2247 := leaf 7 1 [w607,w6,w7,w1,w2,w4,w5]
def c2248 := leaf 7 0 [w607,w91,w6,w7,w1,w2,w4,w5]
def c2249 := leaf 7 0 [w607,w3,w6,w7,w1,w2,w4,w5]
def c2250 := leaf 7 0 [w435,w3,w6,w7,w1,w2,w4,w5]
def c2251 := leaf 7 1 [w608,w6,w7,w1,w2,w4,w5]
def c2252 := leaf 7 0 [w608,w91,w6,w7,w1,w2,w4,w5]
def c2253 := leaf 7 0 [w608,w3,w6,w7,w1,w2,w4,w5]
def c2254 := leaf 7 0 [w479,w3,w6,w7,w1,w2,w4,w5]
def c2255 := leaf 7 1 [w609,w6,w7,w1,w2,w3,w5]
def c2256 := leaf 7 0 [w609,w91,w6,w7,w1,w2,w3,w5]
def c2257 := leaf 7 0 [w609,w4,w6,w7,w1,w2,w3,w5]
def c2258 := leaf 7 0 [w540,w4,w6,w7,w1,w2,w3,w5]
def c2259 := leaf 7 1 [w610,w6,w7,w1,w2,w3,w5]
def c2260 := leaf 7 0 [w610,w91,w6,w7,w1,w2,w3,w5]
def c2261 := leaf 7 0 [w610,w4,w6,w7,w1,w2,w3,w5]
def c2262 := leaf 7 0 [w556,w4,w6,w7,w1,w2,w3,w5]
def c2263 := leaf 7 1 [w611,w6,w7,w1,w2,w3,w4]
def c2264 := leaf 7 0 [w611,w91,w6,w7,w1,w2,w3,w4]
def c2265 := leaf 7 0 [w611,w5,w6,w7,w1,w2,w3,w4]
def c2266 := leaf 7 0 [w612,w5,w6,w7,w1,w2,w3,w4]
def c2267 := leaf 7 1 [w613,w6,w7,w1,w2,w3,w4]
def c2268 := leaf 7 0 [w613,w91,w6,w7,w1,w2,w3,w4]
def c2269 := leaf 7 0 [w613,w5,w6,w7,w1,w2,w3,w4]
def c2270 := leaf 7 0 [w571,w5,w6,w7,w1,w2,w3,w4]
def c2271 := leaf 7 0 [w90,w6,w91,w1,w2,w3,w4,w5]
def c2272 := leaf 7 0 [w90,w7,w91,w1,w2,w3,w4,w5]
def c2273 := leaf 7 0 [w92,w6,w91,w1,w2,w3,w4,w5]
def c2274 := leaf 7 0 [w93,w7,w91,w1,w2,w3,w4,w5]
def c2275 := leaf 7 0 [w83,w5,w91,w7,w1,w2,w3,w4]
def c2276 := leaf 7 0 [w85,w5,w91,w7,w1,w2,w3,w4]
def c2277 := leaf 7 0 [w108,w7,w91,w6,w2,w3,w4,w5]
def c2278 := leaf 7 0 [w111,w7,w91,w6,w2,w3,w4,w5]
def c2279 := leaf 7 0 [w86,w7,w91,w6,w1,w2,w3,w4]
def c2280 := leaf 7 0 [w89,w7,w91,w6,w1,w2,w3,w4]
def c2281 := leaf 7 0 [w12,w3,w91,w6,w7,w2,w4,w5]
def c2282 := leaf 7 0 [w13,w3,w91,w6,w7,w2,w4,w5]
def c2283 := leaf 7 0 [w101,w5,w91,w6,w7,w2,w3,w4]
def c2284 := leaf 7 0 [w102,w5,w91,w6,w7,w2,w3,w4]
def c2224 := node 7 1 [w91,w6,w7,w1,w2,w3,w4,w5] [c2225,c2226,c2227,c2228,c2229,c2230,c2231,c2232,c2233,c2234,c2235,c2236,c2237,c2238,c2239,c2240,c2241,c2242,c2243,c2244,c2245,c2246,c2247,c2248,c2249,c2250,c2251,c2252,c2253,c2254,c2255,c2256,c2257,c2258,c2259,c2260,c2261,c2262,c2263,c2264,c2265,c2266,c2267,c2268,c2269,c2270,c2271,c2272,c2273,c2274,c2275,c2276,c2277,c2278,c2279,c2280,c2281,c2282,c2283,c2284]
def c2286 := leaf 7 0 [w90,w92,w7,w1,w2,w3,w4,w5]
def c2287 := leaf 7 0 [w90,w6,w7,w1,w2,w3,w4,w5]
def c2288 := leaf 7 0 [w91,w92,w6,w1,w2,w3,w4,w5]
def c2289 := leaf 7 0 [w91,w7,w6,w1,w2,w3,w4,w5]
def c2290 := leaf 7 0 [w614,w1,w6,w7,w2,w3,w4,w5]
def c2291 := leaf 7 1 [w615,w6,w7,w2,w3,w4,w5]
def c2292 := leaf 7 0 [w615,w92,w6,w7,w2,w3,w4,w5]
def c2293 := leaf 7 0 [w615,w1,w6,w7,w2,w3,w4,w5]
def c2294 := leaf 7 0 [w616,w1,w6,w7,w2,w3,w4,w5]
def c2295 := leaf 7 1 [w617,w6,w7,w2,w3,w4,w5]
def c2296 := leaf 7 0 [w617,w92,w6,w7,w2,w3,w4,w5]
def c2297 := leaf 7 0 [w617,w1,w6,w7,w2,w3,w4,w5]
def c2298 := leaf 7 0 [w297,w2,w6,w7,w1,w3,w4,w5]
def c2299 := leaf 7 0 [w618,w2,w6,w7,w1,w3,w4,w5]
def c2300 := leaf 7 0 [w317,w2,w6,w7,w1,w3,w4,w5]
def c2301 := leaf 7 0 [w619,w2,w6,w7,w1,w3,w4,w5]
def c2302 := leaf 7 0 [w477,w3,w6,w7,w1,w2,w4,w5]
def c2303 := leaf 7 0 [w620,w3,w6,w7,w1,w2,w4,w5]
def c2304 := leaf 7 0 [w467,w3,w6,w7,w1,w2,w4,w5]
def c2305 := leaf 7 0 [w621,w3,w6,w7,w1,w2,w4,w5]
def c2306 := leaf 7 0 [w527,w4,w6,w7,w1,w2,w3,w5]
def c2307 := leaf 7 0 [w622,w4,w6,w7,w1,w2,w3,w5]
def c2308 := leaf 7 0 [w542,w4,w6,w7,w1,w2,w3,w5]
def c2309 := leaf 7 0 [w623,w4,w6,w7,w1,w2,w3,w5]
def c2310 := leaf 7 0 [w624,w5,w6,w7,w1,w2,w3,w4]
def c2311 := leaf 7 1 [w625,w6,w7,w1,w2,w3,w4]
def c2312 := leaf 7 0 [w625,w92,w6,w7,w1,w2,w3,w4]
def c2313 := leaf 7 0 [w625,w5,w6,w7,w1,w2,w3,w4]
def c2314 := leaf 7 0 [w626,w5,w6,w7,w1,w2,w3,w4]
def c2315 := leaf 7 1 [w627,w6,w7,w1,w2,w3,w4]
def c2316 := leaf 7 0 [w627,w92,w6,w7,w1,w2,w3,w4]
def c2317 := leaf 7 0 [w627,w5,w6,w7,w1,w2,w3,w4]
def c2318 := leaf 7 0 [w90,w7,w92,w1,w2,w3,w4,w5]
def c2319 := leaf 7 0 [w91,w6,w92,w1,w2,w3,w4,w5]
def c2320 := leaf 7 0 [w93,w6,w92,w1,w2,w3,w4,w5]
def c2321 := leaf 7 0 [w93,w7,w92,w1,w2,w3,w4,w5]
def c2322 := leaf 7 0 [w83,w5,w92,w7,w1,w2,w3,w4]
def c2323 := leaf 7 0 [w85,w5,w92,w7,w1,w2,w3,w4]
def c2324 := leaf 7 0 [w108,w7,w92,w6,w2,w3,w4,w5]
def c2325 := leaf 7 0 [w111,w7,w92,w6,w2,w3,w4,w5]
def c2326 := leaf 7 0 [w86,w7,w92,w6,w1,w2,w3,w4]
def c2327 := leaf 7 0 [w89,w7,w92,w6,w1,w2,w3,w4]
def c2328 := leaf 7 0 [w12,w3,w92,w6,w7,w2,w4,w5]
def c2329 := leaf 7 0 [w13,w3,w92,w6,w7,w2,w4,w5]
def c2330 := leaf 7 0 [w101,w5,w92,w6,w7,w2,w3,w4]
def c2331 := leaf 7 0 [w102,w5,w92,w6,w7,w2,w3,w4]
def c2285 := node 7 1 [w92,w6,w7,w1,w2,w3,w4,w5] [c2227,c2286,c2287,c2230,c2288,c2289,c2290,c2291,c2292,c2293,c2294,c2295,c2296,c2297,c2298,c2299,c2300,c2301,c2302,c2303,c2304,c2305,c2306,c2307,c2308,c2309,c2310,c2311,c2312,c2313,c2314,c2315,c2316,c2317,c2318,c2319,c2320,c2321,c2322,c2323,c2324,c2325,c2326,c2327,c2328,c2329,c2330,c2331]
def c2332 := leaf 8 1 [w93,w6,w7,w1,w2,w3,w4,w5]
def c0 := node 8 3 [w1,w2,w3,w4,w5,w6,w7] [c1,c2,c3,c4,c5,c103,c167,c168,c169,c260,c261,c262,c313,c314,c315,c316,c409,c410,c501,c502,c503,c504,c505,c556,c557,c650,c708,c709,c710,c801,c802,c803,c866,c867,c868,c869,c870,c871,c872,c919,c920,c921,c922,c987,c988,c989,c990,c991,c1040,c1091,c1092,c1144,c1145,c1146,c1194,c1241,c1293,c1340,c1341,c1342,c1395,c1396,c1397,c1444,c1491,c1542,c1593,c1594,c1595,c1596,c1651,c1710,c1711,c1712,c1713,c1714,c1779,c1830,c1831,c1832,c1833,c1890,c1891,c1990,c2070,c2071,c2072,c2163,c2223,c2224,c2285,c2332]
def inputs : List W := [w1,w2,w3,w4,w5,w6,w7]
theorem rootFalse : optimized 9 (10-inputs.length) inputs = false := c0.property
theorem reject : search 9 inputs = false := by
  unfold search
  rw [← List.any_filter]
  have only : inputs.sublists.filter (fun ws => decide (ws.length ≤ 10) && (cuts ws == -1)) = [inputs] := by decide +kernel
  rw [only]
  simp only [List.any_cons,List.any_nil,Bool.or_false]
  exact rootFalse
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem lowerS (C : Circuit) (ok : FanInTwo C) (eval : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Fk x) :
    9 < binaryCost C.gates :=
  bound_from_search inputs rfl (by decide +kernel) reject (by decide +kernel) C.gates C.output ok eval

end PEqualNP.Outside.V_meta_102314__k11_aux.Signed

namespace PEqualNP.Outside.V_meta_102314__k11_aux.Mono

-- Adapted from the Apache-2.0 live-wire checker by Bastian Milan (PR 12547),
-- as specialized in PEqualNP.Outside.L_meta_20588.

open PEqualNP.Outside.V_meta_102314__k11_aux.Signed (build live compress live_card live_separates first_live)

abbrev W := BitVec 96

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 48 := ((x >>> 48) &&& ~~~x).setWidth 48

def cuts (ws : List W) : BitVec 48 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 48) ++ (0 : BitVec 48)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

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

def differs (i : Fin 48) (w : W) : Prop :=
  w.getLsbD (48 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 48) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (48 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (48 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 48, differs i goal := by
  unfold differs
  decide +kernel

theorem cuts_spec (ws : List W) (i : Fin 48) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 96 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 48)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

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

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  ((ops a b).filter (fun w => w ∉ a :: b :: r)).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

set_option maxRecDepth 100000 in
theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (fresh : z ∉ a :: b :: r) (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_filter.mpr ⟨List.mem_toFinset.mp hz,decide_eq_true fresh⟩, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 96 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

def bit (k : Fin 96) (z : W) : Bool := z[k.val]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 96) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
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
    · exact ⟨BitVec.allOnes 96, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 96 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 96 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 96 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 96 ∨ t ∈ available ∨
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
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 96) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 96 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

abbrev State := ℕ × List W

def branches (extra : ℕ) (a b : W) (r : List W) : List State :=
  ((ops a b).filter (fun w => w ∉ a :: b :: r)).flatMap fun w =>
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
  apply congrArg (List.any ((ops a b).filter (fun w => w ∉ a :: b :: r)))
  funext w
  simp only [List.any_append, any_guard]
  generalize (extra != 0) = b₁
  cases b₁ <;> simp [Bool.or_assoc, Bool.and_assoc]

def children (extra : ℕ) (ws : List W) : List State :=
  (pairs ws).flatMap fun (a,b,r) => branches extra a b r

theorem descend {k : ℕ} {ws : List W} (hn : ws.Nodup) (h : live basicOps goal (k+1) ws.toFinset) :
    ws = [goal] ∨ ∃ st ∈ children (k+2-ws.length) ws, st.2.Nodup ∧ live basicOps goal k st.2.toFinset := by
  classical
  let extra := k+2-ws.length
  let accept : ℕ → List W → Bool := fun _ vs => decide (vs.Nodup ∧ live basicOps goal k vs.toFinset)
  have room : extra + ws.length = k+2 := by
    have card := live_card h
    rw [List.toFinset_card_of_nodup hn] at card
    dsimp [extra]
    omega
  rcases first_live h with done | ⟨a,ha,b,hb,hab,z,hz,hout,needed,hs,tail⟩
  · exact .inl (singleton_list hn done)
  · right
    obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra accept a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps goal k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      apply dispatch_complete (k := k) (extra := extra) accept (fun hz => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hz))) hop hk (by omega) (by omega) (cuts_full hl)
      exact decide_eq_true ⟨hnd,hl⟩
    have choose : ∃ p ∈ pairs ws, dispatch extra accept p.1 p.2.1 p.2.2 = true := by
      rcases hm with direct | swap
      · exact ⟨(a,b,r),direct,go hp hs hz⟩
      · exact ⟨(b,a,r),swap,go (hp.trans (.swap _ _ _)) (by rw [hs,Finset.insert_comm]) (ops_swap a b ▸ hz)⟩
    obtain ⟨⟨aa,bb,rr⟩,pairMem,yes⟩ := choose
    rw [branch_eq] at yes
    obtain ⟨st,hst,hit⟩ := List.any_eq_true.mp yes
    exact ⟨st,List.mem_flatMap.mpr ⟨(aa,bb,rr),pairMem,hst⟩,of_decide_eq_true hit⟩

def decode (atoms : ℕ → W) : ℕ → ℕ → List W
  | 0, _ => []
  | n+1, z =>
    if z ≤ 1 then [] else
    if z%8 < 7 then atoms (z%8) :: decode atoms n (z/8)
    else if z%64 < 63 then atoms (7+4*(z%64/8)+(z/64)%4) :: decode atoms n (z/256)
    else atoms ((z/64)%1024) :: decode atoms n (z/65536)

abbrev Blocks := Array (Array ℕ)
def readBlock (t : Blocks) (i : ℕ) : ℕ := (t[i/32]!)[i%32]!
abbrev Db := ℕ × ℕ × Blocks × Blocks
def entry (atoms : ℕ → W) (db : Db) (i : ℕ) := decode atoms 12 (readBlock db.2.2.2 i)
def address (db : Db) (ws : List W) : ℕ :=
  let hashes := ws.foldl (fun (h : ℕ × ℕ) w =>
    let z := 1 + w.toNat % 1000000007
    let u := z*z % 1000000007
    (h.1 + u, h.2 + u*z % 1000000007)) (0,0)
  let off := readBlock db.2.2.1 (hashes.1 % db.2.1)
  (hashes.2+off) % db.1
def found (atoms : ℕ → W) (db : Db) (ws : List W) : Bool :=
  if db.1 = 0 then false else
    let i := address db ws
    decide (i < db.1) && decide (ws.Perm (entry atoms db i))
def ready (atoms : ℕ → W) (db : Db) (k : ℕ) (ws : List W) : Bool :=
  (ws != [goal]) && (children (k+2-ws.length) ws).all (fun s => found atoms db s.2)

def dead (k : ℕ) (ws : List W) := ws.Nodup → ¬ live basicOps goal k ws.toFinset
def validDb (atoms : ℕ → W) (db : Db) (k : ℕ) := ∀ i, i < db.1 → dead k (entry atoms db i)

theorem found_dead {atoms : ℕ → W} {db : Db} {k : ℕ} (v : validDb atoms db k)
    {ws : List W} (hf : found atoms db ws = true) : dead k ws := by
  unfold found at hf
  split at hf
  · contradiction
  · obtain ⟨hb,perm⟩ := Bool.and_eq_true_iff.mp hf
    have hp := of_decide_eq_true perm
    have old := v _ (of_decide_eq_true hb)
    intro nd hl
    have eq : ws.toFinset = (entry atoms db (address db ws)).toFinset := by
      ext x
      simp only [List.mem_toFinset,hp.mem_iff]
    exact old (hp.nodup_iff.mp nd) (eq ▸ hl)

theorem checked_dead {atoms db k ws} (v : validDb atoms db k)
    (hr : ready atoms db k ws = true) : dead (k+1) ws := by
  intro nd hl
  obtain ⟨unfinished,all_⟩ := Bool.and_eq_true_iff.mp hr
  rcases descend nd hl with done_ | ⟨st,hm,nd',h'⟩
  · simp [done_] at unfinished
  · exact (found_dead v (List.all_eq_true.mp all_ st hm)) nd' h'

def checkedRange (atoms : ℕ → W) (prev cur : Db) (k lo hi : ℕ) :=
  ∀ i, lo ≤ i → i < hi → ready atoms prev k (entry atoms cur i) = true

theorem chunk (atoms : ℕ → W) (prev cur : Db) (k lo n : ℕ)
    (check_ : (List.range n).all (fun j => ready atoms prev k (entry atoms cur (lo+j))) = true := by decide +kernel) :
    checkedRange atoms prev cur k lo (lo+n) := by
  intro i hlow hhigh
  have hm : i-lo ∈ List.range n := List.mem_range.mpr (by omega)
  simpa only [Nat.add_sub_of_le hlow] using List.all_eq_true.mp check_ (i-lo) hm

theorem joinRange {atoms prev cur k lo mid hi}
    (l : checkedRange atoms prev cur k lo mid) (r : checkedRange atoms prev cur k mid hi) :
    checkedRange atoms prev cur k lo hi := by
  intro i a b
  by_cases h : i < mid
  · exact l i a h
  · exact r i (by omega) b

theorem nextDb {atoms prev cur k} (v : validDb atoms prev k)
    (r : checkedRange atoms prev cur k 0 cur.1) : validDb atoms cur (k+1) := by
  intro i hi
  exact checked_dead v (r i (Nat.zero_le _) hi)

def aw0 : W := (281474976645120*2^48+273748212644088)
def aw1 : W := (280375465148415*2^48+218557040740038)
def aw2 : W := (4278255615*2^48+199792042292661)
def aw3 : W := (280379743273215*2^48+29803232828187)
def aw4 : W := (4294967040*2^48+118109107874667)
def aw5 : W := (1095216660480*2^48+7726764066567)
def aw6 : W := (16711680*2^48+166677339150231)
def aw7 : W := (1095216660480*2^48+0)
def aw8 : W := (16711680*2^48+3311470314243)
def aw9 : W := (1095233372160*2^48+7726764066567)
def aw10 : W := (1095233372160*2^48+166677339150231)
def aw11 : W := (16711680*2^48+158950575083664)
def aw12 : W := (4278255360*2^48+36426173456673)
def aw13 : W := (65535*2^48+145704693826692)
def aw14 : W := (281470681808895*2^48+218557040740038)
def aw15 : W := (280375465083135*2^48+2207646876162)
def aw16 : W := (1099511627520*2^48+118109107874667)
def aw17 : W := (281474959933695*2^48+29803232828187)
def aw18 : W := (280379759984895*2^48+29803232828187)
def aw19 : W := (1099511627520*2^48+122524401626991)
def aw20 : W := (4294967295*2^48+199792042292661)
def aw21 : W := (1099494916095*2^48+199792042292661)
def aw22 : W := (280375465148415*2^48+72852346913346)
def aw23 : W := (280379760050175*2^48+118109107874667)
def aw24 : W := (4278190335*2^48+18764998447377)
def aw25 : W := (280375465148415*2^48+216349393863876)
def aw26 : W := (280379760050175*2^48+135770282883963)
def aw27 : W := (280379743272960*2^48+26491762513944)
def aw28 : W := (281474959933695*2^48+34218526580511)
def aw29 : W := (281474976710655*2^48+279267329834493)
def aw30 : W := (4278255615*2^48+54087348465969)
def aw31 : W := (4294967040*2^48+38633820332835)
def aw32 : W := (281470681743615*2^48+7726764066567)
def aw33 : W := (280379759984895*2^48+175507926654879)
def aw34 : W := (280379743273215*2^48+27595585952025)
def aw35 : W := (4294901760*2^48+114797637560424)
def aw36 : W := (4294967295*2^48+201999689168823)
def aw37 : W := (281470681808895*2^48+219660864178119)
def aw38 : W := (4278255615*2^48+198688218854580)
def aw39 : W := (1095233372160*2^48+0)
def aw40 : W := (4278255615*2^48+164469692274069)
def aw41 : W := (65280*2^48+72852346913346)
def aw42 : W := (4294967040*2^48+115901460998505)
def aw43 : W := (4294967040*2^48+117005284436586)
def aw44 : W := (280379743273215*2^48+12142057818891)
def aw45 : W := (16711680*2^48+0)
def aw46 : W := (281474976710655*2^48+280371153272574)
def aw47 : W := (280379743273215*2^48+20972645323539)
def aw48 : W := (280379743273215*2^48+28699409390106)
def aw49 : W := (280379760050175*2^48+263813801701359)
def aw50 : W := (1099494916095*2^48+201999689168823)
def aw51 : W := (1095233372160*2^48+3311470314243)
def aw52 : W := (280375481860095*2^48+237322039187415)
def aw53 : W := (1095216660480*2^48+5519117190405)
def aw54 : W := (1095233372160*2^48+158950575083664)
def aw55 : W := (4278255615*2^48+182130867283365)
def aw56 : W := (4278190080*2^48+12142057818891)
def aw57 : W := (280375465148415*2^48+147912340702854)
def aw58 : W := (280379743338495*2^48+246152626692063)
def aw59 : W := (1095216660480*2^48+3311470314243)
def aw60 : W := (4294902015*2^48+166677339150231)
def aw61 : W := (1095216660480*2^48+6622940628486)
def aw62 : W := (280375481794815*2^48+166677339150231)
def aw63 : W := (280379743338495*2^48+272644389206007)
def aw64 : W := (280375465082880*2^48+211934100111552)
def aw65 : W := (281474976710400*2^48+277059682958331)
def aw66 : W := (281474976645375*2^48+277059682958331)
def aw67 : W := (16711680*2^48+20972645323539)
def aw68 : W := (16711680*2^48+164469692274069)
def aw69 : W := (4278190080*2^48+194272925102256)
def aw70 : W := (16777215*2^48+166677339150231)
def aw71 : W := (16711680*2^48+7726764066567)
def aw72 : W := (280379743338495*2^48+210830276673471)
def aw73 : W := (16711680*2^48+165573515712150)
def aw74 : W := 164469692274069
def aw75 : W := 20972645323539
def aw76 : W := 147912340702854
def aw77 : W := 6622940628486
def aw78 : W := 5519117190405
def aw79 : W := (4294967040*2^48+281474976710655)
def aw80 : W := (281474976645120*2^48+281474976710655)
def aw81 : W := (4294967295*2^48+281474976710655)
def aw82 : W := 3311470314243
def aw83 : W := 7726764066567
def aw84 : W := (16711680*2^48+162262045397907)
def aw85 : W := (16711680*2^48+149016164140935)
def aw86 : W := (280375481860095*2^48+218557040740038)
def aw87 : W := (4278255615*2^48+36426173456673)
def aw88 : W := (1099511627775*2^48+199792042292661)
def aw89 : W := (4294967040*2^48+36426173456673)
def aw90 : W := (281474976645375*2^48+29803232828187)
def aw91 : W := (281474976710655*2^48+278163506396412)
def aw92 : W := (1099511562240*2^48+114797637560424)
def aw93 : W := (280375481860095*2^48+219660864178119)
def aw94 : W := (280375465148415*2^48+2207646876162)
def aw95 : W := (280375481860095*2^48+236218215749334)
def aw96 : W := (280379759984895*2^48+171092632902555)
def aw97 : W := (281470698520575*2^48+218557040740038)
def aw98 : W := (1099511627775*2^48+201999689168823)
def aw99 : W := (281474959933440*2^48+26491762513944)
def aw100 : W := (281474976710655*2^48+281474976710655)
def aw101 : W := (281474976645120*2^48+167781162588312)
def aw102 : W := (4278255615*2^48+163365868835988)
def aw103 : W := 2207646876162
def aw104 : W := (280379743273215*2^48+3311470314243)
def aw105 : W := (280379743338495*2^48+65125582846779)
def aw106 : W := 0
def aw107 : W := (4278255360*2^48+38633820332835)
def aw108 : W := (281474976645375*2^48+175507926654879)
def aw109 : W := (280379759984640*2^48+167781162588312)
def aw110 : W := (4278255360*2^48+82786757856075)
def aw111 : W := (4278255360*2^48+109278520370019)
def aw112 : W := 1103823438081
def aw113 : W := (280379743338495*2^48+245048803253982)
def aw114 : W := (281470681743615*2^48+2207646876162)
def aw115 : W := (280379759984640*2^48+256087037634792)
def aw116 : W := (16711680*2^48+1103823438081)
def aw117 : W := (4294967040*2^48+3311470314243)
def aw118 : W := (4278255360*2^48+47464407837483)
def aw119 : W := (281474976645375*2^48+273748212644088)
def aw120 : W := (281474976645120*2^48+26491762513944)
def aw121 : W := (280379759984640*2^48+132458812569720)
def aw122 : W := (281474976645120*2^48+277059682958331)
def aw123 : W := (280379743338495*2^48+29803232828187)
def aw124 : W := (280375465148415*2^48+145704693826692)
def aw125 : W := (280379743338495*2^48+254983214196711)
def aw126 : W := (16711680*2^48+2207646876162)
def aw127 : W := (280379760050175*2^48+281474976710655)
def aw128 : W := (4294901760*2^48+12142057818891)
def aw129 : W := (280379743273215*2^48+26491762513944)
def aw130 : W := (281474976645120*2^48+132458812569720)
def aw131 : W := (281470698520575*2^48+237322039187415)
def aw132 : W := (280375481794815*2^48+3311470314243)
def aw133 : W := (1099494915840*2^48+43049114085159)
def aw134 : W := (281470698455295*2^48+166677339150231)
def aw135 : W := (280375465083135*2^48+3311470314243)
def aw136 : W := (4294967295*2^48+118109107874667)
def aw137 : W := (281474976710400*2^48+273748212644088)
def aw138 : W := (281474976645120*2^48+256087037634792)
def aw139 : W := (1099511562240*2^48+122524401626991)
def aw140 : W := 71776119061217280
def aw141 : W := (280379743338495*2^48+208622629797309)
def aw142 : W := (4278190080*2^48+1103823438081)
def aw143 : W := (4278255615*2^48+18764998447377)
def aw144 : W := (1099511562240*2^48+7726764066567)
def aw145 : W := (280379743338495*2^48+199792042292661)
def aw146 : W := (281474976645375*2^48+34218526580511)
def aw147 : W := (4294901760*2^48+3311470314243)
def aw148 : W := (65535*2^48+164469692274069)
def aw149 : W := (1099494850560*2^48+7726764066567)
def aw150 : W := (16777215*2^48+163365868835988)
def aw151 : W := (280379759984895*2^48+166677339150231)
def aw152 : W := (281474976710655*2^48+263813801701359)
def aw153 : W := (65280*2^48+0)
def aw154 : W := (4294967295*2^48+166677339150231)
def aw155 : W := (280379743338495*2^48+100447932865371)
def aw156 : W := (16776960*2^48+73956170351427)
def aw157 : W := (4294901760*2^48+166677339150231)
def aw158 : W := (280375465148415*2^48+77267640665670)
def aw159 : W := (4278255615*2^48+195376748540337)
def aw160 : W := (281474976710655*2^48+277059682958331)
def aw161 : W := (280375465148415*2^48+214141746987714)
def aw162 : W := (16776960*2^48+3311470314243)
def aw163 : W := (280379743338495*2^48+270436742329845)
def aw164 : W := (4294967040*2^48+114797637560424)
def aw165 : W := (65535*2^48+146808517264773)
def aw166 : W := (280379760050175*2^48+246152626692063)
def aw167 : W := (280375465082880*2^48+0)
def aw168 : W := (4294967040*2^48+82786757856075)
def aw169 : W := (280375465083135*2^48+20972645323539)
def aw170 : W := (281470681743360*2^48+0)
def aw171 : W := (1095216660480*2^48+2207646876162)
def aw172 : W := (280379760050175*2^48+210830276673471)
def aw173 : W := (4278255615*2^48+58502642218293)
def aw174 : W := (281470698520575*2^48+219660864178119)
def aw175 : W := (4294967295*2^48+135770282883963)
def aw176 : W := (4294967040*2^48+47464407837483)
def aw177 : W := (281474976710655*2^48+140185576636287)
def aw178 : W := 141289400074368
def aw179 : W := (4294967295*2^48+279267329834493)
def aw180 : W := (280379743273215*2^48+18764998447377)
def aw181 : W := (281474959998975*2^48+272644389206007)
def aw182 : W := (281470681743360*2^48+7726764066567)
def aw183 : W := (4294967040*2^48+109278520370019)
def aw184 : W := (1095216660480*2^48+1103823438081)
def aw185 : W := (280379760050175*2^48+272644389206007)
def aw186 : W := (280379760049920*2^48+118109107874667)
def aw187 : W := (1099494850560*2^48+16557351571215)
def aw188 : W := (280379743338495*2^48+201999689168823)
def aw189 : W := (281470698455295*2^48+7726764066567)
def aw190 : W := (1095216725760*2^48+7726764066567)
def aw191 : W := (4278190335*2^48+20972645323539)
def aw192 : W := (1095216660735*2^48+7726764066567)
def aw193 : W := (1099494850815*2^48+25387939075863)
def aw194 : W := (281474959998975*2^48+246152626692063)
def aw195 : W := (1099511627520*2^48+281474976710655)
def aw196 : W := (4294967040*2^48+277059682958331)
def aw197 : W := (280379743272960*2^48+29803232828187)
def aw198 : W := (4294967040*2^48+122524401626991)
def aw199 : W := (1099511627775*2^48+281474976710655)
def aw200 : W := (4278190080*2^48+17661175009296)
def aw201 : W := (1095233372160*2^48+25387939075863)
def aw202 : W := (280379743273215*2^48+34218526580511)
def aw203 : W := (4278255360*2^48+195376748540337)
def aw204 : W := (1095216725760*2^48+78371464103751)
def aw205 : W := (281474976645375*2^48+274852036082169)
def aw206 : W := (4294967040*2^48+201999689168823)
def aw207 : W := (4294901760*2^48+118109107874667)
def aw208 : W := (281474959933440*2^48+34218526580511)
def aw209 : W := (281474959998975*2^48+210830276673471)
def aw210 : W := (281474976710400*2^48+274852036082169)
def aw211 : W := (1095233372160*2^48+5519117190405)
def aw212 : W := 17661175009296
def aw213 : W := (281474976645375*2^48+281474976710655)
def aw214 : W := (280379743338495*2^48+175507926654879)
def aw215 : W := (1095216660480*2^48+4415293752324)
def aw216 : W := (280379759984640*2^48+175507926654879)
def aw217 : W := (281474976645375*2^48+275955859520250)
def aw218 : W := 158950575083664
def aw219 : W := (280379760050175*2^48+262709978263278)
def aw220 : W := (65535*2^48+147912340702854)
def aw221 : W := (4294902015*2^48+20972645323539)
def aw222 : W := (4278255615*2^48+181027043845284)
def aw223 : W := (4278190335*2^48+195376748540337)
def aw224 : W := (16711680*2^48+25387939075863)
def aw225 : W := (281474976710400*2^48+281474976710655)
def aw226 : W := (4278190335*2^48+164469692274069)
def aw227 : W := (4278190335*2^48+23180292199701)
def aw228 : W := (4278255360*2^48+40841467208997)
def aw229 : W := 18764998447377
def aw230 : W := (281470681743360*2^48+211934100111552)
def aw231 : W := (4278255615*2^48+201999689168823)
def aw232 : W := (280379743273215*2^48+11038234380810)
def aw233 : W := (4294902015*2^48+160054398521745)
def aw234 : W := 4415293752324
def aw235 : W := (4294901760*2^48+194272925102256)
def aw236 : W := (16711680*2^48+163365868835988)
def aw237 : W := (281474976710400*2^48+275955859520250)
def aw238 : W := (1095216726015*2^48+149016164140935)
def aw239 : W := 166677339150231
def aw240 : W := (4278190080*2^48+35322350018592)
def aw241 : W := (4278255615*2^48+146808517264773)
def aw242 : W := (280375465083135*2^48+6622940628486)
def aw243 : W := (16711680*2^48+17661175009296)
def aw244 : W := (16711680*2^48+141289400074368)
def aw245 : W := (280375465148160*2^48+214141746987714)
def aw246 : W := (16711680*2^48+161158221959826)
def aw247 : W := (280375481794560*2^48+166677339150231)
def aw248 : W := (16776960*2^48+166677339150231)
def aw249 : W := (280375465083135*2^48+214141746987714)
def aw250 : W := (280379743272960*2^48+264917625139440)
def aw251 : W := (280379743273215*2^48+19868821885458)
def aw252 : W := (280375465148415*2^48+219660864178119)
def aw253 : W := (16776960*2^48+237322039187415)
def aw254 : W := (16711935*2^48+166677339150231)
def aw255 : W := (16711680*2^48+160054398521745)
def aw256 : W := (4294967295*2^48+263813801701359)
def aw257 : W := (280375481860095*2^48+166677339150231)
def aw258 : W := (280379759984895*2^48+135770282883963)
def aw259 : W := (280375481794560*2^48+237322039187415)
def aw260 : W := (1095233372160*2^48+149016164140935)
def aw261 : W := (280379743338495*2^48+237322039187415)
def aw262 : W := 145704693826692
def aw263 : W := (280379743272960*2^48+238425862625496)
def aw264 : W := (4278255360*2^48+199792042292661)
def aw265 : W := (280375481794560*2^48+229595275120848)
def aw266 : W := (1095233372160*2^48+164469692274069)
def aw267 : W := (280379743338495*2^48+281474976710655)
def aw268 : W := (4294901760*2^48+175507926654879)
def aw269 : W := (280379760049920*2^48+135770282883963)
def aw270 : W := (1099511562495*2^48+166677339150231)
def aw271 : W := (280379743273215*2^48+175507926654879)
def aw272 : W := (1095233372160*2^48+6622940628486)
def aw273 : W := (4294967040*2^48+135770282883963)
def aw274 : W := (4294901760*2^48+201999689168823)
def aw275 : W := (280379743338495*2^48+271540565767926)
def aw276 : W := (65535*2^48+218557040740038)
def aw277 : W := (280379760049920*2^48+259398507949035)
def aw278 : W := (4278190080*2^48+8830587504648)
def aw279 : W := (280379743272960*2^48+203103512606904)
def aw280 : W := (4278190335*2^48+29803232828187)
def aw281 : W := (1095233437440*2^48+7726764066567)
def aw282 : W := (1095216660480*2^48+149016164140935)
def aw283 : W := (1095233372160*2^48+165573515712150)
def aw284 : W := (280379759984640*2^48+26491762513944)
def aw285 : W := (1095216660480*2^48+25387939075863)
def aw286 : W := (280379743273215*2^48+241737332939739)
def aw287 : W := (1099494850560*2^48+194272925102256)
def aw288 : W := 70644700037184
def aw289 : W := (4294901760*2^48+158950575083664)
def aw290 : W := (281470681743360*2^48+219660864178119)
def aw291 : W := (280375465083135*2^48+147912340702854)
def aw292 : W := (1099494915840*2^48+36426173456673)
def aw293 : W := (280379743338495*2^48+228491451682767)
def aw294 : W := (281474976645120*2^48+280371153272574)
def aw295 : W := (1095233372160*2^48+162262045397907)
def aw296 : W := (65280*2^48+77267640665670)
def aw297 : W := (281474976645120*2^48+279267329834493)
def aw298 : W := (65280*2^48+73956170351427)
def aw299 : W := (1095233437695*2^48+166677339150231)
def aw300 : W := (281474976710655*2^48+122524401626991)
def aw301 : W := (281474976645120*2^48+114797637560424)
def aw302 : W := (280375481794815*2^48+161158221959826)
def aw303 : W := (280379759984895*2^48+20972645323539)
def aw304 : W := (4294967040*2^48+263813801701359)
def aw305 : W := (4294967295*2^48+164469692274069)
def aw306 : W := (1095216660480*2^48+166677339150231)
def aw307 : W := (280375481794560*2^48+158950575083664)
def aw308 : W := (16711680*2^48+147912340702854)
def aw309 : W := (4278190080*2^48+29803232828187)
def aw310 : W := (280379760050175*2^48+29803232828187)
def aw311 : W := (280379743273215*2^48+206414982921147)
def aw312 : W := (65280*2^48+218557040740038)
def aw313 : W := (1099494850560*2^48+201999689168823)
def aw314 : W := (4278255615*2^48+272644389206007)
def aw315 : W := (280375465148415*2^48+237322039187415)
def aw316 : W := (1099511627520*2^48+7726764066567)
def aw317 : W := (4294901760*2^48+281474976710655)
def aw318 : W := (280375465082880*2^48+218557040740038)
def aw319 : W := (4294901760*2^48+273748212644088)
def aw320 : W := (4278190080*2^48+199792042292661)
def aw321 : W := (4278255615*2^48+210830276673471)
def aw322 : W := 25387939075863
def aw323 : W := 149016164140935
def aw324 : W := (281474976710655*2^48+135770282883963)
def aw325 : W := (16777215*2^48+149016164140935)
def aw326 : W := (280379759984640*2^48+114797637560424)
def aw327 : W := (4278255360*2^48+35322350018592)
def aw328 : W := (1099511627520*2^48+38633820332835)
def aw329 : W := (280379743338495*2^48+38633820332835)
def aw330 : W := (281474976710400*2^48+118109107874667)
def aw331 : W := (281474959933695*2^48+7726764066567)
def aw332 : W := (1099511627520*2^48+43049114085159)
def aw333 : W := (280379759984895*2^48+12142057818891)
def aw334 : W := (281474959933695*2^48+16557351571215)
def aw335 : W := (4278255360*2^48+1103823438081)
def aw336 : W := (16711680*2^48+144600870388611)
def aw337 : W := (4278255360*2^48+81682934417994)
def aw338 : W := (281470681808895*2^48+72852346913346)
def aw339 : W := (281474976710655*2^48+118109107874667)
def aw340 : W := (1099494850560*2^48+12142057818891)
def aw341 : W := (1095216725760*2^48+72852346913346)
def aw342 : W := (1099511627520*2^48+277059682958331)
def aw343 : W := (281470681808895*2^48+78371464103751)
def aw344 : W := (280379760050175*2^48+65125582846779)
def aw345 : W := (280379759984895*2^48+27595585952025)
def aw346 : W := (281470698455040*2^48+166677339150231)
def aw347 : W := (281474959933695*2^48+12142057818891)
def aw348 : W := (280379760050175*2^48+254983214196711)
def aw349 : W := (280379760050175*2^48+38633820332835)
def aw350 : W := (281470698520575*2^48+236218215749334)
def aw351 : W := (1095233372160*2^48+20972645323539)
def aw352 : W := (1095216660480*2^48+20972645323539)
def aw353 : W := (1099511627520*2^48+36426173456673)
def aw354 : W := (1095216726015*2^48+145704693826692)
def aw355 : W := (281474976645375*2^48+171092632902555)
def aw356 : W := (4294901760*2^48+197584395416499)
def aw357 : W := (1095216660480*2^48+147912340702854)
def aw358 : W := (280375481794560*2^48+211934100111552)
def aw359 : W := (1099494850815*2^48+18764998447377)
def aw360 : W := (280379759984640*2^48+158950575083664)
def aw361 : W := (281474959933695*2^48+20972645323539)
def aw362 : W := (281470681808895*2^48+147912340702854)
def aw363 : W := (280379760050175*2^48+3311470314243)
def aw364 : W := (280379759984895*2^48+3311470314243)
def aw365 : W := (280375481794560*2^48+215245570425795)
def aw366 : W := (4294902015*2^48+164469692274069)
def aw367 : W := (4278190080*2^48+195376748540337)
def aw368 : W := (4278255360*2^48+73956170351427)
def aw369 : W := (281474976710655*2^48+272644389206007)
def aw370 : W := (4278190335*2^48+1103823438081)
def aw371 : W := (1099511562240*2^48+16557351571215)
def aw372 : W := (281474959933695*2^48+27595585952025)
def aw373 : W := (16777215*2^48+164469692274069)
def aw374 : W := (280379759984895*2^48+34218526580511)
def aw375 : W := (4278190080*2^48+3311470314243)
def aw376 : W := (281474959933695*2^48+28699409390106)
def aw377 : W := (281474959998975*2^48+199792042292661)
def aw378 : W := (281474976645120*2^48+264917625139440)
def aw379 : W := (281474976710655*2^48+210830276673471)
def aw380 : W := (281474976645120*2^48+275955859520250)
def aw381 : W := (281474976710655*2^48+273748212644088)
def aw382 : W := (16776960*2^48+231802921997010)
def aw383 : W := (4278190080*2^48+11038234380810)
def aw384 : W := (280375465083135*2^48+0)
def aw385 : W := (4278255360*2^48+45256760961321)
def aw386 : W := (1095216726015*2^48+7726764066567)
def aw387 : W := (280375481860095*2^48+235114392311253)
def aw388 : W := (281474959998975*2^48+201999689168823)
def aw389 : W := (4278190080*2^48+9934410942729)
def aw390 : W := 146808517264773
def aw391 : W := (281474976645120*2^48+238425862625496)
def aw392 : W := (1099511627520*2^48+117005284436586)
def aw393 : W := (280379759984895*2^48+28699409390106)
def aw394 : W := (1095216660480*2^48+164469692274069)
def aw395 : W := (4278255360*2^48+118109107874667)
def aw396 : W := (4278255615*2^48+40841467208997)
def aw397 : W := (65535*2^48+0)
def aw398 : W := (1099511562240*2^48+201999689168823)
def aw399 : W := (1099511562240*2^48+194272925102256)
def aw400 : W := (1099494916095*2^48+182130867283365)
def aw401 : W := (4278255360*2^48+108174696931938)
def aw402 : W := (1095233437440*2^48+78371464103751)
def aw403 : W := (1099494850815*2^48+7726764066567)
def aw404 : W := (4294901760*2^48+171092632902555)
def aw405 : W := 19868821885458
def aw406 : W := (1099494916095*2^48+54087348465969)
def aw407 : W := (65280*2^48+70644700037184)
def aw408 : W := (280375465082880*2^48+214141746987714)
def aw409 : W := (16776960*2^48+72852346913346)
def aw410 : W := (280379743272960*2^48+8830587504648)
def aw411 : W := (281474976645120*2^48+274852036082169)
def aw412 : W := (281470681808895*2^48+216349393863876)
def aw413 : W := (1099494916095*2^48+164469692274069)
def aw414 : W := 163365868835988
def aw415 : W := (4294967040*2^48+1103823438081)
def aw416 : W := (280379759984640*2^48+29803232828187)
def aw417 : W := (4278255360*2^48+107070873493857)
def aw418 : W := (65280*2^48+2207646876162)
def aw419 : W := (281474976710655*2^48+246152626692063)
def aw420 : W := (280379760050175*2^48+199792042292661)
def aw421 : W := (4278190335*2^48+17661175009296)
def aw422 : W := (1099511627520*2^48+115901460998505)
def aw423 : W := (4278255360*2^48+12142057818891)
def aw424 : W := (1095233372160*2^48+1103823438081)
def aw425 : W := (281474976645120*2^48+203103512606904)
def aw426 : W := (280375481860095*2^48+165573515712150)
def aw427 : W := 71940588753491349
def aw428 : W := (1099494916095*2^48+184338514159527)
def aw429 : W := (1099511562240*2^48+166677339150231)
def aw430 : W := (4278255615*2^48+145704693826692)
def aw431 : W := (280379759984895*2^48+162262045397907)
def aw432 : W := 160054398521745
def aw433 : W := (281470681808895*2^48+149016164140935)
def aw434 : W := (280379743338240*2^48+99344109427290)
def aw435 : W := (280379743338495*2^48+236218215749334)
def aw436 : W := (4278190080*2^48+158950575083664)
def aw437 : W := (281470681743615*2^48+6622940628486)
def aw438 : W := 71924031401920134
def aw439 : W := (4294967040*2^48+259398507949035)
def aw440 : W := (4294967040*2^48+195376748540337)
def aw441 : W := (281470681808895*2^48+7726764066567)
def aw442 : W := (1099511562240*2^48+281474976710655)
def aw443 : W := (281474959933440*2^48+264917625139440)
def aw444 : W := (281474976645120*2^48+175507926654879)
def aw445 : W := (280379760050175*2^48+201999689168823)
def aw446 : W := (280375465083135*2^48+143497046950530)
def aw447 : W := (1099494915840*2^48+113693814122343)
def aw448 : W := (4294967295*2^48+182130867283365)
def aw449 : W := (1099511627520*2^48+120316754750829)
def aw450 : W := (65535*2^48+163365868835988)
def aw451 : W := (280375481860095*2^48+149016164140935)
def aw452 : W := (4294967040*2^48+12142057818891)
def aw453 : W := (4294901760*2^48+35322350018592)
def aw454 : W := 71781638178407685
def aw455 : W := (280379759984895*2^48+157846751645583)
def aw456 : W := (280375481794815*2^48+20972645323539)
def aw457 : W := (280379743272960*2^48+17661175009296)
def aw458 : W := (1099511627520*2^48+121420578188910)
def aw459 : W := (4278255615*2^48+194272925102256)
def aw460 : W := (280379759984640*2^48+203103512606904)
def aw461 : W := (1095233372160*2^48+2207646876162)
def aw462 : W := (4294967295*2^48+36426173456673)
def aw463 : W := (281474976710655*2^48+275955859520250)
def aw464 : W := 143497046950530
def aw465 : W := (281474959998975*2^48+254983214196711)
def aw466 : W := (1099494915840*2^48+87202051608399)
def aw467 : W := (280379743273215*2^48+2207646876162)
def aw468 : W := (280379743338495*2^48+227387628244686)
def aw469 : W := (280379759984640*2^48+273748212644088)
def aw470 : W := (280379760050175*2^48+237322039187415)
def aw471 : W := (280379759984640*2^48+166677339150231)
def aw472 : W := (4294967040*2^48+73956170351427)
def aw473 : W := (280379743272960*2^48+247256450130144)
def aw474 : W := (280375465082880*2^48+70644700037184)
def aw475 : W := (1099494850560*2^48+8830587504648)
def aw476 : W := (1095233437695*2^48+149016164140935)
def aw477 : W := (1099511627775*2^48+166677339150231)
def aw478 : W := (280375465082880*2^48+141289400074368)
def aw479 : W := (280379743273215*2^48+171092632902555)
def aw480 : W := (1095233437440*2^48+166677339150231)
def aw481 : W := (1099511562240*2^48+273748212644088)
def aw482 : W := (281474959933695*2^48+25387939075863)
def aw483 : W := (281470698455040*2^48+237322039187415)
def aw484 : W := (4278190080*2^48+52983525027888)
def aw485 : W := (280379759984640*2^48+264917625139440)
def aw486 : W := (280379760050175*2^48+117005284436586)
def aw487 : W := (281474959933695*2^48+3311470314243)
def aw488 : W := (281470681743615*2^48+3311470314243)
def aw489 : W := (1099494915840*2^48+51879701589807)
def aw490 : W := (280375465148415*2^48+236218215749334)
def aw491 : W := (1095216660480*2^48+78371464103751)
def aw492 : W := (1099511562240*2^48+118109107874667)
def aw493 : W := (281470698520575*2^48+166677339150231)
def aw494 : W := (1095216660480*2^48+70644700037184)
def aw495 : W := (280379760050175*2^48+175507926654879)
def aw496 : W := (4294967295*2^48+198688218854580)
def aw497 : W := (280375465148415*2^48+211934100111552)
def aw498 : W := (280375465083135*2^48+19868821885458)
def aw499 : W := (1099511627520*2^48+3311470314243)
def aw500 : W := (281474976645120*2^48+158950575083664)
def aw501 : W := (280379743338495*2^48+172196456340636)
def aw502 : W := (280379743338240*2^48+62917935970617)
def aw503 : W := (4294967040*2^48+166677339150231)
def aw504 : W := (280379743338495*2^48+253879390758630)
def aw505 : W := (281474976710655*2^48+274852036082169)
def aw506 : W := (280379743338240*2^48+248360273568225)
def aw507 : W := (1099494916095*2^48+166677339150231)
def aw508 : W := (1099511627520*2^48+201999689168823)
def aw509 : W := (1095233372415*2^48+166677339150231)
def aw510 : W := (280379760050175*2^48+245048803253982)
def aw511 : W := (281474959933440*2^48+238425862625496)
def aw512 : W := (1099494916095*2^48+198688218854580)
def aw513 : W := (281470698455040*2^48+158950575083664)
def aw514 : W := (1099494916095*2^48+60710289094455)
def aw515 : W := (280379743338495*2^48+219660864178119)
def aw516 : W := (4294967295*2^48+195376748540337)
def aw517 : W := (4294967295*2^48+54087348465969)
def aw518 : W := (1099494850560*2^48+43049114085159)
def aw519 : W := (1099511562495*2^48+25387939075863)
def aw520 : W := (4294967295*2^48+163365868835988)
def aw521 : W := (1099494915840*2^48+7726764066567)
def aw522 : W := (4278190080*2^48+176611750092960)
def aw523 : W := (281474976645375*2^48+166677339150231)
def aw524 : W := (281470698455040*2^48+229595275120848)
def aw525 : W := (280375481860095*2^48+91617345360723)
def aw526 : W := (281474959933440*2^48+203103512606904)
def aw527 : W := (281470681743615*2^48+215245570425795)
def aw528 : W := (65280*2^48+214141746987714)
def aw529 : W := 71797091706540819
def aw530 : W := (4294967040*2^48+81682934417994)
def aw531 : W := (4278190335*2^48+160054398521745)
def aw532 : W := (1099511562240*2^48+175507926654879)
def aw533 : W := (280379759984640*2^48+238425862625496)
def aw534 : W := (281474959998975*2^48+245048803253982)
def aw535 : W := (1099494850560*2^48+35322350018592)
def aw536 : W := (280379760050175*2^48+277059682958331)
def aw537 : W := (1095233437440*2^48+237322039187415)
def aw538 : W := (281474976645120*2^48+278163506396412)
def aw539 : W := (16776960*2^48+7726764066567)
def aw540 : W := (4278255360*2^48+177715573531041)
def aw541 : W := (4278190080*2^48+79475287541832)
def aw542 : W := (280375465082880*2^48+219660864178119)
def aw543 : W := (4278255360*2^48+210830276673471)
def aw544 : W := (4278255615*2^48+166677339150231)
def aw545 : W := (1095216726015*2^48+166677339150231)
def aw546 : W := (280379759984640*2^48+171092632902555)
def aw547 : W := (280379743272960*2^48+194272925102256)
def aw548 : W := (280375465083135*2^48+7726764066567)
def aw549 : W := (280379760050175*2^48+140185576636287)
def aw550 : W := (4278190080*2^48+164469692274069)
def aw551 : W := (1099494850560*2^48+1103823438081)
def aw552 : W := (280375465148415*2^48+143497046950530)
def aw553 : W := (4278255360*2^48+43049114085159)
def aw554 : W := (4278190080*2^48+36426173456673)
def aw555 : W := (65280*2^48+91617345360723)
def aw556 : W := (280379743273215*2^48+268229095453683)
def aw557 : W := (1099511627520*2^48+263813801701359)
def aw558 : W := (280379743338495*2^48+209726453235390)
def aw559 : W := (4278190080*2^48+197584395416499)
def aw560 : W := (280379743272960*2^48+27595585952025)
def aw561 : W := (281470681808895*2^48+217453217301957)
def aw562 : W := (4294967040*2^48+107070873493857)
def aw563 : W := (4278190080*2^48+34218526580511)
def aw564 : W := (4278190080*2^48+26491762513944)
def aw565 : W := (16711935*2^48+162262045397907)
def aw566 : W := (280375465082880*2^48+3311470314243)
def aw567 : W := (280379743272960*2^48+61814112532536)
def aw568 : W := (280379760050175*2^48+270436742329845)
def aw569 : W := (281474959933695*2^48+206414982921147)
def aw570 : W := (281474959933695*2^48+32010879704349)
def aw571 : W := 71778326708093442
def aw572 : W := (280379759984640*2^48+281474976710655)
def aw573 : W := (281470681743615*2^48+149016164140935)
def aw574 : W := (281470681743615*2^48+5519117190405)
def aw575 : W := (4278190080*2^48+18764998447377)
def aw576 : W := (65280*2^48+141289400074368)
def aw577 : W := (281474959998975*2^48+208622629797309)
def aw578 : W := (280375481794560*2^48+0)
def aw579 : W := 211934100111552
def aw580 : W := (280379760049920*2^48+281474976710655)
def aw581 : W := (1095233437695*2^48+163365868835988)
def aw582 : W := (280379743272960*2^48+173300279778717)
def aw583 : W := (4294901760*2^48+8830587504648)
def aw584 : W := (280379743338240*2^48+268229095453683)
def aw585 : W := (1095233372160*2^48+160054398521745)
def aw586 : W := (1095216660480*2^48+158950575083664)
def aw587 : W := (65280*2^48+1103823438081)
def aw588 : W := (4278255360*2^48+267125272015602)
def aw589 : W := (65280*2^48+219660864178119)
def aw590 : W := (16711680*2^48+18764998447377)
def aw591 : W := (281474959933440*2^48+29803232828187)
def aw592 : W := (4278190080*2^48+203103512606904)
def aw593 : W := (281470681743360*2^48+3311470314243)
def aw594 : W := (280379743273215*2^48+210830276673471)
def aw595 : W := (4294967295*2^48+160054398521745)
def aw596 : W := (4294967295*2^48+260502331387116)
def aw597 : W := (16777215*2^48+165573515712150)
def aw598 : W := (1095233372160*2^48+17661175009296)
def aw599 : W := (1099511627775*2^48+140185576636287)
def aw600 : W := (1095216725760*2^48+0)
def aw601 : W := (281470681743615*2^48+219660864178119)
def aw602 : W := (4294967040*2^48+272644389206007)
def aw603 : W := (65280*2^48+3311470314243)
def aw604 : W := (1099494850560*2^48+0)
def aw605 : W := (65280*2^48+4415293752324)
def aw606 : W := (1099494850815*2^48+201999689168823)
def aw607 : W := (280379759984640*2^48+246152626692063)
def aw608 : W := (281474959998975*2^48+69540876599103)
def aw609 : W := (4278255360*2^48+182130867283365)
def aw610 : W := (4278190080*2^48+82786757856075)
def aw611 : W := (280379743338495*2^48+135770282883963)
def aw612 : W := 72852346913346
def aw613 : W := (281474976710400*2^48+279267329834493)
def aw614 : W := (4294967295*2^48+140185576636287)
def aw615 : W := (16777215*2^48+20972645323539)
def aw616 : W := (4294901760*2^48+256087037634792)
def aw617 : W := (280379760050175*2^48+100447932865371)
def aw618 : W := (1099511562240*2^48+0)
def aw619 : W := (65535*2^48+219660864178119)
def aw620 : W := (280375481859840*2^48+237322039187415)
def aw621 : W := (280379743272960*2^48+220764687616200)
def aw622 : W := (281474959933695*2^48+210830276673471)
def aw623 : W := 77267640665670
def aw624 : W := (280379759984640*2^48+272644389206007)
def aw625 : W := 23180292199701
def aw626 : W := (280375465082880*2^48+6622940628486)
def aw627 : W := (280375481794560*2^48+162262045397907)
def aw628 : W := (1099494850815*2^48+34218526580511)
def aw629 : W := (1099511627520*2^48+140185576636287)
def aw630 : W := (280379743272960*2^48+33114703142430)
def aw631 : W := (4278190080*2^48+200895865730742)
def aw632 : W := (280379743273215*2^48+25387939075863)
def aw633 : W := (280375465148160*2^48+72852346913346)
def aw634 : W := (280375481794815*2^48+165573515712150)
def aw635 : W := 73956170351427
def aw636 : W := (280379760050175*2^48+228491451682767)
def aw637 : W := (281470681743615*2^48+25387939075863)
def aw638 : W := (16711680*2^48+73956170351427)
def aw639 : W := (4294901760*2^48+7726764066567)
def aw640 : W := (280375465083135*2^48+218557040740038)
def aw641 : W := (280379743272960*2^48+174404103216798)
def aw642 : W := (280379743273215*2^48+100447932865371)
def aw643 : W := (280379743338495*2^48+193169101664175)
def aw644 : W := (1095233437440*2^48+3311470314243)
def aw645 : W := (280379760050175*2^48+134666459445882)
def aw646 : W := (1095216660480*2^48+17661175009296)
def aw647 : W := (280379743272960*2^48+273748212644088)
def aw648 : W := (281474959998975*2^48+281474976710655)
def aw649 : W := (4294901760*2^48+162262045397907)
def aw650 : W := (65280*2^48+5519117190405)
def aw651 : W := (4278190080*2^48+0)
def aw652 : W := (4294901760*2^48+117005284436586)
def aw653 : W := (65280*2^48+78371464103751)
def aw654 : W := (281470681808640*2^48+219660864178119)
def aw655 : W := (280375481794815*2^48+2207646876162)
def aw656 : W := (1095216660735*2^48+0)
def aw657 : W := (280379743338495*2^48+263813801701359)
def aw658 : W := (281470681808895*2^48+2207646876162)
def aw659 : W := (281470698455040*2^48+0)
def aw660 : W := 162262045397907
def aw661 : W := (280375465082880*2^48+215245570425795)
def aw662 : W := (4278255615*2^48+177715573531041)
def aw663 : W := (281474959933440*2^48+210830276673471)
def aw664 : W := (4294967040*2^48+197584395416499)
def aw665 : W := 71780534354969604
def aw666 : W := (4294902015*2^48+165573515712150)
def aw667 : W := (4278255615*2^48+184338514159527)
def aw668 : W := (16776960*2^48+158950575083664)
def aw669 : W := (280379743273215*2^48+196480571978418)
def aw670 : W := (16711680*2^48+6622940628486)
def aw671 : W := (65535*2^48+166677339150231)
def aw672 : W := (16776960*2^48+78371464103751)
def aw673 : W := (4294902015*2^48+175507926654879)
def aw674 : W := (4278190335*2^48+34218526580511)
def aw675 : W := (4278190080*2^48+40841467208997)
def aw676 : W := (280375465082880*2^48+216349393863876)
def aw677 : W := (280379743338495*2^48+279267329834493)
def aw678 : W := (280379743272960*2^48+34218526580511)
def aw679 : W := (280379743338495*2^48+104863226617695)
def aw680 : W := (281474959998975*2^48+270436742329845)
def aw681 : W := (4294901760*2^48+16557351571215)
def aw682 : W := (4278255615*2^48+56294995342131)
def aw683 : W := (1099511562495*2^48+160054398521745)
def aw684 : W := (280379759984640*2^48+135770282883963)
def aw685 : W := (4294967295*2^48+56294995342131)
def aw686 : W := (1099494916095*2^48+272644389206007)
def aw687 : W := 71782742001845766
def aw688 : W := (280375465082880*2^48+17661175009296)
def aw689 : W := (1095233372160*2^48+141289400074368)
def aw690 : W := (281474976710400*2^48+280371153272574)
def aw691 : W := (4278255360*2^48+54087348465969)
def aw692 : W := (280379743272960*2^48+167781162588312)
def aw693 : W := (4294901760*2^48+121420578188910)
def aw694 : W := (280379743338495*2^48+69540876599103)
def aw695 : W := (281474959998975*2^48+237322039187415)
def aw696 : W := (4294901760*2^48+20972645323539)
def aw697 : W := (281474976645375*2^48+135770282883963)
def aw698 : W := (4278190335*2^48+199792042292661)
def aw699 : W := (4278190335*2^48+54087348465969)
def aw700 : W := (4294901760*2^48+0)
def aw701 : W := (4294901760*2^48+122524401626991)
def aw702 : W := (4278255360*2^48+51879701589807)
def aw703 : W := (281474959933695*2^48+246152626692063)
def aw704 : W := (1095216660480*2^48+141289400074368)
def aw705 : W := (16711680*2^48+146808517264773)
def aw706 : W := (280375481794815*2^48+164469692274069)
def aw707 : W := (280379759984895*2^48+277059682958331)
def aw708 : W := (4294902015*2^48+201999689168823)
def aw709 : W := (4294967040*2^48+108174696931938)
def aw710 : W := (16776960*2^48+0)
def aw711 : W := (280379743338495*2^48+241737332939739)
def aw712 : W := (4278190335*2^48+166677339150231)
def aw713 : W := (280375481794815*2^48+7726764066567)
def aw714 : W := (4294902015*2^48+133562636007801)
def aw715 : W := (4278190080*2^48+157846751645583)
def aw716 : W := (280379743338495*2^48+126939695379315)
def aw717 : W := (4294967295*2^48+280371153272574)
def aw718 : W := (4278255615*2^48+52983525027888)
def aw719 : W := (280379743273215*2^48+16557351571215)
def aw720 : W := (4278255360*2^48+194272925102256)
def aw721 : W := (1099494850560*2^48+25387939075863)
def aw722 : W := (280379743272960*2^48+246152626692063)
def aw723 : W := (281474976710400*2^48+263813801701359)
def aw724 : W := (16711680*2^48+145704693826692)
def aw725 : W := (281470681808895*2^48+237322039187415)
def aw726 : W := (1099494850560*2^48+17661175009296)
def aw727 : W := (280379743272960*2^48+210830276673471)
def aw728 : W := (280379743338240*2^48+241737332939739)
def aw729 : W := (281474959933695*2^48+241737332939739)
def aw730 : W := (280379743273215*2^48+277059682958331)
def aw731 : W := (281474959933440*2^48+272644389206007)
def aw732 : W := (1099494850815*2^48+166677339150231)
def aw733 : W := (280379760050175*2^48+271540565767926)
def aw734 : W := (1099494850815*2^48+197584395416499)
def aw735 : W := (65280*2^48+164469692274069)
def aw736 : W := (281474959933695*2^48+33114703142430)
def aw737 : W := (4294967295*2^48+277059682958331)
def aw738 : W := (280379759984895*2^48+259398507949035)
def aw739 : W := (280379743338495*2^48+280371153272574)
def aw740 : W := (280379759984895*2^48+281474976710655)
def aw741 : W := (4294902015*2^48+25387939075863)
def aw742 : W := (281474959998975*2^48+228491451682767)
def aw743 : W := (4278255615*2^48+160054398521745)
def aw744 : W := (1099494850560*2^48+34218526580511)
def aw745 : W := (16711680*2^48+5519117190405)
def aw746 : W := (280379760050175*2^48+259398507949035)
def aw747 : W := (280375481794815*2^48+149016164140935)
def aw748 : W := (1099494916095*2^48+200895865730742)
def aw749 : W := (280379760050175*2^48+115901460998505)
def aw750 : W := (4278190080*2^48+44152937523240)
def aw751 : W := (281470698455040*2^48+3311470314243)
def aw752 : W := 71779430531531523
def aw753 : W := (280375465148415*2^48+166677339150231)
def aw754 : W := (280379759984895*2^48+246152626692063)
def aw755 : W := (280375481794815*2^48+162262045397907)
def aw756 : W := (4294902015*2^48+149016164140935)
def aw757 : W := (280375465082880*2^48+147912340702854)
def aw758 : W := (4294901760*2^48+38633820332835)
def aw759 : W := (280379760049920*2^48+277059682958331)
def aw760 : W := (4294901760*2^48+262709978263278)
def aw761 : W := (4294967295*2^48+210830276673471)
def aw762 : W := (65535*2^48+216349393863876)
def aw763 : W := (280375465083135*2^48+166677339150231)
def aw764 : W := (4278255615*2^48+157846751645583)
def aw765 : W := (280379760050175*2^48+133562636007801)
def aw766 : W := (4278190080*2^48+206414982921147)
def aw767 : W := (281470698455295*2^48+161158221959826)
def aw768 : W := (1095233372160*2^48+161158221959826)
def aw769 : W := (280375465083135*2^48+211934100111552)
def aw770 : W := 71921823755043972
def aw771 : W := (4278190080*2^48+175507926654879)
def aw772 : W := (4294967040*2^48+45256760961321)
def aw773 : W := 218557040740038
def aw774 : W := (4278190080*2^48+20972645323539)
def aw775 : W := (280375481859840*2^48+232906745435091)
def aw776 : W := (280379743273215*2^48+166677339150231)
def aw777 : W := (280379759984640*2^48+210830276673471)
def aw778 : W := (280379743272960*2^48+224076157930443)
def aw779 : W := (4278255615*2^48+270436742329845)
def aw780 : W := (4294901760*2^48+17661175009296)
def aw781 : W := (4294901760*2^48+167781162588312)
def aw782 : W := (1099511627775*2^48+279267329834493)
def aw783 : W := (280375465083135*2^48+25387939075863)
def aw784 : W := (4278190080*2^48+264917625139440)
def aw785 : W := (281474976645120*2^48+263813801701359)
def aw786 : W := (1099494915840*2^48+197584395416499)
def aw787 : W := (280379760050175*2^48+261606154825197)
def aw788 : W := (280375481860095*2^48+147912340702854)
def aw789 : W := (4294901760*2^48+115901460998505)
def aw790 : W := (1095216725760*2^48+219660864178119)
def aw791 : W := (281474976710400*2^48+140185576636287)
def aw792 : W := (4278190080*2^48+23180292199701)
def aw793 : W := (280375465148160*2^48+218557040740038)
def aw794 : W := (281474976645375*2^48+280371153272574)
def aw795 : W := (280379743273215*2^48+9934410942729)
def aw796 : W := (4294901760*2^48+132458812569720)
def aw797 : W := (280375465082880*2^48+235114392311253)
def aw798 : W := (1099494915840*2^48+201999689168823)
def aw799 : W := (1099511562240*2^48+3311470314243)
def aw800 : W := (281474959998975*2^48+104863226617695)
def aw801 : W := (280379743272960*2^48+272644389206007)
def aw802 : W := (4294901760*2^48+135770282883963)
def aw803 : W := (280375465148415*2^48+6622940628486)
def aw804 : W := (281470698455295*2^48+2207646876162)
def aw805 : W := (280379760050175*2^48+122524401626991)
def aw806 : W := (16777215*2^48+145704693826692)
def aw807 : W := (281474959933695*2^48+175507926654879)
def aw808 : W := (4278190335*2^48+194272925102256)
def aw809 : W := (4294967295*2^48+38633820332835)
def aw810 : W := (4278190335*2^48+27595585952025)
def aw811 : W := (281474976710400*2^48+135770282883963)
def aw812 : W := (4278255615*2^48+281474976710655)
def aw813 : W := (4294901760*2^48+277059682958331)
def aw814 : W := (4294967295*2^48+200895865730742)
def aw815 : W := (4294902015*2^48+18764998447377)
def aw816 : W := (281474959998975*2^48+175507926654879)
def aw817 : W := (16711680*2^48+237322039187415)
def aw818 : W := (1095216726015*2^48+219660864178119)
def aw819 : W := (4278190080*2^48+38633820332835)
def aw820 : W := (280375465083135*2^48+149016164140935)
def aw821 : W := (1099511562240*2^48+158950575083664)
def aw822 : W := (280379743272960*2^48+97136462551128)
def aw823 : W := (281470698455040*2^48+7726764066567)
def aw824 : W := (1095233372415*2^48+7726764066567)
def aw825 : W := (16711680*2^48+70644700037184)
def aw826 : W := (4278255360*2^48+201999689168823)
def aw827 : W := (280375481794815*2^48+232906745435091)
def aw828 : W := (4278255360*2^48+272644389206007)
def aw829 : W := (4294967295*2^48+272644389206007)
def aw830 : W := (16776960*2^48+162262045397907)
def aw831 : W := (280379743273215*2^48+65125582846779)
def aw832 : W := (4278190080*2^48+198688218854580)
def aw833 : W := (281474976645375*2^48+140185576636287)
def aw834 : W := (280375465148415*2^48+70644700037184)
def aw835 : W := (280375481794815*2^48+237322039187415)
def aw836 : W := (280379759984895*2^48+241737332939739)
def aw837 : W := (281474976645120*2^48+140185576636287)
def aw838 : W := (280379743272960*2^48+229595275120848)
def aw839 : W := (1099494916095*2^48+210830276673471)
def aw840 : W := (4278255615*2^48+23180292199701)
def aw841 : W := (4294901760*2^48+120316754750829)
def aw842 : W := (281474959998975*2^48+271540565767926)
def aw843 : W := (280379759984895*2^48+206414982921147)
def aw844 : W := (280379743338495*2^48+206414982921147)
def aw845 : W := (65280*2^48+147912340702854)
def aw846 : W := (4278190335*2^48+25387939075863)
def aw847 : W := (4294967040*2^48+280371153272574)
def aw848 : W := (281474976645120*2^48+34218526580511)
def aw849 : W := (4278190080*2^48+16557351571215)
def aw850 : W := (65280*2^48+237322039187415)
def aw851 : W := (280379760050175*2^48+208622629797309)
def aw852 : W := (4278190080*2^48+105967050055776)
def aw853 : W := (16777215*2^48+237322039187415)
def aw854 : W := (4294967040*2^48+43049114085159)
def aw855 : W := (280379743338495*2^48+218557040740038)
def aw856 : W := 165573515712150
def aw857 : W := (16711935*2^48+3311470314243)
def aw858 : W := (4294901760*2^48+279267329834493)
def aw859 : W := (4278190335*2^48+12142057818891)
def aw860 : W := (4278255360*2^48+184338514159527)
def aw861 : W := (280375465082880*2^48+20972645323539)
def aw862 : W := (280375481794560*2^48+3311470314243)
def aw863 : W := (4294967040*2^48+279267329834493)
def aw864 : W := (280375465148415*2^48+149016164140935)
def aw865 : W := (1095233372160*2^48+163365868835988)
def aw866 : W := (281470698455040*2^48+219660864178119)
def aw867 : W := (280379743272960*2^48+12142057818891)
def aw868 : W := 71794884059664657
def aw869 : W := (16711680*2^48+19868821885458)
def aw870 : W := (280379743338495*2^48+243944979815901)
def aw871 : W := (4278255615*2^48+208622629797309)
def aw872 : W := (280375465082880*2^48+232906745435091)
def aw873 : W := (281474959933440*2^48+246152626692063)
def aw874 : W := (4294967040*2^48+37529996894754)
def aw875 : W := (281474976645375*2^48+279267329834493)
def aw876 : W := (280379743273215*2^48+230699098558929)
def aw877 : W := (4278190080*2^48+201999689168823)
def aw878 : W := (280375465082880*2^48+217453217301957)
def aw879 : W := (4294967040*2^48+210830276673471)
def aw880 : W := (280379759984895*2^48+210830276673471)
def aw881 : W := (280379743272960*2^48+28699409390106)
def aw882 : W := (281474976710655*2^48+262709978263278)
def aw883 : W := (4294967040*2^48+140185576636287)
def aw884 : W := (65280*2^48+6622940628486)
def aw885 : W := (4278190080*2^48+47464407837483)
def aw886 : W := (4294901760*2^48+160054398521745)
def aw887 : W := (4294967295*2^48+184338514159527)
def aw888 : W := (280379743272960*2^48+32010879704349)
def aw889 : W := (280379759984640*2^48+263813801701359)
def aw890 : W := (280379759984895*2^48+117005284436586)
def aw891 : W := 71917408461291648
def aw892 : W := (280375465083135*2^48+72852346913346)
def aw893 : W := (280379743338240*2^48+206414982921147)
def aw894 : W := (280379760049920*2^48+263813801701359)
def aw895 : W := (4294902015*2^48+162262045397907)
def aw896 : W := (281470698455295*2^48+3311470314243)
def aw897 : W := (281470681808640*2^48+215245570425795)
def aw898 : W := (4294901760*2^48+1103823438081)
def aw899 : W := (4294967040*2^48+246152626692063)
def aw900 : W := (65280*2^48+145704693826692)
def aw901 : W := (281474976710400*2^48+259398507949035)
def aw902 : W := (4278255360*2^48+113693814122343)
def aw903 : W := (4278255615*2^48+246152626692063)
def aw904 : W := (16711935*2^48+158950575083664)
def aw905 : W := (280379760050175*2^48+279267329834493)
def aw906 : W := (280379760050175*2^48+280371153272574)
def aw907 : W := (1099511627775*2^48+263813801701359)
def aw908 : W := (4278255360*2^48+56294995342131)
def aw909 : W := (280379743273215*2^48+246152626692063)
def aw910 : W := (280375465148415*2^48+73956170351427)
def aw911 : W := (4278255615*2^48+91617345360723)
def aw912 : W := (280375465082880*2^48+2207646876162)
def aw913 : W := (280375465148160*2^48+211934100111552)
def aw914 : W := (4278255360*2^48+246152626692063)
def aw915 : W := (4278190080*2^48+5519117190405)
def aw916 : W := (280379759984895*2^48+173300279778717)
def aw917 : W := (16711680*2^48+229595275120848)
def aw918 : W := (4294902015*2^48+277059682958331)
def aw919 : W := (4294902015*2^48+197584395416499)
def aw920 : W := (4278255360*2^48+87202051608399)
def aw921 : W := (1099511627775*2^48+164469692274069)
def aw922 : W := (280379759984895*2^48+174404103216798)
def aw923 : W := (65535*2^48+149016164140935)
def aw924 : W := (280375465082880*2^48+229595275120848)
def aw925 : W := 71777222884655361
def aw926 : W := (1095233372160*2^48+4415293752324)
def aw927 : W := (281470698455040*2^48+211934100111552)
def aw928 : W := (65535*2^48+72852346913346)
def atomBlock0 : Array W := #[aw0,aw1,aw2,aw3,aw4,aw5,aw6,aw7,aw8,aw9,aw10,aw11,aw12,aw13,aw14,aw15]
def atomBlock1 : Array W := #[aw16,aw17,aw18,aw19,aw20,aw21,aw22,aw23,aw24,aw25,aw26,aw27,aw28,aw29,aw30,aw31]
def atomBlock2 : Array W := #[aw32,aw33,aw34,aw35,aw36,aw37,aw38,aw39,aw40,aw41,aw42,aw43,aw44,aw45,aw46,aw47]
def atomBlock3 : Array W := #[aw48,aw49,aw50,aw51,aw52,aw53,aw54,aw55,aw56,aw57,aw58,aw59,aw60,aw61,aw62,aw63]
def atomBlock4 : Array W := #[aw64,aw65,aw66,aw67,aw68,aw69,aw70,aw71,aw72,aw73,aw74,aw75,aw76,aw77,aw78,aw79]
def atomBlock5 : Array W := #[aw80,aw81,aw82,aw83,aw84,aw85,aw86,aw87,aw88,aw89,aw90,aw91,aw92,aw93,aw94,aw95]
def atomBlock6 : Array W := #[aw96,aw97,aw98,aw99,aw100,aw101,aw102,aw103,aw104,aw105,aw106,aw107,aw108,aw109,aw110,aw111]
def atomBlock7 : Array W := #[aw112,aw113,aw114,aw115,aw116,aw117,aw118,aw119,aw120,aw121,aw122,aw123,aw124,aw125,aw126,aw127]
def atomBlock8 : Array W := #[aw128,aw129,aw130,aw131,aw132,aw133,aw134,aw135,aw136,aw137,aw138,aw139,aw140,aw141,aw142,aw143]
def atomBlock9 : Array W := #[aw144,aw145,aw146,aw147,aw148,aw149,aw150,aw151,aw152,aw153,aw154,aw155,aw156,aw157,aw158,aw159]
def atomBlock10 : Array W := #[aw160,aw161,aw162,aw163,aw164,aw165,aw166,aw167,aw168,aw169,aw170,aw171,aw172,aw173,aw174,aw175]
def atomBlock11 : Array W := #[aw176,aw177,aw178,aw179,aw180,aw181,aw182,aw183,aw184,aw185,aw186,aw187,aw188,aw189,aw190,aw191]
def atomBlock12 : Array W := #[aw192,aw193,aw194,aw195,aw196,aw197,aw198,aw199,aw200,aw201,aw202,aw203,aw204,aw205,aw206,aw207]
def atomBlock13 : Array W := #[aw208,aw209,aw210,aw211,aw212,aw213,aw214,aw215,aw216,aw217,aw218,aw219,aw220,aw221,aw222,aw223]
def atomBlock14 : Array W := #[aw224,aw225,aw226,aw227,aw228,aw229,aw230,aw231,aw232,aw233,aw234,aw235,aw236,aw237,aw238,aw239]
def atomBlock15 : Array W := #[aw240,aw241,aw242,aw243,aw244,aw245,aw246,aw247,aw248,aw249,aw250,aw251,aw252,aw253,aw254,aw255]
def atomBlock16 : Array W := #[aw256,aw257,aw258,aw259,aw260,aw261,aw262,aw263,aw264,aw265,aw266,aw267,aw268,aw269,aw270,aw271]
def atomBlock17 : Array W := #[aw272,aw273,aw274,aw275,aw276,aw277,aw278,aw279,aw280,aw281,aw282,aw283,aw284,aw285,aw286,aw287]
def atomBlock18 : Array W := #[aw288,aw289,aw290,aw291,aw292,aw293,aw294,aw295,aw296,aw297,aw298,aw299,aw300,aw301,aw302,aw303]
def atomBlock19 : Array W := #[aw304,aw305,aw306,aw307,aw308,aw309,aw310,aw311,aw312,aw313,aw314,aw315,aw316,aw317,aw318,aw319]
def atomBlock20 : Array W := #[aw320,aw321,aw322,aw323,aw324,aw325,aw326,aw327,aw328,aw329,aw330,aw331,aw332,aw333,aw334,aw335]
def atomBlock21 : Array W := #[aw336,aw337,aw338,aw339,aw340,aw341,aw342,aw343,aw344,aw345,aw346,aw347,aw348,aw349,aw350,aw351]
def atomBlock22 : Array W := #[aw352,aw353,aw354,aw355,aw356,aw357,aw358,aw359,aw360,aw361,aw362,aw363,aw364,aw365,aw366,aw367]
def atomBlock23 : Array W := #[aw368,aw369,aw370,aw371,aw372,aw373,aw374,aw375,aw376,aw377,aw378,aw379,aw380,aw381,aw382,aw383]
def atomBlock24 : Array W := #[aw384,aw385,aw386,aw387,aw388,aw389,aw390,aw391,aw392,aw393,aw394,aw395,aw396,aw397,aw398,aw399]
def atomBlock25 : Array W := #[aw400,aw401,aw402,aw403,aw404,aw405,aw406,aw407,aw408,aw409,aw410,aw411,aw412,aw413,aw414,aw415]
def atomBlock26 : Array W := #[aw416,aw417,aw418,aw419,aw420,aw421,aw422,aw423,aw424,aw425,aw426,aw427,aw428,aw429,aw430,aw431]
def atomBlock27 : Array W := #[aw432,aw433,aw434,aw435,aw436,aw437,aw438,aw439,aw440,aw441,aw442,aw443,aw444,aw445,aw446,aw447]
def atomBlock28 : Array W := #[aw448,aw449,aw450,aw451,aw452,aw453,aw454,aw455,aw456,aw457,aw458,aw459,aw460,aw461,aw462,aw463]
def atomBlock29 : Array W := #[aw464,aw465,aw466,aw467,aw468,aw469,aw470,aw471,aw472,aw473,aw474,aw475,aw476,aw477,aw478,aw479]
def atomBlock30 : Array W := #[aw480,aw481,aw482,aw483,aw484,aw485,aw486,aw487,aw488,aw489,aw490,aw491,aw492,aw493,aw494,aw495]
def atomBlock31 : Array W := #[aw496,aw497,aw498,aw499,aw500,aw501,aw502,aw503,aw504,aw505,aw506,aw507,aw508,aw509,aw510,aw511]
def atomBlock32 : Array W := #[aw512,aw513,aw514,aw515,aw516,aw517,aw518,aw519,aw520,aw521,aw522,aw523,aw524,aw525,aw526,aw527]
def atomBlock33 : Array W := #[aw528,aw529,aw530,aw531,aw532,aw533,aw534,aw535,aw536,aw537,aw538,aw539,aw540,aw541,aw542,aw543]
def atomBlock34 : Array W := #[aw544,aw545,aw546,aw547,aw548,aw549,aw550,aw551,aw552,aw553,aw554,aw555,aw556,aw557,aw558,aw559]
def atomBlock35 : Array W := #[aw560,aw561,aw562,aw563,aw564,aw565,aw566,aw567,aw568,aw569,aw570,aw571,aw572,aw573,aw574,aw575]
def atomBlock36 : Array W := #[aw576,aw577,aw578,aw579,aw580,aw581,aw582,aw583,aw584,aw585,aw586,aw587,aw588,aw589,aw590,aw591]
def atomBlock37 : Array W := #[aw592,aw593,aw594,aw595,aw596,aw597,aw598,aw599,aw600,aw601,aw602,aw603,aw604,aw605,aw606,aw607]
def atomBlock38 : Array W := #[aw608,aw609,aw610,aw611,aw612,aw613,aw614,aw615,aw616,aw617,aw618,aw619,aw620,aw621,aw622,aw623]
def atomBlock39 : Array W := #[aw624,aw625,aw626,aw627,aw628,aw629,aw630,aw631,aw632,aw633,aw634,aw635,aw636,aw637,aw638,aw639]
def atomBlock40 : Array W := #[aw640,aw641,aw642,aw643,aw644,aw645,aw646,aw647,aw648,aw649,aw650,aw651,aw652,aw653,aw654,aw655]
def atomBlock41 : Array W := #[aw656,aw657,aw658,aw659,aw660,aw661,aw662,aw663,aw664,aw665,aw666,aw667,aw668,aw669,aw670,aw671]
def atomBlock42 : Array W := #[aw672,aw673,aw674,aw675,aw676,aw677,aw678,aw679,aw680,aw681,aw682,aw683,aw684,aw685,aw686,aw687]
def atomBlock43 : Array W := #[aw688,aw689,aw690,aw691,aw692,aw693,aw694,aw695,aw696,aw697,aw698,aw699,aw700,aw701,aw702,aw703]
def atomBlock44 : Array W := #[aw704,aw705,aw706,aw707,aw708,aw709,aw710,aw711,aw712,aw713,aw714,aw715,aw716,aw717,aw718,aw719]
def atomBlock45 : Array W := #[aw720,aw721,aw722,aw723,aw724,aw725,aw726,aw727,aw728,aw729,aw730,aw731,aw732,aw733,aw734,aw735]
def atomBlock46 : Array W := #[aw736,aw737,aw738,aw739,aw740,aw741,aw742,aw743,aw744,aw745,aw746,aw747,aw748,aw749,aw750,aw751]
def atomBlock47 : Array W := #[aw752,aw753,aw754,aw755,aw756,aw757,aw758,aw759,aw760,aw761,aw762,aw763,aw764,aw765,aw766,aw767]
def atomBlock48 : Array W := #[aw768,aw769,aw770,aw771,aw772,aw773,aw774,aw775,aw776,aw777,aw778,aw779,aw780,aw781,aw782,aw783]
def atomBlock49 : Array W := #[aw784,aw785,aw786,aw787,aw788,aw789,aw790,aw791,aw792,aw793,aw794,aw795,aw796,aw797,aw798,aw799]
def atomBlock50 : Array W := #[aw800,aw801,aw802,aw803,aw804,aw805,aw806,aw807,aw808,aw809,aw810,aw811,aw812,aw813,aw814,aw815]
def atomBlock51 : Array W := #[aw816,aw817,aw818,aw819,aw820,aw821,aw822,aw823,aw824,aw825,aw826,aw827,aw828,aw829,aw830,aw831]
def atomBlock52 : Array W := #[aw832,aw833,aw834,aw835,aw836,aw837,aw838,aw839,aw840,aw841,aw842,aw843,aw844,aw845,aw846,aw847]
def atomBlock53 : Array W := #[aw848,aw849,aw850,aw851,aw852,aw853,aw854,aw855,aw856,aw857,aw858,aw859,aw860,aw861,aw862,aw863]
def atomBlock54 : Array W := #[aw864,aw865,aw866,aw867,aw868,aw869,aw870,aw871,aw872,aw873,aw874,aw875,aw876,aw877,aw878,aw879]
def atomBlock55 : Array W := #[aw880,aw881,aw882,aw883,aw884,aw885,aw886,aw887,aw888,aw889,aw890,aw891,aw892,aw893,aw894,aw895]
def atomBlock56 : Array W := #[aw896,aw897,aw898,aw899,aw900,aw901,aw902,aw903,aw904,aw905,aw906,aw907,aw908,aw909,aw910,aw911]
def atomBlock57 : Array W := #[aw912,aw913,aw914,aw915,aw916,aw917,aw918,aw919,aw920,aw921,aw922,aw923,aw924,aw925,aw926,aw927]
def atomBlock58 : Array W := #[aw928]
def atoms (i : ℕ) : W := match i/16 with
  | 0 => (atomBlock0)[i%16]!
  | 1 => (atomBlock1)[i%16]!
  | 2 => (atomBlock2)[i%16]!
  | 3 => (atomBlock3)[i%16]!
  | 4 => (atomBlock4)[i%16]!
  | 5 => (atomBlock5)[i%16]!
  | 6 => (atomBlock6)[i%16]!
  | 7 => (atomBlock7)[i%16]!
  | 8 => (atomBlock8)[i%16]!
  | 9 => (atomBlock9)[i%16]!
  | 10 => (atomBlock10)[i%16]!
  | 11 => (atomBlock11)[i%16]!
  | 12 => (atomBlock12)[i%16]!
  | 13 => (atomBlock13)[i%16]!
  | 14 => (atomBlock14)[i%16]!
  | 15 => (atomBlock15)[i%16]!
  | 16 => (atomBlock16)[i%16]!
  | 17 => (atomBlock17)[i%16]!
  | 18 => (atomBlock18)[i%16]!
  | 19 => (atomBlock19)[i%16]!
  | 20 => (atomBlock20)[i%16]!
  | 21 => (atomBlock21)[i%16]!
  | 22 => (atomBlock22)[i%16]!
  | 23 => (atomBlock23)[i%16]!
  | 24 => (atomBlock24)[i%16]!
  | 25 => (atomBlock25)[i%16]!
  | 26 => (atomBlock26)[i%16]!
  | 27 => (atomBlock27)[i%16]!
  | 28 => (atomBlock28)[i%16]!
  | 29 => (atomBlock29)[i%16]!
  | 30 => (atomBlock30)[i%16]!
  | 31 => (atomBlock31)[i%16]!
  | 32 => (atomBlock32)[i%16]!
  | 33 => (atomBlock33)[i%16]!
  | 34 => (atomBlock34)[i%16]!
  | 35 => (atomBlock35)[i%16]!
  | 36 => (atomBlock36)[i%16]!
  | 37 => (atomBlock37)[i%16]!
  | 38 => (atomBlock38)[i%16]!
  | 39 => (atomBlock39)[i%16]!
  | 40 => (atomBlock40)[i%16]!
  | 41 => (atomBlock41)[i%16]!
  | 42 => (atomBlock42)[i%16]!
  | 43 => (atomBlock43)[i%16]!
  | 44 => (atomBlock44)[i%16]!
  | 45 => (atomBlock45)[i%16]!
  | 46 => (atomBlock46)[i%16]!
  | 47 => (atomBlock47)[i%16]!
  | 48 => (atomBlock48)[i%16]!
  | 49 => (atomBlock49)[i%16]!
  | 50 => (atomBlock50)[i%16]!
  | 51 => (atomBlock51)[i%16]!
  | 52 => (atomBlock52)[i%16]!
  | 53 => (atomBlock53)[i%16]!
  | 54 => (atomBlock54)[i%16]!
  | 55 => (atomBlock55)[i%16]!
  | 56 => (atomBlock56)[i%16]!
  | 57 => (atomBlock57)[i%16]!
  | 58 => (atomBlock58)[i%16]!
  | _ => 0
def db2 : Db := (0,0,#[],#[])
theorem valid2 : validDb atoms db2 2 := by intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
def disp3b0 : Array ℕ := #[0,0,2,6,0]
def disp3 : Blocks := #[disp3b0]
def data3b0 : Array ℕ := #[359968141264,313797242832,9912655542905,2948859013124600,1,1455416296,9835352423481,372584640488,9551878289785]
def data3 : Blocks := #[data3b0]
def db3 : Db := (9,5,disp3,data3)
def r3b0 := chunk atoms db2 db3 2 0 9
theorem valid3 : validDb atoms db3 3 := nextDb valid2 r3b0
def disp4b0 : Array ℕ := #[31,0,0,0,7,0,11,20,0,0,0,1,0,6,4,1,15,2,0,29,0,60,1,0,2,19,1,7,16,33,0,1]
def disp4b1 : Array ℕ := #[3,57,2,0,0,2,7,0,1,0,0,0,35,0,1,0,8,5,1,0,10,43,8,0]
def disp4 : Blocks := #[disp4b0,disp4b1]
def data4b0 : Array ℕ := #[289909760472,337689568224,9612056755256,323461833160,306549482472,1,67599236152,9268430305530,2607014477512,1775493592,2959201894024,1,2111037896,56886983736,80675691549136,9806266064,9594948124217,309771624904,1,2879746735816,1,288835097560,9835395054649,9139581041273,81569055237096,2879752208008,298497860040,286956970448,1,288836408264,1,1307178472]
def data4b1 : Array ℕ := #[1,2523263172448,331784770520,80332038587856,9268530608377,307355050449,76621236131272,285611903441,9320007285880,78270474216416,331786081224,1,308429447640,3272732868296,9579745112,2452395884368,307358065122,9328070344,285613872088,285611915234,365605282256,12683517856,12960280416,80469525782984,9806274248,2959202123472,298499695064,285615182792,77102274565072,363459764696,298499563976,367753683400]
def data4b2 : Array ℕ := #[1307173336,307087270361,368829129704,363994932208,9672249114170,302522950112,9697977072696,2409446080272,9594952384057,286957232584,2980675092296,76415031566792,302524516848,307358327265,9594910441019,315409422816,285615049697,303061787104,2516820393808,325878797272,77102274565584,77102272468440,2387969572552,2939876310664,76896080486864,2445953695648,77445842586088,2484608401248,372855002088,325878146016,11651719008,2458838433562]
def data4b3 : Array ℕ := #[76689916810201,2478163885841,2387969965768,298496811464,91121044681177,80194655216080,325878141896,20090027082158056,20142804445802466,78476676679144,313797239776,23590930087055304,303867486680,399505032,19738182287724512,315676550120,363854472,334468342752,355944886746,76689904227289,9594847821370,2510378303112,2905514802824]
def data4 : Blocks := #[data4b0,data4b1,data4b2,data4b3]
def db4 : Db := (119,56,disp4,data4)
def r4b0 := chunk atoms db3 db4 3 0 96
def r4b96 := chunk atoms db3 db4 3 96 23
def j4b0 := joinRange r4b0 r4b96
theorem valid4 : validDb atoms db4 4 := nextDb valid3 j4b0
def disp5b0 : Array ℕ := #[0,13,0,9,13,0,1,19,0,1,0,0,3,1,1,0,100,8,2,1,9,2,4,2,0,81,7,12,0,0,6,11]
def disp5b1 : Array ℕ := #[0,2,48,4,1,0,0,0,2,0,0,11,1,0,4,5,8,1,2,0,0,9,14,33,1,0,14,2,0,23,2,6]
def disp5b2 : Array ℕ := #[0,24,0,9,49,0,8,53,2,1,14,5,7,5,0,2,1,6,6,30,2,9,20,0,12,2,4,0,0,3,2,3]
def disp5b3 : Array ℕ := #[0,0,26,21,1,0,0,7,5,10,10,3,9,17,2,36,6,7,0,4,27,1,2,9,7,10,20,1,3,17,14,23]
def disp5b4 : Array ℕ := #[1,4,7,43,0,0,1,2,129,0,0,139,0,0,7,0,0,4,43,2,0,16,4,1,4,0,7,4,0,5,4,1]
def disp5b5 : Array ℕ := #[0,1,3,4,3,4,3,8,17,0,0,16,2,0,11,3,6,0,2,11,7,2,0,33,8,15,12,1,14,5,5,1]
def disp5b6 : Array ℕ := #[178,6,46,0,17,0,0,1,0,2,2,0,0,4,41,0,0,4,1,4,0,4,8,5,0,0,0,0,1,43,1,0]
def disp5b7 : Array ℕ := #[8,4,4,0,7,41,2,12,20,20,2,20,3,1,1,4,0,8,21,14,11,2,10,0,0,0,1,184,2,0,6,20]
def disp5b8 : Array ℕ := #[20,7,23,3,0,0,5,5,0,8,0,0,155,0,26,2,2,0,25,11,11,1,17,9,0,19,5,33,8,9,0,0]
def disp5b9 : Array ℕ := #[18,2,0,4,1,6,20,8,14,14,0,0,34,0,0,1,1,2,7,5,0,0,5,1,0,1,10,13,4,0,1,1]
def disp5b10 : Array ℕ := #[1,6,0,64,2,17,25,4,2,33,1,177,0,9,2,0,4,9,0,2,2,1,0,0,3,2,0,4,0,1,13,1]
def disp5b11 : Array ℕ := #[6,0,0,0,14,2,4,0,0,2,15,29,1,0,24,8,1,0,1,20,0,28,17,3,1,0,5,138,95,1,7,18]
def disp5b12 : Array ℕ := #[4,35,2,0,0,0,0,27,0,2,3,12,14,2,0,2,23,0,0,13,0,0,1,11,2,0,0,21,1,24,0,1]
def disp5b13 : Array ℕ := #[0,1,0,10,7,2,4,1,2,1,5,12,121,9,0,7,7,0,2,4,1,0,9,0,0,2,19,0,19,0,38,21]
def disp5b14 : Array ℕ := #[2,45,0,0,2,4,19,18,1]
def disp5 : Blocks := #[disp5b0,disp5b1,disp5b2,disp5b3,disp5b4,disp5b5,disp5b6,disp5b7,disp5b8,disp5b9,disp5b10,disp5b11,disp5b12,disp5b13,disp5b14]
def data5b0 : Array ℕ := #[2424485908104,22488190810321,527988872,612969889074952,2437388635784,445971157464,18485282601096,2611322232736,325507596753,94623004296,2321425567440,531699581409,80469866832328,612969478004360,14735576712,93012688144,2443818454928,2398737108680,2409446080272,2516820369248,2385848999760,76839155921,12343774992,21234073204936,75247254103008,2282751987400,2503942803144,24017212275400,78449801416,72007317640,19275555272912,2276330507976]
def data5b1 : Array ℕ := #[2495352868561,92944758993,2310687075976,4081047752,24893373281928,16076738256,540793885160,2719991432,10454240968,620666319478624,2284895325969,75631196360,2847534976721,2310679801608,761403614826257,24738753936072,2330006101776,22934887856776,15831338768,10457325400,625614054641488,19309915011281,20134566034056,2347173367640,91267561096,19825315019537,403085845488,89253771464,2390126169800,2334301069072,2323555258064,471603733480]
def data5b2 : Array ℕ := #[531968291272,494434440,14205030096,95629704456,612969578667656,2387982847816,2387971346120,2424480669608,2686478913224,2632810643152,71403796616,75966740104,2538295205728,100125965664,19086576711888,19584792918225,74697430131688,92341598416,95093028488,77778482824,71403174088,20065849703112,156920291586735880,1,1,1,2523273244512,19670692264145,72842273341939,16885174184,3397376200,611320252501832]
def data5b3 : Array ℕ := #[96770487944,455095865832,2480329957282,2804598873800,18433741682824,2392285126488,445971153880,19275558418640,611869966376648,72208480456,74560059335648,81469995144,2465288097416,454324122072,612419965505368,23037967070856,74697498289120,80865687688,427621648,19086579857616,454525305304,446237626824,2295636889224,92072967432,403086496200,75094325456,71402977489,2495346609873,394496565704,540425703880,2454568504968,81067013768]
def data5b4 : Array ℕ := #[71403665544,19224021170960,613519217078178,19447353964168,2451555976,91468987672,72209102984,10196291344,593728041324232,187882601301966664,1,1,20598418569352,88583009928,88986122449,2497501433553,2435242135458,747659660824264,326661768,14737719120,19670695409873,2312813629272,2525410303840,20392248081032,616818196549392,12596486048,589879767404168,81469700304,74624564424,584382158942112,74559657329120,18485283649672]
def data5b5 : Array ℕ := #[2287064780552,2407300775752,20083011221640,2111037896,610770488331984,22282033428104,3877619336,75564449122,2310687137552,79389292752,653652163170193,2381545709328,72611297488,2845411610320,2566222978976,79456401608,75765448032,2641381756616,93213489800,2437363469960,72842574807537,20615612593800,506333487560,2420185640872,444102864,19447357109896,2407311261448,2295656812168,2287056428960,2293507231368,74758780552,74826186000]
def data5b6 : Array ℕ := #[637708665823072,77378026467793,2387974459208,2929154039696,2420196126624,2901246087066,2409453522640,87643453064,2319260290760,2400860446552,94019321104,11788029640,16624099232,3835676296,2465281838728,10457321368,12319694736,2812266120,629462580268817,2546886217424,82946521224,157905458300190480,743261597535944,19619169172168,16100822800,23433108518536,531699855816,2488919891728,76637993672,71403009672,2385831202512,2821763047264]
def data5b7 : Array ℕ := #[72208971912,188727026232098504,16888303240,2278468595552,619566740680544,74147442575313,97307359441,2293498879888,446237623240,89253837576,628362791816912,92073164048,93482153608,78852094664,2385833340768,2385833234200,84422391944,445971165656,2579122556552,78651521736,2458845646545,437381222864,74835037512152,78919891728,76637304456,71403469008,2304226823816,78852356304,18588360505552,2501795319496,2398738096041,71604663944]
def data5b8 : Array ℕ := #[616817768701648,19155309034248,2508231511752,91401778824,87039473288,2319278051160,72208316040,19138116318856,79120988952,19224015928672,82946390152,326279348706,89119553672,2405153292120,75630738784,2521115336608,14759694096,325777088968,2398735011536,97173141128,2353640939336,2907678084952,79645300614112,589879725461256,2387972427464,2398738157329,20186101447368,84355348616,616818179772184,446239592928,2387996479304,15814561416]
def data5b9 : Array ℕ := #[91938650248,2297806364488,641557334003336,23896953191112,16620949192,23037946886344,2387977572040,18588363651280,161142420532363025,3038758536,2405163777816,78047115473,2484623810392,72208775376,3875522184,2458848792337,454526357976,14472384200,2467435548504,2439526682312,612969477988113,2310679736008,22282032117960,2317112811216,22127413557457,83684260040,2276328410832,2486774501144,72477079752,157905454005223192,627812893331144,11536371408]
def data5b10 : Array ℕ := #[18330662467208,20306369706776,2282769813256,3198146769,394999099856,2287039614728,72409773704,2585547181768,386376393160,360216200,22934930847880,20701506698592,104353332560,19876870093584,3118459592,2780960857952,437381219280,2396578095010,2385848962832,2353628421904,3170887816,3116353160,2518975188680,76828205372392,1775493592,26199044651793,2297793847056,3724527240,2390143995656,2284895248081,161142420532756241,2403011071696]
def data5b11 : Array ℕ := #[93079305424,2413769400161,2330001821320,78449538696,2284917268104,612420116463448,2282761461664,19275568642184,2284912025288,2484618600288,91468954896,2413743185745,77107264856,16888270664,13952290584,97106294408,10457419608,13936561864,80395925704,2317122186952,18485282076296,3529500880,435714248,2308533325592,13936594632,446237635016,1,446239589344,1,11536404176,1,2701503962976]
def data5b12 : Array ℕ := #[18554000767176,96032587032,76637371016,82946193616,11805789960,2480321564369,19275568642832,90999160088,71403140744,94756895432,14737690456,360478344,2323554176720,2405172137808,2510388371144,611869966360345,1,1,77443135624,76235175560,2310687071880,2918401937032,611869966446344,2284895260433,14203948752,519600328,309884552,92207282824,2407324893024,1,2345038487312,2392275791688]
def data5b13 : Array ℕ := #[2310681829064,403254268376,2302080421512,72979611640280,23278489695880,13683822352,2306395279048,94153242833,97240020616,19481713703121,624514417233544,2302087728904,13668126344,95025658065,2828229578448,81469273736,97642446176,78450161288,2385833299736,18554003912904,71403436232,2310670360272,72841772384754,2383693192976,19016889506587088,2403004813008,728418601635528,20598426433745,2398727610283,2278468554520,2317121138312,72208447112]
def data5b14 : Array ℕ := #[90798061192,82274776712,1,76168066696,1,326279623120,89120077960,742712252698521,1,1,21234061145736,1,2398727671578,1,1,2789202120,78651456208,612420133261000,2353630453592,25529028703880,74759241032,2297795878744,13944950536,71402944136,71403763912,627812893339464,2587694632776,91133705552,12590194584,2387985993416,2291344060232,10463612552]
def data5b15 : Array ℕ := #[10458476360,614618737127264,2287048036040,2310679797528,22282047584464,74559722480616,2287052148616,75631131928,403087544800,2561942687368,86905288328,3500131976,72208742600,2542591250120,19567632448784,13668159112,486045904,2424494264160,2654279212744,19516073440904,23244108199560,3240089800,385571086792,2317107482449,83617085576,77510244561,2409471348496,2418038247249,11805855496,2394437881616,12830344,19120948771608]
def data5b16 : Array ℕ := #[597576323583816,74560058024928,19498893571720,2418052931490,719622105968401,77652368286152,2385849028368,2357923389200,2450277703496,13683793680,2478164545297,2445963894688,446239601120,19516076586632,2398737031081,72208250504,19876863277768,22282034739336,2317132652385,11797503904,2347185970960,2828222238344,617917246857129,2545927816,71940208776,2469591453464,90864907912,623964602699464,156779554098380488,2319259209416,641557241696080,14203916120]
def data5b17 : Array ℕ := #[616817768685338,72209070280,2295657828168,2680036462280,16084078288,648154378547040,19344287595289,2458863472401,76827902337496,616817768771344,16888303432,16638742296,76637862600,87777703560,76758782702033,584382158933784,9927855824,9328070344,2499668840136,71403632848,3802126544,87040030856,2310678687368,2394422185608,621215957847688,19498896717448,403087541216,2403024662352,76704937608,79791945352,91468791056,16888303368]
def data5b18 : Array ℕ := #[20065843674464,76759317082585,2411612540696,74624562824,74692000520,612969478008456,20392250964680,2394422218376,20306361842448,2231355016,2329989291872,87643354760,2430946184840,76772047057,89120111368,2317121199888,2310679768840,86234199688,18416561813640,13683855120,13935513288,2420183568224,2424494235488,2430940942024,2688626396872,22436655921360,2514701192968,326794584,74079559471560,82275268816,2514674978440,2390127218376]
def data5b19 : Array ℕ := #[85630417032,71470446792,472308511184,2435225358105,19687872133329,2413767303010,427325576,72208939216,437381231056,2319279132360,2396569702097,19275568118552,2675734159200,2392275750600,611870092209864,20186090437384,745461174443936,19275568643344,75563924249,88381879944,16619867848,19103764970184,2256520840,92475520648,96435010832,612969578671752,24738823404232,19636332525192,71671772808,93079567632,1,13398642376]
def data5b20 : Array ℕ := #[645405624667784,80060218056,19103758154440,2284895317777,16899837712,437882442192,74758913368,19876869307016,2387983896264,2396568620744,18485283387528,13936598936,2942029434696,2317132644040,646505127944032,78450096264,84959328456,91536258696,693234581770001,16613576392,2394936968,3531589256,593728066490120,77912897160,502823120,10463678088,19808145636688,2282753068744,76690194809305,611869966380744,13683887888,19739417246488]
def data5b21 : Array ℕ := #[22780273490129,88986221914,71403403400,86636852872,587680727371400,2306393181904,18296302729416,3445606024,2390127251144,612969578708744,1,1,614618737086232,14735556424,2291344019144,2420183539552,14203948744,10458435272,1,19636335670920,95696746120,2284907830984,2785007752,74825889928,80597251720,23673601783432,2323572002576,18347842336392,1,2450267217752,615718299025248,1]
def data5b22 : Array ℕ := #[14221774608,1,10455326608,74557291288,1,1,1,1,2310678748944,16624062216,1,403087552992,14203948888,74624301768,2458838306577,15546126032,2424494231456,12319657608,2418062364514,2592065160,2310679731912,18485281552584,77859029250512,2321427664584,22625632908936,21612030589640,77583816577512,20186110884632,93750885648,71403698384,368933640,2291363942024]
def data5b23 : Array ℕ := #[2551187443400,78449440392,23330016984392,2424494329696,351827592,2295637970568,75765414024,72208709768,89589512840,21904075258065,19619152919240,2310677634760,2396565409689,446237635568,99789896392,19739413839200,2295631646344,75295980304,18485282338440,2302079340168,14203948824,540827443656,2317107576674,2409454571216,81469437576,95159875720,19155296188552,13944926088,71336229064,77980006609,76896454037992,2632812740296]
def data5b24 : Array ℕ := #[79026925593048,16888303496,16613609160,2478172966728,74557782800,2317113798344,12056465096,2291359747720,2435220115153,2424482766760,20168922889488,1,1,72209004752,1,2398711955370,1,74079223927256,2330001874712,1,74691672264,1,19876850957064,617917246848938,2499666742992,1,1,1,71403107976,75563760337,652552618057560,2295655731024]
def data5b25 : Array ℕ := #[612969578733328,10463682376,1,1,19172476057809,2418044538577,300175057368,19275568642256,20117384067280,2420183535520,2924842225488,1,615168643862352,2497509826466,21749476883144,616817768705744,2291351396240,19155299334280,88851445384,463685804488,81469536392,91469150416,2387973443272,19567618553992,90798095568,93012196488,11789110984,18279122598088,2302074101672,2287046954696,92073130120,82394179953112]
def data5b26 : Array ℕ := #[2443805921040,78449309832,13667077768,4091528840,2284895219473,2284902588104,2319277035272,74557127376,2420183633760,2317107506897,16615673608,2314961112984,2310686023376,10172173960,616268482629456,2430939860824,81268340360,2514699095824,15815609992,79590619344,72208414344,19120936450248,1,91133343880,71738882184,1,1,1,90932278920,2302084587424,1,385572135392]
def data5b27 : Array ℕ := #[2413765205786,19928406818144,77040482440,19172479203537,81067342472,86234462344,2387997527896,2435218018193,23519011273352,96501857480,75563695441,2319268683680,532438053336,2304227905160,72842608886257,616268482670352,92341106312,1,2392295612232,1,1,610770488373072,16889384584,18485281028296,13668163472,587130946391752,16082996944,612419965546312,74624563912,2310672391880,644305576144720,13953339144]
def data5b28 : Array ℕ := #[78382595336,1,540223467976,1,2291353456336,1,19138128640720,2531852754784,540424651208,4028614280,326990472,2912934024,1,2284895252177,2458865569553,2555482410696,1,19120939595976,2553346396058,2317130546896,77107591376,90730690184,2394421137032,18365022206088,20083009648264,95294092936,10457354072,16076705488,78382659784,22402291464401,90998733960,2591992782752]
def data5b29 : Array ℕ := #[2439536119432,74624563400,9926807176,2430936747720,15815642760,75564087505,82945832584,2351480938256,80060380808,3825190536,22780261170521,463484477912,2738865800,13944987552,2456698130265,368605384,3019888264,78516877512,78919137928,616818196516624,16637693704,2310678683272,14203948952,377520112608,75295652048,90797866120,19567613312264,74759109256,2284917272200,587130963111848,23553418983048,16888303304]
def data5b30 : Array ℕ := #[16629342112,92207119704,14759673696,74557454544,9918455696,659148958011160,2484618567496,77240254841826]
def data5 : Blocks := #[data5b0,data5b1,data5b2,data5b3,data5b4,data5b5,data5b6,data5b7,data5b8,data5b9,data5b10,data5b11,data5b12,data5b13,data5b14,data5b15,data5b16,data5b17,data5b18,data5b19,data5b20,data5b21,data5b22,data5b23,data5b24,data5b25,data5b26,data5b27,data5b28,data5b29,data5b30]
def db5 : Db := (968,457,disp5,data5)
def r5b0 := chunk atoms db4 db5 4 0 96
def r5b96 := chunk atoms db4 db5 4 96 96
def r5b192 := chunk atoms db4 db5 4 192 96
def r5b288 := chunk atoms db4 db5 4 288 96
def r5b384 := chunk atoms db4 db5 4 384 96
def r5b480 := chunk atoms db4 db5 4 480 96
def r5b576 := chunk atoms db4 db5 4 576 96
def r5b672 := chunk atoms db4 db5 4 672 96
def r5b768 := chunk atoms db4 db5 4 768 96
def r5b864 := chunk atoms db4 db5 4 864 96
def r5b960 := chunk atoms db4 db5 4 960 8
def j5b0 := joinRange r5b0 r5b96
def j5b1 := joinRange r5b192 r5b288
def j5b2 := joinRange r5b384 r5b480
def j5b3 := joinRange r5b576 r5b672
def j5b4 := joinRange r5b768 r5b864
def j5b5 := joinRange j5b0 j5b1
def j5b6 := joinRange j5b2 j5b3
def j5b7 := joinRange j5b4 r5b960
def j5b8 := joinRange j5b5 j5b6
def j5b9 := joinRange j5b8 j5b7
theorem valid5 : validDb atoms db5 5 := nextDb valid4 j5b9
def disp6b0 : Array ℕ := #[1,16,2,5,1,22,1,0,0,0,0,30,106,0,3,21,11,20,0,0,1,9,1,0,0,0,0,0,0,8,3,45]
def disp6b1 : Array ℕ := #[0,116,0,6,0,7,2,52,5,0,9,0,1,3,24,15,3,0,3,5,12,38,3,30,43,15,9,60,4,1,0,21]
def disp6b2 : Array ℕ := #[96,0,0,0,3,11,0,0,1,0,0,0,2,33,53,0,4,67,7,10,4,0,19,9,8,11,0,1,0,0,53,19]
def disp6b3 : Array ℕ := #[0,0,0,2,2,0,0,46,16,46,0,5,1,635,7,13,3,14,6,1,20,1258,0,10,4,18,12,1,11,0,0,8]
def disp6b4 : Array ℕ := #[7,0,189,11,8,3,15,0,1,17,4,3,7,1,255,21,11,0,63,0,0,2,1,1,1,4,1,0,12,0,5,0]
def disp6b5 : Array ℕ := #[11,0,8,6,963,0,0,1,0,0,111,96,4,0,266,0,1,41,32,6,5,6,9,11,17,1,105,1,0,0,4,9]
def disp6b6 : Array ℕ := #[4,47,28,0,0,0,2,8,1,47,5,10,0,4,7,0,0,53,0,0,0,0,4,4,25,0,1,0,5,8,48,16]
def disp6b7 : Array ℕ := #[0,3,4,1,2,42,0,4,62,8,0,16,17,2,3,4,1,2,0,7,55,3,6,11,13,3,0,6,8,11,4,0]
def disp6b8 : Array ℕ := #[4,44,0,0,1251,0,3,1,4,0,0,4,0,1,10,0,14,4,6,12,20,2,151,1,45,0,2,0,0,0,0,8]
def disp6b9 : Array ℕ := #[686,5,0,1,3,1,6,0,6,72,0,0,61,13,16,6,5,6,30,0,0,0,4,0,115,6,128,3,2,0,9,20]
def disp6b10 : Array ℕ := #[5,1,2,25,3,75,0,23,4,0,2,2,656,5,0,0,98,1,4,0,44,0,22,14,3,0,5,8,0,1,0,985]
def disp6b11 : Array ℕ := #[2,42,4,12,3,5,74,1,6,172,10,8,0,4,0,0,0,2,4,61,0,0,3,0,0,37,0,17,19,23,4,115]
def disp6b12 : Array ℕ := #[0,6,0,11,0,2,6,16,38,1,1,21,6,0,585,3,0,2,22,0,0,0,1,0,0,21,10,33,4,35,13,20]
def disp6b13 : Array ℕ := #[19,2,0,0,0,1,0,0,0,7,470,237,10,39,3,12,4,149,119,0,4,0,66,47,0,0,0,79,10,0,1,2]
def disp6b14 : Array ℕ := #[0,2,25,13,0,5,6,7,1,37,17,12,1,2,22,0,6,10,3,13,6,10,0,0,0,7,0,3,0,12,0,0]
def disp6b15 : Array ℕ := #[119,0,0,51,0,119,3,3,5,0,0,2,0,0,13,0,3,2,0,0,26,0,1061,0,48,4,12,0,0,2,25,0]
def disp6b16 : Array ℕ := #[0,1,2,4,1,11,21,2,4,0,0,14,0,0,0,3,41,9,0,13,0,35,0,0,769,0,2,0,0,2,0,0]
def disp6b17 : Array ℕ := #[0,1,12,2,10,8,49,7,4,0,2,2,7,6,13,0,22,0,0,9,10,0,8,13,0,8,3,0,3,6,1,0]
def disp6b18 : Array ℕ := #[2,13,792,2,2,27,5,0,22,25,5,0,2,186,15,1,3,16,4,3,46,3,6,142,2,9,0,69,0,26,59,2]
def disp6b19 : Array ℕ := #[1,5,6,0,16,0,0,4,2,0,7,1,0,4,2,1,2,0,0,6,44,10,19,3,12,1139,0,5,0,52,0,61]
def disp6b20 : Array ℕ := #[43,447,44,5,3,34,5,18,12,13,2,18,290,2,3,0,2,166,1218,97,2,0,6,0,9,7,9,1,16,0,0,0]
def disp6b21 : Array ℕ := #[12,11,1,0,3,11,11,36,12,0,0,2,0,0,12,323,0,100,0,0,0,33,2,3,15,43,8,114,1,6,225,5]
def disp6b22 : Array ℕ := #[4,36,2,0,2,5,4,1,1,3,0,21,2,5,0,3,1,0,0,0,62,0,4,35,6,26,1,3,13,4,490,4]
def disp6b23 : Array ℕ := #[4,0,175,1,26,0,64,0,0,11,0,9,54,9,14,0,1,36,5,23,1,17,330,60,0,2,0,32,1,1,0,11]
def disp6b24 : Array ℕ := #[16,0,0,11,0,29,0,0,1,1,67,93,10,9,0,0,25,12,9,18,25,280,0,3,0,6,20,209,1,0,0,0]
def disp6b25 : Array ℕ := #[0,0,2,0,1,1,3,31,1,2,0,0,0,3,2,15,0,42,0,1,14,0,2,10,0,1,6,24,0,1,0,100]
def disp6b26 : Array ℕ := #[0,0,3,0,7,0,19,1,0,0,28,15,0,7,0,0,4,0,0,0,2,2,1,3,0,0,9,0,2,21,104,25]
def disp6b27 : Array ℕ := #[363,9,4,0,43,102,7,15,43,14,2,2,0,33,3,1,7,0,0,27,12,0,1,4,12,2,0,1,0,22,3,1]
def disp6b28 : Array ℕ := #[79,0,40,0,1,0,32,0,4,0,352,35,217,4,14,0,1,1,1,42,4,1,2,0,37,2,13,29,0,0,38,0]
def disp6b29 : Array ℕ := #[26,7,24,0,153,0,5,51,22,44,3,49,0,0,25,1,14,7,113,9,21,1,0,7,0,4,36,17,2,7,9,12]
def disp6b30 : Array ℕ := #[24,1,1,35,0,1,0,1,0,11,0,4,24,11,4,32,36,18,1,20,5,11,0,4,9,1,3,48,1,43,7,0]
def disp6b31 : Array ℕ := #[1,0,12,2,0,100,0,16,2,1,3,1,2,13,17,44,0,24,0,1,21,5,0,0,362,1,1,13,1,5,15,1]
def disp6b32 : Array ℕ := #[15,9,0,2,2,0,0,6,111,0,0,15,1,0,12,0,55,0,108,0,1,0,0,0,6,0,36,1,16,169,84,0]
def disp6b33 : Array ℕ := #[0,0,0,39,2,0,2,0,11,11,16,0,1,4,0,176,12,11,1,2,198,55,3,2,10,0,0,0,166,248,1,0]
def disp6b34 : Array ℕ := #[1,0,3,5,23,5,0,34,5,10,4,7,0,24,0,0,3,0,0,62,5,6,0,8,156,0,0,3,1,0,1,3]
def disp6b35 : Array ℕ := #[0,0,1,0,12,15,23,13,0,1,12,0,9,2,1,0,0,89,0,36,23,2,0,13,1,22,0,13,0,2,1093,14]
def disp6b36 : Array ℕ := #[10,3,144,8,2,2,0,0,2,7,14,25,2,15,0,18,32,56,0,18,15,0,3,1253,0,2,1,0,402,20,40,44]
def disp6b37 : Array ℕ := #[490,2,8,52,28,16,2,5,2,1,21,1,12,0,4,14,9,22,0,6,0,0,3,2,13,4,2,32,1,3,17,0]
def disp6b38 : Array ℕ := #[84,1,1,2,0,16,8,0,173,0,31,33,23,3,1,0,0,18,6,1,16,1,2,7,14,351,2,3,4,2,7,3]
def disp6b39 : Array ℕ := #[19,4,3,14,4,4,23,0,7,0,57,9,12,227,3,43,0,5,2,0,7,0,0,17,3,2,10,0,555,2,0,8]
def disp6b40 : Array ℕ := #[3,0,1,1,0,0,0,0,2,49,9,17,475,4,0,4,0,0,0,38,0,25,1,3,4,9,6,0,3,4,26,0]
def disp6b41 : Array ℕ := #[154,0,0,0,21,0,27,12,19,0,0,0,4,1,0,0,2,4,56,8,0,17,7,12,11,2,8,0,22,2,232,8]
def disp6b42 : Array ℕ := #[0,0,13,24,0,0,36,0,0,1073,6,17,11,36,0,6,0,0,0,60,7,1,3,21,18,12,26,2,5,4,18,0]
def disp6b43 : Array ℕ := #[0,7,2,113,0,40,1,1,2,124,2,0,0,33,6,3,1,27,18,0,5,6,3,5,0,1,4,2,2,2,5,0]
def disp6b44 : Array ℕ := #[19,0,0,27,0,34,2,0,2,8,1,0,1,21,19,8,0,1,2,1257,0,0,5,91,5,37,3,2,1,0,0,37]
def disp6b45 : Array ℕ := #[0,21,128,0,5,0,4,1037,0,2,1,0,176,37,5,1,2,23,4,2,0,2,0,3,0,1,5,10,1,36,6,0]
def disp6b46 : Array ℕ := #[6,2,6,0,4,19,40,5,1,0,0,15,0,1,6,5,5,0,15,5,0,0,0,56,33,0,4,0,18,10,0,11]
def disp6b47 : Array ℕ := #[0,0,28,2,0,37,6,7,0,10,0,0,64,5,3,42,46,3,0,13,2,11,2,5,3,26,0,0,0,0,0,0]
def disp6b48 : Array ℕ := #[15,6,0,3,2,19,1,3,0,314,12,2,0,15,0,10,0,0,18,1,22,0,0,2,0,0,0,5,2,41,1,3]
def disp6b49 : Array ℕ := #[2,0,27,0,1,0,35,5,136,24,3,10,5,0,1,18,5,19,26,1,212,244,5,10,19,2,0,48,1,39,7,1]
def disp6b50 : Array ℕ := #[0,18,0,3,16,10,0,1,0,4,27,34,5,54,344,0,0,1,20,5,1,3,26,22,31,2,0,48,0,0,0,3]
def disp6b51 : Array ℕ := #[3,0,0,4,0,0,0,0,40,12,31,2,3,2,4,26,0,11,1,0,141,2,135,143,2,1,149,2,26,0,6,2]
def disp6b52 : Array ℕ := #[26,7,0,309,11,11,0,0,0,1,0,3,5,23,7,334,7,1,12,0,0,25,2,4,0,1,70,2,11,504,4,0]
def disp6b53 : Array ℕ := #[9,16,43,0,2,6,7,8,6,0,20,33,19,164,0,4,9,0,18,6,7,0,91,195,0,4,46,1,7,0,15,1]
def disp6b54 : Array ℕ := #[0,11,3,22,3,37,2,17,3,2,0,0,429,0,8,5,8,4,1,6,13,0,0,0,0,3,3,10,8,794,0,0]
def disp6b55 : Array ℕ := #[1,0,45,1,0,180,0,63,0,151,7,7,0,0,0,34,10,0,0,6,141,5,2,0,64,1,26,6,384,9,11,10]
def disp6b56 : Array ℕ := #[6,0,15,14,0,0,0,4,0,82,10,7,3,0,18,48,34,11,14,11,0,0,68,10,10,100,0,0,2,4,1,0]
def disp6b57 : Array ℕ := #[3,0,4,4,0,44,0,0,5,1,3,0,819,2,3,33,7,0,2,0,33,0,0,0,17,0,4,0,1,127,2,2]
def disp6b58 : Array ℕ := #[6,7,0,0,0,1,0,48,0,3,86,0,393,6,1,0,3,3,2,0,8,26,4,10,89,1,0,31,0,73,5,7]
def disp6b59 : Array ℕ := #[0,4,23,5,3,0,0,0,0,0,0,5,0,2,1,0,2,1,6,0,0,20,1,4,1,1,140,1,3,22,0,0]
def disp6b60 : Array ℕ := #[0,3,4,1,7,1,0,2,8,0,66,7,0,3,5,5,211,4,1,1,19,10,2,1,0,2,1,59,5,1,2,8]
def disp6b61 : Array ℕ := #[0,31,0,0,20,17,3,2,5,0,0,233,2,1,10,53,0,374,10,0,33,10,6,1,1,151,0,2,9,0,31,4]
def disp6b62 : Array ℕ := #[3,37,5,2,6,2,0,0,19,14,0,1,0,43,0,0,0,40,34,4,9,2,242,0,0,35,31,155,4,22,71,10]
def disp6b63 : Array ℕ := #[65,58,0,4,1,2,22,5,31,13,5,33,4,0,7,4,5,71,42]
def disp6 : Blocks := #[disp6b0,disp6b1,disp6b2,disp6b3,disp6b4,disp6b5,disp6b6,disp6b7,disp6b8,disp6b9,disp6b10,disp6b11,disp6b12,disp6b13,disp6b14,disp6b15,disp6b16,disp6b17,disp6b18,disp6b19,disp6b20,disp6b21,disp6b22,disp6b23,disp6b24,disp6b25,disp6b26,disp6b27,disp6b28,disp6b29,disp6b30,disp6b31,disp6b32,disp6b33,disp6b34,disp6b35,disp6b36,disp6b37,disp6b38,disp6b39,disp6b40,disp6b41,disp6b42,disp6b43,disp6b44,disp6b45,disp6b46,disp6b47,disp6b48,disp6b49,disp6b50,disp6b51,disp6b52,disp6b53,disp6b54,disp6b55,disp6b56,disp6b57,disp6b58,disp6b59,disp6b60,disp6b61,disp6b62,disp6b63]
def data6b0 : Array ℕ := #[578745526408,2614094536,580892481744,611492817096,762350655112,627597100680,18296417123592,162588409195290,158877496629457,19464758000400,150218720925320,18657286617296,18416718085384,2883831432,703299315920,583038658760,27514553992,165612110207112,573910542472,135106165448,579280558280,616859691800,651753670280,19511859409,26826720904,672695305864,635647027400,659273533064,620077770961,5013708060261657,18227798767752,611493603464]
def data6b1 : Array ℕ := #[18907879624,583574210184,5026903341168264,574451603592,152692626282704,598066062984,571228014216,18829085276368,150218718828168,83667221192,21659305608,760737949320,4771814294747928,595926177992,174957929683153,18773661904,18416642587784,118077291280,3888376016,579280296072,578739758728,18330911275656,152967504189640,85902984,583036298888,28437300872,596458335000,19292808050312,111492791640,19499024938632,19481945472273,18571253544584]
def data6b2 : Array ℕ := #[150905924081800,98758884624,588407101576,639408003272,20220596780304,18639914335584,620618827400,183479197227144,686115772616,133084248264,27145488008,622226298504,3015952008,623835867345,659810403976,18536910059720,147882241934984,1249732266225302280,18571329338640,587866560136,159014841211016,25870424264,623298995848,576061434640,18571412928136,96451721928,637798696584,124368747216,4719038138743432,621154654344,4749824867465416,605045910288]
def data6b3 : Array ℕ := #[4987318506125521,18227748174616,18657228684560,586258564744,578208651400,124427204816,18519688936648,18983713011848,613639513736,589476120200,577669154440,19017938794120,4219725960,150631071336072,24763090568,580888287440,749469943432,147057624995464,596455450832,569082637000,19310004206361,22212953736,649076402376,588405003912,18085791368,762886482632,24897345736,157915317005080,19567761751312,702760076936,640485681800,19830589064]
def data6b4 : Array ℕ := #[18382417590408,22488254806225,650149620432,3685734600,661960780560,597529192648,166436519537288,109268990088,77258848464,4741028305140872,149119230264968,107189139080,5057689532562200,19928488410464,166986470385873,4741027902160152,20753113217736,147057622898312,617937098888,18657161575632,1284635128977159816,612561569416,4749824330332872,19258405878408,729064659080,3085098229672,109470874896,81376901768,715107583624,608806361288,18897813665928,674844891272]
def data6b5 : Array ℕ := #[577132283528,724774410376,634040600200,646388631176,695240218760,619540899976,94446582536,161488702527696,725843433096,175370038930184,583577360520,147332502907528,596992321736,3890469072,4719037803952904,635647814344,156953261102728,92089120392,18828976519880,19103787055816,687727691400,162313374001864,783287053072,155853741086929,18227757153032,13683887888,610955150984,4771814562691856,147332500810376,573370001032,14472384200,109345273480]
def data6b6 : Array ℕ := #[18554216020744,132908873352,153654684281624,710276269704,150631029393032,573907921544,172759084690184,117935208072,21491772620128,695780755080,574984799880,647999514832,18691588422928,156128600118920,107189140168,596462262480,588407363784,176607025158344,647998204040,146507860788872,18227656160904,154754321733841,577670465160,132950030536,19636355364488,572833130120,29343270536,721550558856,18262158244616,21290206856,19241309894864,639946180232]
def data6b7 : Array ℕ := #[712422447304,115779074248,608269490376,623836654289,755372120264,71403665544,18949353273480,18227731954960,598066321032,595385894536,18657237073176,11536404176,620078029009,586261715080,18296517982984,109344488584,4048519302792,622226032264,158190190712968,1208073763511860560,18370971272,711352904400,19498907499144,675375995016,635647285448,18657169176776,637796084424,621155174024,616321247880,4022584968,595386947792,187464826218120]
def data6b8 : Array ℕ := #[701686868104,111416473800,150493628192976,641557325960,92291234000,646386019016,644775925384,18605755889800,582734180126609,149394097690760,19533468825736,4789408024296216,2481973968,624379292442,83583105736,18691512628872,580353509000,595922241160,638336625360,153242394674824,444102864,202857869465808,19444713096,19310146812689,623836125393,29158721160,599139805393,651220469384,2948851912,701684770440,752148015240,135198964496]
def data6b9 : Array ℕ := #[805839292040,595925391496,98741811336,583037863560,23454467720,826777529112,18983570405000,631893116552,623299253896,3551521560,19447485331080,18382274983560,18554232797896,18760382576848,19464615392904,18983646199056,674840696968,20367492744,23840381128,19103938149704,156678374807761,642096556240,29108389512,583035250312,596993108680,2613302920,4776212407843016,596455708880,126641797256,692558223560,648536386248,4719037803428616]
def data6b10 : Array ℕ := #[4219984008,617932641928,148706913413328,18330911309128,160389310442256,166436557280904,13683822352,165886801462920,111559081224,597529450696,30534490248,18897671059080,3886274768,94303976136,149256671315592,4705843463191248,171659380119761,579817696024,18296333237576,620082490129,163000593930448,150081292458120,19361493515616,25903941256,18554023606472,20598620715144,23756495057,157915344268056,3351496328,619541158024,21680759797384,4326619516744]
def data6b11 : Array ℕ := #[147882254517896,571763583176,579816646856,4899359723748040,18897746853136,596479927328608,162725699250376,18863445014736,3503051116304,4881765926729864,637259994760,596992579784,154754191710417,132908350152,18554073414344,72208971912,326794584,4912552051766920,4886163370113808,18605654834312,583571592840,18261965830344,620080392913,613637412488,111491972296,125786320,159427124521736,571764632344,571229849224,135240121616,570690890520,152555193620616]
def data6b12 : Array ℕ := #[83709196936,29024503432,18296325568712,17934801032,668933015176,604515855121,573370259080,149119211395208,4903755824265352,690412045960,627063380168,159014845405320,126449383560,18244869192840,2614356760,621154916488,721013687944,18262015638216,18949210666632,100779850888,98732931280,2950944968,19481718978769,19172682661146,577671513736,584111605384,151455663113864,18451145194192,18296375376584,18433939896456,685039151240,135164885128]
def data6b13 : Array ℕ := #[630818330824,21759968904,578745264336,638872438408,5026902334274256,19309920286929,160251772922632,586795959944,586797013200,23337027208,150905949243016,571224868488,18777587972872,19533326218888,135198440208,655515436680,18210626763984,586255947400,148706894539536,18829018462920,599144524561,18760382675664,19121067817160,18605613282952,25467733640,581967800456,30719002248,212753453144200,18949286460688,4899358180244168,18382375418568,694707013256]
def data6b14 : Array ℕ := #[2613570248,765571880584,572833388168,19447527275208,695777618568,18416701308168,19086708078800,627057617672,2606208257809,126507579528,18622868158600,587872065744,18244911790216,126516491912,18605689077008,19413017065096,28370192008,2953295302352,824089242384,606120176264,19687936129233,4222347912,638869826248,153379850414289,570691934408,25534879952,571765676232,615250118280,783823923984,708662249096,26893797000,161488729790664]
def data6b15 : Array ℕ := #[599142427345,22363948680,689870980744,18622801049224,20323550132432,595919623816,18502509066952,109344520840,208630305511632,598605027464,4159433480,98674998544,18347973703304,20598478108296,182791784356040,23484646061704,19481861586193,596462262408,3571770593048,3499049750416,1295894694981532368,182516883380360,577672300168,4156025608,2951469192,572837849736,715104966280,18502643481360,638333474440,18244844680840,21148233922184,79397156488]
def data6b16 : Array ℕ := #[18519890230544,98599204488,593238410888,148981770348168,574447928968,739265734280,18330869071056,20015175304,152280296834696,573374720648,150631075530376,19189888480904,19584798193873,4886164040710936,19138205482184,604508514513,4806999002184392,574448982224,712419559048,176194853001424,111559113480,18330793834120,589480843400,579818739912,627059185864,1236221570423453832,19310495368,571759913736,19481794477265,98607889616,133109415192,22145844872]
def data6b17 : Array ℕ := #[588403955336,2946750664,152417765148296,636728371992,18330827389648,151455688279688,590554056328,589478745736,20117601155208,22749857416,589481105608,22649161352,18433805678728,575521679496,3153586376,609344542344,19241226009296,159839472839449,570689841352,18236753544,4736629855648536,18210651929873,621153867400,148981768251016,1222710376401468696,18348048940240,598607128712,89942161032,18622868454536,159564729150161,19516204807816,157915287644952]
def data6b18 : Array ℕ := #[4224707336,152967491610824,111492004552,18536860121873,24008153288,575522728720,20581248170184,83499185800,577667319432,658739555088,635116443856,3569916710816,579814545608,621152556680,326990472,576061958920,5172037197789320,19914475144,130962454736,19207051082376,109470350608,18519890360456,4741028304813264,28084979336,5057691814264160,3020135730952,614180055825,3548637392,23085368968,19584940801297,675377830088,18416634460808]
def data6b19 : Array ℕ := #[685039409288,2615924872,714030438600,5229214755224785,18210626796240,20272010524296,111559408776,686649755272,571761481928,92282320520,149394116565200,19189729097352,2231355016,18794633821464,155441392764552,1222710548201733256,598069209800,592164669064,18760341519120,570687740104,19481869974809,18320639624,833218930824,621693627160,682895328904,163138011912400,3567769227160,19584873692369,158602656475921,2785007752,661961304840,610418280072]
def data6b20 : Array ℕ := #[109394819208,572838111944,573913426704,185815583938184,681283934408,148432035506376,19241377037072,90000357000,18244911265928,3017988247240,3152799880,821945690904,573374982856,21131053791944,163412917081736,18416701340424,22867302608,672698985224,18622877105416,79262938760,20564260976776,152280322000520,773627037320,578741594312,98683387160,18941433992,117867837576,71403107976,5136852423114080,664642242184,18536968779912,111559408968]
def data6b21 : Array ℕ := #[643704276616,4828988965943496,643169507528,148157126142152,171384323954888,3955476104,575523772552,148157130336456,701686335112,162450781493448,3778736524936,150081311332560,3083060872,4153666248,174408001902792,576058026120,133109513560,18622629512,631356512456,22347171464,581427250824,29628483208,587868395720,72208414344,717792462472,132908874440,20873355753096,718866204296,4908153803144473,582503880912,165062146774664,579277149832]
def data6b22 : Array ℕ := #[644780119688,757523802320,18622876843208,174682854643336,638337668744,18966390535816,4741028304942728,4710241710667976,3817064072,4052814270224,697391367816,155991215691400,19310062926609,174820585096840,18536901670536,20168981116552,83641793672,5946092780026568,183204466120840,19138205514440,18708701148808,616864410384,614713247368,135198473568,19258481703688,607733929608,604508772561,18777587611784,635112249552,150218741892744,4749824531529032,173308645464200]
def data6b23 : Array ℕ := #[18966466329872,18348015385809,650146211464,152555212495056,1285761114782825160,703295383176,20283606664,19584949189913,183066660165840,166161675175560,133109447448,27262928520,18519889836168,669469894856,161488700430536,4688251611872608,31708857992,23587750215000,159702176492305,31574640264,4697047570611400,656592071376,18210585705808,659277212424,161488757053640,128613907664,18588558719184,5092871690059032,150493592541384,150493623998664,628134504648,150493588347080]
def data6b24 : Array ℕ := #[155441417930376,18330827913936,174820593489544,18639913777288,576058541704,152142857881224,837516773000,652296308360,660884145800,646926560016,571223828689,22397540488,19378850003080,750540282056,18966533142664,666251548872,111542302920,19780257416,569616090760,3147032200,98749676816,18622935496840,2277754504,19688095513882,118085778184,174820507506888,18760399354056,636724177680,19688070346961,630284600968,2256520840,126524619400]
def data6b25 : Array ℕ := #[135122713352,83650182344,205744093779592,19086665906968,599682958984,18536977168584,595388782800,175232633526481,113631328968,4688251276785288,728531977864,164374972974728,152417746278536,3548895440,604513233681,24275012091160,18330827423064,135106689800,153104962016904,624372738257,575519578248,4714639690104160,682892711560,157640441185928,766110844552,3091011112776,4894960737450184,583577098448,3704930340552,607734983448,22045181576,150905953437320]
def data6b26 : Array ℕ := #[4886164040349904,602365225168,25115448968,3155972493128,148157140813448,4705843463256776,643165313224,605045385416,693092206216,694170142344,571228276360,502823120,600750418128,174270720235729,4741028304418440,71738882184,583041542280,4223916168,117884877448,596459641040,2743322248,678600885896,4806999001822856,589477697160,600220358792,3707875790680,630278842504,627064171288,18468249631880,653364020872,4675057271373080,18829026556040]
def data6b27 : Array ℕ := #[18279338113160,18210618898568,24125593800,4021283608,722624300680,597533382856,581964121736,22833710728,4221299336,154479351552209,19344289200913,19411158664,152692645157072,118094691680,3420973264,699538851464,621158324360,18347931531976,161626162452616,579283441800,111626451720,586261453008,162450796173448,161076394055304,582504405192,3979799826128,152142883047048,3553356560,20736591496,646927603848,670547822216,129980616]
def data6b28 : Array ℕ := #[631359395976,168910441662088,573909756680,157640416020104,598070520520,148157145016456,3418613896,153242369509000,597533378184,4710241643625744,18588424501456,579819531032,18330751662792,113690048720,602902087304,153379839924433,18502676150408,18828959446664,710808946312,746782185672,652292114056,18210643541192,19292950657160,18451161971400,109336361608,148432016632584,685580207752,582738455170969,4719038340561032,117942810824,2881742472,18777504086808]
def data6b29 : Array ℕ := #[756981945992,573374191240,592701539976,4881766665845448,16888270664,149256648255112,581965179088,630280406664,570692725528,98749775184,580893797144,571766467352,577669678728,595925129424,3551259344,18760399452872,619006908616,2481711752,146920175561480,634573276808,629211388040,669470152904,19464565062280,681281046152,149256646157960,155578898830984,579278202504,19378707396232,3079924360,4697047570643656,162038680639688,18210635675272]
def data6b30 : Array ℕ := #[572837320328,96451722440,18622792889992,588943443592,583835822530464,146920179755784,166436808943240,100813306064,124494313680,150493607221384,148294575576712,5132458671766152,23051851400,686114461320,81570593552,603441326288,79422323920,100771362952,5062085767100040,707591915144,661957887624,135106165512,636721818320,3084837162696,578204719304,18365052648584,611489147016,4802601425959632,158739994761425,794568157832,577670727304,148294573479560]
def data6b31 : Array ℕ := #[98749709072,117884353160,98518664,20151801248456,586798848208,3420706952,18210568043802,600751205072,18829034944712,587865507464,150218723022984,18382291761352,722087429768,18794658953416,609881413256,115921680520,162451010078344,165886975535304,4789407151881568,18485496543368,624372996305,1236221175283579672,4934542149843152,5150051864705233,18519889870088,72208939216,601294100616,647996106376,582500468360,709739398792,3485722824,628671891080]
def data6b32 : Array ℕ := #[576055405192,179768106408072,605045643464,671084693128,636188083848,3553618712,74557454544,624916687568,18725881017992,621694666376,19138121594504,18760374188168,21904080533713,580889864400,162038464633032,164374943623304,581966218888,18536859826385,18279195506312,718329333384,81570069264,111434037448,20478244224352,2883835528,600750676176,18210552085776,646923409544,18244911562000,673769580680,5040097144633553,642630534792,23502027258064]
def data6b33 : Array ℕ := #[18210476291720,583573428424,111483845320,166436731349704,154204442183304,614715878161,687194495112,13668159112,166986329867912,19155296188552,19980136512794,648537691784,629211911816,588410247304,18416584652936,152692680808656,2414069384,622225245832,661954751112,77200128136,827847071944,21491831044808,4785008904043872,21340538504,710809732744,163962609986248,92214949512,77133018760,18725822297736,27011237512,18502542718600,175782525655249]
def data6b34 : Array ℕ := #[658740079368,602363123920,23519164594824,4828990510266576,614177434394,133118326984,622872502439560,149394112370888,94254168264,18382240905425,26625398408,18279204157064,732826945160,574450817232,158190169741512,147057627093128,629206931080,18519806474448,171384307182360,1202444178078301528,20803700360,4050667867976,628131883720,124360095952,653907192016,578738964104,135038793864,19842638839057,571228800648,74557782800,2738865800,4894960671029448]
def data6b35 : Array ℕ := #[152967523064008,18210643573448,625987536520,20048722294408,123689096,733362251912,723698042504,582503618696,149394076719304,25786538184,586257782984,639406691976,19120941725896,109345273992,3487815880,643170298648,149394080913608,672696363800,4159171352,3416512648,579276888273,642090526344,703296947848,575524563728,3084577017760,19086581987536,19172481333457,624375360209,167261310544081,163962601592456,174820322957520,659274591000]
def data6b36 : Array ℕ := #[146232978687624,5018105235208840,23209775758545,601827039432,150631037785736,160801560189128,1,4785009105336456,18829094189192,592634059853512,150081307138248,18674290292360,19842571730129,4776213079685256,1,605586441864,25383880328,1236221347083844232,175919803127432,1,19636396521096,595921459400,4018399440,3420973192,1,210829611878024,580893010704,150631035688584,18863386294408,573906872456,154891632765720,18365052680840]
def data6b37 : Array ℕ := #[600756185872,79422356176,18313698113672,19897735376,32212174472,2879641224,18347847612040,5070881725447504,150081275680968,24712796360,581962024584,3684423304,155166548421384,18657295235208,614178478289,18485353936520,150081271486664,19155299334280,13936594632,94429542600,81427986056,22488405802257,676991326416,115854867728,578743429256,1,625984924360,152555208300744,115779073672,757524326600,1,20250052232]
def data6b38 : Array ℕ := #[18330667742856,4763018403018952,5299581688020320,96451459784,83709164168,149119219783816,1,4776212744174800,18001909896,111492757704,19172623940881,608805049992,4806999740381384,29863364232,659812501128,156128654644872,18519805950160,18863319185032,160526625663688,708128786056,1,1,3499024584328,107189140680,3152537808,1,18554198980808,135114292360,152555172649160,18777503725776,83633405128,569079219848]
def data6b39 : Array ℕ := #[152555176843464,578741331592,1,20409499286216,175507477883672,109471103760,4886163369622296,1,702219798152,132908874952,668937476296,18811905407184,577671251592,115779074760,1,795104499848,2470119968456,656592595656,733362514120,1,1,577133341464,20317165192,1,18347990219912,148706902928144,632962664072,712958531720,3483621576,18880499840648,18262141204680,19155360184456]
def data6b40 : Array ℕ := #[685043608328,152135116052664144,689340930184,21216903329416,715640784520,571224606344,18296500943048,587870230664,658736662152,4776213079160968,1,608268179080,94237128904,132991974664,19629299912,571229329544,162588277070032,19688112291097,154754229459153,770402675336,147882246129288,24427546248,19103795543368,92291234512,23175534279952,646923676424,22367954564744,18330810350728,4908153736035610,113647876888,595389307080,25031563400]
def data6b41 : Array ℕ := #[113631853336,1,1,1,19722304518792,20684377193160,117884976464,4710241643559120,18863394683080,705443125448,21944518280,77551240,4019186384,616862832848,3569891544840,19662816904,20959264011912,150493632382600,135189789960,130954066056,18296316394760,18828951582344,640478865032,617930278536,578743691464,1,583038920912,708661462664,614174283985,20065502856,153105033325256,149394095593608]
def data6b42 : Array ℕ := #[735507110024,94295324872,626524407432,725304469713,18639914335000,3084577021792,2613307016,648538216072,724767590024,3552827600,160801549708056,18313555506824,19189829761233,98758588552,27212564104,587868133000,100771888408,149668956718728,2614356688,156815887160968,201483557529808,19172632329497,665718352080,18932173404296,18657152628360,763963360904,25853647048,519600328,31121655432,579279767176,83516749448,1]
def data6b43 : Array ℕ := #[596458330312,4018657488,637257631368,583570540168,768254142664,18554064763080,580887243472,658199791240,18313631300880,573907130504,679676729544,589483989128,707057141384,582497851016,1236221570420832456,777383040648,111618587416,692556912264,152692685002960,150081290360968,126516492424,619011107536,811210894032,3957844752,738726233736,579280820432,19499108825736,3619931784,15814561416,770942682760,644780649096,19209869521]
def data6b44 : Array ℕ := #[3567744061128,175370275903624,620621453448,132925651720,675378878600,18262006986952,577667057288,18296366725320,580890379912,18347998608584,21560626576656,19172556831953,729063615112,595385370248,616325961864,623300307592,109470579472,14203916120,586254894728,27229341320,18468216306968,159564662041288,202995335681672,4763018603887952,164649861372104,18502642727560,18365228809488,788118624465,29091649160,801540664080,18330818739400,612569438344]
def data6b45 : Array ℕ := #[825702991496,26440844936,198597272393928,602903145240,132992073032,83633437384,159702008720081,152555191523464,691485787784,617397873432,791345874568,577671780488,731746920656,21760001672,113631329048,32363169416,5172037198347016,179218363177169,583039960712,92290710224,696854496904,679670967048,651221527320,150905915692680,606119127176,3569900982152,21818198750856,616858638544,587870492872,1,4023118608,571224872584]
def data6b46 : Array ℕ := #[18571404278480,3148867784,634043226248,23269955792,611494119048,573377866376,576060910352,670550710480,1222710462301076680,159702006622929,18829052017352,31658526344,595918571144,152692622093008,752688556232,128722434256,180592723351752,726919539480,19035252619400,18365153573000,149668981884552,715103913608,4802601426025160,132992006920,18416760027272,2615400072,157228164176081,673769047688,2614618824,586799372488,107188878024,648534021768]
def data6b47 : Array ℕ := #[18674441419400,19550447631120,98682895560,630815709392,5805357103445640,581967014096,18519805984024,572840995464,617922013564689,579816122568,18244903139536,573909494408,640479123080,3689933584,3851912,4021021392,130811459208,20443859024584,150905913595528,5545874104023249,157777970326288,2394936968,18203199112,616321767560,596993633032,19159500424,679672535240,609344546440,111618063128,598607120008,18296316427016,665182006032]
def data6b48 : Array ℕ := #[185678063200968,624917211848,612422576377544,148981772445832,130887253264,27330037384,608810560272,570689317064,18451003111048,571763058888,658733525640,18932030797448,19498916411016,635117759256,156815788594824,588406572680,132925127432,595388520584,1,1,1,1,569617148696,637258421896,1,170422500845192,1,588407625936,674839653000,1,1,1]
def data6b49 : Array ℕ := #[1,18932106591504,1,198597786196168,18152904912,603441851152,20839038254360,711886366929,149119238658256,2481449680,572300445320,1,1,1,1,1,1,1,621151504008,583035766408,1,1,702755891409,4048787738248,18519798119704,571223295624,642096031952,20615607907976,109470612752,5004915121421664,18244810898776,21027983488648]
def data6b50 : Array ℕ := #[494434440,4908154608450841,586795435656,600751991504,573911853832,574451341512,113563957456,1,163000629582032,2611205768,602904713352,577667323528,163275478128840,19344422632721,4930147860970256,18519730223304,19138213903048,18416625809544,18760198912784,19207050786952,20048663608672,689874388616,3888367240,18674466453712,4675057271733016,4023380760,754299684488,2609697918746,625450665608,18382417361544,608273689360,2951473928]
def data6b51 : Array ℕ := #[611489924744,19447569218184,614174550809,18794600494728,627060501256,705440237192,22783416456,19550447106832,1047968073352,1,18639914334984,1,1,1,1,100771888392,598071826056,20237700855432,583575263368,635113826512,1,152417754667144,18210652224840,575525088008,579819268872,670010951304,19275555272912,695240476296,19705267517576,2610505420424,18485488154832,578742896264]
def data6b52 : Array ℕ := #[24846976648,19035110012552,81360615560,730673170056,1,181417396913800,606119385224,1,1,24393991816,634574853768,157777919989896,578740283016,148294596544136,1,3572046368520,18691554606360,4152617160,18760365799632,570692463368,641558890120,22402296740049,72007317640,149806395672200,113706564880,571766205192,19035185806608,4903755824003208,149394120754824,4894960737351880,170422236604616,741414782600]
def data6b53 : Array ℕ := #[17850877576,600216426696,162450917808264,682361870544,18708759607504,1,188427016324744,18657287370960,21726414472,583573165704,1,1,574447404680,148019689277064,18227698138392,576057240328,4749824531397896,1,1,586259617928,1,3498763488904,19018072750216,1,1,668934330504,1,186227993077384,772012239048,1,1,1]
def data6b54 : Array ℕ := #[1,1,1,1,96518830280,18210493069512,674305918600,98556738696,1,150493636576904,19069603444944,113639455952,20149393032,18210443099472,577665746568,649069053576,616858905368,597534955720,586798585992,1,1,575521155208,20461181761672,595382752904,19086791965456,1,1,148432025021192,150081315522184,1,1,1]
def data6b55 : Array ℕ := #[676453402248,591627798152,569618716808,586257520264,1,71403140744,607733933704,4675057271208728,595923294344,19258607532808,351827592,753228044497,32262506120,631352580232,1,582503356624,159839506389201,1,121592016,21088917640,165062157265616,4719038139497096,571225130632,18502550321352,100704253576,583575525576,309884552,634577737928,19447376803464,147469935569672,609342445192,19430322797840]
def data6b56 : Array ℕ := #[18536860646161,427621648,1,21105657480,2814625416,2789202120,18708667366744,109461928072,4723436454215008,24108816592,778460977361,23236363912,27833321096,650685966544,587867084424,147469931375368,152555216684680,18468241438920,178256273720968,2479081096,2477779656,1,1,1,682891658888,118069164168,595921196680,641554695816,601290168520,149806420838024,1,19842513795281]
def data6b57 : Array ℕ := #[113714953496,4089693832,18348057590408,19705124910728,596461213904,651757340296,18052204168,4153404104,649073518728,19292782884488,159289840748168,5185230867560648,571223819912,1,586032150974160,150218731411592,148019714442888,1,575521670792,1,92098295432,18657286846672,23672604296,155716373436616,72208709768,4903756629309576,579813501640,616326753040,660885203736,19602146130632,586259880136,173995661978376]
def data6b58 : Array ℕ := #[19103787809480,3567482965704,18330877721224,117901785736,5018108388833992,574450555016,81377655432,2605939822361,623841110810,20237725564256,589480314504,666250237576,632429987464,92282058376,18365111401224,128680262424,132925750624,175782561306248,150631058753160,157228147398865,109470349520,76839155921,18914859579016,4223920264,649071421064,1,4152875208,179768085436616,4806999539350296,594849023624,711883746001,571760437960]
def data6b59 : Array ℕ := #[596459645136,619011631816,570686696136,4908153668926745,589481367760,19962822687441,19017930143368,645851760264,72208447112,4224969488,179493274633864,19138255846088,1,1,597533386952,135056357512,1,1,1,19516288694920,595923556552,1,583040755920,19258464565448,4749824531430152,635653314760,176194790086864,20838954368344,4022589648,19018005937424,28655404680,149256650352776]
def data6b60 : Array ℕ := #[621157275784,612565763720,3951290504,709202527880,4776212743386760,151043346253448,135106165384,598072350344,825162459336,573911062664,19086649359056,619546143504,2616191696,111609411784,18536859728081,98556770952,573908445832,4719038138972808,109327710344,612566816976,579282655440,19189737485960,19120959289544,586792818312,147469946050696,19292875159752,18706552968,4916949762505496,19980010683601,18605852296,133092637976,167261346195080]
def data6b61 : Array ℕ := #[18536901703304,598071569096,117968108680,697928238728,577667581576,661423909584,573374195336,148294577674376,4806999740643528,173995892660424,25803277960,2451555976,649073780936,1,743027763408,620084058321,615245932753,623842154705,4157336328,658202679504,573375245008,196260772440200,1,747320362632,18571421055688,577666270856,636720769232,18227630995080,19948066440,774161815176,18347865175688,623305283208]
def data6b62 : Array ℕ := #[670551234760,92147840648,133017401544,81377131144,72208742600,635111205584,117926557320,653903259272,3146237576,680751257808,117900867208,607197054600,572837324424,19103787285192,683969595016,152417773541584,74557291288,18846140102280,619005597320,19595745480,4776212408596680,643706902664,697393993864,726917174920,802077010129,581967538376,582499686600,25937528456,4048527724168,4881766664927432,572838374096,118002351376]
def data6b63 : Array ℕ := #[4226013320,4155239112,766112941704,18691470720344,686117078664,574446098056,1236221261183187656,597535480008,23521614024,596461738192,607731832456,3086446628552,12830344,19000758924936,20392386558664,576054356104,25182520968,92231880,656055200528,200109069424776,2610503225105,5018105234717384,609881417352,619547187336,72611297488,164237685016200,574444787336,26457626832,18330685306504,109345307856,606123584280,1]
def data6b64 : Array ℕ := #[1,149119234463944,18119350472,3503075233552,1,596998609096,1,635649120456,1,578203408008,615786989192,1,18691579738312,151043371419272,660886771848,611492292816,19516096280200,603442375432,570153494664,160801528736520,3150702728,620079864017,730138400392,4894959731243208,19310063713552,18468266081560,598068156040,111475194056,580889078552,17834137800,163137995134600,573376288392]
def data6b65 : Array ℕ := #[149119198812360,19619152919240,149119203006664,17867692232,22246545617,650142541448,158190217971336,164100317375112,775237650056,575518534280,18227723270344,577671518416,611490982024,1,2883839624,126642321544,18811846686856,149394124949128,156953223354568,111559900440,2953319419600,1,161076406638728,24276588168,1,19481911916753,98733684944,1,1,148706917608216,1,623837960401]
def data6b66 : Array ℕ := #[594312152712,18416576036192,572839417480,171384319765192,1,18777386973896,623301088904,630817544392,128613121232,156540952626824,19464682536208,665712051848,153242369513608,3951548552,18760399518472,18244978636936,4978523353151112,636721556176,148706881956632,21096644245128,5004912437066512,628130834632,109345274504,588409460944,3148605064,18337416840,148706886150936,4806999002806920,18622868912264,693100075144,4221819016,147607372416648]
def data6b67 : Array ℕ := #[639409309320,632967125192,4776212408072392,18210568338776,150631039883400,596457543888,740341573768,19739450965344,2474894984,19138298116808,19224113511776,3418605192,583572117128,98540780816,689336998088,19481727368465,637259208328,597531285704,150081319716488,3709486403400,629204567688,19189695675729,4806998599826200,668937209480,18227765574416,18811779577480,74624301768,702219011720,177431728085192,128596342992,666255747856,1]
def data6b68 : Array ℕ := #[740339476104,18365027481736,600751729424,126650187024,109470349448,601825728136,619542993032,29880141448,21910963848,19847403728,586256471688,3571794710296,790802979016,636721027280,19688078736666,18622801802888,150218750286032,19584991131857,618471343752,81444501640,111492757128,820871949080,3503058456336,596994414792,1,1,595388258512,734437557896,1,578746574984,3687040648,1]
def data6b69 : Array ℕ := #[150905936660104,1,1,1,18743060887176,1,152555220878984,647995311752,3150964936,1,1,573372094088,606120700552,18811855075528,576054614152,152967520970952,111559867144,1,157777846594184,670550448264,1,126574950536,644776717000,1,1,1,1,1,665179113096,18485496281224,19481777699025,608807667336]
def data6b70 : Array ℕ := #[17951540872,486045904,2953302642384,98733160656,20289190393480,156815811659400,595920148104,113773935376,19756731104536,1,572835223176,581966751880,812282275976,603438958216,18210643705160,1,744631822544,174408066914512,153242394679432,159702065338577,3953912456,689875175048,1,2329989291872,83692123784,150356151486088,12596486048,20031542164168,5075283127336209,165612097628936,18622868387976,614175860945]
def data6b71 : Array ℕ := #[650142799496,4828989301487240,111492758216,824625846481,748394104456,128738950416,753762813576,18468266113816,641555753096,156540940052616,641557063888,20099061960,159564626384520,17985132680,149119217686664,796177712776,162175949723784,109344750216,109471104272,620617521352,115779075272,4934542149581008,148706896632016,83666959560,587873376392,76704937608,19894170843336,3430044012232,18244836030088,22728731817608,28303120584,628131092680]
def data6b72 : Array ℕ := #[608270796424,609879316104,675378354376,685045438600,163000577157328,5062085767428744,118077029648,579819006744,128671841488,18210627549904,18365102980232,18622801278600,599683754704,582496798344,18330911014024,81377754448,29695592072,19103787908440,128613906056,128613153488,613639505544,18244911824144,18279162214609,174957761910992,164237534021256,69158536,665716779208,3571777933080,4710242046211720,606123584264,570692201240,612028892808]
def data6b73 : Array ℕ := #[19584856914129,18382292089608,148157136627336,5976879508781192,158602553710728,642089731720,4156802696,5018105234355848,18227747912984,18416702094088,92291235024,668933544072,2475153032,148706900830992,148981780834440,4991716821334728,109345307784,3703312453320,96460371592,3488344840,634039294152,616327277320,827310201032,682358457992,576056978056,571229333640,4890562019884360,90135099016,2951211800,18433873049736,111559342856,150493598832264]
def data6b74 : Array ℕ := #[23907489992,19859752384136,23312872535688,580886194384,18708835104904,79405546704,21357315720,19344297588945,19309928708881,18519797332168,571765943064,663568500360,20384269960,148157134530184,177431631615624,620084849434,3552831696,635654105880,4723436252854408,819796896520,751078459016,656589178504,4991718029555336,653904823944,18433948286224,18279203894920,586798323920,111559900424,113581521104,692559529608,150493596735112,23501909916944]
def data6b75 : Array ℕ := #[161351311804040,19696404104,815505065608,602365216392,90067728008,128747339032,18365178477832,1295894042146503304,599684541201,754839448346,111492233928,2479614600,19138206268104,18485353674376,150356176651912,74825889928,24243034312,83557906056,614175599377,113631328976,4222085896,18519797890312,4156807368,642094196872,604514801873,583041280200,79330309768,153654686369416,109470579984,179493467571848,19413067134600,133110201112]
def data6b76 : Array ℕ := #[18468182980232,147882271295112,5581060086724817,18485362849416,595384588488,18399463503496,2616715976,166986302613712,126516492936,685041244296,18210627025616,111492791496,623306074832,579283179720,18674407733384,159564571863688,19756731136792,28185642632,1,581960984200,576059337480,589483202768,1,1,663569811080,3683904136,619543259912,2607818870545,571223033480,150905917790344,661424433864,118077128016]
def data6b77 : Array ℕ := #[1,161626281990280,4226804496,1,1,577671784584,18519797628104,1,642092099208,1,368605384,658203203784,152417769347272,20357909870216,100762974408,703833303176,1,604509039377,2545927816,1,3821258376,608804530824,605045910296,20134646577864,172758713489544,18416701569800,173308825814664,665175976584,571222509192,621694937296,680751782088,18674298813064]
def data6b78 : Array ℕ := #[18708692498056,83666991816,705981835400,601831238416,603435821704,574450292944,18674340624008,571224876680,2605671386833,175920100918920,153104957822600,2549082896,152417733695688,705444698312,4890563227843272,19670823631057,118077061904,18777588267792,157228118043409,3554924752,570152961672,18760307079304,667863467656,71222920,18485429434504,20216502408,644773832328,18313505175176,175782678742664,18382291532488,152830063143688,188976600176840]
def data6b79 : Array ℕ := #[19808313539920,20976385160840,18330911046280,596999400216,151318224160392,18485362325128,152417737889992,18708768292112,174682865129608,163412849978056,3150169736,25350329992,575524039440,656055724808,3147556488,573377080016,23437727880,72477079752,579279242888,18227747945240,71470446792,4745426283656840,20220529637000,18519856281736,19550547574032,2479876808,153654711535240,608267659912,18823993552,115778812616,199834405422728,729600486024]
def data6b80 : Array ℕ := #[18571262195336,604510607569,162450993305800,19069544724616,4916950433560784,19292816701064,18227798243464,77266974856,183204159936720,703833818760,674838603912,19138205743816,157090672793224,677527144072,707052951176,18640106715344,4719037803166984,146920183949960,572840209104,190350903728264,27715880584,133109676824,18674416122056,580886452432,18760239969928,19498957567624,168498089150088,4899359724075720,146920186047112,675375466120,212478560561352,653370050184]
def data6b81 : Array ℕ := #[3884181712,725311548112,771475368144,2608087306009,162038626113160,695239689864,577665484424,22230515611272,1,152967518869704,18743086087440,19979952748753,4886164040874192,106911880,71336229064,153517247415944,603975829128,614173240017,1,1,19069477615240,1,1,94446353160,1,1,1,582501521544,4806999002479312,18485437823176,20954662536,19808346732680]
def data6b82 : Array ℕ := #[3282290312,761276913800,693097453776,5981277286333128,577664960136,159564609607304,19241284696264,645314889352,586794653896,29041280648,19086666136344,4815795430947592,4697047571397320,3550730448,162725716023496,682355840648,92224124552,150768468346504,669476182216,667326596744,577667327624,158739986372817,183204069758600,18382417066120,687194233032,692022658696,832147544200,583578409096,25098634888,174683123074696,18726014974088,583836893089624]
def data6b83 : Array ℕ := #[588409985224,5013707322064145,100814059728,4996116411610760,19224088312528,132908088520,151318249326216,156540944246920,18760315467976,158190270404816,3955480712,18186454664,18502676674696,624913794696,747855140488,130761127560,150218746091720,100772116616,583040493704,18588491872464,580890913552,20924836937056,90134152,132891310280,161213872855240,149119242847880,606660183688,18691521279624,582499423880,4190784949968,154067108091528,579282393224]
def data6b84 : Array ℕ := #[20117383051400,2615929480,98750462736,159976909686408,163412864652936,653365855880,135198178576,20821757950088,4987319579867345,611491244168,805304518280,148981799708880,157503008528593,19069553113288,150218714634440,150218710440136,641019922056,98624666896,578743953616,580888816336,633503213704,18433830877960,160801690217240,18227664811656,152005418927752,4912553595271377,152830100887752,152417752569992,154067101800656,658202417288,584648476296,158190180226696]
def data6b85 : Array ℕ := #[605051672776,586262763656,624379025617,19172640718106,26239485576,154204442187984,644774090376,17850910344,19120936450248,149394087204488,574446622920,656052307592,18537052763784,733363816072,18519713674888,21062493533832,600756705488,77124368008,22280099976,24779904648,1,109009096,588406048392,582501783752,598602934408,595381700232,742488524424,680750995592,1,810666944721,71940208776,1]
def data6b86 : Array ℕ := #[1,1,1,576058546312,1,1,1,149394085107336,19395954146656,1,19206975813840,674838861960,600215115400,18536843245192,1,168360832658200,1,638331381384,587869701768,77200162064,650684393672,152692710168784,149256658741384,3884439760,576055929480,4701445818710664,148432018725064,4697047570873032,20014362294984,605045910280,4719037803199240,148294586062984]
def data6b87 : Array ℕ := #[587870755024,18983579055752,678064547976,24595351176,29662075080,22313617032,13683793680,150768493512328,595926440072,133033917704,150081281971848,580891175704,649609856648,135231731848,575520369416,18330827128016,100813535440,21440291437256,147057618704584,669471987912,18210644327112,22984743048,81561942152,75043993808,19193092305,147057614510280,157228143204561,18760374712456,2944657608,621218946256712,148432022924040,79288138440]
def data6b88 : Array ℕ := #[160938950903432,128806320912,4943337974824273,599684278984,627057092808,4806999741003912,678062450312,18382274459272,19447417960072,100771592328,19121134663880,746246620808,96393001096,98749938448,25736169096,132908120776,19172674271441,649076664456,150081279874696,2814629512,21323761288,22763099944584,18897679709832,162313350933128,176607002089608,571225134728,19189829270873,147332492421896,624374831313,132966808776,32061179528,167261207774856]
def data6b89 : Array ℕ := #[18502508377736,579812452552,152555183134344,147332496616200,18725948161296,657662920328,598680300064600,583034726024,179768133666440,743023830664,2479085192,3420973840,149943834625672,674306976536,605047478472,666252854920,117901425352,18502534067848,633503729288,18052236936,18502609861904,79423109840,162313527088776,684506465928,18365053434504,18725872367240,23253178504,152005444093576,18348040550024,152555181037192,117942876936,611488884360]
def data6b90 : Array ℕ := #[634573805704,118085941384,124427466960,18485487892688,600752511184,601288857224,629206144648,579276625544,588409198728,19550463688016,570685647048,18880633796744,152830044269256,19086582511824,2951469256,620085373721,571759388872,30282794632,159427277613840,135198210832,21155989128,111434071320,599681919770,83508133208,776844076680,150218729314440,18330860680840,578744993416,2884102864,18949219317384,25249629832,754839972633]
def data6b91 : Array ℕ := #[22884079240,19310012594961,828924741256,3550997272,577669683336,100712742024,581966489808,30668708048,126448859272,1254236432790977224,21732349474440,621152819336,680211498632,13668163472,18468274993352,153929574771472,19103871040712,3499048701576,18365254236808,19687877408977,19276978384,177431654680200,1208073677612514656,586791765640,1,1,166161637435016,19636463892104,614713252049,19086640707792,18605621933704,174408175966417]
def data6b92 : Array ℕ := #[16076738256,4022593744,135097514120,18811813689552,164650052217624,578740799112,18210643802824,31859889800,20266833544,19138289400520,20495541238408,75765448032,623306599112,148981787117192,5013710073526481,1230591933448713864,589483727048,109345307920,627057879752,2411972232,1,577667585672,573912115984,4727834165607752,1,638331639432,599143990920,128613906640,98607855240,4925745922439960,18365045045384,71402977489]
def data6b93 : Array ℕ := #[577669940872,656049171080,111559408840,19172540053713,4227328776,81419335304,150631048272008,573911066760,579276359304,652830566536,814431323784,705981302408,596458330320,28873508488,128663714512,23018297480,19260201096,19612485256,18365094853256,21239912648,1236221570422142600,4899358650006216,149943859791496,711352108680,163275450870552,571225654920,18330827160272,696317625992,635110156496,3488082712,81495129360,147332507097224]
def data6b94 : Array ℕ := #[2944915656,1,627057350856,4776213079719184,732827216080,629209028808,4153928456,13944987552,18365052910216,19688020016401,790272132744,4802600486435536,19911325317328,75295652048,79422585552,18347906332296,19052423575760,18433746958472,154754225264849,4916949896428312,25518102728,760207366353,717255591560,741417408648,595386423432,3569915662088,3084577116000,18571194824840,147882250323592,585185347208,574443734664,619008214664]
def data6b95 : Array ℕ := #[18777587907336,19911325153416,2592065160,761814312584,30769370760,135106166088,157777892731664,176057493739144,18330726463112,579812710600,573377604296,19292908714184,20942151286032,577669945544,102680200,126524357768,5150048240826504,623302665864,589479790216,18220009096,694168836296,13936598936,19155427555464,29729146504,578206025352,18210493397768,4024686800,4996115337607816,25199298184,652831082120,19687952907473,18588449700632]
def data6b96 : Array ℕ := #[156953223353992,4723436051527304,152417777731208,19103862652232,599141378760,18880491189896,81745544,672158434952,572840733384,4223395976,588403431048,650683598472,18102535816,18829102152400,582498375304,610951490320,18227764820616,92089906824,100813569304,571759646920,3567768178376,2949376776,111492791576,164924907050632,3499031924360,19344507304721,19516137436808,155303997855880,575517485192,595384325768,18554207370520,23957816968]
def data6b97 : Array ℕ := #[150493619799688,601827829896,580890384592,18244911036552,147744811370120,18227631127896,20568786568,149256677615824,94362695880,18451137067144,666249718408,583288472149856,19109201544,588404741768,617934472840,651755243144,577671522512,18880566983952,839121103057,570685905096,189663794944200,596995991752,1327420424948284104,147195055556232,580887767760,819257404176,683428529800,18262149594392,724771784328,635650435848,643163220168,583574734472]
def data6b98 : Array ℕ := #[83634191048,21273429640,579817171720,21045096021344,4908155950627025,581962819784,577668105864,836974144272,163138009814664,18296509332760,583575787728,18227756824776,18760400239384,573373671048,4930147458611912,148706915506384,18433822456968,2881734280,18554132134088,79204218504,100771626248,153242369517704,29242644680,4223911560,111626190088,658196383368,596994414216,765032917192,109345275016,571764108040,3569898884872,161351284549768]
def data6b99 : Array ℕ := #[595386685640,1015218947720,4903756629047432,21199849323792,579278194312,693633271432,159839449770769,148981795514568,96451721416,3084577050464,679137756808,572836800136,26675693192,163000786873112,579815074504,20117466937480,18262074357960,635110414544,132992760584,28756067976,676456028296,573913159816,18777545668816,174958040827528,4259772862152,582501259464,570690366216,651756816008,623302404744,632968173768,641553655432,589482940552]
def data6b100 : Array ℕ := #[2546189960,18296434096328,18519889606792,79346826376,94437932312,183204445149384,28940617352,3567751401160,4020492496,5158843393997512,435714248,18244911332488,586259089032,148569445090952,570688269000,194061732403400,18966399186568,163550335064264,135105903880,19344472963281,147882273392264,20632854133448,586796488840,678064014984,21216953398920,689335686792,18296317180680,596462267152,27095123592,148981764057288,601828345480,146095539743512]
def data6b101 : Array ℕ := #[749467846280,147882265003656,18794734450824,573908965512,586260142288,148981759862984,21910996616,769867634888,18433897954568,170422427445384,632963192968,19688028405017,4894960737516313,18451153843848,640485152392,167261190997640,2947279560,4692649390865736,707057412304,19172548443417,612568389768,595922765448,117884091528,720476817032,714569672328,18639914334992,100771888400,692026338056,12056465096,149256683898504,164100090878088,1295893956245846728]
def data6b102 : Array ℕ := #[94437964568,595923818704,26944128648,640479390344,154341881136776,21474756232,578745788624,18210644426072,148157138725000,596995730184,654441694856,150218754475656,18387748488,586794391176,698464594128,571226965640,83633666760,19395887004296,643163478216,575517743240,162038594656456,571762010824,590017185416,796715379480,18450994460296,573376817800,156540908595408,113756895440,171659438840016,18382408677584,18244919983368,162175939242768]
def data6b103 : Array ℕ := #[150905926178952,31188801744,23773271688,646921316488,153242394683528,111492758728,427325576,19713148552,81569807632,166573979453064,19189695543505,360216200,18674374736080,4741028304189064,750000531592,583040231632,686119704712,18451070254352,174407978834056,72409773704,2273560200,1222710548200422664,4806999740676304,133101288200,18674374572168,572839946888,18227631323784,601977485467488,1,621693102216,574448457864,668399823056]
def data6b104 : Array ℕ := #[19729925768,132992236296,149531517765256,2615667408,20048725640,4886163369785552,611494389968,100771888480,150631067146448,579282131152,635648076488,79355215048,153929669138056,18416768417040,600753564432,25635505800,182516916934792,18365053533520,148569470256776,20890477198688,640480958088,2606216679240,1,182791746607304,620616210056,3704921919176,154341906302600,18468350623072,587872590032,3888371920,654978565768,18244919721160]
def data6b105 : Array ℕ := #[621155698312,21508952489312,741952186504,157228097071897,19894204397768,4894959730981064,135055867208,148981774534280,18296316656392,613639509640,173308718864008,695244150984,18588365781200,799933983512,22625693759112,574446360200,586796751048,662494758536,20770276537992,652290279048,706518173320,83566818952,5119260237788808,21508310664,171659470297288,19207051311240,182104748967560,23538391249,628138699528,18760383429392,4943338108156113,606125414536]
def data6b106 : Array ℕ := #[676988967112,18416693180552,150493600929928,147469941861000,589477172872,18760266021648,75630738784,1,3414419592,205606627563656,146232976590472,1,1,1,18382299921096,1,630278571656,18605554563208,24326920401,713497495176,18794591843976,4220775048,1,1,148981778737288,147469939763848,18640047995016,670543627912,577669416584,634037982856,135105936136,100889032840]
def data6b107 : Array ℕ := #[18777428228296,575520107144,741950088840,18227798801160,612563932808,1,1,649075082888,18811746581192,18519890197768,113622677712,1,648534813384,126457772168,18794667638032,3160261234312,98540484744,13398642376,1,601825208968,161213845596936,663031629448,147057616602760,151867979974280,16613609160,2877548168,176194712492240,1,1,81569906000,723161171592,4156811464]
def data6b108 : Array ℕ := #[117884123784,149394108171912,107189139656,675379927240,700612077704,18588508388624,173308454623432,574448720072,596459636360,596993370824,4727834165280088,126574688392,2543053448,729605719688,159839535749329,18639980885640,149531542931080,160526810213128,126516493448,731212142216,100705007240,690948916872,132908873928,152417781925512,22699529864,151180785206920,1,4157860632,598607124616,1,179768095921800,1]
def data6b109 : Array ℕ := #[1,646921574536,135207090312,712423229064,668939835528,737120086808,18914993535112,132958681800,606121220232,699001980552,19258598816528,147882244032136,5062085766575752,182104650410696,164374933137032,18588441279696,5295182366177992,595383277192,668936427656,575522466568,576595412616,2948843144,664105371272,81569839888,19585024687313,579816638088,832678910161,1,1,700075722376,1,601290959056]
def data6b110 : Array ℕ := #[19864180936,150081302939272,18674291178192,4802600486501064,18210510208336,4780610857106056,1,164787465995912,18382291237064,19377641681,113631329624,1,18210484942472,18777504021272,4741028304780488,22299235088008,573913950992,18689775240,571763574408,588408936656,1,583036561608,700612593288,19997342332552,153792160983824,3481528520,18640056383688,2948847816,5576662442866897,1,20367459976,151593102067336]
def data6b111 : Array ℕ := #[24528242312,19894103471752,1,4881765927647880,326661768,1,570689832584,19206908704392,1,23588722897,1,157777857080072,2613298824,3151227088,641559161040,686653425288,2611997384,1,124301375696,4158904520,579278461128,156266026485384,109471103184,19495082193,152555204101768,153792116943568,1,649070888584,1,149256673421512,19478304392,159564605413000]
def data6b112 : Array ℕ := #[705440766088,147882262906504,800472680072,157915356850968,135081426248,148844322997896,661421016712,157090727319176,18829118929608,828389967496,18421302920,1,18760190524112,30081468040,18330836039304,100746425992,19997182949000,614172190929,3414677640,74976884360,579816642760,579814025928,132077704,151868005140104,582504667272,18279161952465,164787241600648,18846274058376,4776212744140424,149256641964232,570689837256,18639444176]
def data6b113 : Array ℕ := #[4710241844428128,571763579080,622766311048,100704482952,680747063496,149256637769928,151180810372744,571229324936,79213131400,19159537288,109278199056,681822111368,571225917064,206431246604488,587332830856,682354787976,18672998600,4749824532183816,5018105235339912,571760962248,570687220424,18588516777240,28202452616,196260795508936,90067465864,813894452872,18536902456968,2719991432,148294565091528,18674290850512,19142723208,154479332677841]
def data6b114 : Array ℕ := #[4881765926861448,581960189576,132992859488,712422971528,2877806216,1005555271304,164100048939784,18674357533320,714571237000,150905945053392,29762737800,580894059280,21766734413152,18656221384,19000892881032,698465109640,675916531336,155303955917576,19360864392,18914850928264,19275686639824,109470317840,150218758669960,744094951560,18227832454496,3152266888,18313505437320,148432037599432,148294569285832,164237477406929,5356754480725272,663566403208]
def data6b115 : Array ℕ := #[657126049416,177019339921617,597579438956384,17918023304,149119209297544,98557524616,6012064551270024,797245171921,1,115787724424,18382341864136,665717041360,19447493720776,586793342600,1,18519805720784,3955484808,18914926722320,676986078856,736045549192,1,24410806472,1,1,151593127233160,732283790984,3085428944,600758020888,109470578896,109395081352,1,113631067416]
def data6b116 : Array ℕ := #[18485429172360,156266051651208,4154710216,149119207200392,77267237000,18502508935880,583577622736,668400338568,92290448592,571222771336,727455622792,76168066696,3555453712,149394089302152,692562155656,17901246088,148844348163720,608803481809,616856545488,152967491602056,166024208968328,1,1,23312897439368,126516230792,1,3417041544,1,1,1,111433841928,4749824531659528]
def data6b117 : Array ℕ := #[4692649390538072,164787266766472,648531928712,148706892442320,28403746440,3481786568,577671775880,836436748497,4776213078931592,609344538248,18640014506120,4776212743616136,92215211656,183479004289160,174957900322952,692023716632,79414196872,18485362062984,23504836744,577668368008,31775966856,206843878033032,98557000328,148706890345168,1,5273192200960208,1,701149726344,687189514440,149256652441224,18416651008776,621692569224]
def data6b118 : Array ℕ := #[588405266632,581964654728,578746312904,1,23175467136648,767183280328,1,586261977296,1253109948768319688,20117584377992,1,3086455049928,616319674504,644241147528,679670442184,660347274888,18846131451528,154204442192080,612024707281,18244869946640,784903694544,736578758792,152967491606728,574445311624,581962557064,159152275965576,695783648016,614172448977,94236604616,192687623891144,150631062952136,769332070024]
def data6b119 : Array ℕ := #[368933640,600217732744,132924865800,576059599632,18433764522120,150081284069512,576058550408,18296316951904,3148072584,624915891848,149256656644232,18846207245584,575521675400,2344863368,19756664518280,704370689672,111617801496,630818068680,130761389704,5185230867626760,712420611720,683430106760,19052364855432,3486247688,18433814329992,161076610057864,19670907517713,19911324890760,150631027300552,595925653712,150631031494856,152555185232008]
def data6b120 : Array ℕ := #[132917362008,661960255696,19000750274184,19000826068240,665718081160,3957577864,575519058568,148294583965832,18743194843272,18485437561032,18554006042824,18743085791368,3280193160,166986441025672,111542565064,601288338128,571225138824,1,109471103112,81578719368,151730541020808,1236221347082533640,577665222280,109470350096,19258464631560,587873114312,128789280976,2814633608,581964916936,4780611662412424,26088527496,18365220419720]
def data6b121 : Array ℕ := #[2609112712,4226280208,636727056592,628136078104,18296308005064,210004659394760,4776212408630552,689871767176,19052297746056,18828951058056,18261948266696,18313564157576,19550446845200,113581030744,591090927240,589482678480,2479089288,18536859794193,94379212040,166849020937864,13944926088,4780610588605192,18760400206600,77124630152,4916950433889040,3484150472,686650807944,18279338375304,601291474568,579275572872,20904330888,22313654472]
def data6b122 : Array ℕ := #[18760399780616,569082112720,3549686480,92291233416,21407684744,4925749412100808,576060643464,79221782152,158877469366472,1,113631099672,4925746391874320,22127418833105,111559408904,658195596936,92290480848,603435030737,18519806311704,732825643208,659810936968,617397601928,117901556424,1,680744175240,153792165178128,188427041490568,172758709299848,1,616856803536,614623218667352,739269667024,18554148650248]
def data6b123 : Array ℕ := #[4886164041202448,1,1,665713886856,648001341064,100705107152,1,1,1,117900933768,94312103112,162725751675080,599680861832,3552822920,573376555728,160251800180936,20598545217744,728529880712,630279890568,575521942280,18365136665736,18468266867480,606123584272,2401400426328,161488769636552,614713256145,18296450612488,653364815496,4925746727746328,19052373244104,132924964168,600753826576]
def data6b124 : Array ℕ := #[20237650785928,18227765345048,19516213197512,163550307805960,3084568661832,577669687432,18262090874120,98624370824,155991161165448,650148828808,25971050120,161351406184584,2615924360,3953383560,607733925512,628137121992,18640039606472,21558642312,616320461448,1208073763512122696,18622868946192,162588285458640,18554081541320,115871348944,616319932552,186365293619336,19481920306458,109345307984,679670700232,577667589768,111617833752,648532186760]
def data6b125 : Array ℕ := #[109470578824,652291597960,587869177480,20117441771144,111559900432,128655063248,30148613768,75966740104,19103770507976,2481182344,572839684816,24343660168,18743052236424,18296383503560,130820109960,132924898056,18262023765192,153517278873224,598068947656,22280062600,18588575759120,18725822035592,18777486948488,18365086201992,624380078801,18743128030480,154891655834376,816572782792,22263285384,719628993957649,636722862288,4899361066351304]
def data6b126 : Array ℕ := #[642095761032,622228915848,18313496787152,4675057270947096,18519798085832,18622801837264,595389569160,18279195768456,593775281800,22488406325384,18468316936328,731210574608,151730566186632,647997146760,2614356680,4793805667694216,18891102417,163413057596113,150631046174856,576056449160,18399597459592,111492791504,18932039448200,164649869760712,31289465032,18210643967304,199421895629008,583033931400,4824592195025104,632215404711768,4159695640,96594327688]
def data6b127 : Array ℕ := #[3022014779160,100704779472,762889103560,159427166460040,160664117036680,630282774728,20718812986640,3430052433608,2609370760,588402378376,527988872,611488089736,629205096584,100771462280,92157015688,707055577224,18416567089288,18777419839112,128613907152,27917207176,742491150472,571223824593,577669949640,582500992648,602365221072,19550446877456,98557623632,621155965136,102712968,74691672264,19292900588312,19207051344656]
def data6b128 : Array ℕ := #[4222610184,155029075904136,21457979016,18468266343192,687186626184,582502045904,94379244296,111106256,610954635472,587872327816,166024420780744,111559900512,170422303704712,18330911669584,23790049416,630815180424,3224684666784,19258489763976,83667615064,148157147113608,152417744180872,5018105234880136,20736558728,163137965774472,589479008456,4763018268343648,18382349957256,694167525000,628132927688,19172548704968,158465188162184,688801433224]
def data6b129 : Array ℕ := #[2603523903249,30064690824,2812532360,18639930620552,817116998424,627058404104,159701998234393,4754222377105032,629745632904,3153062096,579820317448,18537027500240,18622809438408,19756731890456,152417742083720,583038396552,600751467216,612564457672,94312135368,153104991377032,649612482696,71671772808,631352051336,4886164040645328,2476988040,659811199176,128613382864,150905905207496,150905909401800,646925773576,4741028841684248,20417824392]
def data6b130 : Array ℕ := #[167261186803336,580890388688,18777495337160,611492554888,716181849736,20632980191880,3418609800,18519797561544,2613832328,18674374309512,746249246856,18382282847880,688260368008,156953223359176,18571396151432,19035118663304,5018105235012304,719403075208,19859819527440,83625277064,573372885704,812820711048,71604663944,573374187144,30970660488,650144634504,18588433152720,704907560584,2881738376,4719038138711176,642091566728,30869997192]
def data6b131 : Array ℕ := #[4969727662520968,83667745480,4877368887441544,150905940859080,18330911799944,146232974493320,3485714056,150493609318536,4828989637032072,804228950808,118077815568,158602486606600,573914475272,581961508488,18588383344848,119457416,96527514896,4877368887178888,611490457224,19612518024,571767253768,31541123280,726378210952,19086791736080,572836014792,159564594932424,148981793408648,671621564040,155578844305032,585722218120,673232176776,583578147016]
def data6b132 : Array ℕ := #[614711154897,570693511944,5638230799055056,148432014535368,586799634568,21509010913992,4675057270979352,76235175560,573911058056,689338304136,96451720840,629743020744,650685695624,18227748698904,155029101069960,1295894265484801672,18399454852744,666789725832,146782736607944,22733084296,4780611796630152,146782740802248,152967552424136,20921145544,18468250123536,126650448656,126583601288,148432012438216,18399530646800,81376869512,23001482888,18468174329480]
def data6b133 : Array ℕ := #[153104943142536,571226703496,19103787023560,18382358345928,647462373000,572837316232,18245003705608,3150440656,609881409160,152692607408336,693092992648,83700514000,579278198408,582497327240,19636547779208,163413040818824,596994419400,19430255654536,3149129864,360478344,3485718728,18640014833800,4025215760,18674365921928,19756731366168,19241284762392,696315528840,641552860808,18571295095944,148294567184008,3085953808,19584999521562]
def data6b134 : Array ℕ := #[586262501576,164649993497369,764500231816,146645301848776,146645297654472,18468183014608,18691655235720]
def data6 : Blocks := #[data6b0,data6b1,data6b2,data6b3,data6b4,data6b5,data6b6,data6b7,data6b8,data6b9,data6b10,data6b11,data6b12,data6b13,data6b14,data6b15,data6b16,data6b17,data6b18,data6b19,data6b20,data6b21,data6b22,data6b23,data6b24,data6b25,data6b26,data6b27,data6b28,data6b29,data6b30,data6b31,data6b32,data6b33,data6b34,data6b35,data6b36,data6b37,data6b38,data6b39,data6b40,data6b41,data6b42,data6b43,data6b44,data6b45,data6b46,data6b47,data6b48,data6b49,data6b50,data6b51,data6b52,data6b53,data6b54,data6b55,data6b56,data6b57,data6b58,data6b59,data6b60,data6b61,data6b62,data6b63,data6b64,data6b65,data6b66,data6b67,data6b68,data6b69,data6b70,data6b71,data6b72,data6b73,data6b74,data6b75,data6b76,data6b77,data6b78,data6b79,data6b80,data6b81,data6b82,data6b83,data6b84,data6b85,data6b86,data6b87,data6b88,data6b89,data6b90,data6b91,data6b92,data6b93,data6b94,data6b95,data6b96,data6b97,data6b98,data6b99,data6b100,data6b101,data6b102,data6b103,data6b104,data6b105,data6b106,data6b107,data6b108,data6b109,data6b110,data6b111,data6b112,data6b113,data6b114,data6b115,data6b116,data6b117,data6b118,data6b119,data6b120,data6b121,data6b122,data6b123,data6b124,data6b125,data6b126,data6b127,data6b128,data6b129,data6b130,data6b131,data6b132,data6b133,data6b134]
def db6 : Db := (4295,2035,disp6,data6)
def r6b0 := chunk atoms db5 db6 5 0 96
def r6b96 := chunk atoms db5 db6 5 96 96
def r6b192 := chunk atoms db5 db6 5 192 96
def r6b288 := chunk atoms db5 db6 5 288 96
def r6b384 := chunk atoms db5 db6 5 384 96
def r6b480 := chunk atoms db5 db6 5 480 96
def r6b576 := chunk atoms db5 db6 5 576 96
def r6b672 := chunk atoms db5 db6 5 672 96
def r6b768 := chunk atoms db5 db6 5 768 96
def r6b864 := chunk atoms db5 db6 5 864 96
def r6b960 := chunk atoms db5 db6 5 960 96
def r6b1056 := chunk atoms db5 db6 5 1056 96
def r6b1152 := chunk atoms db5 db6 5 1152 96
def r6b1248 := chunk atoms db5 db6 5 1248 96
def r6b1344 := chunk atoms db5 db6 5 1344 96
def r6b1440 := chunk atoms db5 db6 5 1440 96
def r6b1536 := chunk atoms db5 db6 5 1536 96
def r6b1632 := chunk atoms db5 db6 5 1632 96
def r6b1728 := chunk atoms db5 db6 5 1728 96
def r6b1824 := chunk atoms db5 db6 5 1824 96
def r6b1920 := chunk atoms db5 db6 5 1920 96
def r6b2016 := chunk atoms db5 db6 5 2016 96
def r6b2112 := chunk atoms db5 db6 5 2112 96
def r6b2208 := chunk atoms db5 db6 5 2208 96
def r6b2304 := chunk atoms db5 db6 5 2304 96
def r6b2400 := chunk atoms db5 db6 5 2400 96
def r6b2496 := chunk atoms db5 db6 5 2496 96
def r6b2592 := chunk atoms db5 db6 5 2592 96
def r6b2688 := chunk atoms db5 db6 5 2688 96
def r6b2784 := chunk atoms db5 db6 5 2784 96
def r6b2880 := chunk atoms db5 db6 5 2880 96
def r6b2976 := chunk atoms db5 db6 5 2976 96
def r6b3072 := chunk atoms db5 db6 5 3072 96
def r6b3168 := chunk atoms db5 db6 5 3168 96
def r6b3264 := chunk atoms db5 db6 5 3264 96
def r6b3360 := chunk atoms db5 db6 5 3360 96
def r6b3456 := chunk atoms db5 db6 5 3456 96
def r6b3552 := chunk atoms db5 db6 5 3552 96
def r6b3648 := chunk atoms db5 db6 5 3648 96
def r6b3744 := chunk atoms db5 db6 5 3744 96
def r6b3840 := chunk atoms db5 db6 5 3840 96
def r6b3936 := chunk atoms db5 db6 5 3936 96
def r6b4032 := chunk atoms db5 db6 5 4032 96
def r6b4128 := chunk atoms db5 db6 5 4128 96
def r6b4224 := chunk atoms db5 db6 5 4224 71
def j6b0 := joinRange r6b0 r6b96
def j6b1 := joinRange r6b192 r6b288
def j6b2 := joinRange r6b384 r6b480
def j6b3 := joinRange r6b576 r6b672
def j6b4 := joinRange r6b768 r6b864
def j6b5 := joinRange r6b960 r6b1056
def j6b6 := joinRange r6b1152 r6b1248
def j6b7 := joinRange r6b1344 r6b1440
def j6b8 := joinRange r6b1536 r6b1632
def j6b9 := joinRange r6b1728 r6b1824
def j6b10 := joinRange r6b1920 r6b2016
def j6b11 := joinRange r6b2112 r6b2208
def j6b12 := joinRange r6b2304 r6b2400
def j6b13 := joinRange r6b2496 r6b2592
def j6b14 := joinRange r6b2688 r6b2784
def j6b15 := joinRange r6b2880 r6b2976
def j6b16 := joinRange r6b3072 r6b3168
def j6b17 := joinRange r6b3264 r6b3360
def j6b18 := joinRange r6b3456 r6b3552
def j6b19 := joinRange r6b3648 r6b3744
def j6b20 := joinRange r6b3840 r6b3936
def j6b21 := joinRange r6b4032 r6b4128
def j6b22 := joinRange j6b0 j6b1
def j6b23 := joinRange j6b2 j6b3
def j6b24 := joinRange j6b4 j6b5
def j6b25 := joinRange j6b6 j6b7
def j6b26 := joinRange j6b8 j6b9
def j6b27 := joinRange j6b10 j6b11
def j6b28 := joinRange j6b12 j6b13
def j6b29 := joinRange j6b14 j6b15
def j6b30 := joinRange j6b16 j6b17
def j6b31 := joinRange j6b18 j6b19
def j6b32 := joinRange j6b20 j6b21
def j6b33 := joinRange j6b22 j6b23
def j6b34 := joinRange j6b24 j6b25
def j6b35 := joinRange j6b26 j6b27
def j6b36 := joinRange j6b28 j6b29
def j6b37 := joinRange j6b30 j6b31
def j6b38 := joinRange j6b32 r6b4224
def j6b39 := joinRange j6b33 j6b34
def j6b40 := joinRange j6b35 j6b36
def j6b41 := joinRange j6b37 j6b38
def j6b42 := joinRange j6b39 j6b40
def j6b43 := joinRange j6b42 j6b41
theorem valid6 : validDb atoms db6 6 := nextDb valid5 j6b43
def disp7b0 : Array ℕ := #[0,2,44,0,80,12,60,0,5,6,0,26,23,2,3,18,19,12,12,1,0,17,135,26,1,20,2,6,13,3,0,2]
def disp7b1 : Array ℕ := #[5,57,11,2,0,0,57,21,17,1,3,0,4,0,3,10,0,70,1,0,0,0,0,0,13,0,1,22,1,4,16,2]
def disp7b2 : Array ℕ := #[15,0,18,0,59,2,0,3,6,0,0,173,0,0,5,1,23,8,1,3,11,0,0,0,1,7,0,7,14,18,1,0]
def disp7b3 : Array ℕ := #[0,34,143,13,0,11,34,10,0,6,10,0,2,0,22,0,3,0,2,10,31,8,1,8,3,39,1,7,0,30,31,3]
def disp7b4 : Array ℕ := #[0,27,0,0,45,4,11,0,1,29,5,0,62,0,4,6,4,1,0,0,21,23,6,73,0,11,11,14,13,2,8,0]
def disp7b5 : Array ℕ := #[3,26,1,35,10,0,85,3,0,17,1,0,1,9,4,9,0,12,17,2,1,20,0,33,0,18,59,0,8,2,25,122]
def disp7b6 : Array ℕ := #[0,0,0,6,10,8,1,0,0,11,4,3,3,40,5,7,2,17,4,0,1,20,2,49,0,4,0,0,12,0,12,3]
def disp7b7 : Array ℕ := #[3,1,74,1,1,0,1,0,0,0,6,25,4,13,5,0,0,0,6,1,0,10,0,0,18,3,11,7,2,1,7,0]
def disp7b8 : Array ℕ := #[31,8,20,3,4,0,0,0,11,0,0,2,0,0,75,2,5,2,7,0,2,35,96,0,5,0,13,0,0,7,14,27]
def disp7b9 : Array ℕ := #[4,54,0,11,7,3,0,9,9,2,3,0,0,0,15,19,0,1,4,29,133,13,1,0,0,59,50,2,0,43,0,0]
def disp7b10 : Array ℕ := #[14,6,60,0,1,6,0,1,2,0,0,0,5,1,0,1,7,7,0,2,0,0,2,0,2,0,15,1,12,5,0,4]
def disp7b11 : Array ℕ := #[146,64,2,0,0,55,14,6,0,2,68,0,0,0,46,62,0,32,7,0,17,3,0,1,0,16,0,5,6,22,68,10]
def disp7b12 : Array ℕ := #[1,1,0,0,1,0,15,0,6,0,1,7,8,8,5,0,13,0,1,20,2,0,6,0,6,1,0,1,0,136,5,6]
def disp7b13 : Array ℕ := #[10,11,0,0,2,4,1,0,3,8,0,0,3,0,0,34,1,3,2,2,0,200,26,1,2,7,3,0,3,166,8,1]
def disp7b14 : Array ℕ := #[2,0,3,2,2,14,25,0,0,0,5,0,0,18,4,1,0,0,58,4,37,55,20,52,16,77,5,0,33,3,0,0]
def disp7b15 : Array ℕ := #[0,2,0,26,8,7,1,0,10,0,0,0,11,1,3,7,41,52,23,5,2,34,2,1,4,5,0,0,0,3,4,3]
def disp7b16 : Array ℕ := #[0,0,5,0,10,0,1,135,0,54,33,31,0,5,1,3,0,3,23,8,40,7,0,4,0,0,48,1,520,0,24,38]
def disp7b17 : Array ℕ := #[8,0,3,9,0,3,4,1,0,13,0,15,19,2,18,1,0,1,13,1,2,3,1,14,0,0,0,1,3,2,2,6]
def disp7b18 : Array ℕ := #[496,0,5,0,17,11,0,5,3,2,4,2,0,0,0,43,6,4,0,7,4,74,5,0,14,1,38,3,12,0,3,4]
def disp7b19 : Array ℕ := #[82,7,5,12,16,3,18,0,2,0,10,0,0,0,5,40,59,51,43,9,1,6,87,8,4,0,2,1,11,13,0,42]
def disp7b20 : Array ℕ := #[1,0,0,7,36,2,0,8,0,7,28,1,2,3,5,77,15,41,0,23,44,2,1,0,0,3,2,14,3,66,6,2]
def disp7b21 : Array ℕ := #[1,0,4,14,11,0,18,8,43,0,7,18,0,4,0,25,188,1,2,0,0,1,0,4,16,2,8,0,1,2,24,41]
def disp7b22 : Array ℕ := #[0,12,0,27,13,163,0,51,5,53,4,3,15,12,64,0,2,8,0,1,0,21,0,0,46,13,65,2,0,0,2,3]
def disp7b23 : Array ℕ := #[1,0,1,2,2,0,5,0,17,0,10,13,15,0,8,42,25,0,49,63,1,16,136,0,14,85,5,0,1,11,28,8]
def disp7b24 : Array ℕ := #[2,32,0,1,13,0,0,65,3,1,1,0,4,5,11,0,1,60,0,46,0,1,63,8,0,5,22,56,2,0,0,0]
def disp7b25 : Array ℕ := #[3,0,10,0,1,2,0,17,2,1,0,32,4,7,7,51,9,6,3,0,1,3,1,2,8,0,0,8,2,13,0,62]
def disp7b26 : Array ℕ := #[6,55,2,0,0,0,8,3,7,0,1,0,39,0,3,8,19,0,10,0,8,0,0,133,11,8,1,73,13,2,1,7]
def disp7b27 : Array ℕ := #[2,0,0,4,7,241,0,0,1,23,1,9,0,0,12,4,6,1,8,2,0,39,0,0,1,26,1,7,0,6,1,33]
def disp7b28 : Array ℕ := #[0,0,3,1,7,0,5,1,19,11,25,0,0,60,5,10,4,6,1,4,3,16,4,0,11,4,7,2,0,11,1,0]
def disp7b29 : Array ℕ := #[93,5,26,5,0,27,32,0,1,36,1,7,0,41,1,0,0,1,3,60,1,19,0,1,56,4,2,0,3,1,0,7]
def disp7b30 : Array ℕ := #[16,13,0,10,7,5,2,4,23,5,7,3,0,2,25,0,0,0,1,100,6,15,10,0,31,2,0,61,11,1,0,3]
def disp7b31 : Array ℕ := #[0,22,0,1,1,16,17,30,1,5,0,0,2,0,11,5,1,130,5,0,54,4,48,1,8,0,1,2,0,78,5,14]
def disp7b32 : Array ℕ := #[3,0,7,16,8,19,2,9,4,0,1,3,0,8,0,31,3,1,0,0,6,5,1,0,0,5,0,7,11,0,158,0]
def disp7b33 : Array ℕ := #[12,35,40,26,27,0,6,0,1,0,4,5,18,9,16,0,1,2,1,2,8,8,1,1,0,0,56,22,18,166,5,7]
def disp7b34 : Array ℕ := #[25,13,5,1,1,3,0,9,0,25,5,9,60,9,0,2,23,14,1,86,12,1,1,2,18,26,10,2,0,3,0,0]
def disp7b35 : Array ℕ := #[17,8,63,236,19,4,30,14,3,0,0,2,5,1,4,0,0,0,0,14,32,1,87,2,148,2,2,84,3,32,0,0]
def disp7b36 : Array ℕ := #[6,5,20,17,2,0,0,0,17,11,8,2,2,2,3,0,24,2,16,31,0,0,33,1,4,2,1,3,1,5,7,0]
def disp7b37 : Array ℕ := #[12,2,7,123,6,0,2,51,14,0,71,7,201,6,4,0,1,23,4,37,88,5,3,4,27,0,5,50,2,1,6,100]
def disp7b38 : Array ℕ := #[0,150,2,18,0,2,5,5,0,4,0,0,20,4,0,1,86,0,0,0,0,2,1,2,31,106,4,0,0,107,9,108]
def disp7b39 : Array ℕ := #[0,7,1,7,90,10,48,19,6,1,6,4,4,24,4,143,0,97,5,13,4,0,163,12,1,0,0,67,0,11,1,1]
def disp7b40 : Array ℕ := #[0,68,0,4,109,18,14,5,70,117,0,0,101,13,21,61,0,3,109,7,14,0,7,11,193,0,0,0,35,4,9,3]
def disp7b41 : Array ℕ := #[7,0,5,1,0,0,0,2,0,63,0,76,2,0,13,44,22,0,0,0,14,0,0,0,8,15,1,5,28,5,4,1]
def disp7b42 : Array ℕ := #[20,0,0,0,0,0,13,2,1,8,3,0,0,0,0,25,0,7,1,5,0,0,61,16,2,0,0,3,20,3,7,0]
def disp7b43 : Array ℕ := #[0,0,7,6,0,41,6,5,1,0,4,11,3,0,47,7,1,21,5,2,1,4,0,29,19,44,14,0,2,0,0,4]
def disp7b44 : Array ℕ := #[1,2,3,0,4,1,2,2,1,2,17,1,0,0,2,1,27,5,2,32,6,3,10,1,2,0,2,19,0,3,65,0]
def disp7b45 : Array ℕ := #[35,13,0,4,261,2,34,0,0,783,0,109,0,54,11,26,2,0,0,43,2,75,4,5,23,80,0,2,3,0,2,5]
def disp7b46 : Array ℕ := #[4,3,0,23,3,6,5,34,0,44,2,4,0,8,0,4,0,6,3,27,3,0,17,0,4,91,0,8,21,0,0,0]
def disp7b47 : Array ℕ := #[25,0,0,0,100,2,1,0,0,1,0,2,0,8,0,1,4,17,6,0,6,0,2,15,2,0,0,0,19,1,71,2]
def disp7b48 : Array ℕ := #[7,0,8,18,23,0,22,17,0,0,0,3,0,0,0,2,0,7,22,1,6,0,0,11,0,1,10,232,4,0,0,3]
def disp7b49 : Array ℕ := #[31,11,11,0,2,0,2,0,2,54,3,9,25,28,1,0,6,14,2,1,67,0,2,15,42,0,0,90,1,100,2,0]
def disp7b50 : Array ℕ := #[0,36,0,0,14,3,53,0,32,5,15,6,0,0,7,3,7,3,3,3,0,2,4,0,1,1,0,9,7,0,3,6]
def disp7b51 : Array ℕ := #[0,0,3,2,2,20,0,54,3,5,3,0,0,0,6,1,0,0,0,166,0,12,7,14,0,3,34,13,14,0,0,1]
def disp7b52 : Array ℕ := #[1,9,56,0,0,10,9,10,0,5,0,70,0,0,0,1,59,6,107,20,0,25,0,0,0,4,9,86,3,16,24,4]
def disp7b53 : Array ℕ := #[6,2,12,5,13,2,2,9,13,0,2,0,2,0,0,0,21,8,96,71,5,1,14,14,12,0,2,0,90,4,0,0]
def disp7b54 : Array ℕ := #[5,9,2,34,54,79,26,1,3,7,2,5,17,22,22,0,0,0,0,3,37,2,6,0,0,12,5,0,19,2,0,0]
def disp7b55 : Array ℕ := #[4,2,1,12,11,0,25,3,151,0,10,0,16,273,16,2,17,45,13,0,1,0,0,13,4,0,4,48,17,1,6,8]
def disp7b56 : Array ℕ := #[4,2,96,4,5,45,1,0,59,3,7,5,0,1,0,0,9,8,211,3,6,6,312,0,1,0,13,22,0,0,4,3]
def disp7b57 : Array ℕ := #[8,1,2,30,18,64,0,0,68,1,0,0,6,1,0,0,9,7,6,1,0,1,0,2,0,0,34,3,3,0,8,10]
def disp7b58 : Array ℕ := #[3,2,3,0,1,2,2,19,0,11,0,40,2,0,4,2,0,0,0,1,7,0,2,225,3,1,60,18,2,0,8,0]
def disp7b59 : Array ℕ := #[0,11,0,1,17,0,8,0,26,1,4,0,0,0,0,0,127,4,7,6,77,2,0,1,7,6,4,152,125,69,0,7]
def disp7b60 : Array ℕ := #[17,77,0,21,2,6,5,2,13,1,2,0,0,2,22,0,0,0,6,17,7,21,2,122,0,9,6,63,0,3,0,0]
def disp7b61 : Array ℕ := #[0,5,0,22,8,59,21,0,19,3,135,2,1,141,145,0,0,0,1,2,3,0,0,12,0,10,1,2,33,12,1,2]
def disp7b62 : Array ℕ := #[7,2,0,24,33,4,0,0,17,0,0,2,1,5,38,4,384,0,2,6,11,0,10,0,1,5,0,2,8,5,0,46]
def disp7b63 : Array ℕ := #[101,3,0,3,4,199,7,19,0,15,2,0,9,0,0,5,2,2,60,7,0,0,0,26,0,1,0,2,0,2,12,0]
def disp7b64 : Array ℕ := #[21,3,0,6,0,0,184,62,0,13,19,3,1,0,0,7,2,7,16,1,104,10,6,12,76,76,2,0,0,0,25,3]
def disp7b65 : Array ℕ := #[0,20,13,5,0,52,3,15,0,3,16,103,1,1,0,0,0,0,2,0,0,37,3,0,1,78,6,45,5,0,0,0]
def disp7b66 : Array ℕ := #[0,6,6,41,0,1,34,27,1,51,0,1,4,7,8,0,2,0,7,5,1,42,2,1,9,3,4,1,35,6,0,7]
def disp7b67 : Array ℕ := #[7,0,0,20,2,0,18,1,34,0,5,11,1,50,3,1,0,53,4,1,15,1,71,1,0,24,0,3,0,0,0,6]
def disp7b68 : Array ℕ := #[0,1,0,0,20,0,0,0,1,0,0,88,0,0,106,26,6,0,0,4,0,1,24,7,14,0,5,1,2,1,17,1]
def disp7b69 : Array ℕ := #[1,18,0,25,5,5,110,1,1,6,0,2,0,0,18,24,7,18,1,2,0,0,0,7,0,0,121,0,11,11,11,72]
def disp7b70 : Array ℕ := #[0,8,1,21,1,27,1,0,5,26,3,0,19,18,2,7,6,3,0,5,4,0,12,3,2,5,0,2,2,0,0,24]
def disp7b71 : Array ℕ := #[1,18,0,2,15,6,2,0,8,0,29,1,5,9,6,1,0,0,29,1,20,0,2,1,61,4,17,2,1,2,3,0]
def disp7b72 : Array ℕ := #[94,8,89,15,2,6,4,15,0,7,0,0,3,2,0,15,18,13,0,1,3,5,1,6,3,34,6,17,4,10,3,21]
def disp7b73 : Array ℕ := #[120,1,2,24,3,3,0,0,0,6,1,15,6,0,0,0,277,61,10,6,0,17,89,0,9,0,18,3,0,0,27,0]
def disp7b74 : Array ℕ := #[1,7,0,14,4,7,0,71,0,293,11,4,55,1,31,0,15,2,0,1,3,2,2,2,5,13,2,0,1,0,11,0]
def disp7b75 : Array ℕ := #[0,1,0,117,1,6,8,0,20,0,3,2,0,2,0,5,71,36,1,0,160,2,10,177,0,7,4,2,1,6,1,11]
def disp7b76 : Array ℕ := #[0,5,27,0,0,0,9,4,33,5,0,0,9,0,1,0,4,2,6,10,5,9,6,2,1,0,5,0,5,0,2,14]
def disp7b77 : Array ℕ := #[8,1,2,0,1,9,0,1,0,0,0,0,3,0,0,6,1,44,1,0,2,5,11,3,6,0,8,5,0,0,4,23]
def disp7b78 : Array ℕ := #[0,11,5,81,7,26,0,41,0,0,0,0,2,1,0,47,2,78,0,0,9,0,5,0,0,10,0,3,7,3,0,0]
def disp7b79 : Array ℕ := #[20,2,3,33,0,0,9,283,0,8,0,25,5,5,4,1,52,1,1,0,1,3,5,39,1,0,65,54,2,1,2,14]
def disp7b80 : Array ℕ := #[0,0,21,122,5,0,10,0,0,0,0,2,0,4,0,0,0,9,3,39,7,1,37,53,60,20,25,0,0,0,1,0]
def disp7b81 : Array ℕ := #[0,16,1,0,2,13,10,1,0,64,0,0,0,14,9,0,1,0,30,7,2,22,13,20,0,75,0,4,3,4,4,5]
def disp7b82 : Array ℕ := #[2,6,19,7,0,25,0,6,1,0,1,0,1,3,0,0,4,28,1,3,5,8,0,5,0,6,0,6,0,0,0,22]
def disp7b83 : Array ℕ := #[12,0,0,1,79,0,0,58,16,3,5,0,71,45,1,1,77,58,1,1,36,0,1,0,1,7,4,0,33,0,26,0]
def disp7b84 : Array ℕ := #[2,0,5,0,0,3,1,2,9,10,9,15,2,2,1,27,7,0,0,18,0,0,25,0,1,2,0,17,0,4,0,62]
def disp7b85 : Array ℕ := #[6,0,52,0,147,2,5,0,23,9,4,0,1,21,3,0,2,0,0,15,3,10,18,3,326,2,2,4,90,0,28,0]
def disp7b86 : Array ℕ := #[3,3,1,1,6,28,24,3,1,4,0,0,2,24,21,0,0,3,7,0,17,10,9,34,6,14,1,1,0,17,11,0]
def disp7b87 : Array ℕ := #[7,1,4,2,9,0,2,0,5,1,1,10,36,78,14,0,0,1,33,33,3,52,5,1,111,11,95,0,101,55,0,30]
def disp7b88 : Array ℕ := #[17,0,6,6,39,3,2,2,0,5,2,19,2,0,6,0,1,0,7,1,20,0,31,0,2,160,6,7,0,6,7,3]
def disp7b89 : Array ℕ := #[3,5,3,5,1,5,0,1,21,1,4,14,0,4,0,13,7,0,0,6,0,34,0,0,0,1,1,1,9,3,0,16]
def disp7b90 : Array ℕ := #[0,0,0,3,7,1,3,0,0,0,0,2,1,7,0,0,0,548,126,1,202,4,3,10,0,0,0,25,0,0,4,1]
def disp7b91 : Array ℕ := #[389,271,8,53,6,0,2,2,6,6,0,1,0,132,11,5]
def disp7 : Blocks := #[disp7b0,disp7b1,disp7b2,disp7b3,disp7b4,disp7b5,disp7b6,disp7b7,disp7b8,disp7b9,disp7b10,disp7b11,disp7b12,disp7b13,disp7b14,disp7b15,disp7b16,disp7b17,disp7b18,disp7b19,disp7b20,disp7b21,disp7b22,disp7b23,disp7b24,disp7b25,disp7b26,disp7b27,disp7b28,disp7b29,disp7b30,disp7b31,disp7b32,disp7b33,disp7b34,disp7b35,disp7b36,disp7b37,disp7b38,disp7b39,disp7b40,disp7b41,disp7b42,disp7b43,disp7b44,disp7b45,disp7b46,disp7b47,disp7b48,disp7b49,disp7b50,disp7b51,disp7b52,disp7b53,disp7b54,disp7b55,disp7b56,disp7b57,disp7b58,disp7b59,disp7b60,disp7b61,disp7b62,disp7b63,disp7b64,disp7b65,disp7b66,disp7b67,disp7b68,disp7b69,disp7b70,disp7b71,disp7b72,disp7b73,disp7b74,disp7b75,disp7b76,disp7b77,disp7b78,disp7b79,disp7b80,disp7b81,disp7b82,disp7b83,disp7b84,disp7b85,disp7b86,disp7b87,disp7b88,disp7b89,disp7b90,disp7b91]
def data7b0 : Array ℕ := #[1,173858793707144,4561246836944,4694357231240,154081609352,1210545877244040,213540062856,790064523400,3481786568,1416154484529352,195957540488,650880997512,4574075115720,788186760,32707139784,38526372037515464,4741635463376,1335892031522440,4874739566216,855295624,4973557368456,1,1,5347173423312,4754524559560,6051606780040,230451496584,227767142024,210050401928,19295848072,38526357542000840,4586966308488]
def data7b1 : Array ℕ := #[148578682504,4582671341192,5381573007560,5540444817032,1179759534888584,180254066312,38280072842963720,5068042492040,115778812616,5132425053832,204010604168,1207247291991688,151319809869448,4853298284168,4982124271752,5110971193544,753892841672,147609228662408,261053138568,178106582664,20266833544,4664305075848,4711522457224,5780960921224,5523313182344,4763053639304,4780283877576,4861839984264,1205048419731080,1372174757578376,1311701081216648,1218242391529672]
def data7b2 : Array ℕ := #[171796810942088,5600574359176,5454549702280,163745285768,1047091472520,771144280856,4655729821320,577664960136,4595583469192,158510794376,5407340714192,738323588744,152006469863048,28942714504,145821044037256,175556445832,4655704655496,255415993992,256758171272,2614618824,1589877455935624,1207247375877768,1219342624540296,943880128136,571761481928,1195152798303880,166026987144,4664288298632,148569554671752,5025057167560,249107760776,1184157531068616]
def data7b3 : Array ℕ := #[994411014352,205755434632,6068753090184,5299924584072,151180967921288,788992874632,1249028633220744,5652113966728,119457416,1214944309593736,4857593251464,152281010395336,9988852442407618184,28391163528,616990762632,926228666568,1538200795268744,1361179238647432,31610329224,1219342104446600,995954514128,593238410888,149119981307528,4158904520,4647091656912,149944688433288,151593748260488,4565520832712,624915891848,1,1,4591305279112]
def data7b4 : Array ℕ := #[1278715682052305,1,9781684110735959688,4634229786248,25195136648,4617062537352,4745894778504,177167058568,1312802505447560,37787490025990792,38596737558108368,218774554248,163476850312,147746195761352,32163939976,1,5102391744712,20889650824,4565504055496,23592917192,4599846979208,1368875434203344,5656406869640,149394389981320,4758813235336,1,222801086088,5424484927112,22347171464,4754493097608,9664590520411745040,151868491941512]
def data7b5 : Array ℕ := #[5102374967496,1298506673211016,182535767688,1333691397658832,1201749884847752,23576139976,1205048168072840,1203949159761544,1,1,1,1202849564247688,1,1232536126539400,1,3953383560,1198451299670152,1198451266078344,249778849416,4960628463825,582497327240,4629968406152,1,1323795591644808,5441694161104,620414600,5750931806408,24672950480,3420973840,1,1388667197113992,5561967888008]
def data7b6 : Array ℕ := #[4625669249160,4591299025032,1210545810135240,155855161125073,145958889843480,148020402837704,5561942722184,1201749750630024,4767354898056,4634254952072,578743953616,156363310728,147607953593992,259039872648,5716536411784,4604139882120,4844712581256,1251227874580616,875225671816,4681489144008,4690039195272,1216043502491784,4831773148808,157839705736,5342874257032,1219342507099784,1629459857758344,149670072674512,9646575709587499720,874688800904,38244893298776200,19310495368]
def data7b7 : Array ℕ := #[23072823504,1371074423904456,1446941179168392,158645012104,3280193160,4608480991368,1195152664086152,5488903145096,3152266888,5295646361224,4552638027912,5699360704136,1064948717768,234880681608,231122585224,4612742403720,1271020090476168,23020394120,172485475821776,1397462803596936,1296308019054216,151318937721032,927235032712,153007867528,1,32734365320,4672892913288,4754505685200,152068343432,1,173945833096,577133341464]
def data7b8 : Array ℕ := #[1196252209305224,235283334792,5557672920712,4629945337480,1,33808144520,1194053269936264,1201749633189512,156815788594824,1286412515104968,244410140296,1174261859309192,159852971656,1218242844477064,31073453704,4595573020872,1195152747972232,1,4629928560264,5385840674440,1173162347681416,27868972680,250181502600,148845238151304,4711566498000,1,33782978696,4728748464264,212197885576,19138205514440,594849023624,145958953019528]
def data7b9 : Array ℕ := #[1302905525028488,5347185968776,1,37752306722396296,1,1196252192528008,1385368360240776,145223239304,1,185404267686024,4556928796296,1293009568056968,1200650406774408,4758779680392,233538504328,5772373051016,1209446634014344,926968699088,5153897760392,5136720021128,225351222920,1375472889808520,157034399368,1247929205479624,4617060440264,4801741932168,6506812458632,5321401484936,578206025352,4737283868296,(41023*2^48+150768506099920),1]
def data7b10 : Array ℕ := #[5488949249672,192736315016,1047630436488,1240233077032584,5291334649480,38385632399845000,37928223217543368,2879641224,5003601200776,153517430130312,4750225397968,152280808801928,25176262280,4625635694216,772148549832,4655689975432,161764230817416,3554924752,146508441966216,788856563336,605586441864,176361752200,18758977160,168845559432,147746061543624,148981335688,29519468752,4737292261000,148310247048,1,1245730115077768,155304736582408]
def data7b11 : Array ℕ := #[4582669244040,169650865800,4586964211336,771611678920,227096053384,1194053102159496,(35551*2^48+147057608218832),18119350472,5544781727368,148020201244296,3414677640,197433935496,19713148552,1046085097096,4574119155912,147609025243344,4707252618888,4745934624968,1321596937488008,1208347105642120,259576743560,257160824456,145684685908616,4771645671048,4578382665352,4814616315528,223606392456,5420233967240,1187456133060808,167674105816712,1189655240202448,234075375240]
def data7b12 : Array ℕ := #[155029587871368,1207247812085384,156497528456,231659456136,152143504074376,38104147757361936,1309501789488776,4634215106184,5166780597896,33759872648,874755909256,26828785288,147195636733576,111617801496,4909082560136,38315265804987160,5012161775240,5587689457288,243202180744,857508931784,23022454408,254476469896,1210546263082632,1191854380893832,31660623496,1344686748780168,5407298766472,4999276873352,926362884296,4926312728200,240249390728,4763097679496]
def data7b13 : Array ℕ := #[1327096173381256,591090927240,4599857501832,570685647048,177838147208,37646747698448008,38104150441716496,1190754651166344,2944657608,1208347021723272,5037950458056,4651418076808,33220942024,145822056700104,1220441800623752,583102875272,4973523814024,19897735376,1190754634389128,4617058305672,4728714909320,158466508581512,553305736,207097611912,22533817992,571224606344,158877549315720,1220441347638920,5866860267144,4853264729736,5295688341640,4733022455432]
def data7b14 : Array ℕ := #[790064781448,177569711752,4913381726417,1548095930193544,251523679880,1012666718344,4745903163016,1365579147462280,1268820782045320,185756993160,1211645355316872,5153906186376,37681936371799688,1302905239815816,151318736127624,635379116752,5042251712136,92282058376,38315251309472536,5647852591312,4561223763592,892875294344,1376572401436296,1012129847432,1433746955786448,1174261876086408,4797463742088,153142085256,172872091272,1377672097613448,1188555812423304,5523279627912]
def data7b15 : Array ℕ := #[6300702262920,4947787564680,42642939815642760,1173162364458632,157642138048648,5299926648456,1213844395349640,4758819526856,1213844378572424,37506010216388232,652626356872,1205048671389320,167503382152,4655696266888,1250128547497608,4801744034000,146509513615568,4741612390024,1429352164055176,159718753928,148712900232,1229238262744712,4814620547208,4638558345416,1211645372094088,4595600246408,145684477241544,1207247409469576,5780962985608,5501788046984,1197351989364360,200520943240]
def data7b16 : Array ℕ := #[4595575080584,4154710216,4604190218376,4659980715656,1199551012619912,33768298632,4625675540680,4767352800904,24631002760,1189655105984720,148158512875144,616991020680,4857559697032,147607414621832,4604165052552,85902984,149383988872,1461235216205448,5394457909448,5055111448200,27902564552,144552150664,5261320177288,1246829895141000,1401860950808712,147196708382928,4836095383761,4552633796232,994880772304,38420811407939208,218237683336,1194053303486088]
def data7b17 : Array ℕ := #[149944684238984,4591271724680,4681487046792,5304225846920,24639395464,5690795968136,1197351905445512,4745915750608,28980500616,4634221397640,29467039880,5574852789896,148294884120785,151397254792,1282014552479944,231391020680,232598980232,1353482523035272,20149393032,188575565448,156765963912,6188999558792,1332591768585864,145820848735880,1189655189870800,4608436951176,150357273729224,1449143205583048,4690083235464,111416473800,5093824878800,4720166918280]
def data7b18 : Array ℕ := #[1194053186045576,147746196019400,147059338631304,(36831*2^48+147195063948936),1236934642812552,5239795041928,1206148132685448,1323795977520776,4887611922568,221458908808,5205439502472,4754463737480,4827515934856,4737336301776,5768076019336,19312625288,25167873672,25176266376,4702949262984,261455791752,1220441716737672,27315357320,161329366664,583040231632,1199550928701064,4702974428808,24133982408,5162546452680,38280072844793992,5630687364744,4642857506952,28946945672]
def data7b19 : Array ℕ := #[19411158664,1201750136505992,185622775432,183609509512,604514801873,4754472130184,1232536965400200,3619931784,149531700479624,1475528196277896,3685734600,17934801032,1181958474258632,4728754755784,1352382910781649,5128176191112,1,4758788064904,1220442035504776,1235834527237768,1306203489523912,147773376136,1,255147558536,5072291317384,926161290888,616527283848,189917742728,4617047857352,4690095818376,18725822297736,159584536200]
def data7b20 : Array ℕ := #[4810321385672,5716538476168,38631916022515336,1174261892864200,4831775213192,4604141946504,1194053051827848,198507677320,1220441364416136,145822118041736,149119514695816,5046557132424,3148072584,1184157463922312,5222642440328,4638518499528,4625644078728,5342876321416,215016457864,145625892488,28389103824,201192031880,155442978473608,148021148113032,3817064072,5488905209480,1220442069059208,1361179221902984,201326249608,4694357268680,6111723701896,5312809485960]
def data7b21 : Array ℕ := #[1064944523464,943744346248,216358635144,146507902994056,149670072932560,5557639366280,37506010210626256,4844687410824,1415055476180616,4883375675528,4823216768648,33774590088,1452438888302216,1308402831546568,4565535475336,494434440,1212745387001480,150769049523848,147745994434696,256087082632,151868626167432,147608423351944,2481182344,5231205107336,21508310664,5089532008648,175824881288,5059456714376,148296152893064,5102406387336,1597574154770632,31075518088]
def data7b22 : Array ℕ := #[5029375166088,32149297360,4638535276744,5549082986120,216224417416,148844432320648,23607559816,229646190216,148844505712264,1366676696123016,21357315720,5072337421960,4561225865424,150356265265944,9997858129812904136,805504018640,150905953437320,4758800652496,4711526651528,208305571464,32700810888,586261715080,4677217245320,5381564618952,147195097761416,1168764284393672,18689775240,126507579528,1362278699981008,1266621154810056,38350448025388680,197836588680]
def data7b23 : Array ℕ := #[1202849547503240,5471750543496,6335013766792,4685807179912,155558004360,9646575709585402576,1196252494481032,6476795922056,19799164552,1343587035858568,152336778888,151455845828232,4552623347912,5171094444232,1185257210463880,4702934582920,3550730448,4737285932680,149807645845704,5291336713864,109470317840,1245731205634257,202131555976,1192953556944520,243470616200,4728723293832,4591313705096,159047665288,4604150372488,1245731155265160,583033931400,1413955461273800]
def data7b24 : Array ℕ := #[257429259912,217566594696,146509312813840,145958956951760,1302906783357128,613637412488,20015175304,1378771542132360,145958287689352,5003571840648,1185257076246152,4595560400520,1202849463584392,5604917560968,738323589328,1290810427393672,107188878024,1422751705290376,24683436240,5789601154696,146647293618824,5003580233352,145684410132616,147609301019336,39828186823120520,5420200412808,6352220931720,1201749935212168,4750202324616,1208347290158728,5660706035848,5566212556424]
def data7b25 : Array ℕ := #[150905905207496,2613570248,4896197658248,26795230856,1047494117000,1216043418605192,4707269396104,1208346870728328,33264982216,1216043401827976,29496395400,1219342221919880,4977831397000,17867692232,1208346904320136,239309866632,150083134544008,1412856100603528,5055163881680,1374373361436296,4707244230280,22500263560,5166782662280,4582711187080,4587006154376,4866132887176,24656173192,4909084624520,5115240990344,857509189832,4720143849672,31627069064]
def data7b26 : Array ℕ := #[1203949008766600,4659978618504,891801552520,4982147303048,154480167868625,150770121173200,5012163839624,146508911724168,4926279173768,1180859130402952,5407300830856,21659305608,27367790800,38491173706787608,570685905096,4681482815112,5059410614480,145822052505800,4754516170960,4625656666320,4999278937736,1194053186049672,4647089555080,1188555661428360,4728735881424,653969032,2944915656,155442106325192,1209446617269896,1188555695020168,152280943027848,1185256958805640]
def data7b27 : Array ℕ := #[1206148048836816,2256520840,33277565128,243739051656,147745927325896,4642834438344,1406260557563528,905627272,4617075082888,25193044104,1006290568,1212745202452104,5510424123528,4810348611208,37681936367605384,147196106491528,27873203848,4977806198408,1289710815107272,5222650829000,4745873802888,1356781141842128,27365693576,209513531016,24131885192,148020335470216,148844567063176,20375886024,5750946449032,1352383145625224,92147840648,4947754010248]
def data7b28 : Array ℕ := #[18605852296,4715836262024,4591290636424,145684611459281,4767348639368,212466321032,5931301521032,4587010311816,123689096,4582715344520,154343271815368,37506010212193928,1297408956782792,5428773602952,1209446533351048,1192953926043272,4831785735816,151730723735176,4591273859208,4745882195592,4698692081800,4694359328392,109268990088,4694384494216,5454593705608,1203949142984328,246020753032,4922017760904,1250128312583816,4702940874376,4604156663944,5746636839112]
def data7b29 : Array ℕ := #[4595566691976,5501790111368,39018954856323208,239444084360,1197351754450568,1,25211913864,1197351788042376,579812452552,3890469072,245618099848,858515555976,5574819235464,1211645657269896,1203949176538760,147746533398664,4840373573832,574446098056,1432647242794632,1,5871205533320,736712967816,1199550777706120,5630653810312,1199550811297928,4612786444496,1,1217143433512584,40954078681089672,165490116232,5261286622856,1198451534546568]
def data7b30 : Array ℕ := #[721076602504,5037981877896,1395265021855368,1192953573721736,5235537827976,27869010120,5055113512584,1168764317948112,4574133835976,1213844680525448,4677194176712,9997857305168697480,206023870088,1179759501334664,149806572103304,154342063851144,578738964104,4763112359560,4552650573448,5007866807944,1220442102613640,4685784111304,159290598606472,150357269534920,151593683244680,1,1,1,1,1266620970260616,151318870353544,5385884752072]
def data7b31 : Array ℕ := #[5467463927432,4767394743944,1,788325980296,4775946967240,213137409672,569618716808,1316099127690888,1046621968584,168308688520,252865857160,5531852818056,5682176673416,5239797106312,150768510551688,25169938056,1,586262501576,38280072840599688,247362930312,167100728968,5828218148488,248302454408,5944169678472,1179759585220744,27317421704,1265521441818248,4754465801864,5467447150216,5768078083720,1363378782029448,19799168648]
def data7b32 : Array ℕ := #[4737296455304,18320639624,5536191830216,28967917776,160252069931784,1198451148675272,596457543888,5360054126216,208037136008,4810302511312,600220358792,5690775000712,168223398151816,216895506056,197165500040,42009618970040456,4952082531976,145684949096584,5128142636680,1234735267235464,12830344,4814616352968,4724461885576,1,4681472366792,1,32738597000,872072840,5454547605712,4857563928200,1427149751801480,5110946023048]
def data7b33 : Array ℕ := #[1465635510863496,615245932753,1395264518538888,5072293381768,4707229550216,1185257076250248,5699358606984,4758758704776,5776701610184,738323589840,1236934374414544,1351283466258056,160389776266888,1,4655685781128,1,1,1,1,4668591621768,1,1,190588831368,213271627400,2743322248,5364376323720,155441904731784,5312811550344,4758767097480,219579860616,5476053899464,1]
def data7b34 : Array ℕ := #[1366676545128072,1415055442626184,152005601642120,892875303112,772280674504,158466771769480,235954423432,4574110767304,4578426706128,600347764944,1207247325582984,1,228840883848,5059423159944,149807578736776,942938515592,1,4565501920904,4921984206472,1208347306935944,943011907208,1,1,2476988040,4986417141384,1,4574093990088,4844658050696,4625623111304,1,4763089290888,1]
def data7b35 : Array ℕ := #[1,4668593718920,633705327312,1,4634210911880,5231207171720,5549049431688,1,23574005384,1,5102372832904,1187456233724104,1294110338013393,1282014451816648,4599901542608,943073258120,4763072513672,754966845640,5394449520840,4844666443400,149532640008392,151594754894032,1217143248963208,148844432578696,1,1205048520394376,20373788808,1261124083173000,154480503154824,160792495752,1203949226870408,145821788264648]
def data7b36 : Array ℕ := #[1297407765600392,150083202177224,5162485630600,5025050876104,235417552520,754429974728,4745926236368,4586962114184,1198451400328840,163342632584,1231436480731344,1202849312589448,4690097915528,4879034570376,926295516808,1202849346181256,5750912894600,1212745118603472,18222106248,4694344648328,151263037064,4582667146888,573906872456,19801228936,1517309789128328,150769519281800,1422752007243400,239578302088,226156529288,239980955272,4720141752456,4853308807368]
def data7b37 : Array ℕ := #[31645980808,155423786632,4728693933704,24127653512,90134152,788791547528,17850910344,1266620903151816,4698669013192,151665690248,5003573905032,157504831219921,37893038839940744,1282013998831816,4638549919368,31629203592,5604884006536,572840995464,32705042056,30570104456,160940672931976,33227232904,5789567600264,4019186384,4926316959880,573907921544,1208347256604296,172603655816,4089693832,1,4642832341128,1]
def data7b38 : Array ℕ := #[4728702326408,4659974456968,1,1323795675568328,145959220930768,20900173448,4707235841672,1046420375176,1187455982065864,5252730242696,1,1,247497148040,1,1,736712971912,5566214620808,1205048654612104,1,1,1,1,129980616,206158087816,4973534332552,588404741768,1256725583714512,4866134951560,1201749985511048,5149634250376,1,5089471186568]
def data7b39 : Array ℕ := #[1205048688166536,39968931290797704,1271019184506504,1012599609480,1308402730883272,152143439058568,151799907976,1214944410257032,5626342098568,4784551581320,210587272840,5115243054728,994411005576,31073458384,3851912,256355518088,33764104328,245215446664,147058330163400,38244894372518024,1308402277898440,4982113748616,200118290056,1,1,253402728072,144820586120,143478408840,169248212616,1,1,1209446801786504]
def data7b40 : Array ℕ := #[1,5591988655752,206694958728,360478344,4681499592328,155716386281608,3085953808,4647091619464,4754476324488,4814643578504,193407403656,1209446382356104,149531631545112,1399663705900680,260247832200,4664319755912,27332139144,1367776174233808,201728902792,1196252477736584,4664294590088,20344428680,1209446415947912,4660020561544,4810315056776,147745927583944,4874722821768,4595604478088,4939182987472,4617041528456,5729471612552,5424528934536]
def data7b41 : Array ℕ := #[5171125864072,1206147897841800,3351496328,151593144272520,4690058069640,5003582331016,4896199722632,1191854045349512,4586976757384,4690074846856,4745875867272,4685782014088,4690093721224,147609226569352,4582681790088,4694350939784,1280914923374216,38561544594773640,5089479579272,1261123797960328,4827528480392,1201750119728776,4758811138256,2814625416,167369164424,19864180936,173811615368,4767350703752,5454560151176,789863196880,652021590216,199312983688]
def data7b42 : Array ℕ := #[4724438816968,615786989192,3886274768,250047284872,23056045704,579812710600,23039268488,4625667152080,1201750153283208,6317833897608,149808117700744,161765237450960,179907248511112,205218563720,5428775667336,1196252393817736,28925970056,652631857288,4565535512776,4565510346952,252194768520,5059431585992,4715808999048,145820779801368,857441814152,5484658476680,4647116822736,5403005863560,33248204936,3955476104,5037948323464,571759388872]
def data7b43 : Array ℕ := #[4668572747400,98518664,720002860680,165337039619720,33279662280,23607597256,1496419235972744,621694666376,5007868872328,24117205192,1012060636808,252731639432,151044596426952,157640927987336,220922037896,1023067784,595381700232,4552617019016,720541836936,5381579261576,4655683683976,1350184105625224,1181958574921864,4677192079496,771144280848,149806572361352,875762542800,173677397640,5205485635208,38455992020096648,257295042184,152144510707920]
def data7b44 : Array ℕ := #[1266621356099208,4891906885256,221056255624,891935778440,1047696239312,788321785992,28934362760,20872906376,39089312324901072,38280067474254616,4612763371144,258234566280,38596737556015312,1180859046516360,5304269850248,1420552531040456,1216043703781000,4621336495752,1218242945140360,5793866798728,790071601936,148570695264456,147746397079176,5682178737800,1217143165114576,875695433864,4952048977544,5531854882440,37365273263074072,162000455304,20369557128,32147195528]
def data7b45 : Array ℕ := #[574447928968,2615400072,1382072627189896,1427150053754504,788990781576,5222665471624,1214944225707656,5342932981384,94236604616,1180859029739144,616460174984,4711570692304,1186356487177864,4728746367184,19855791752,4634208814728,1207247476541064,22212953736,3951290504,4934862854352,229780407944,5471773574792,772213565576,162268890760,5673637037704,5360056190600,1205048738498184,1,1,5201150826120,5613463488136,111106256]
def data7b46 : Array ℕ := #[1,1,1,1,5085234944200,1496422809519752,151594153002632,1191854414448264,4720137520776,147058128569992,154067851008136,1,1175361354160264,1338090836674184,1,124494313680,4758760769160,161626162452616,5746651481736,5110948087432,4629960017544,4655717243016,1,1211645640525448,4629934851720,1,1,4672922278024,5390154553552,4702930388616,5321403619464,4556958161032]
def data7b47 : Array ℕ := #[891801561288,38385632397477512,1236934223419528,5119571613904,4604146178184,226693400200,580892481744,4595556206216,788252575368,1249028834547848,5295629616776,5287083727048,4642828109448,1191854062126728,169382430344,33256593608,1228138080028296,25226593928,29475391112,1438144817710728,4625616782984,221995779720,1394164704921224,600348022992,838518408,240115173000,149945084799176,27858524360,4698666915976,145684812777096,1314999431546504,149670206892232]
def data7b48 : Array ℕ := #[33239816392,146234033817224,1190754835678856,1198451433887944,942938773640,193675839112,1213844663781000,5330039654024,4844660115080,167537203734664,5282807634056,704300680,4664279910024,5269910111880,1211645556606600,151868561151624,1374373562730120,5029358388872,989513352,149532635814088,5068002645640,4578403632776,5385823929992,5291393373832,1210546363745928,1174261943195272,1202849698465416,27852228232,4582706992776,195018016392,146646686493384,153947391624]
def data7b49 : Array ℕ := #[1173162431567496,427621648,37752306720303240,5347169224328,145821784070344,1186356503955080,152142900086408,874151921288,154343003379912,5514723247752,586254894728,4556939286728,4668564358792,5274198825160,5162487694984,1181958507813064,1,1,1244630586709640,926966606032,1209446818563720,4745886389896,1,1,1208347139196552,1,1,217298159240,1220441565742728,26258359944,1,1]
def data7b50 : Array ℕ := #[4599878469256,4883346278024,1260024286332552,1,5145312057544,1,1,1177560511633032,573907130504,4947798087880,155442038957704,1218242760590984,1304004717926608,33762007176,1177560494855816,2814629512,1212744967608456,5673590937808,4677187847816,4565495666888,4728695998088,1219342070892168,772146456776,4685777782408,181059372680,2877548168,32726014160,4638516364936,1277616036206801,1396364013389448,24144430728,153930277837000]
def data7b51 : Array ℕ := #[147745524930760,154618480264,5068023617672,5037956749512,170009964037768,771609585864,4999335597704,146968069768,5252696688264,20359108808,1195152848635528,598066321032,145684613819080,1194053404149384,1331492491843208,5476068542088,149256658741384,196897064584,650885196560,149394192586960,4659976521352,230183061128,4556949735048,25203525256,37646747705792136,145959221188816,185354339976,149395530832008,143612626568,4724436719752,720002864776,4651447441544]
def data7b52 : Array ℕ := #[1208346753325256,175959099016,1240232993146504,150219426093256,5776716252808,609342445192,174214268552,1267720431556232,25186748040,1213844579862152,4574125409928,1,4617079314568,28978403536,164416374408,5089473250952,4720127072456,197568153224,789261305480,1170963307649224,199715636872,1,4733051820168,4801762870920,1013136480392,1,5626344162952,1209446768232072,236357076616,1,195689105032,651954481288]
def data7b53 : Array ℕ := #[5394464163464,212868974216,1,772752529544,20872910472,4814610024072,4634215143633,1188555544025288,147469931375368,4664286201480,4870427859153,4561253128328,1373275829487240,4681466037896,1,1187456133060744,147607555131016,5235550373512,5291353527944,4741641754760,1197352022918792,4642817661128,150083127723656,5381545707144,1219341819233928,152280878012040,5171092309640,5622063875720,5686507259528,4973507069576,5501846771336,5763831350920]
def data7b54 : Array ℕ := #[5729438058120,159152829875848,4853247985288,148569558870800,145683940628680,1196252242822792,1214944141859024,1196252276414600,4874724886152,1203948673222280,1220441431525000,5484624922248,18639444176,4737340496080,151044529318024,1210546179196552,1342487289317000,152143908816520,1330392695003272,588406572680,1176460882527880,4879024084616,185085904520,148020270454408,151869632800976,6652889581192,5652147558608,1178659905820808,4672899209416,1046554601096,5523262883464,241725785736]
def data7b55 : Array ℕ := #[170187736712,1389766490675408,4758771291784,4715853039240,5536183441608,150357401659592,4552654805128,28424755408,4827494925960,5055170172552,5372974684360,28407978192,148570628155528,1428249313724040,5424495380104,155029657081480,149119981836424,4565501958344,1220441515411080,147609226827400,258637219464,652627662984,4629920171656,2611205768,1229237591656072,1199551046174344,1234735300789896,1200650373219976,241860003464,1197351637047496,1208347004978824,160255624840]
def data7b56 : Array ℕ := #[18891102417,1203949126207112,5372957907144,4999295751816,1274317853607560,23574042824,148021140768392,1198451249338504,28928034440,1199550660303048,145822055656216,4152617160,4707225355912,4952086763656,4857542952584,69158536,5527608149640,571759646920,190991484552,37646747700811400,4677177399496,223874827912,4702928291464,5278500079240,261590009480,788991039624,4608462117000,211124143752,4556935092424,1228138516235912,149944682145928,158108141192]
def data7b57 : Array ℕ := #[4634204653192,5295654787208,4604144081032,4685767334088,1455737406408328,4595554109064,142673102472,252463203976,1188555795678856,203205297800,4591254980232,153813173896,77551240,4698662684296,1319397377398408,4922028284104,27904661712,4617045759624,6030119323272,4647089559760,1216043687036552,5304236295816,159450318472,150218718828168,149807981381256,27856427208,222129997448,228035577480,737855112,151318805337736,874621692040,1242432553310416]
def data7b58 : Array ℕ := #[173408962184,4591263372936,147745323337352,20874970760,650813626577,38596737556273360,4582727964296,5222631917192,146508043503240,212734756488,149670139783304,183206856328,4625627305608,577132283528,151182035380424,4638549956808,4655725627016,1,32149259912,2884102864,151868022179464,4638524790984,149945017690248,152281949661392,5471740020360,1344686245500552,19300046984,147607690406536,5553377953416,5673603483272,1,1217143014119560]
def data7b59 : Array ℕ := #[202399991432,38033779014751880,4728706520712,737786717832,1200650121561736,1203949042321032,147195238270600,179717195400,6704380954248,5755241416328,218371901064,37893038841517704,3951548552,1,20386334344,569079219848,1218242676742352,1206147813955208,737249846920,5746617927304,1250128446834312,1206147797177992,4711547618952,4629926463112,148021342103760,4694340454024,1192953775048328,6571295725768,4668608398984,21457979016,4720154297992,4552621250184]
def data7b60 : Array ℕ := #[4814652004488,208171353736,1190754684683912,1211645825042056,175153792648,205352781448,4634250757768,1216043603117704,1197351888701064,124360095952,580888287440,18773661904,180925154952,1211645439203464,1211645405611656,1189655290534096,1190754718275720,1064942430408,6107439257800,24687630544,5029396174984,9889770776677046408,21340538504,652493445256,1203948689999496,198373459592,1,190857266824,145683739035272,5295631681160,4836118414984,147102287496]
def data7b61 : Array ℕ := #[1176460899305096,1202849581057672,4642844886664,1325996628203720,4827536906376,1199550911956616,4733028751560,4651424372936,1213844462459016,5338602363080,3147032200,5557622621832,5269876557448,5381554133192,5330006099592,576060643464,1554692983182984,254073816712,5411629390024,145684081928840,1213844428867208,1178659922598024,31643883656,1213844848297608,5080887548112,5514689693320,32692459144,4724432488072,4561230059720,155692222088,147882762290824,224143263368]
def data7b62 : Array ℕ := #[4741618686152,21290206856,20392663176,4823227259080,251792115336,185403730814600,151045068281992,5385825994376,1450239697307272,1198451182229704,4797457455313,37928226438768264,5274161075848,5244096304776,216627070600,1,5377269651656,27854292616,209110877832,224814352008,192467879560,37752306720561288,1235834493688017,4617085606088,1,4754520365264,232464762504,5347171288712,191931008648,160389842568,1202849195186376,1410657010239112]
def data7b63 : Array ℕ := #[926966864080,96451459784,21474756232,944684133000,5377252874440,150323512968,1232536780850824,5012165974152,148571167119496,1219342322550408,151319876987088,5072310195848,3548637392,144283715208,153929673857232,1205048637834888,244007487112,1,4853273155720,1210546095347920,37822673322502856,224545916552,4698652235976,30553327240,1,4896256382600,170456172168,24110876296,143344191112,148982945015944,1205048184850056,151869030909576]
def data7b64 : Array ℕ := #[152280339039880,143209973384,146699634312,772146714824,5776682698376,1192953640830600,5596327626376,4677204625032,154067716790472,33803950216,4879053445320,4883363055240,4685794559624,187770259080,1486523195152584,926230501000,1,149807109232840,628671891080,5476034987656,1,771609843912,5102398036176,2877806216,4857595386064,18656221384,259174090376,5420183668360,20916950664,4574091855496,121592016,1220441951618696]
def data7b65 : Array ℕ := #[668532463240,4024686800,148019731482248,26778486408,1229238027863688,1209446650824328,236088641160,152967523064008,5622101661832,20904330888,4750231689352,33271236232,182669985416,4681503824008,183475291784,150357334550664,5149617473160,891466016968,1192953724716680,157437052552,233001633416,1367776023238280,5282771982472,213674280584,156267748513928,4552661096648,4672897112200,22483519112,1236934139532936,1236934122755720,1231436682057936,31610324616]
def data7b66 : Array ℕ := #[5738038515848,19834820232,208842442376,142270449288,149670678747272,176194712492240,249644631688,4926262429320,5235516819080,222935303816,126516230792,603435030737,42431823380736792,5394430609032,4707223258760,4556932995208,4638510110920,4982126364296,146646690420360,1310603129870536,149945556654216,1,4591305316488,1201750102951560,146508043507336,4591280150664,19818043016,5132450219656,1231436463916680,1221541010299088,1293009299621512,198641895048]
def data7b67 : Array ℕ := #[1,1202849446839944,4617054144136,1453538349598344,1209446264953032,39405967376898256,4973509133960,4943459042952,144417932936,39054130098194056,5592032659080,145822050412744,840261944968,1201749649966728,154752697992,232062109320,4853250049672,19855792336,37681936365512328,4724422039752,5763797796488,20568786568,24635201672,225217005192,1,1,5269918537864,1511812230989448,1,1208347038537928,1,651556285192]
def data7b68 : Array ℕ := #[18421302920,151318266365576,5330048080008,19295815304,4947737265800,927302150352,1,1214943990864008,1,1,5793845823112,4823223064776,1400762059900552,1,1,37506010210100872,5523264947848,6201918015112,150768651060872,651554188040,1,27319556232,5338629588616,1200650624878216,1,5493233731208,1205048553948808,1,4737317422728,1,1212744883721864,4595549947528]
def data7b69 : Array ℕ := #[4647133599952,4655681586824,1,3420973264,1212744866944648,1264422953638024,32736499920,152281347769992,585185347208,1412856704583304,151181968271496,5630637065864,5527574595208,149256648255112,5574802491016,1047701739728,3085428944,4694338356872,4702924129928,1386468526179976,4655729788552,4947745658504,1211645841819272,201057814152,4681470269064,5317154752136,166429640328,145822123022536,1188555829237960,4806022224080,183743727240,166711500729112]
def data7b70 : Array ℕ := #[4857545016968,71222920,4552629634696,4617066731728,569617148696,159316100744,5287075338440,153105644115592,148020740212360,3149129864,1319397796791944,1205048201627272,5257014761672,204413257352,4152875208,1267720347633288,1046091130504,994411010256,1213844865074824,5261269878408,149806907639432,149944682403976,4591257044616,4634206717576,4569813698184,150357267441864,1,1539299904280712,235685987976,1,1236934844139144,155030126839432]
def data7b71 : Array ℕ := #[4582706993360,4694376143056,4651422275720,4698679461512,150081591564424,19948066440,5347181811336,1,1216043452122760,1209446516606600,1,4702970234504,1194053269931656,4853258475656,146508037745360,1289711133874376,5665047103112,5755207861896,6687249319560,5411616807112,4608434854024,20352779912,4595596052104,4556930898120,5987169650312,38280072838506632,1197351922260168,5196881025224,4629972605064,5248435275400,184280598152,5274190436552]
def data7b72 : Array ℕ := #[5553344398984,4733026654344,147059336796296,37646747702642312,5497511921288,4745930430672,5265623533192,4664275715720,5231209306248,149532767938760,1608569354897032,5334311590024,1199550945515720,5536198084232,5544788018824,4715867719304,5922694841992,23070721672,821741192,5510405249160,4561227962504,1216043485714568,1201750019065480,160524060296,4604186024072,4741616588936,157168617096,145821916195016,4574125447368,1211645791487624,1216043871553160,5372989326984]
def data7b73 : Array ℕ := #[4574100281544,4720120743560,4638516402376,146782736607944,806238283912,1299607963223688,772616210056,150357873514632,144954803848,4552642222288,4763103970952,5128125892232,151319275095688,925691528840,4750208620744,29502691528,31109109968,1218242525747336,4763078805128,5282763593928,145684345383624,4153928456,1179759451003080,1201749666743944,4565491472584,150631205815944,1213844814743176,6708724156040,5368694359688,1242431915776136,20954662536,1601972687783560]
def data7b74 : Array ℕ := #[146508708834064,3146237576,18236753544,164147938952,38280073916705560,233404286600,4642811332232,1,21323761288,753899133128,771744061640,23563557064,159152825685640,576056449160,147745457563272,1220442052281992,1064942688456,6116018669192,31092332752,892942411984,237967689352,4921967462024,5059406415496,4565485176456,4591265470600,1304004734703824,155304534988424,5557624686216,33759910024,1184157665286280,2474894984,1206148099131016]
def data7b75 : Array ℕ := #[1,19511859409,5862565299848,1,4724449265288,24664557192,4672892880520,4586987280008,5549032687240,23557260936,31660660872,616997054088,1256725214615176,5102356088456,891398908104,1240232758302856,32147200208,24148662408,4681510115528,1340288182212808,4582692312712,5566216755336,4556928763528,1,4986396169864,258771437192,1,1,4866137086088,146296981128,1208346853988488,148157134530184]
def data7b76 : Array ℕ := #[652357125768,168174470792,1,1,1,617594742920,161597802120,92290448592,1684435321706696,1,175690663560,1325994648492168,1,5115245189256,1,5068046648968,1,5334328367313,5750896150152,1,1,179046106760,4883329500808,210855708296,169516648072,5179705350344,4801741899400,171395696264,4715844650632,1251228780550344,150457730696,198910330504]
def data7b77 : Array ℕ := #[4677171070600,9781684110725474504,1188555644688520,3548895440,150860383880,1,4754497291912,2812532360,1217142930232968,4715827873416,151044931962504,4758815332560,145683873261192,151182507235464,1191854263453320,5596294071944,236759729800,1217142913455752,1,582501259464,1,1210545944352904,148845573171400,4685761005192,1,583574210184,4629915977352,5789550855816,5604867262088,579276359304,1,1]
def data7b78 : Array ℕ := #[1063406267144,29485876872,240920479368,33237681800,4020492496,18758944392,151593284781704,892472650504,5209774315720,20394760328,4625671346384,4668623079048,4707219097224,1,81745544,151456913287368,5420185732744,1,5364407781000,148571030800008,1301805694671048,26780550792,1196252511291016,244141704840,5634971883720,926700258952,1186356705281672,1345786260407944,1,1202849480399048,1232535975544456,223740610184]
def data7b79 : Array ℕ := #[4969228846728,1194053068605064,146646686226056,9889770501792847496,4690089526920,189112436360,20417824392,145959355148488,4982097004168,4844714678480,4690064361096,5424505898632,213808498312,5201144534664,151731791194312,1,31612389000,1,1,4591271762056,4926264493704,234343810696,891331790472,5411644032648,146508039313032,1408458658072200,3015952008,5106686711432,572839417480,1,1,4629949536456]
def data7b80 : Array ℕ := #[4681478653576,1,3821258376,1,5377284294280,573376288392,165758551688,4960649435345,23070725768,5591999104648,4982105396872,219177207432,5162542258384,4617024784008,39018954316039816,145822050670792,1,24115107464,4810298312328,1216043888330376,5441708803720,38104147226253512,4767375869576,1227038987830920,1197351737710728,215821764232,5875506829520,1,163208414856,4574085601480,1196252125419720,977700898440]
def data7b81 : Array ℕ := #[4707265201800,1199550760966280,4651418044040,37681936365770376,221190473352,1294109448783496,1,149670542427784,92089120392,771542468232,170993043080,4763064125064,4733022422664,150082995607688,5454543406728,4582665045640,4664273618568,643704276616,1221540842526928,4672882432200,4617033176712,4608485148296,4694334195336,4947739330184,1306203254642888,5196868442312,233135851144,1046489585288,250718373512,5244113082568,4879068087944,5338596034184]
def data7b82 : Array ℕ := #[37506010210358920,4561223730824,1208346786879688,6438147545296,126574950536,3884181712,155443045591248,5317121197704,4797463709320,4728750561488,4741612357256,651484977352,5128151062664,1284213105973448,250584155784,177301276296,1168764301170888,4668600010376,4595552011912,1298506656470664,150220706404488,1397466091931272,1191854129235592,25203529936,1191854213121672,4655696234120,179582977672,22363948680,1220442119390856,262126880392,196628629128,4681491241168]
def data7b83 : Array ℕ := #[5037931579016,1219342473545352,4608478894216,1708625080796808,1186356571063944,596993370824,4668583233160,5574804555400,5089527814352,5927040108168,4612792735880,27854330056,158190180226696,5261271942792,202534209160,4750206523528,4810344416904,1209446550165704,4861854701192,5613507495560,149532700829832,4702926194312,5630639130248,5531857016968,5768111675600,6481101412552,1333691229886600,164684809864,1194053437703816,145821849086088,618133706888,166563858056]
def data7b84 : Array ℕ := #[4586960012936,20931630728,1188555577579720,4698645907080,4565489375432,1390865800939144,1219342171555464,788319692936,1212745168897672,23561459912,4694380299912,926230506184,788393084552,4793118447825,1652549769713872,172335220360,151044059814088,150357267699912,149945420334728,148570158651592,4621319751304,20390566024,4823218870472,210453055112,5665013548680,161763767338632,1211645674079880,18152904912,1288611471214216,19312592520,4720158529672,4952032233096]
def data7b85 : Array ℕ := #[1196252377073288,38209703563740808,1186356654950024,1047697545424,5248401720968,788454435464,4999327205000,4552608667272,1404059957287120,259442525832,4604141983880,596455708880,1185256975582856,589476120200,1266621272213128,1194053085382280,1494219877210248,1453538097972872,1216043837998728,651558115464,29500594312,5536164529800,38280072838764680,4574091892936,4556918315208,1280915879712977,6051585808592,5445955536520,4642849118344,857511024264,1213844697335432,1197351670601928]
def data7b86 : Array ℕ := #[5372955772552,1190754567280840,874219038856,147609233648336,235820205704,251926333064,5128127956616,955958920,167673642337928,1207247241660040,1332591550482056,152143040595592,145685087508104,4763070416520,33271273672,235551770248,33246107848,754632328,1047561234640,4745907357320,195554887304,1219342305773192,1214943906977416,1012129846920,154343131310280,4651407595720,1283113913075336,1214943890200200,28982597840,1199550693857480,1211645288208584,157640997197448]
def data7b87 : Array ℕ := #[1202849295849608,180522501768,20908562056,261321574024,753894938824,4690049681032,1364477370877576,1219342339327624,149807041865352,171127260808,577667057288,1081654897416,149669670279368,155441434969736,142941537928,4578432997512,148844436777744,6197585335944,1330394976704136,20250052232,5368660805256,4733011974344,37681933687445704,168224465610952,259308308104,2546189960,248436672136,20891784840,5226945791624,178777671304,1411756370871944,4861881964744]
def data7b88 : Array ℕ := #[5059408479880,149944548186312,1213844311464136,4724415710856,1168764317948104,4565487240840,20357011080,250986808968,1328193487197832,160926713480,2475153032,4921969526408,1400761338517712,4883367286920,248839325320,4741601908936,1208347239827080,150357737195144,20283606664,227632924296,4561213282504,149532633721032,4677208856712,4823216735880,148294609389192,145821049285320,4617077217488,4672909657736,4982122174600,23559325320,4659978655880,148845506062472]
def data7b89 : Array ℕ := #[5068013094536,163611068040,590017185416,242665309832,31627106440,145821781977288,1289711033211080,4685798791304,581964654728,5196895667848,4556945540744,651283383944,151456846178440,5102358152840,152006669101256,197299717768,5549034751624,168577123976,5274205079176,1328193940182664,1330394389502152,180119848584,1289710580226248,4720124974728,1200650473883272,1253427518555784,4638505916616,204950128264,147058197780104,154484262536,4629913880200,26241615496]
def data7b90 : Array ℕ := #[145959288039560,5647867233928,944079366344,205621216904,5128136382600,5750898214536,4586960017032,610951490320,580353509000,151731724085384,4582665049736,1203948891326088,1190754818934408,151043858220680,5244140308104,25193039496,4647148280016,33799755912,207902918280,5282795013768,4655700461192,4599907833992,1180859080033928,4638499620488,1577782760921224,238638777992,214882240136,995484756176,5738061547144,1180859113625736,4642815563400,154068857641096]
def data7b91 : Array ℕ := #[1443642359072392,223472174728,149533239793800,5604869326472,1254526308800136,1209446365616264,153105644120776,1211645539862152,1582180706769096,256892389000,583570540168,1572285689284232,145683812439688,944689633416,5789552920200,4874727020680,203607950984,145822388050056,148569957058184,29471234184,4647125211344,20216502408,5252679943816,1185256992360072,5248443701384,18775721608,1045950613128,4707221161608,188441347720,1213844563117704,4758792259208,145822121973960]
def data7b92 : Array ℕ := #[1218242441860744,4552652708048,5411610478216,1586579072047312,5686521939592,1218242425083528,172737873544,5707996776072,170835269114056,1361179641300616,583571592840,2543053448,1220442085836424,151182370915976,1207247442986632,4690055972488,994947885264,1454637307614856,1217143215408776,1312800659953800,153656408397960,4977831364232,1231437084673672,29496362632,610418280072,573372094088,3282290312,4625648273032,1201749935179400,1207247325546120,1219342221887112,1200650641655432]
def data7b93 : Array ℕ := #[572835223176,4982099068552,152555208300744,167811075266184,1184157564622472,1184157581399688,28439435472,5720835540616,4814593279624,4681449293448,238236124808,23037171336,5179701156040,1206148082386568,571759913736,28414269648,585722218120,1202849228740808,1200650608101000,5141033867464,4690100012680,38104147222059208,1240232674416264,1340289776048264,5441675249288,5171075565192,155716453385864,9781684110723377360,1011660085384,1589877288163528,1219342389659272,5377250739848]
def data7b94 : Array ℕ := #[187367605896,4844691605128,156266538452616,27317459080,5424478635656,5729421313672,4685765236360,179851413128,637191816,228572448392,5536172955848,244544358024,5381528962696,5484608177800,586261977296,149669468685960,1343587455256200,150356865046728,4827478181512,5634967689416,6158920107656,213942716040,181730461320,1203948757108360,4608451593864,5454545471112,4586962077320,4651434821256,4823206287560,149944346592904,21088917640,165750564448456]
def data7b95 : Array ℕ := #[4582667110024,5604877752456,1266621188364496,1178659989706888,1207247191328392,1176460966413960,161901604755080,5613473941128,5742356514440,19279038088,4797430154888,4720164821192,4733039199880,584648476296,4694336259720,90000357000,209781966472,162038464633032,1245730383513224,33231427784,19360864392,4767348606600,191394137736,147504940680,180319093516488,4879034533512,2609112712,4578409928904,4741629134472,1206147998467720,805505844872,4810300376712]
def data7b96 : Array ℕ := #[4728727488136,1339189006091912,1700928247781576,1203948840994440,4664315561608,608803481809,1210545860466312,9646575022390635288,652625569928,1210545843689096,1312800760579720,586799634568,1177560545150600,4612769667272,1216043720590984,148846045026440,1178660073592968,247631365768,856972052104,4677175301768,21558642312,5037933643400,4982107494536,719533098632,1374373780833928,1275417365235336,151128819336,5334334621320,5583428081864,39405973819349200,1196252410632392,4569796920968]
def data7b97 : Array ℕ := #[258503001736,4642855409864,145683537717457,220250949256,18001909896,1046959343240,1209446298507464,6682906117768,1187455998843080,229511972488,3884439760,151457385142408,255952864904,148158378404040,1220442136168072,151868162688648,21407684744,157705488008,5304219551368,219848296072,37998598941825224,738256479880,4599884765384,771676694152,145089021576,4591261276296,788319950984,1216043334719688,5192569276040,4870444598920,1219342490322568,145959827003528]
def data7b98 : Array ℕ := #[4698683693192,1280914889819784,39089312323066064,4711576983688,1236934407964296,151732263049352,38209703559546504,4939182987464,145958958777992,5222615172744,4565531318472,4952034297480,257026606728,150083134806224,1220441616074376,1195152815081096,222264215176,4647108434128,151181498767560,173543179912,651553921160,1603071746463952,5471723275912,25218205320,4793137322184,146507976399056,25178359432,3684423304,5673586738824,5527599798480,4964933879432,4681457686152]
def data7b99 : Array ℕ := #[33237719240,4883373578440,229109319304,4750191843528,351827592,1421651975521928,4660001687176,1275417264609416,5287089981064,29485914312,152605214344,4655700465288,209379313288,4677215148232,942942972688,617997387400,687523464,4750202291848,146162763400,1202849681688200,4720133359240,5746601182856,239175648904,1455740224980616,1321597994490065,5742310414544,1194053102164168,6073081616520,145685083313800,147057658807944,174885357192,212063667848]
def data7b100 : Array ℕ := #[4724453496968,6347909191304,43241066088089224,587332830856,146431198856,200655160968,21239912648,1205048402953864,1323795440687304,4638503819464,152006601992328,5287056426632,148159122106504,192199444104,37681933683251400,211929450120,227364488840,4159695640,580886194384,4698650138248,4801758676616,891331799240,4685805082824,5295633815688,944012257416,125786320,4870478153352,5209765927112,5510428280456,4861844215432,1195152563422856,5141061093000]
def data7b101 : Array ℕ := #[81351702737,6541172197000,152280479549064,4561240508040,771144280840,4964967433864,5269859813000,5433104226504,147745392547464,20377983184,1362278918047368,892875299016,28959524488,5677932005000,5329989355144,150356663453320,857980782216,4222085896,1220442018727560,4681501726928,1212745152153224,4582709089928,1555793216194184,184817469064,1354582152136328,4608493574280,149394926852232,5514672948872,219445642888,4642823947912,771142183688,720541828744]
def data7b102 : Array ℕ := #[1214944192153224,4836118452433,155289568904,42361453560720072,1247929121592968,4672876103304,147746805246728,149532633979080,152555185232008,5196862113416,4823233513096,38315250768144593,5244106753672,925828115144,1444742122358408,173171731323080,4612767570056,22649161352,4617037371016,1216043586373256,4720145946832,158779229832,240383608456,4578376373896,4629955823240,5647833679496,157641466955400,1301805711448264,145821782235336,149806578394760,1211645573421256,1228138012956296]
def data7b103 : Array ℕ := #[4587004057224,5274171524744,4556911986312,158878952310408,5677898450568,174751139464,164514085722248,199044548232,1012599604872,1212745068234376,19662816904,1039845000,25184650888,1201749868070536,1190754852493512,1420552816253136,944685439112,4677183686280,4956362856584,3486247688,1187456015620296,5282761459336,1209446751454856,1320496905803400,158913447560,4801725122184,4642836535504,17850877576,24094131848,4574081407176,4690093758600,5738027992712]
def data7b104 : Array ℕ := #[18222073480,1407361243596424,30536582792,37681933150574800,590554056328,4831836067976,193810056840,1213844596676808,182401549960,4638501684872,5257025209992,1205048268736136,4827503351944,4870486579336,166832293512,145683808245384,3955484808,5476018243208,165199741175432,1081658824840,4724419942024,5514719053448,148021141297288,19849500296,152873649800,18742167176,39018954852910728,4574075111048,5252682008200,1196252226082952,172066784904,255013340808]
def data7b105 : Array ℕ := #[166161204872,4685773620872,4763059930760,27873204424,5707963221640,24102524552,151318406874760,1207247694644872,32740694224,147058667538056,5776665953928,170858825352,1175361370937480,1206148266903176,1207247627568776,40109661260867793,151181297174152,5523267082376,1221541010261640,4552612861576,6154639820424,651417609864,4608470505608,20048725640,1206147847472776,4887658022536,1322696231011976,181327808136,1064949508888,39054130105538184,4750219069064,4552656901768]
def data7b106 : Array ℕ := #[1012060645512,1205048352622216,1206147881064584,754027321544,147746464196816,256221300360,5394413864584,1262222873417864,233806939784,149533103474312,4608453728392,753892837000,1429348590508232,4698689984712,28405881040,4659974424200,29513139848,5235500074632,37787490024937608,148019871991432,4677196273872,4578407831688,19316824200,147608831257224,146833852040,145822251730568,4909099341448,857511029448,4814595344008,4664271521416,4767392646792,4711553915080]
def data7b107 : Array ℕ := #[1242431949330568,5763781052040,4681451357832,1189655256979664,5171077629576,151043992446600,4969216263816,1207247241697480,4685786208464,1218242727036552,5579133114568,164013721224,5493223245448,208976660104,6150370056400,5299964434632,4651401266824,4694376105608,1201749733852808,4737346787464,4664319723144,1227038450997448,187099170440,4591259179144,5205485602440,181462025864,5424480700040,5742322960008,177032840840,4655706752648,209647748744,4599882668168]
def data7b108 : Array ℕ := #[578204719304,5879757756040,4827480245896,9664590520424327816,148570091284104,4733005645448,173274744456,150220099279048,1192953825379976,152007140956296,259845179016,1,230854149768,5729423378056,575521942280,5381531027080,5484610242184,1,1,944551221384,173006309000,167906035336,146646689376976,1,805501650568,148158517602504,5153901991560,147608622590152,5317133813384,1201749817738888,1,1]
def data7b109 : Array ℕ := #[1335890152474248,4741595580040,148847117960,600817518216,1,1,19780257416,4565487278280,1331494219896456,1,4561206953608,2609370760,1,5527557850760,652625827976,32182851792,18313505437320,1,4634231883400,5334301066888,167771817608,247094494856,145684879894736,4655717238408,29519468680,145491674760,200386725512,154215827080,23559362760,1324897083021448,1217143198664328,1]
def data7b110 : Array ℕ := #[1465632423855752,633707157128,32166074576,1189655005321424,218506118792,1190754667944072,191125702280,18052236936,1,5497518212744,244678575752,1,4690045486728,192602097288,1,1,1,4724459788488,925832038024,737182738056,4861873576136,5510394726024,37998598937630920,5274179950792,147639158408,4900536632968,5269884983432,4698658522760,720541832840,5716542703240,5798176409224,5179715798664]
def data7b111 : Array ℕ := #[1196252158974152,4887611922640,1211645388871816,1198451551291016,145821048236744,5153922963592,1341387928684168,234612246152,245886535304,149669602911880,1,145958954583688,19283269256,161732019848,1210546145642120,1170963324426440,874151929992,153929606481544,149944480818824,1217143114745480,148845908706952,5896937625224,158376576648,4612763338376,1298507008792200,147744853575304,1219342288995976,1367776056755848,1236934206642312,38526372574386384,1213844412127368,5222617237128]
def data7b112 : Array ℕ := #[146507972204752,1342487943628424,5553327654536,224948569736,1236934592480904,189246654088,4797434386056,1175361387714696,204815910536,616923645576,31123790032,581966218888,5471725340296,1350184525022856,149532231325896,5673588803208,4947793893584,150632884328072,219982513800,20344428168,28407978184,4595568825992,20803700360,235014899336,5634982332040,5351489324680,167811612137672,39159685905111240,145821379582152,151457248822920,216492852872,21944518280]
def data7b113 : Array ℕ := #[5304221615752,22263285384,4720103999112,145959690684040,124301375696,2411972232,146509110962376,4629911783048,5746603247240,251657897608,39335603466393808,166299783649480,191528355464,145684009839304,24146565328,5755191117448,1219341836011144,1360079626356360,790065310344,151732126729864,1227038652324040,256623953544,4698671110352,4672913889416,875695429768,597535480008,1,33785075848,1,6292064093832,194883798664,4629959984776]
def data7b114 : Array ℕ := #[4574079310024,4720112391816,1,234478028424,22145844872,20065502856,4556949772424,149806976849544,580886452432,4642794587784,1216043619932360,4638545762504,578746574984,891801557192,27904661704,5905565271688,6390902905040,4763057833608,150632080328328,5235552508112,5785306187400,5583442724488,4771660388560,4724428326536,1251227690031312,5141027538568,146565416584,5269861877384,4690100050120,576054356104,169113994888,1212745336669832]
def data7b115 : Array ℕ := #[1311701181879944,4625627268744,1206148283680392,145683269273224,1194053286708872,147196305729736,1179759451003016,1320499187504776,4681461880456,38420803891746440,4801762908296,168711341704,570153494664,5514675013256,17918023304,4715859330696,4715834164872,102712968,1212744917239432,259979396744,4642802980488,9727641327526472456,1242431563454088,5222625663112,5329991419528,222532650632,578208651400,1290811870234248,1430448538343632,4939197630088,4737323718856,4754526656648]
def data7b116 : Array ℕ := #[4823199958664,154886915720,1212744950831240,17901246088,27336333448,5463143794312,1,168040253064,4578403600008,753960212680,1190754600835272,1,1,1,1,1,1,1,1,31614523528,4793168742024,1,147745862305416,4883312756360,1,4694397077128,5660752135816,1,21946648200,1,1,156094875272]
def data7b117 : Array ℕ := #[19729925768,157571270280,1,1322696499447432,150220099803336,19830589064,1211645321763016,18238850696,150631208179336,33227233480,1,4711551817864,150494708750536,4599878436488,1322696080017032,144015279752,5596277327496,569082637000,19495082193,24096196232,37681933146380496,19815945864,227901359752,1384269150602888,149120051566728,4724440914128,5256991655560,1170963341203656,1200650591323784,1200650138338952,246289188488,4677162718856]
def data7b118 : Array ℕ := #[149920859784,5299962337416,1279815126533768,145958959835272,5476020307592,1219342523877000,4018399440,150356797679240,241457350280,5776668018312,1206148233348744,4226013320,171261478536,1081654630536,175422228104,169735625102984,569616090760,1219341852788360,4685752653448,1180858962630856,151456376674504,4672880334472,574446622920,148845036558536,37787490020743304,4574077175432,1219342557431432,771146111112,230317278856,1265521945134728,4556916217480,4887624468104]
def data7b119 : Array ℕ := #[150082732415112,4750185514632,19193092305,254610687624,146646684133000,1656947648452744,4612752890056,4922024089808,4853294127240,5914104907400,149808048498896,1214944175408776,149532029732488,1011592976520,2481973968,33220937352,151731254581448,170053518984,148982408144520,29479585416,1219342205109896,600217732744,249913067144,154343466845832,603637384,145684278003336,5394415928968,147608555481224,5630641264776,1198451467442384,146508037219976,226827617928]
def data7b120 : Array ℕ := #[4685744260744,20388468944,145821177988744,4582723769992,186964952712,4733043431560,32717620872,19377641681,5222627759752,1572285269891208,152202561160,4690043389576,5591982360200,5441687864968,1408458406413960,145958818535624,5613484459656,255684429448,5261274077320,38455997925672584,4561244739720,225753876104,5763783116424,21105657480,4664286168712,1213844345018568,5205452048008,1194053236377224,5158236804744,18622629512,185220122248,22045181576]
def data7b121 : Array ℕ := #[1181958642030728,1423853632800392,1245730417067656,2344863368,5433118869128,1194053152491144,111559081224,242933745288,4668589524616,236222858888,5325730039432,5235502139016,4720156432592,155155351176,152470996616,25174165128,4595577177736,1398562701100680,4741633366152,4604167149704,1172062869608648,1185257193686664,4668614690440,1220441481856648,4707237975688,4651439052936,23024588424,5390169196168,145685155670728,190454613640,38350448025921160,4660018464392]
def data7b122 : Array ℕ := #[1216043435382920,1179759534889096,33776687304,5338579289736,891935779016,221861561992,151181431400072,24670853320,38455996315064520,1382069540182152,4578393151688,5317104453256,599743776392,4591301122184,4552658998920,4891902690952,1422751470409352,4784551581896,4702951360136,1464533365212808,1047695452368,4642847021264,572838374096,4655679489672,578743691464,1387569380017800,1200650507437704,6107435063504,1214944091489928,5527559915144,153655198336648,1378771424691848]
def data7b123 : Array ℕ := #[1371077510912200,5209780569736,584111605384,185488557704,5119586256520,633702962824,1,1177560427747528,1429348573731024,581427250824,4952090957448,4715819484808,37787488410130056,1217143383180936,152007004636808,1393064757123280,1,1217142963750536,1,1046159026896,1,1217142997342344,1211645774710408,1264422131554504,1,4599867988168,1246829626705544,5179682244232,1671241685452424,150769718520008,207634482824,5278500046472]
def data7b124 : Array ℕ := #[165221680776,146509043853448,26812040840,4651405497992,1616265969845896,591627798152,5802444150408,944414901896,1179759400671368,4672920180936,4754503588040,154067045435016,4582700701320,4586995668616,721078703752,28395395280,164513077254344,1212745353447048,4960680892625,146028545672,169598855145672,149806437877384,19142723208,4733009876616,5145333029064,5248384976520,5978546161288,5664996804232,570152961672,1236934558926472,5579147757192,163879503496]
def data7b125 : Array ℕ := #[599682958984,22517073544,4698637555336,162403108488,148294749898376,4638501722312,1387567232538248,5634948777608,142404667016,4677206759632,4561211184776,1208347340490376,4612780115592,27367790728,149119983671496,147196238620808,176495969928,151456175081096,5351480936072,3150440656,1191854313784968,5639277299336,617529993928,37541195124566728,177435494024,5141065324680,1207247543649928,4629951628936,4685796694224,4582683924104,5553329718920,5969956226696]
def data7b126 : Array ℕ := #[4745936722056,771611678344,1410657379337864,5372939028104,146920421714568,4973557401224,145958616942216,20923242120,1360079475361416,150055077512,165087463048,4990722595025,1218242626373256,149249771144,150905926178952,4763053672072,149119985768648,5226935305864,160940001838728,151731052988040,4720106063496,31090235600,179314542216,874621687944,2414069384,4926295983752,3487815880,215419111048,4737321621640,1349084711442568,4909088855688,1213844797965960]
def data7b127 : Array ℕ := #[4629926430344,148844834965128,1200650155116168,5046523577992,148158514981064,203473733256,4913413183697,199984072328,1223740184512136,599139805393,4556956063944,5231211398792,33225136328,5660718581384,5540493051528,5123877066376,586860168,581962024584,147609094445192,5583409170056,5785272632968,4990705817809,1606369996134600,20898076296,944757795592,178375018120,5368644060808,177703929480,5647844198024,1212745303115400,1240232942847624,576054614152]
def data7b128 : Array ℕ := #[4642796652168,4587018737288,154342594697416,223203739272,1279815562741384,1216043368274120,5600622593672,192333661832,4617066731720,4724398966408,4715825776264,164819027592,650887026824,4952051111560,1218242710292104,1185257059468936,1186356755613320,4574121253064,4672888718984,5536147785352,147196439947473,5604871461000,4595583501960,145821050066568,1210546128897672,1227038434220240,1219342590985864,4604175538376,4861888218760,4793135187592,1280915057591944,1046091122312]
def data7b129 : Array ℕ := #[1372174338180744,4939164075656,4668574844552,4724407359112,4556924601992,148569560701064,153517893609096,4763099776648,145822124857480,149670075034392,1207247711422088,995954518224,617057871496,33757812872,5007929727112,170284913519376,4767407326856,753892845768,4741599811208,149807446607496,28439398024,5652162201224,926234695880,4578420377224,1357882784171656,4552656902352,1293009299658888,5755193181832,145357457032,5252738668168,4634204620424,155826439816]
def data7b130 : Array ℕ := #[4767384258184,31643879048,772683327696,152006132488392,943542753480,148571301336712,4767367480968,4651445344456,1207247677867656,18205296264,601290168520,4883314820744,4647139891408,231256802952,1449139900471432,1210546044978824,179448759944,1302905105630856,4733049723080,4758821623944,1346887214876296,4647114725584,1206148115941000,188978218632,220385166984,4750223300744,1427149516920456,147907593864,231793673864,5596279391880,891935779528,4586978891400]
def data7b131 : Array ℕ := #[1208347155941000,2883839624,5067996350088,586794653896,4707246327432,226290747016,210989926024,1294109213902472,29517371528,4685746325128,38350448029853832,1185257143355016,4617081411792,602902087304,1312800693508232,142538884744,215955981960,4561251031240,4221819016,4599895213704,148176029320,19444713096,5209747015304,4625677637768,226559182472,4797423900881,892942411976,771141916808,25172067976,146509582817416,219042989704,33223001736]
def data7b132 : Array ℕ := #[167537673496784,4556937189584,220787820168,(37631*2^48+149531534547080),5411593733768,5072297612936,4741639657672,162537326216,166698075784,4690039228040,1195152915744392,214748022408,251121026696,1206147730069704,5433085314696,4698681596112,258368784008,1275417298163848,1266621658089096,651352594056,38526365058193608,1341388213896840,146646684391048,1214944359925384,150631210010248,243067963016,1306203858622664,27889981640,1217143399958152,253134292616,163074197128,1214943940494984]
def data7b133 : Array ℕ := #[4672901306576,4711537137864,874755909768,159181883016,572833130120,24668756104,573370001032,4591257081992,5377233995400,617533916808,1214943974086792,4018657488,151594352240840,254744905352,22517077640,5076605126280,1423851401430664,146508037478024,1187456216946888,172201002632,20883396232,1413955796780680,38104147219966152,4896197662929,4745913653448,1389766322903176,1174261892863624,616997045896,5441658504840,147196777584776,5591984424584,5256995886728]
def data7b134 : Array ℕ := #[151043927430792,1198451316447368,4694361425544,18203199112,4655723529864,592701539976,4668581136008,1229237440661128,1271018882516616,4651413882504,4711547586184,202668426888,228975101576,28393298128,5248410146952,4784530609800,575523772552,150218741892744,1216043821221512,1197352039663240,1,1,583637649032,1265521492149896,150769651411080,5252698822280,5012197431496,4733018261128,4728756852872,5119552702088,1199551062918792,5390135641736]
def data7b135 : Array ℕ := #[4629972600456,4690085332616,210721490568,4879017789064,4720116586120,4754501490824,4660033144456,193138968200,5613457196680,4874739603080,40355957236287112,152417777731208,4608434849416,622228915848,5338581354120,4952036432008,237430818440,4561219569288,1295209832863953,4741608195720,4750189745800,33231427720,2549082896,4797413410440,1207247761753736,217029723784,4634248660616,19805460104,4561227957896,5317106517640,149532163958408,3687040648]
def data7b136 : Array ℕ := #[4702924097160,153380924418257,1217143349626504,210318837384,19262293640,221593126536,4625669211784,5080908519632,1450239898601096,5772421285512,4737317389960,4595549914760,5321449719432,145821312214664,1236934441518728,4724451399888,4604139886728,1229237608470736,1206147981723272,152005930894984,5411639838344,1295208121587336,160658278024,1047695710416,148570026268296,37893038845450440,771072706184,260516267656,593775281800,208439789192,943341160072,5192575567496]
def data7b137 : Array ℕ := #[211795232392,6094493533832,27852232904,5278466492040,1228138398832849,4651426470096,40813342263601288,4642807174792,4707252651656,29483816584,5153945994888,169598788036744,4569813665416,652424243408,1,1271019922704008,1,156266607662728,255818647176,3420706952,4655681554056,4681505921232,1,4870427854472,1187456082729160,4733030848720,1046091126408,1,1,1308402848286344,196494411400,1218242894808712]
def data7b138 : Array ℕ := #[1,1,5579114202760,150726166152,1,149669537896072,253939598984,194078492296,4664321853064,4647100045520,1218242475378312,595918571144,24639395976,5248387040904,149944415803016,4612746561160,1236934055647432,225082787464,5128172034184,4741620783312,4561232156880,41798519178652440,20889687688,5664998868616,5639243744904,651551828104,5003599108232,23070688904,4964917134984,736780084872,5587737691784,1187456166615240]
def data7b139 : Array ℕ := #[4677166913160,151044999080144,214076933768,146508775942352,575519578248,201863120520,4758798555336,257563477640,150493704214736,1184157648509064,1184157614917256,5334313682568,1203948941657736,4617058338440,4574077212872,4660010075784,1218242508970120,196091758216,4685756847752,1208347072092368,1212745185707656,1339188620248712,650882832520,145685081220744,1361179272201864,1181958558144136,3483621576,1181958541366920,33808107144,978239866504,4625654569160,148571097917648]
def data7b140 : Array ℕ := #[1240232707933832,245081228936,4763055736456,164282156680,772081436296,1209446852118152,194346927752,33801853064,790070810760,5536149849736,5540459497096,789460543688,236893947528,652632648464,37928230733736136,4659993298568,1,5935579743880,5287039682184,4711564363400,1,37681933681158344,5368646125192,1201749750666888,1,1189655357642960,19629299912,234209592968,241994221192,1,1,1]
def data7b141 : Array ℕ := #[1,5372941092488,1,1,1,5299974882952,1,187904476808,5781011220104,1,1,5600589039240,4861854664328,1180859063294088,1,1,892472649928,1533802480359624,152739432072,148844969191048,1,152144108054728,154342265181832,4724401030792,4964963239560,4750229592264,29523663048,145821045872264,247228712584,1212744799836360,1,164788292535944]
def data7b142 : Array ℕ := #[874755910280,31612426376,151456309307016,209245095560,1210546313414280,148569556506760,1,922404488,4866170640520,1214944376702600,259710961288,5196845368968,1210545893983880,37681933147695312,994880776400,149256637769928,1384268999640712,1210545927575688,1236934307301000,5677881706120,650813621896,5652128646792,24664524424,1173162330904200,150770190375048,5647816935048,4578386822792,616997049992,4737306941640,1202849597802120,191796790920,1379870516926673]
def data7b143 : Array ℕ := #[601827039432,4672867751560,4552633829000,4728733784264,926230501576,5183970952840,162134673032,5287085786760,188844000904,28405843592,38526358078871760,581962557064,147058195945096,5441683675272,19314727120,162671543944,145760110216,4556903634568,944683346056,4801708377736,148158518904456,1174261842531976,170724607624,148444464776,1347985216554632,4647106336976,5282744714888,5682182968968,5067998414472,5587691591888,214345369224,38315258825665304]
def data7b144 : Array ℕ := #[228169795208,1197351955814608,39933744234354312,151043388458632,20916951240,4599861659272,1346885587486344,5231240763592,111609411784,1321598715910344,5738011248264,4982132660432,151594285131912,5274154780296,4608460019848,5244090009224,147746202048712,171664131720,4754497259144,150905915692680,145683806152328,1384268613769416,5729425512584,4745911556232,4775946966664,4982143146120,211392579208,18725422728,151731187213960,1220441582519944,150356732663432,5166803671240]
def data7b145 : Array ℕ := #[250449938056,260918920840,38561557479675528,246826059400,4827482380424,4556895241864,5707946477192,229377754760,3683904136,4556941346440,148569487296136,149670609545424,149945487452368,156403776613136,170321954440,1214944326370952,875762542728,5196891473544,4608485185672,1209446667568776,771611683528,5411595798152,4707219064456,246557623944,37646747701336264,237699253896,171798349448,4750198130312,1175361454823560,4814597478536,4690041292424,19803362952]
def data7b146 : Array ℕ := #[1212745051489928,1199550979070160,5626348390024,29492201096,4698641749640,145958751168136,4625637754504,195823322760,5454579062992,5385886849160,2277754504,4801754482312,149670078961872,1207247409432200,4604190181000,5716586710664,4831823447688,5342924555912,219311425160,609879316104,38209703564011728,572833388168,1227038903982289,5003590719688,2231355016,242128438920,5068006840456,150631212107400,5377236059784,4715815290504,4664296687240,23022491272]
def data7b147 : Array ℕ := #[147608958125704,1,1081657781008,1,4964969568464,146509446497928,5488953443976,1,38104147220224200,161866237576,1177560528410760,260113614472,1,1,186830734984,5360081393800,1,1180858996185288,4702968137352,18672998600,1,5441660569224,1,1430448085358800,582563907208,1280916164925064,19109201544,4595593954952,4604183926920,5742306215560,149668998923912,176093316744]
def data7b148 : Array ℕ := #[1220441330861704,1217143232218760,651822352008,4565512444104,18186454664,582496798344,167234946696,1219342054114952,4732988901000,573370259080,217969247880,4651392915080,24150759632,4608436913800,5493202273928,1218242911585928,149943876830856,147744994084488,1206148015282376,1223740184549576,1205048453285512,28965820616,1409557699975376,1596474760545928,186562299528,5613459261064,19595745480,1384268865422984,38385632400631944,4797415474824,4694334162568,5222619371656]
def data7b149 : Array ℕ := #[147608085977288,4741578835592,151181366384264,5463137502856,24654076104,4879019853448,4732997293704,1399661826852488,5153912440456,5029375198856,38350448031417992,27315361928,151044397188744,4561190209160,788324150032,5321416165000,4827480283345,29504788688,1327094445328008,155718131112072,1012129852040,144686368392,1533802295810184,5334284322440,805634303624,9889772563383436936,153105644116168,150357804312784,1254526308763272,21155989128,4737334167176,18941433992]
def data7b150 : Array ℕ := #[4741587228296,4758796458120,176898623112,4561198601864,4724411553416,147196641265288,1217142846347464,4750210717904,31123752584,180790937224,230719932040,1254526744970888,38385632401942664,583039960712,650685695624,148570496026248,1321597004596872,789393434760,5334292715144,1407361159710344,5772387731080,1202849513953488,5510377981576,37998598935537864,3416512648,1218242861254280,5033661744776,4754486810824,4612784347272,184549033608,4556947675344,4625652471944]
def data7b151 : Array ℕ := #[574450555016,164550592136,4672911792336,5291384948360,147370722952,32197531856,174482704008,1393065109407368,168223861630600,18102535816,4771660351112,1451339276011144,4870429918856,151869230147784,228304012936,1,1046086932104,149786642056,154350044808,1,145683409782408,1,1324895422077064,1210546330191496,220653602440,1201749918402184,5089477482120,33774552712,23037134472,1172062903163080,21726414472,146507970111696]
def data7b152 : Array ℕ := #[5269864011912,5329993554056,236625512072,38209703557711496,151594824095880,5166830896776,9889770501782362312,5007885686984,4909132859016,1319397612279432,651552086152,1198451232560776,4621319718536,1,4964919199368,5364355352200,4668570650248,152144040945800,570691934408,4999327172232,4681482847880,252060550792,1219341919897224,1198451215783560,5407349065352,5312832559304,857515219144,5587704137352,4629936948872,1323795541350024,170834597758600,5012212074120]
def data7b153 : Array ℕ := #[156267077420680,152006065120904,146508104854224,33223039176,570082952,4775942772936,18777856208,1,2950944968,145685081478792,146508574349512,4973551114440,149670007654024,4874729117320,4608445339784,943475385992,4994988202193,1,90067728008,1,4711530808968,1177560461301960,1,790066616456,1,1,149944885560968,208574006920,1,151182438033616,37681933681416392,1200650356442760]
def data7b154 : Array ℕ := #[1368875987814024,5411606320776,1219342003783304,5141010794120,5287041746568,132077704,162805761672,5299941328520,1207247208105608,4728731687048,4745907324552,1236934340860104,212332103304,5780977665672,1208346921097352,5089498454152,1217143098001032,1207247661090440,4634263340680,169785083528,4578424608904,5360089782472,147195769116872,1320497509783176,1192953791825544,1209446583720144,1,253536945800,1,1210546279859848,4655738209928,109461928072]
def data7b155 : Array ℕ := #[1188555711797384,1,1267720616068744,4612750792328,1220441666406024,1,1,5360073005256,203876386440,1,1367775922575568,150356193691272,1,5501838345864,1,150494375303368,4823183214216,1,1,4651436955856,1,1,4574079309960,616992855688,1,1,1,148158514710152,1,1,5110964902088,147607884383880]
def data7b156 : Array ℕ := #[1321598464252112,5244092073608,5321458145416,20392663248,4556897306248,5677883770504,5196847433352,4599899445384,24681301640,5647818999432,3484150472,5274156844680,1346886946478280,152281547008200,4715813193352,240786261640,1206147830732936,4733041334480,147608227277448,738256471688,4629951633616,576595412616,5055161747080,578744993416,1,145894327944,1357880401811080,1,20879201928,25169970824,167637599880,145683545057928]
def data7b157 : Array ℕ := #[1,1282015475226832,4707263104648,1,170590389896,944683604104,111475194056,5235504273544,4801710442120,5282746779272,4608451631240,1214944208963208,5256974911112,4655698364040,4720160626896,148020939450568,147746197854408,1081652537480,211258361480,1197351804819592,159987189384,168442906248,1391965497153736,5738013312648,4655715141256,26241582728,1296307717064328,37681933144287440,1192953540167304,150770054055560,4836114258129,4561242642640]
def data7b158 : Array ℕ := #[1212745085049032,25218172552,600350124824,145683806410376,224277481096,5209759630984,4823229318792,4754514036360,1220441834178184,236491294344,1200650222225032,5768126318216,5239845340808,789932398728,1261123663775368,249376196232,4634240272008,806171175048,4642851215568,27365656200,1362278414768328,33816533128,32153491080,1440343690004104,5707948541576,618001581704,1,147057663002248,572300445320,37787490018650248,5415924319880,4793160390864]
def data7b159 : Array ℕ := #[1207247577204360,4887607723656,5592041084552,4750168770184,4848971896968,151180827412104,161195148936,4634223494792,155960657544,1409557951596168,5484643834064,149670074767568,1,5072341616264,1196252528035464,37893038844401864,1,4758792226440,1214943823091912,4831789893256,5617802462856,1200650306111112,24687630472,4604156626568,155717453736072,164953245320,1211645875373704,5342891001480,1195152580200072,4578391053960,28391200976,19696404104]
def data7b160 : Array ℕ := #[4741631269072,4750177162888,1,1,1,28963723400,210184619656,5716553156232,22500300424,4625648240264,5312859784840,146508372756104,4660010113224,150357202421384,1413955578714248,1207247224882824,152144579909768,151319474333896,5488919889544,29471233672,5390146160264,618064505040,4599865890440,4745896876232,4664269424264,174348486280,251255244424,4694378202760,4634210944648,5205435303560,4612790638792,153544738440]
def data7b161 : Array ℕ := #[4844691572360,40215226727257736,238504560264,145958955640968,32163977424,4224969488,4668593751688,574984799880,1199550828075144,145959223290648,169185869289096,6584170104456,144149497480,176227534472,18370971272,5742308279944,146095539743512,146508641725200,149806578386568,4677210953936,5231255406216,4647095851216,1,5119565317768,4732990965384,5669342070408,172209127802504,155021133448,17985132680,4685800888528,1243531242817160,169919301256]
def data7b162 : Array ℕ := #[151869163038856,17951540872,1,1,147195567523464,1,1,148844438608008,1,5278477010568,1186356638172808,4668568553096,805499815560,5287052269192,1344686648153736,109009096,1213844898629256,33277565136,149518206600,1206147763624136,145822117512840,5553331853448,4857582803144,1218242743846536,38350448027223688,24127686280,33793464456,1236934156310664,892942412568,4582715381384,4586985182856,149532098942600]
def data7b163 : Array ℕ := #[4737300612744,4565485181128,5798157534856,246691841672,5458842535560,173140526728,633700869768,5334286386824,1408458154793160,5291351393928,145821247198856,33776687240,30570137224,4728727455368,4741580899976,583035766408,1219342439990920,579276888273,4587010348680,1232536243979912,193541621384,230585714312,1,1194053337040520,5003622139528,5471758932176,4582690215560,771209292488,31090198152,1,19849463432,151934125704]
def data7b164 : Array ℕ := #[5179665499784,1214944074745480,4672871945864,150769181907144,145822659898120,4638526888136,1582181293934216,736712976008,5510380045960,239846737544,5196857955976,37998598935795912,248570889864,1240232976402056,153655267546760,222398432904,1294108945504456,158879019428048,1319397914232456,5149634283144,4556907828872,5076611417736,4569796888200,175019574920,1195152949298824,20099061960,1202849362958472,1218242357975240,151181836142216,23557265608,37787490019699336,1012599613576]
def data7b165 : Array ℕ := #[738256475784,21273429640,4896247957128,4612759176840,1,4578430900424,254342252168,260382049928,4866183186056,5166797342344,4642798786696,1402960831535240,5566262855304,4909099304584,28944849096,146507970369744,1283114668087432,5012178519688,1355681294665352,145958952748680,1211645690824328,570687740104,4758781778120,788995238664,205486999176,995954509448,178911889032,888850056,1184157497514184,5407315510920,1212744900499592,1368875887188176]
def data7b166 : Array ℕ := #[143075755656,182804203144,578203408008,926899497160,857511024840,1217143131560136,4595608635016,149394993956488,1357880468920529,788993141512,1195152596977288,4604198606984,4913402697937,2946750664,1213844714079880,150083128514184,599812986504,4625637791944,4599905736904,248705107592,4853254280840,4647139853960,805701413000,242396874376,1378771558909576,4702982817416,1210546162452104,20877104776,20908562632,4999293617800,32723917000,143746844296]
def data7b167 : Array ℕ := #[181554976638600,239712519816,27889981576,1282014233712840,616453883528,1265521441855112,3417041544,147745933613256,152281479899272,160121407112,4629909685896,5634932033160,151594687776392,4750221203664,1278715480725713,149669741587224,5660701836936,5226914334344,1397465756386952,579275572872,150220102162640,1418353440638600,5785255888520,5583392425608,237162382984,149533170591952,1365577318712968,5141012858504,29515274448,18907879624,1198451517736584,163689452001416]
def data7b168 : Array ℕ := #[6670021215880,253000074888,5510388471944,4612771764432,4767398938248,5403028932232,109327710344,891331795144,176630187656,5643547100808,148844904175240,4767373772424,5428823901832,238772995720,5501804791432,4771645708496,5596281526408,1196252444186832,579818739912,1236934089201864,145822318848208,4698685790416,4745924101768,4715809031816,148020872341640,28959491720,150082128435336,9889770501780265168,148570360244360,4793118443144,4153404104,4939147331208]
def data7b169 : Array ℕ := #[1189655022098640,4823185278600,151456244291208,4853275252872,5042245420680,1218242609628808,5007917106824,5145364486344,4664321857744,737182729864,38244885245712592,1209446432725128,187233388168,218908771976,5446012159624,4651397109384,24647747208,6287769126536,1206148216571528,5115291289224,588943443592,145958686152328,4578399438472,1236934827361928,4711568595080,1210545776580808,5055128192648,578740799112,151869702002824,3420973192,4728717007048,1185257244018312]
def data7b170 : Array ℕ := #[261724227208,146508171963152,151731122198152,250852591240,4702959748744,4733001488008,242531092104,659812501128,151531472520,4621336528520,149806578390664,6459567818376,1,1,4595585566344,4604175538312,4711535040136,1,598068947656,600884635856,1,4702942971528,20369589896,1354581850150536,1,25184618120,37681933144545488,260784703112,4586970502792,4599874274952,150768980313736,5239811786376]
def data7b171 : Array ℕ := #[4561202796168,30536550024,4604158761096,1081652795528,1216043921884808,4595568789128,5682226972296,4156025608,5531903116936,152830296713928,27332101768,219714078344,151319407224968,5153956518088,1261123428861576,1308402512779464,5768092763784,4595604440712,19801265800,4647093754064,5209730270856,5256976975496,4715855136392,161060931208,4754480481928,180388284040,203339515528,147744925149976,1364477639313032,38033779013184272,27871107272,617397873432]
def data7b172 : Array ℕ := #[771213215368,617462613640,1212744833390792,166295422600,9988852304968664712,4720137553544,5433068570248,4591282247816,1191854280230536,1328193755633288,1208346820433544,1207247627536008,37787490018908296,4664313464456,5179717933264,147608018609800,5209738663560,4219725960,1446940826884304,4724455594192,1336989982836360,5072308061832,1208346837210760,4750170834568,1219342540654216,4887609788040,771274566280,19260201096,20921145544,18387748488,5110996321928,1396363593991816]
def data7b173 : Array ℕ := #[771139823752,149531559970440,6137445271176,1210546028234376,1354582571533960,29464905352,1253427015276744,1012060641416,5312826230408,4741591422600,167810940782216,243604833928,1279815059461768,1188555611133576,106911880,1064943217352,151593815627976,5360104425096,38385632403506824,1266621020592264,1188555627910792,147469941861000,148845975824592,9637568235448555144,196360193672,1186356722058888,1273217922582152,4599886862544,4780283840136,151457315940560,111491972296,4797472134792]
def data7b174 : Array ℕ := #[145820708226696,149115553416,926968965912,4857580705928,600354052304,4758809003656,3955480712,221324691080,4668564391560,5076596737672,1217142947010696,1190754886047952,4664271488648,5205437367944,243873269384,4578412026064,27887884488,1056622216,6042955990664,721077896,18337416840,145959757801680,5231221851784,214211151496,151732193847504,174616921736,942944802952,4844708349576,96393035104,4737338398856,38385620589471880,5119535957640]
def data7b175 : Array ℕ := #[5390118897288,154067112810632,28949043400,260650485384,4565529221320,152282018863240,4625665017480,1211645606975696,148844434413704,167675045332616,5450250503816,4642828142216,875695425160,4668572784264,1191854028572296,1451339292788360,4707277784712,1189655038875856,22833710728,1213844630231248,152144443590280,4608441145480,1298506891351688,4883346310792,20384269960,4586976794248,599274014344,1352385226032776,26258392712,5119544350344,4677187880584,5162535929480]
def data7b176 : Array ℕ := #[1197351720933000,4973542725832,5183964661384,215687546504,4582681826952,148021411305608,38526375258740936,147236505224,19815909000,4711574886600,1250128262289032,2814633608,37822670637099800,165337710975176,1220441666443464,1197351704155784,612024707281,5248389175432,1216043737335432,1199550744188552,4767359092360,241591568008,4690095855824,5372943227016,146508506982024,926832388232,1199550727411336,155030797932680,633701127816,4582675535496,5003588585096,4668610496136]
def data7b177 : Array ℕ := #[180656719496,1186356470400648,875762543376,4728744232584,1574484192482952,573913159816,1227038920759505,1214944108304584,1227038417443016,152692626282704,5523298539720,5068052977872,19847403728,1063943138056,4823195801224,(37535*2^48+148019682990280),5179667564168,235149117064,1220441985173128,5278449747592,1294108760955016,4685777815176,150220096915080,5557628917384,1299606520383112,18052204168,1503016137967240,1,5420189963912,224411698824,37646747705268360,4660024755848]
def data7b178 : Array ℕ := #[246423406216,737182733960,720002868872,189783525000,4617087703176,23072822920,4896214402696,145959227218128,5579097458312,147195701749384,5566229300872,149532568700552,19281172104,1296307717101768,148844365203080,4629953726088,4866149631624,176764405384,4659999590024,789796079240,4574102378696,31075555536,1212745286338184,4977852335752,1220441683183240,4797432288904,587865507464,5634934097544,147058331998408,874151925896,5639227000456,4694392882824]
def data7b179 : Array ℕ := #[994880767624,4763080902280,5089521485448,4638499625160,5115257734792,151455705319048,575517485192,5626392397448,1398564429153928,574443734664,9781684385620158600,1295208708753032,151319946188936,4552661096072,4591263373448,592164669064,32153491664,569082112720,4582727964808,150189295240,172469438088,149394188125832,4647106299528,5068000549000,249241978504,788923930824,145821716956808,38350448027756168,1637157059872392,3481528520,155442642938056,231927891592]
def data7b180 : Array ℕ := #[5141023381128,152006000105096,145958147180168,4737304843912,4612738209416,571226703496,147745929418952,4711543424648,650880739464,4707254716040,4707237938824,151730583225992,943410370184,151593614034568,1217142879901896,5540442752648,19478304392,581960189576,32721819784,6012901742216,4595572983432,6167524722312,1420552648480904,4694397114504,149394322871944,651015481992,5579143562888,4629911750280,4745890547336,4874773120648,165624333960,1218242643187912]
def data7b181 : Array ℕ := #[214479586952,24685533320,9664590520413842184,5660703901320,1219342607763080,4552663193736,153655737304712,586797013200,4767365383816,151043528967816,5785257952904,158053851196184,247899801224,5080939976912,4861837919880,5428790347400,1253426830727304,29475427976,229914625672,4930593052808,223069521544,579814545608,600282744456,1316099211614416,5583394489992,1220441817400968,4750181357192,255281776264,145821043779208,1187456267278536,5600572294792,147609232856712]
def data7b182 : Array ℕ := #[33799755984,4715811096200,27351013512,1220441850955400,6468205987464,5574808786568,228438230664,178643453576,152143571441864,143881062024,148569627805320,148569554413704,4930576275592,5007883552392,166966511240,1421652243957384,150994601608,4793120507528,4939149395592,28976268936,19914475144,244947011208,1196252293191816,5652111902344,2883831432,28389099144,155717856380552,571765676232,4578370078344,27334236296,926228408520,171529913992]
def data7b183 : Array ℕ := #[4694369814152,102680200,4698662717064,1179759417448584,892472649864,4711556012240,148569689156232,5540488857224,1394165610890888,1202849279071880,5390171330768,4754518268040,1202849262294664,788997068936,242799527560,149806574196360,1395263914559112,4921967466705,1307303689016968,3689933584,148845373933192,1205048335845000,1214943923755144,19276978384,170010635393224,39863398579820753,20317165192,5708005201544,4578378471048,145685088299728,650954131080,130761389704]
def data7b184 : Array ℕ := #[5377238194312,5939891455624,1,4694353036936,228706666120,21946615432,20923205256,1220441481894024,972736136,1047158581448,38104147220491016,1486523279038088,5682193417864,38455988798871752,38596737562302672,5531869562504,4599844914824,5218355857032,5630664333448,148432016632584,1495319321729224,927371352200,5119561128072,151456714049160,4629949531784,109344488584,152007071754448,4690066458248,32197494408,5420227713233,1299606738486920,1198451500992136]
def data7b185 : Array ℕ := #[5566271281288,4866191612040,4219984008,1210546061793480,181193590408,4599853307528,5218339079816,145959155910280,151869565683336,5209732335240,197970806408,4737344690376,1555792712915144,5360070870664,944482019536,241054697096,148158517864656,650813630673,771140081800,617999484552,5433070634632,4900509369992,151731591956104,1181958591661704,148041811592,165355898504,1181958625253512,1216043653486800,1231436614911624,149669139433096,4608439048328,153655804418256]
def data7b186 : Array ℕ := #[24651978376,4659984909960,4647135697104,1405159301105288,18220009096,4758775449224,5793883576456,5110962767496,(37727*2^48+148844325099720),157302834824,5055132423816,1203948908103304,3550997272,182133114504,3083060872,149258292685008,77124630152,145822119089800,3957577864,4617064634568,4672915986640,38385632399312520,233672722056,149944017340040,41517031849978640,1311702993819272,1198451417073288,4556951869648,4612782250192,788722337416,24683431560,1409557699937928]
def data7b187 : Array ℕ := #[1,4625631463048,5059412711048,1,4724432520840,1217143332849288,1209446348838536,142807320200,1,4591254984840,1,594312152712,1209446332061320,1208347122386568,40144841880360584,150769114539656,150494706386568,5295679915656,942940608648,5239816017544,27336332936,600349858000,38491188202302232,1,1,5128153159816,4668566455944,4754484713096,1190754735052936,161463584392,1,1289711150614152]
def data7b188 : Array ℕ := #[4844674795144,32717588104,1309501856635080,1,6034380736136,156631746184,3488082712,153410520712,1,156229093000,944690424592,147746201004824,257966130824,4870432053384,197031282312,874621683336,1203948656445064,1192953892488840,588402378376,5098096739976,1220441901287048,27367786120,1548096014080136,152143369848456,5385874228872,1211645455980680,1176460865750664,168979777160,892405541064,17834137800,202265773704,5390120961672]
def data7b189 : Array ℕ := #[92231880,1333691481507464,1304006311762128,37752306726590600,5153895696008,5772370986632,5347219523208,32151394512,4831815096528,1218242458638472,4857566025928,4986427627144,5162502375048,4556937189576,926972893392,1178659889043592,149394859743368,183341074056,4552640125128,891868670152,4737313228424,5119538022024,255550211720,1179759434225800,6309292197512,573908965512,165750967101648,37998598942878408,1213844479236232,189515089544,1214943856646344,1184157598177416]
def data7b190 : Array ℕ := #[158053314057864,3079924360,152005461132936,27902527112,1207247426209416,5321399420552,1,1365577083869320,4728710678152,2883835528,1,5007891978440,1400761640502920,1297407144842888,152281882543752,4638543665352,1,772152744136,1,1389766205462728,1219342574208648,5115295520904,5278451811976,942871398024,155442575829128,3414419592,1295209597982856,4664328144520,1,241323132552,4681512212616,1046084839048]
def data7b191 : Array ℕ := #[1,171932567176,1250128564242056,771615873224,1,719535199880,151868693534920,145959223023824,1,4578422511824,1,1197352006108808,148021274986120,4659991201416,26812008072,1,1,1,6609950431432,1,5579099522696,586791765640,33248205000,1,4651441150160,1,154342932072072,23020390024,1199551029364360,5089487931016,206560741000,1643753726985864]
def data7b192 : Array ℕ := #[158242358920,1305104313403016,22517040776,5587687392904,212600538760,33757808264,771409544,4810321348232,31643846280,150356334200456,1,157973923464,5639229064840,20875007624,5261305534664,4745928333448,4926295950984,4599897348304,5626358843016,1,4737325816016,18085791368,146508043511432,1310601737324168,575517743240,199849854600,4733045528784,5604894529672,215284893320,4784530572936,607731832456,4565543901384]
def data7b193 : Array ℕ := #[189649307272,1220442001950344,39018954316830344,1,1]
def data7 : Blocks := #[data7b0,data7b1,data7b2,data7b3,data7b4,data7b5,data7b6,data7b7,data7b8,data7b9,data7b10,data7b11,data7b12,data7b13,data7b14,data7b15,data7b16,data7b17,data7b18,data7b19,data7b20,data7b21,data7b22,data7b23,data7b24,data7b25,data7b26,data7b27,data7b28,data7b29,data7b30,data7b31,data7b32,data7b33,data7b34,data7b35,data7b36,data7b37,data7b38,data7b39,data7b40,data7b41,data7b42,data7b43,data7b44,data7b45,data7b46,data7b47,data7b48,data7b49,data7b50,data7b51,data7b52,data7b53,data7b54,data7b55,data7b56,data7b57,data7b58,data7b59,data7b60,data7b61,data7b62,data7b63,data7b64,data7b65,data7b66,data7b67,data7b68,data7b69,data7b70,data7b71,data7b72,data7b73,data7b74,data7b75,data7b76,data7b77,data7b78,data7b79,data7b80,data7b81,data7b82,data7b83,data7b84,data7b85,data7b86,data7b87,data7b88,data7b89,data7b90,data7b91,data7b92,data7b93,data7b94,data7b95,data7b96,data7b97,data7b98,data7b99,data7b100,data7b101,data7b102,data7b103,data7b104,data7b105,data7b106,data7b107,data7b108,data7b109,data7b110,data7b111,data7b112,data7b113,data7b114,data7b115,data7b116,data7b117,data7b118,data7b119,data7b120,data7b121,data7b122,data7b123,data7b124,data7b125,data7b126,data7b127,data7b128,data7b129,data7b130,data7b131,data7b132,data7b133,data7b134,data7b135,data7b136,data7b137,data7b138,data7b139,data7b140,data7b141,data7b142,data7b143,data7b144,data7b145,data7b146,data7b147,data7b148,data7b149,data7b150,data7b151,data7b152,data7b153,data7b154,data7b155,data7b156,data7b157,data7b158,data7b159,data7b160,data7b161,data7b162,data7b163,data7b164,data7b165,data7b166,data7b167,data7b168,data7b169,data7b170,data7b171,data7b172,data7b173,data7b174,data7b175,data7b176,data7b177,data7b178,data7b179,data7b180,data7b181,data7b182,data7b183,data7b184,data7b185,data7b186,data7b187,data7b188,data7b189,data7b190,data7b191,data7b192,data7b193]
def db7 : Db := (6181,2928,disp7,data7)
def r7b0 := chunk atoms db6 db7 6 0 96
def r7b96 := chunk atoms db6 db7 6 96 96
def r7b192 := chunk atoms db6 db7 6 192 96
def r7b288 := chunk atoms db6 db7 6 288 96
def r7b384 := chunk atoms db6 db7 6 384 96
def r7b480 := chunk atoms db6 db7 6 480 96
def r7b576 := chunk atoms db6 db7 6 576 96
def r7b672 := chunk atoms db6 db7 6 672 96
def r7b768 := chunk atoms db6 db7 6 768 96
def r7b864 := chunk atoms db6 db7 6 864 96
def r7b960 := chunk atoms db6 db7 6 960 96
def r7b1056 := chunk atoms db6 db7 6 1056 96
def r7b1152 := chunk atoms db6 db7 6 1152 96
def r7b1248 := chunk atoms db6 db7 6 1248 96
def r7b1344 := chunk atoms db6 db7 6 1344 96
def r7b1440 := chunk atoms db6 db7 6 1440 96
def r7b1536 := chunk atoms db6 db7 6 1536 96
def r7b1632 := chunk atoms db6 db7 6 1632 96
def r7b1728 := chunk atoms db6 db7 6 1728 96
def r7b1824 := chunk atoms db6 db7 6 1824 96
def r7b1920 := chunk atoms db6 db7 6 1920 96
def r7b2016 := chunk atoms db6 db7 6 2016 96
def r7b2112 := chunk atoms db6 db7 6 2112 96
def r7b2208 := chunk atoms db6 db7 6 2208 96
def r7b2304 := chunk atoms db6 db7 6 2304 96
def r7b2400 := chunk atoms db6 db7 6 2400 96
def r7b2496 := chunk atoms db6 db7 6 2496 96
def r7b2592 := chunk atoms db6 db7 6 2592 96
def r7b2688 := chunk atoms db6 db7 6 2688 96
def r7b2784 := chunk atoms db6 db7 6 2784 96
def r7b2880 := chunk atoms db6 db7 6 2880 96
def r7b2976 := chunk atoms db6 db7 6 2976 96
def r7b3072 := chunk atoms db6 db7 6 3072 96
def r7b3168 := chunk atoms db6 db7 6 3168 96
def r7b3264 := chunk atoms db6 db7 6 3264 96
def r7b3360 := chunk atoms db6 db7 6 3360 96
def r7b3456 := chunk atoms db6 db7 6 3456 96
def r7b3552 := chunk atoms db6 db7 6 3552 96
def r7b3648 := chunk atoms db6 db7 6 3648 96
def r7b3744 := chunk atoms db6 db7 6 3744 96
def r7b3840 := chunk atoms db6 db7 6 3840 96
def r7b3936 := chunk atoms db6 db7 6 3936 96
def r7b4032 := chunk atoms db6 db7 6 4032 96
def r7b4128 := chunk atoms db6 db7 6 4128 96
def r7b4224 := chunk atoms db6 db7 6 4224 96
def r7b4320 := chunk atoms db6 db7 6 4320 96
def r7b4416 := chunk atoms db6 db7 6 4416 96
def r7b4512 := chunk atoms db6 db7 6 4512 96
def r7b4608 := chunk atoms db6 db7 6 4608 96
def r7b4704 := chunk atoms db6 db7 6 4704 96
def r7b4800 := chunk atoms db6 db7 6 4800 96
def r7b4896 := chunk atoms db6 db7 6 4896 96
def r7b4992 := chunk atoms db6 db7 6 4992 96
def r7b5088 := chunk atoms db6 db7 6 5088 96
def r7b5184 := chunk atoms db6 db7 6 5184 96
def r7b5280 := chunk atoms db6 db7 6 5280 96
def r7b5376 := chunk atoms db6 db7 6 5376 96
def r7b5472 := chunk atoms db6 db7 6 5472 96
def r7b5568 := chunk atoms db6 db7 6 5568 96
def r7b5664 := chunk atoms db6 db7 6 5664 96
def r7b5760 := chunk atoms db6 db7 6 5760 96
def r7b5856 := chunk atoms db6 db7 6 5856 96
def r7b5952 := chunk atoms db6 db7 6 5952 96
def r7b6048 := chunk atoms db6 db7 6 6048 96
def r7b6144 := chunk atoms db6 db7 6 6144 37
def j7b0 := joinRange r7b0 r7b96
def j7b1 := joinRange r7b192 r7b288
def j7b2 := joinRange r7b384 r7b480
def j7b3 := joinRange r7b576 r7b672
def j7b4 := joinRange r7b768 r7b864
def j7b5 := joinRange r7b960 r7b1056
def j7b6 := joinRange r7b1152 r7b1248
def j7b7 := joinRange r7b1344 r7b1440
def j7b8 := joinRange r7b1536 r7b1632
def j7b9 := joinRange r7b1728 r7b1824
def j7b10 := joinRange r7b1920 r7b2016
def j7b11 := joinRange r7b2112 r7b2208
def j7b12 := joinRange r7b2304 r7b2400
def j7b13 := joinRange r7b2496 r7b2592
def j7b14 := joinRange r7b2688 r7b2784
def j7b15 := joinRange r7b2880 r7b2976
def j7b16 := joinRange r7b3072 r7b3168
def j7b17 := joinRange r7b3264 r7b3360
def j7b18 := joinRange r7b3456 r7b3552
def j7b19 := joinRange r7b3648 r7b3744
def j7b20 := joinRange r7b3840 r7b3936
def j7b21 := joinRange r7b4032 r7b4128
def j7b22 := joinRange r7b4224 r7b4320
def j7b23 := joinRange r7b4416 r7b4512
def j7b24 := joinRange r7b4608 r7b4704
def j7b25 := joinRange r7b4800 r7b4896
def j7b26 := joinRange r7b4992 r7b5088
def j7b27 := joinRange r7b5184 r7b5280
def j7b28 := joinRange r7b5376 r7b5472
def j7b29 := joinRange r7b5568 r7b5664
def j7b30 := joinRange r7b5760 r7b5856
def j7b31 := joinRange r7b5952 r7b6048
def j7b32 := joinRange j7b0 j7b1
def j7b33 := joinRange j7b2 j7b3
def j7b34 := joinRange j7b4 j7b5
def j7b35 := joinRange j7b6 j7b7
def j7b36 := joinRange j7b8 j7b9
def j7b37 := joinRange j7b10 j7b11
def j7b38 := joinRange j7b12 j7b13
def j7b39 := joinRange j7b14 j7b15
def j7b40 := joinRange j7b16 j7b17
def j7b41 := joinRange j7b18 j7b19
def j7b42 := joinRange j7b20 j7b21
def j7b43 := joinRange j7b22 j7b23
def j7b44 := joinRange j7b24 j7b25
def j7b45 := joinRange j7b26 j7b27
def j7b46 := joinRange j7b28 j7b29
def j7b47 := joinRange j7b30 j7b31
def j7b48 := joinRange j7b32 j7b33
def j7b49 := joinRange j7b34 j7b35
def j7b50 := joinRange j7b36 j7b37
def j7b51 := joinRange j7b38 j7b39
def j7b52 := joinRange j7b40 j7b41
def j7b53 := joinRange j7b42 j7b43
def j7b54 := joinRange j7b44 j7b45
def j7b55 := joinRange j7b46 j7b47
def j7b56 := joinRange j7b48 j7b49
def j7b57 := joinRange j7b50 j7b51
def j7b58 := joinRange j7b52 j7b53
def j7b59 := joinRange j7b54 j7b55
def j7b60 := joinRange j7b56 j7b57
def j7b61 := joinRange j7b58 j7b59
def j7b62 := joinRange j7b60 j7b61
def j7b63 := joinRange j7b62 r7b6144
theorem valid7 : validDb atoms db7 7 := nextDb valid6 j7b63
def disp8b0 : Array ℕ := #[0,0,4,33,0,3,0,1,7,0,3,0,0,30,0,8,21,13,99,0,60,375,0,0,23,16,2,0,0,0,0,0]
def disp8b1 : Array ℕ := #[14,6,1,0,17,2,6,325,0,7,7,0,0,0,0,2,1,2,20,0,0,3,0,16,0,0,0,0,21,25,7,4]
def disp8b2 : Array ℕ := #[44,31,85,1,3,4,0,3,0,1,4,0,0,7,1,5,4,9,11,0,14,3,0,0,5,0,1,0,0,32,0,3]
def disp8b3 : Array ℕ := #[478,5,3,0,6,1,8,6,0,0,27,5,7,15,0,9,2,379,2,4,16,2,1,0,16,28,54,61,5,2,2,114]
def disp8b4 : Array ℕ := #[1,19,1,1,9,43,1,7,185,33,1,159,5,0,49,6,0,148,5,0,0,0,132,5,0,0,27,225,2,0,49,86]
def disp8b5 : Array ℕ := #[0,203,0,72,50,8,8,20,1,0,1,23,1,4,7,0,6,3,25,5,1,4,25,0,0,13,0,7,0,106,33,73]
def disp8b6 : Array ℕ := #[0,405,9,23,112,4,0,5,4,0,1,322,1,0,5,10,3,0,3,0,57,27,8,0,0,2,0,0,1,16,0,0]
def disp8b7 : Array ℕ := #[1,4,1,0,2,53,5,0,12,3,121,12,228,10,6,2,0,65,370,2,35,1,0,1,1,4,214,5,0,11,7,0]
def disp8b8 : Array ℕ := #[21,33,54,30,2,13,0,1,14,0,0,422,250,7,29,0,9,4,3,1,0,1,67,1,3,7,0,0,24,0,0,7]
def disp8b9 : Array ℕ := #[24,0,0,0,20,1,5,0,0,36,0,17,1,2,66,12,1,21,0,2,0,0,3,3,0,10,8,32,2,48,0,3]
def disp8b10 : Array ℕ := #[1,4,2,6,9,4,2,5,2,0,12,2,18,13,7,0,0,0,13,0,14,0,12,5,4,3,16,4,0,3,0,328]
def disp8b11 : Array ℕ := #[5,9,22,270,27,0,225,1,13,32,19,0,0,0,0,523,278,0,7,47,0,11,15,0,0,4,19,1,27,12,0,2]
def disp8b12 : Array ℕ := #[18,29,17,5,5,46,12,17,59,10,4,199,7,9,0,0,9,36,1,19,11,0,8,13,0,0,5,3,0,72,7,61]
def disp8b13 : Array ℕ := #[20,13,300,0,0,0,47,4,0,5,7,76,6,2,2,0,3,2,4,1,0,0,128,130,0,14,3,0,7,18,0,10]
def disp8b14 : Array ℕ := #[1,0,1,0,8,1,4,4,0,0,0,114,0,0,1,15,1,13,0,0,0,3,1,413,3,0,0,0,0,1,2,1]
def disp8b15 : Array ℕ := #[148,3,20,21,0,0,0,7,14,5,0,3,14,2,1,2,1,13,2,27,2,1,0,84,7,18,0,1,66,7,2,0]
def disp8b16 : Array ℕ := #[1,14,0,2,4,1,0,0,1,1,13,7,1,1,0,0,10,0,8,0,2,2,0,0,31,2,1,16,27,116,0,2]
def disp8b17 : Array ℕ := #[393,0,0,5,3,5,15,1,6,0,70,1,71,2,38,153,2,2,0,0,47,1,10,0,2,24,3,12,12,5,32,65]
def disp8b18 : Array ℕ := #[4,2,0,0,2,0,21,3,34,7,24,54,4,168,0,3,39,0,7,1,12,0,0,90,0,71,11,32,0,19,20,14]
def disp8b19 : Array ℕ := #[0,2,4,0,17,0,25,1,10,8,6,1,16,84,4,0,20,0,50,0,0,0,0,0,248,2,3,0,1,9,4,0]
def disp8b20 : Array ℕ := #[1,3,2,0,64,4,0,5,5,19,3,8,3,29,3,332,15,0,181,4,2,18,2,0,10,4,1,12,11,0,5,26]
def disp8b21 : Array ℕ := #[0,0,8,5,4,6,0,2,0,4,239,1,0,14,46,20,32,2,0,9,10,12,11,6,3,1,0,0,0,2,0,364]
def disp8b22 : Array ℕ := #[0,0,0,0,40,1,1,0,0,9,69,0,0,1,0,0,0,8,17,503,0,39,1,6,14,0,22,2,101,43,1,0]
def disp8b23 : Array ℕ := #[7,7,4,2,0,2,0,0,43,26,4,0,12,0,6,0,2,2,0,0,2,0,0,1,0,16,20,3,2,2,7,6]
def disp8b24 : Array ℕ := #[13,0,0,88,51,231,0,0,0,1,3,31,34,1,1,2,1,49,0,0,0,0,9,28,76,0,63,4,10,15,5,0]
def disp8b25 : Array ℕ := #[0,2,0,3]
def disp8 : Blocks := #[disp8b0,disp8b1,disp8b2,disp8b3,disp8b4,disp8b5,disp8b6,disp8b7,disp8b8,disp8b9,disp8b10,disp8b11,disp8b12,disp8b13,disp8b14,disp8b15,disp8b16,disp8b17,disp8b18,disp8b19,disp8b20,disp8b21,disp8b22,disp8b23,disp8b24,disp8b25]
def data8b0 : Array ℕ := #[1,37933100484232,170456172168,37417284978312,37795544090248,37589402437256,261673895560,30553327240,9420483824633480,18320639624,9526038954165896,1207247375877768,106911880,1,1,10775085908149896,32684066440,9921865958737544,18119350472,43533486179976,36455631734408,37795342763656,1,1,4651388721288,175019574920,38001719297672,4866183186056,9649185196000904,1,235786651272,9446872774788744]
def data8b1 : Array ℕ := #[37589083670152,37864280344200,1,37383160120968,9895476069058184,150726166152,1,17834137800,42090242950792,197098391176,4561240508040,9508445828597384,10361665778009736,38001400530568,9508444754855560,1,1,1,36936332527240,9710757847156360,37863961577096,162738652808,11373218488829576,37692481652360,11320444346615432,1,9675572803978888,38963791971976,1,37383076234888,170993043080,1]
def data8b2 : Array ℕ := #[37898287761032,4552619153032,788186760,4672859358856,45388744279688,38036179699336,37967460222600,24656173192,4677204625032,11030173411100296,1,144015279752,166295422600,37520783623816,178375018120,1,9701962156787336,11496366475495048,37692162885256,235987977864,24681301640,9675571596019336,32686130824,9455667659851400,37485970900616,9745939937543816,10528795706181256,172737873544,9675570522277512,1,9666777650480776,177032840840]
def data8b3 : Array ℕ := #[18761078992,1,1,9570016734922376,1,37932999820936,10748699105478280,1,154383599240,4698679461512,1187456216946888,149786642056,2812532360,36798792910472,235904091784,150994601608,1,1,41918763026056,9745941279721096,164147938952,20361205896,1,9895474324227720,38654537549448,9737146126222984,42502492702344,36421271996040,10088992397248136,36936416413320,42090360391304,10695916641765000]
def data8b4 : Array ℕ := #[4733039199880,143344191112,192803423880,166966511240,10423241784608392,36798759356040,37830021269128,9578814706992776,9587611068450440,4750219069064,19262293640,129980616,37898405201544,145642669704,175959099016,36455212304008,4672861423240,1172062819276424,11804224228345480,36764416394888,9719553940178568,9622795172103816,29462840968,174214268552,20386334344,38413801277064,37451745379976,37142390294152,36455531071112,4711564363400,9921866629826184,10528790874343048]
def data8b5 : Array ℕ := #[11566733609059976,38620043593352,37142356739720,37486088341128,9745943829857928,163611068040,9895475129534088,9728348288370312,37451946706568,17901246088,11769044419659400,38036079036040,11540343450945160,9693163916281480,10001030393284232,36936282195592,9666775905650312,9701958264473224,132077704,37348548724360,4582709089928,9570016600704648,26828785288,9684369568089736,37795225323144,37761184351880,1177560511633032,33801853064,9587611873756808,37967040792200,32700810888,42639998764680]
def data8b6 : Array ℕ := #[36799162009224,38035760268936,36489538487944,147504940680,44770302543496,37967359559304,9895473921574536,9649183451170440,29464905352,37760983025288,1,4741629134472,19312625288,179046106760,37795191768712,24144430728,109009096,9701961888351880,152605214344,9596405148206728,19264358024,151799907976,1,1,3817064072,197064836744,9921865824519816,9587610665797256,9587609592055432,4556945540744,37898489087624,4926279173768]
def data8b7 : Array ℕ := #[36421171332744,4672876103304,172201002632,10722307873621640,37005270107784,11839411419006600,36764533835400,37142759392904,3884181712,9666776710956680,27315361928,37005068781192,39066653083272,37829920605832,1,36936483522184,9701962559440520,37589050115720,42262159083144,1,37486172227208,9710756102325896,1206148048836816,168040253064,36420852565640,37932681053832,179448759944,1006290568,37417251423880,37829601838728,11030173276882568,174751139464]
def data8b8 : Array ℕ := #[9728352046466696,163476850312,36936399636104,36489655928456,4844674795144,4617024784008,1219342339327624,37898354869896,18622629512,1194053236377224,9666774429255304,4745924101768,9526038417294984,9622797319587464,92231880,4754514036360,620414600,37863928022664,168174470792,10836658156652168,9666775502997128,37795594421896,37211428537992,10951003339409032,10757495601153672,9728350435853960,162705098376,10352869148116616,38001366976136,9596408772085384,11118133938669192,9693166063765128]
def data8b9 : Array ℕ := #[10607959335421576,4707225355912,37692129330824,9701962962093704,168308688520,37417368864392,9701963633182344,29479585416,9745942487680648,19279038088,210067179144,37211227211400,102712968,9473260382766728,9473261456508552,169382430344,18421302920,11338037203748488,176227534472,197182277256,1220441565742728,188474902152,38585868404360,9719552195348104,9649185598654088,36627312985736,231558792840,9737144381392520,37898556196488,10132968835827336,173543179912,214244705928]
def data8b10 : Array ℕ := #[154752697992,154618480264,37589167556232,37451627939464,36902190892680,26797365448,36627111659144,42502559811208,42365120857736,36901989566088,174348486280,4728744232584,9455667525633672,24113010888,4556939286728,9710759860422280,37932647499400,161597802120,36489739814536,38001484416648,37898472310408,9745943695640200,37451594385032,11813026361165448,31627069064,37864045463176,11857001054914184,4617026848392,42537204762248,37486239336072,10053806682982024,38929281238664]
def data8b11 : Array ℕ := #[4737283868296,18236753544,192769869448,9701958130255496,161060931208,9526038014641800,11549138336007816,18188551816,9526036940899976,36455178749576,9622793427273352,9710758249809544,23020390024,37486155449992,10854248195212936,37760865584776,41334261597832,9455667391415944,155423786632,162822538888,37417452750472,37692246771336,9578812962162312,4685744260744,9684367823259272,9745940742850184,9948255043110536,148712900232,152470996616,9728346543539848,201376581256,9693162171451016]
def data8b12 : Array ℕ := #[9596405013989000,11461176600479368,38070421997192,123689096,37142826501768,9622797051152008,11100537591875208,37760832030344,36489605596808,39788207589000,37486038009480,173408962184,158376576648,10132969641133704,174616921736,214362146440,9446872103700104,38070220670600,9719555953444488,37967007237768,38516763051656,37004951340680,37589251442312,9728350167418504,155155351176,9737148139488904,10168153207916168,38035726714504,231441352328,9693165795329672,39376209495688,38001568302728]
def data8b13 : Array ℕ := #[37451997038216,143881062024,27852232904,45217264354952,37932764939912,37864129349256,37004917786248,197131945608,41918410704520,192887309960,161329366664,37417318532744,149954414216,38860343658120,11364422664242824,169113994888,4737285932680,37795661530760,21946648200,231407797896,10132968433174152,9745941548156552,4617041528456,9728350838507144,4690097915528,171395696264,36455296190088,9737146528876168,11399609183815304,36489806923400,4685746325128,37589117224584]
def data8b14 : Array ℕ := #[37692330657416,10379257964054152,9649185330218632,9570019419276936,11628308139263624,9693166466418312,9710754357495432,10484814167328392,40097495565960,9701957996037768,37761234683528,37211109770888,36420819011208,10088988907587208,18085791368,179868190344,9728351912248968,158426908296,9745939266455176,9701963498964616,4629953726088,38001434085000,37829568284296,180656719496,9745940340197000,37863995131528,37417519859336,36489723037320,173945833096,36798809687688,5239845340808,9341318316344968]
def data8b15 : Array ℕ := #[4552658998920,40956371584648,9675573475067528,37967124678280,1196252276414600,10088991457724040,37211076216456,9921863140165256,38035844155016,955958920,9728351241160328,36901872125576,36626994218632,11637098729358984,197333272200,9693166869071496,231810451080,37932848825992,9684369970742920,197249386120,37589318551176,4737300612744,4595552011912,10476016463693448,37005320439432,37692196439688,29467039880,159852971656,42983881361032,24631002760,10581571190572680,180270843528]
def data8b16 : Array ℕ := #[37142407071368,36901838571144,9596404879771272,4801725122184,159450318472,38001635411592,9921865690302088,17918023304,9649181706339976,5312811550344,9719550450517640,37864196458120,172603655816,9578812827944584,36455380076168,18205296264,855295624,37623678289544,180522501768,17934801032,37795560867464,42708651132552,162973533832,9710758652462728,9728352180684424,9411686926304904,9737142636562056,125786320,36420936451720,11522754620343944,4561192273544,9710759726204552]
def data8b17 : Array ℕ := #[9622793293055624,37211478869640,168979777160,38001551525512,37864112572040,37692397766280,4698629162632,4750168770184,4685761005192,9719554074396296,10581571861661320,4599895213704,9728346409322120,173677397640,18220009096,9737146260440712,37795242100360,4668568553096,37829685724808,38035928041096,9693162037233288,2414069384,10643140083631752,38070103230088,37452064147080,972736136,155692222088,37142725838472,162889647752,36455245858440,37589234665096,4732988901000]
def data8b18 : Array ℕ := #[33279662280,4677156390536,36902241224328,36626960664200,37692313880200,37967208564360,41952736888456,4595566691976,152739432072,24633067144,145223239304,9737146931529352,9684366078428808,10854251148002952,38070069675656,9341318182127240,164684809864,4642844886664,37932915934856,36627363317384,4711514064520,9649181572122248,46282265249416,4561190209160,9455668867810952,193038304904,9728352314902152,10889434714785416,4698631227016,9737148542142088,1198451500992136,11232484624352904]
def data8b19 : Array ℕ := #[10748697092212360,9719555819226760,9578812693726856,26778486408,1056622216,9737148005271176,37761301792392,175422228104,9684369702307464,149920859784,9649186001307272,156497528456,41334530033288,9596408100996744,4750170834568,270414825096,37829769610888,38035793823368,36455447185032,4561206953608,261925553800,165758551688,4741578835592,4724449265288,36421020337800,4732990965384,9508445962815112,9719555148138120,9737147334182536,9710757981374088,9710759055115912,37932832048776]
def data8b20 : Array ℕ := #[36455363298952,9710754223277704,149803419272,37967074346632,9622793158837896,11038964403848840,20338099848,164282156680,37005387548296,11434792884815496,11461179419051656,4556895241864,36455262635656,218522896008,38070472328840,4711516128904,231877559944,9684370373396104,4677171070600,9728346275104392,37279997019784,37967275673224,24647747208,10977395645007496,9693161903015560,12830344,36420886120072,26258359944,9728351778031240,38035995149960,23559325320,180119848584]
def data8b21 : Array ℕ := #[4823233513096,9693167405942408,37451963483784,11047765865580168,150206072456,37829635393160,9719556087662216,20336035464,9666777382045320,39719739770504,9737148273706632,26780550792,9719554745484936,4698645907080,9675571730237064,261623563912,37451644716680,154350044808,164013721224,10607955845760648,38035911263880,36798776133256,18186454664,37967191787144,9701959472432776,9684370776049288,9570018882406024,4745873802888,4741580899976,4754463737480,4750185514632,9420483421980296]
def data8b22 : Array ℕ := #[9737142502344328,9719550316299912,24094131848,24096196232,4733005645448,2877548168,248587667080,37211545978504,37383227229832,10933415582549640,39513329682056,9596406356166280,20352779912,9877881869747848,37761201129096,36421087446664,2273560200,9701960814610056,153947391624,37383025903240,4556897306248,179314542216,37142373516936,37829836719752,9754738580702856,42433907443336,37417435973256,77551240,5166782662280,4711530808968,37760882361992,151397254792]
def data8b23 : Array ℕ := #[36902308333192,36627430426248,42537053767304,9649181437904520,10836660035700360,172335220360,36421003560584,9710759591986824,37932714608264,244292699784,9596407698343560,27852228232,9710754089059976,4677154326152,40028859975304,9737148407924360,43396114335368,10467218357405320,163208414856,37829752833672,175824881288,29521565832,9332522089105032,10607957590591112,4552600274568,164416374408,10739901536061064,37005286885000,26795230856,9701963364746888,9684365944211080,4745875867272]
def data8b24 : Array ℕ := #[37795208545928,10792679973242504,9570019687712392,10581572801185416,36798893573768,4728693933704,235853760136,4754465801864,40028776089224,4672895015112,11478774960539272,4741595580040,150323512968,171127260808,37004968117896,1180859063294088,160658278024,10476017268999816,4814595344008,170053518984,9570017406011016,39582367925896,144820586120,9895474055792264,9570018479752840,24110876296,9675573877720712,154249381512,2743322248,44014589625992,9587612544845448,9570018077099656]
def data8b25 : Array ℕ := #[11126929629038216,148847117960,4561225865424,4556911986312,10502404742760072,37211445315208,10132970312222344,19803362952,9737142368126600,160255624840,9420483287762568,9719555685009032,4720154297992,38070539437704,180254066312,9737147871053448,4677189982416,37142490957448,11593120814384776,11047766536668808,10264910768031368,989513352,9719550182082184,9587610800014984,4552602338952,39616627000968,37211126548104,9895475800622728,236055086728,10880639829722760,9921861126899336,36799128454792]
def data8b26 : Array ℕ := #[36799229118088,231458129544,4728695998088,11707472439592584,261506123400,42399614813832,9719554342831752,4578374277328,36902207669896,9508444217984648,36627329762952,9578814170121864,10994987696834184,167771817608,4552650573448,4745890547336,37795325986440,4625665017480,4754480481928,41300354844296,36798977459848,39582267262600,119457416,4556941346440,4681499592328,11206094063584904,261472568968,9666775637214856,37555025921672,36627010995848,142941537928,1]
def data8b27 : Array ℕ := #[9745942219245192,28976268936,1,146699634312,1,9992232823867016,1,9578815512299144,9622794635232904,11047765731362440,178643453576,11364423335331464,9684365809993352,22533817992,121592016,37142574843528,165087463048,43052282070664,1,1,36901888902792,10757494930065032,9675569985406600,164953245320,1,1,37382908462728,9728347751499400,4702959748744,1,167100728968,10731106785216136]
def data8b28 : Array ℕ := #[11821822588405384,36798843242120,1,1,24635201672,9701962022569608,36936550631048,9693163379410568,1176460865750664,5338581354120,150860383880,4651434821256,166563858056,37451611162248,9473261590726280,4728710678152,174885357192,4552617019016,38070438774408,179582977672,9675573609285256,36936349304456,18152904912,9526036806682248,9570018211317384,9649182914299528,261875222152,9728349093676680,38757297997448,9596408906303112,151934125704,176495969928]
def data8b29 : Array ℕ := #[10889436593833608,37142440625800,9693164721587848,37382874908296,143478408840,37795409872520,9622795977410184,38070120007304,98518664,4578420377224,4612780115592,1,1,1,10660734954030728,1,9895476203275912,1,5244092073608,9701963230529160,9675574280373896,10423241650390664,20340234376,1,37760848807560,9649184256476808,173006309000,1,1,36799044568712,1,1]
def data8b30 : Array ℕ := #[1,154131941000,235702765192,1,1,1,4617060440264,9710755565454984,9728351643813512,1,235736319624,9666777784698504,1,37795275654792,9693167271724680,144954803848,10810266522142344,11821822319969928,1,32740694224,10001030930155144,154098386568,9455668196722312,37142641952392,37004934563464,4599844914824,38860360435336,9455669270464136,37383277561480,9701960277739144,9446872506353288,41299935413896]
def data8b31 : Array ℕ := #[148041811592,42949202855560,231424575112,37898623305352,150055077512,142673102472,9948254372021896,9710756907632264,169650865800,10801473650345608,9420483153544840,4556907828872,37451728602760,721077896,36798960682632,37898421978760,40475536574088,9596407161472648,179884967560,28944849096,37142558066312,4758809003656,9895472310961800,165490116232,4642794587784,11126925065635464,4659999590024,37486306444936,1,9508444083766920,236105418376,24098330760]
def data8b32 : Array ℕ := #[9587609055184520,1,37795476981384,11469977659557512,1,37760966248072,9675574683027080,1,37486105118344,1,9719551658477192,1,1,11118132059621000,18775721608,9737143844521608,4681455589000,40922297058952,153410520712,37211092993672,23559362760,4964967433864,166026987144,10388055533471368,154501039752,158510794376,9710759457769096,888850056,9701961083045512,9587612679063176,10238519670392456,37795393095304]
def data8b33 : Array ℕ := #[11531549236971144,231743342216,4599846979208,30536550024,37451812488840,159047665288,9745940474414728,9596407966779016,9499649735575176,39066636306056,10722305055049352,687523464,9675569851188872,173140526728,9666773892384392,11601919725979272,9701958801344136,9737145186698888,36901855348360,143612626568,36626977441416,9719553000654472,231542015624,31073458384,9895478216541832,37005052003976,156631746184,176898623112,36936231863944,1219342322550408,4642796652168,4724398966408]
def data8b34 : Array ℕ := #[4612788541064,1179759585220744,3414419592,9420483019327112,10757494795847304,41884218738312,180002408072,1039845000,9596405685077640,157973923464,11346829672892040,9701959875085960,147102287496,9684367286388360,9526038148859528,9622797185369736,9728350301636232,9596406758819464,40097445234312,37761050134152,37451678271112,9473259845895816,9552425891055240,9895477008582280,4625660823176,9877879990699656,9737147736835720,37074039916168,9693165929547400,9719555550791304,36936198309512,42571480614536]
def data8b35 : Array ℕ := #[9666777516263048,37211210434184,44220748056200,9508443949549192,164819027592,36489874032264,25172067976,1,1,1,36489672705672,9666778187351688,4724401030792,9684368628565640,9948252492973704,9578814975428232,4599861659272,37383344670344,38345232795272,9649185464436360,1,166698075784,821741192,37417586968200,180925154952,1,10317686789293704,9728351509595784,9745944232511112,157437052552,231625901704,18102535816]
def data8b36 : Array ℕ := #[38070086452872,152068343432,36627094881928,9693167137506952,37760915916424,37417385641608,26258392712,19281172104,9526036404029064,24689727624,1177560410970320,37451879597704,37005135890056,165355898504,9948253164062344,9675569716971144,11047765597144712,197199054472,18605852296,36936600962696,38379357652616,37898304538248,4642811332232,9684371178702472,9622795440539272,37589385660040,9666778590004872,9710758115591816,9895472176744072,149820196488,36901972788872,152336778888]
def data8b37 : Array ℕ := #[11452384399771272,236172527240,9745942621898376,872072840,10352870758729352,37005001672328,37589184333448,38860427544200,10643142231115400,147907593864,11549141423015560,4561217472136,38001702520456,37898270983816,37864263566984,4681449293448,9587608920966792,159987189384,162671543944,9376502822651528,9578815780734600,261522900616,184163157640,9446871566829192,148444464776,165221680776,9693164184716936,146968069768,4724415710856,37864062240392,4578376373896,9948254237804168]
def data8b38 : Array ℕ := #[37761117243016,37451795711624,4694378202760,11232483953264264,162839316104,177301276296,18337416840,37692464875144,9710759323551368,9622796245845640,152202561160,9895478082324104,38482403313288,37485987677832,36627178768008,42296468489864,9578813499033224,37761033356936,9578814572775048,11786637411010184,37383244007048,9983436059756168,4698664818888,9728349362112136,37211294320264,4720103999112,38070203893384,43018090104456,37005202998920,9693164990023304,177569711752,36902056674952]
def data8b39 : Array ℕ := #[231491683976,31627106440,9719554208614024,9666773758166664,231693010568,9737146394658440,149937637000,37898673637000,9622793964144264,37382925239944,11214889753953928,9710756370761352,737855112,145508451976,11733861389747848,20394760328,9622795037886088,39066703414920,37005119112840,214378923656,145911105160,11689880521983624,37932983043720,176093316744,11320444615050888,3481528520,11601919591761544,148176029320,9728348154152584,37692263548552,4857542952584,9693162708321928]
def data8b40 : Array ℕ := #[36901922457224,36627044550280,37486356776584,9473259711678088,9693163782063752,37932781717128,165624333960,10132972728141448,231609124488,175573223048,151665690248,9719555416573576,36455514293896,38001501193864,9649184524912264,9737147602617992,145625892488,28925970056,653969032,37211361429128,37211160102536,9745942353462920,9745938729584264,9587608786749064,10168151194650248,9649183316952712,161463584392,38826134914696,9649182243210888,10942207112169096,9684369836525192,37039629846152]
def data8b41 : Array ℕ := #[4720106063496,38070287779464,235753096840,11074154278864520,9710757176067720,10132971520181896,192904087176,10766287264990856,9728347080410760,11760249668814472,41128455489160,4681451357832,11425996791793288,37211277543048,9719552463783560,148310247048,37417268201096,174482704008,9737144649827976,148578682504,36627245876872,36936668071560,197081613960,9948254908892808,11443590588450440,37967342782088,18001909896,10001031467026056,24129788104,4651384522376,4672909657736,38036062258824]
def data8b42 : Array ℕ := #[36902123783816,11628307602392712,4681466037896,43086792803976,150457730696,9710755968108168,9710754894366344,4857545016968,9657979007321736,9745944635164296,37589066892936,37967141455496,36902039897736,28928034440,197048059528,9666773623948936,42674308171400,10792679302153864,9745944098293384,38929465788040,4556930898120,180790937224,146565416584,9508445425944200,9684371044484744,4612729816712,4578370078344,41849842222728,38001383753352,22483519112,9745943024551560,11364424543291016]
def data8b43 : Array ℕ := #[9376502688433800,177435494024,37589033338504,162721875592,37863944799880,9570018613970568,38070153561736,9473259577460360,9745943427204744,9948248600659592,222817863304,40956321253000,38035860932232,9737145455134344,4625616782984,162805761672,10132972459705992,36421154555528,11285254740035208,90134152,147773376136,111106256,29513139848,4720120743560,9675571193366152,37863911245448,4642798786696,36627161990792,4651386586760,145760110216,2944915656,9684368091694728]
def data8b44 : Array ℕ := #[168442906248,19312592520,9719553269089928,37417637299848,36420953228936,36489555265160,169516648072,41231366932104,156363310728,168577123976,9719550987388552,36489924363912,9737143173432968,9737144247174792,9526036269811336,9719552061130376,37692146108040,9745944366728840,4634254952072,37898740745864,4625631463048,4883329500808,17951540872,10449629795239560,38070271002248,38070354888328,150088631944,10695918520813192,37829903828616,4578372142728,4612731881096,11549137530701448]
def data8b45 : Array ℕ := #[9675572535543432,37692112553608,9526036135593608,37829702502024,36936567408264,4758758704776,1177560427747528,9745938595366536,37486423885448,9684368897001096,22500300424,37589435991688,28942714504,261489346184,10590363391280776,28967917776,153007867528,10203335566739080,214227928712,41300103186056,38001752852104,192786646664,171932567176,22500263560,166832293512,179851413128,37864313898632,40716239292040,11118132730709640,9701961754134152,10933416253638280,10994989575882376]
def data8b46 : Array ℕ := #[36455195526792,172872091272,162688321160,197450712712,37382891685512,11786637276792456,36936248641160,9438076681766536,9446871298393736,9684366615299720,9684367689041544,37932630722184,4651401266824,18387748488,244426917512,85902984,22485583496,9376502554216072,37692515206792,36455312967304,192753092232,36455161972360,9745944500946568,9587612007974536,171529913992,9596408637867656,9745944769382024,175153792648,261606786696,11082944734742152,37932664276616,9446871432611464]
def data8b47 : Array ℕ := #[4685771528328,161866237576,163090974344,142404667016,38001350198920,166161204872,9728348556805768,10027415316907656,37417234646664,36489521710728,4758760769160,3282290312,37967024014984,4578386822792,37485954123400,143209973384,38035743491720,102680200,4612746561160,214630581896,145491674760,11329238292153992,235719542408,37898640082568,27315357320,36661672724104,4617075082888,163879503496,18725422728,44461064898184,37933033375368,266237298312]
def data8b48 : Array ℕ := #[11074154144646792,18727487112,37966990460552,169785083528,9420484093068936,36489991472776,38035709937288,154115163784,37898321315464,193155745416,4625614718600,148981335688,11417201504077448,9587610263144072,30536582792,1199551012619912,144686368392,37383009126024,42055849657992,9745938461148808,39410233689736,9745943964075656,32690361992,18370971272,11232484490135176,18188519048,36455564625544,167503382152,37486323222152,37486004455048,159718753928,163745285768]
def data8b49 : Array ℕ := #[39100945712776,37417704408712,10792679167936136,23020394120,11047766670886536,9587611605321352,36420835788424,10951005218457224,43258675381896,41677875758728,11294054725371528,176630187656,9666775100343944,44186304431752,37829585061512,43464699594376,4810300376712,11241275080230536,179717195400,17867692232,38757398660744,9649184390694536,9570016869140104,31073453704,9649183719605896,4758775449224,9754738714920584,36420802233992,197517821576,40063018387080,162403108488,156229093000]
def data8b50 : Array ℕ := #[37967393113736,9895473518921352,235836982920,9957046706947720,3953383560,37589503100552,38036112590472,37829551507080,32734365320,10994989710100104,9675573743502984,11170909557278344,1,1,10766291425740424,9666776442521224,1,40028608317064,18742167176,4737334167176,37657803146888,18238850696,38001819960968,9578816451823240,180388284040,36799111677576,9473261053855368,154232604296,37383093012104,163158083208,1,37864381007496]
def data8b51 : Array ℕ := #[38929432233608,1,1,11751452233614984,1,9763532526241416,147370722952,21946615432,1190754600835272,4617068828872,36489890809480,1,36798910350984,11830618547209864,9508446231250568,145089021576,81745544,158108141192,37692582315656,1184157463922312,9622796916934280,1,1,40440941954696,11399609452250760,37142709061256,36421204887176,1,18203199112,36489572042376,9675574951462536,153813173896]
def data8b52 : Array ℕ := #[11118130985879176,37829954160264,9701960009303688,1,1,1,1,36936215086728,37142507734664,11777836754585224,253016852104,9526037611988616,40475402356360,9693165661111944,261757781640,17985132680,235920869000,167906035336,10643143707510408,9728350033200776,37382958794376,1,1,145894327944,9596406893037192,37417603745416,4685794559624,9675571998672520,147639158408,1,1,1]
def data8b53 : Array ℕ := #[1]
def data8 : Blocks := #[data8b0,data8b1,data8b2,data8b3,data8b4,data8b5,data8b6,data8b7,data8b8,data8b9,data8b10,data8b11,data8b12,data8b13,data8b14,data8b15,data8b16,data8b17,data8b18,data8b19,data8b20,data8b21,data8b22,data8b23,data8b24,data8b25,data8b26,data8b27,data8b28,data8b29,data8b30,data8b31,data8b32,data8b33,data8b34,data8b35,data8b36,data8b37,data8b38,data8b39,data8b40,data8b41,data8b42,data8b43,data8b44,data8b45,data8b46,data8b47,data8b48,data8b49,data8b50,data8b51,data8b52,data8b53]
def db8 : Db := (1697,804,disp8,data8)
def r8b0 := chunk atoms db7 db8 7 0 8
def r8b8 := chunk atoms db7 db8 7 8 8
def r8b16 := chunk atoms db7 db8 7 16 8
def r8b24 := chunk atoms db7 db8 7 24 8
def r8b32 := chunk atoms db7 db8 7 32 8
def r8b40 := chunk atoms db7 db8 7 40 8
def r8b48 := chunk atoms db7 db8 7 48 8
def r8b56 := chunk atoms db7 db8 7 56 8
def r8b64 := chunk atoms db7 db8 7 64 8
def r8b72 := chunk atoms db7 db8 7 72 8
def r8b80 := chunk atoms db7 db8 7 80 8
def r8b88 := chunk atoms db7 db8 7 88 8
def r8b96 := chunk atoms db7 db8 7 96 8
def r8b104 := chunk atoms db7 db8 7 104 8
def r8b112 := chunk atoms db7 db8 7 112 8
def r8b120 := chunk atoms db7 db8 7 120 8
def r8b128 := chunk atoms db7 db8 7 128 8
def r8b136 := chunk atoms db7 db8 7 136 8
def r8b144 := chunk atoms db7 db8 7 144 8
def r8b152 := chunk atoms db7 db8 7 152 8
def r8b160 := chunk atoms db7 db8 7 160 8
def r8b168 := chunk atoms db7 db8 7 168 8
def r8b176 := chunk atoms db7 db8 7 176 8
def r8b184 := chunk atoms db7 db8 7 184 8
def r8b192 := chunk atoms db7 db8 7 192 8
def r8b200 := chunk atoms db7 db8 7 200 8
def r8b208 := chunk atoms db7 db8 7 208 8
def r8b216 := chunk atoms db7 db8 7 216 8
def r8b224 := chunk atoms db7 db8 7 224 8
def r8b232 := chunk atoms db7 db8 7 232 8
def r8b240 := chunk atoms db7 db8 7 240 8
def r8b248 := chunk atoms db7 db8 7 248 8
def r8b256 := chunk atoms db7 db8 7 256 8
def r8b264 := chunk atoms db7 db8 7 264 8
def r8b272 := chunk atoms db7 db8 7 272 8
def r8b280 := chunk atoms db7 db8 7 280 8
def r8b288 := chunk atoms db7 db8 7 288 8
def r8b296 := chunk atoms db7 db8 7 296 8
def r8b304 := chunk atoms db7 db8 7 304 8
def r8b312 := chunk atoms db7 db8 7 312 8
def r8b320 := chunk atoms db7 db8 7 320 8
def r8b328 := chunk atoms db7 db8 7 328 8
def r8b336 := chunk atoms db7 db8 7 336 8
def r8b344 := chunk atoms db7 db8 7 344 8
def r8b352 := chunk atoms db7 db8 7 352 8
def r8b360 := chunk atoms db7 db8 7 360 8
def r8b368 := chunk atoms db7 db8 7 368 8
def r8b376 := chunk atoms db7 db8 7 376 8
def r8b384 := chunk atoms db7 db8 7 384 8
def r8b392 := chunk atoms db7 db8 7 392 8
def r8b400 := chunk atoms db7 db8 7 400 8
def r8b408 := chunk atoms db7 db8 7 408 8
def r8b416 := chunk atoms db7 db8 7 416 8
def r8b424 := chunk atoms db7 db8 7 424 8
def r8b432 := chunk atoms db7 db8 7 432 8
def r8b440 := chunk atoms db7 db8 7 440 8
def r8b448 := chunk atoms db7 db8 7 448 8
def r8b456 := chunk atoms db7 db8 7 456 8
def r8b464 := chunk atoms db7 db8 7 464 8
def r8b472 := chunk atoms db7 db8 7 472 8
def r8b480 := chunk atoms db7 db8 7 480 8
def r8b488 := chunk atoms db7 db8 7 488 8
def r8b496 := chunk atoms db7 db8 7 496 8
def r8b504 := chunk atoms db7 db8 7 504 8
def r8b512 := chunk atoms db7 db8 7 512 8
def r8b520 := chunk atoms db7 db8 7 520 8
def r8b528 := chunk atoms db7 db8 7 528 8
def r8b536 := chunk atoms db7 db8 7 536 8
def r8b544 := chunk atoms db7 db8 7 544 8
def r8b552 := chunk atoms db7 db8 7 552 8
def r8b560 := chunk atoms db7 db8 7 560 8
def r8b568 := chunk atoms db7 db8 7 568 8
def r8b576 := chunk atoms db7 db8 7 576 8
def r8b584 := chunk atoms db7 db8 7 584 8
def r8b592 := chunk atoms db7 db8 7 592 8
def r8b600 := chunk atoms db7 db8 7 600 8
def r8b608 := chunk atoms db7 db8 7 608 8
def r8b616 := chunk atoms db7 db8 7 616 8
def r8b624 := chunk atoms db7 db8 7 624 8
def r8b632 := chunk atoms db7 db8 7 632 8
def r8b640 := chunk atoms db7 db8 7 640 8
def r8b648 := chunk atoms db7 db8 7 648 8
def r8b656 := chunk atoms db7 db8 7 656 8
def r8b664 := chunk atoms db7 db8 7 664 8
def r8b672 := chunk atoms db7 db8 7 672 8
def r8b680 := chunk atoms db7 db8 7 680 8
def r8b688 := chunk atoms db7 db8 7 688 8
def r8b696 := chunk atoms db7 db8 7 696 8
def r8b704 := chunk atoms db7 db8 7 704 8
def r8b712 := chunk atoms db7 db8 7 712 8
def r8b720 := chunk atoms db7 db8 7 720 8
def r8b728 := chunk atoms db7 db8 7 728 8
def r8b736 := chunk atoms db7 db8 7 736 8
def r8b744 := chunk atoms db7 db8 7 744 8
def r8b752 := chunk atoms db7 db8 7 752 8
def r8b760 := chunk atoms db7 db8 7 760 8
def r8b768 := chunk atoms db7 db8 7 768 8
def r8b776 := chunk atoms db7 db8 7 776 8
def r8b784 := chunk atoms db7 db8 7 784 8
def r8b792 := chunk atoms db7 db8 7 792 8
def r8b800 := chunk atoms db7 db8 7 800 8
def r8b808 := chunk atoms db7 db8 7 808 8
def r8b816 := chunk atoms db7 db8 7 816 8
def r8b824 := chunk atoms db7 db8 7 824 8
def r8b832 := chunk atoms db7 db8 7 832 8
def r8b840 := chunk atoms db7 db8 7 840 8
def r8b848 := chunk atoms db7 db8 7 848 8
def r8b856 := chunk atoms db7 db8 7 856 8
def r8b864 := chunk atoms db7 db8 7 864 8
def r8b872 := chunk atoms db7 db8 7 872 8
def r8b880 := chunk atoms db7 db8 7 880 8
def r8b888 := chunk atoms db7 db8 7 888 8
def r8b896 := chunk atoms db7 db8 7 896 8
def r8b904 := chunk atoms db7 db8 7 904 8
def r8b912 := chunk atoms db7 db8 7 912 8
def r8b920 := chunk atoms db7 db8 7 920 8
def r8b928 := chunk atoms db7 db8 7 928 8
def r8b936 := chunk atoms db7 db8 7 936 8
def r8b944 := chunk atoms db7 db8 7 944 8
def r8b952 := chunk atoms db7 db8 7 952 8
def r8b960 := chunk atoms db7 db8 7 960 8
def r8b968 := chunk atoms db7 db8 7 968 8
def r8b976 := chunk atoms db7 db8 7 976 8
def r8b984 := chunk atoms db7 db8 7 984 8
def r8b992 := chunk atoms db7 db8 7 992 8
def r8b1000 := chunk atoms db7 db8 7 1000 8
def r8b1008 := chunk atoms db7 db8 7 1008 8
def r8b1016 := chunk atoms db7 db8 7 1016 8
def r8b1024 := chunk atoms db7 db8 7 1024 8
def r8b1032 := chunk atoms db7 db8 7 1032 8
def r8b1040 := chunk atoms db7 db8 7 1040 8
def r8b1048 := chunk atoms db7 db8 7 1048 8
def r8b1056 := chunk atoms db7 db8 7 1056 8
def r8b1064 := chunk atoms db7 db8 7 1064 8
def r8b1072 := chunk atoms db7 db8 7 1072 8
def r8b1080 := chunk atoms db7 db8 7 1080 8
def r8b1088 := chunk atoms db7 db8 7 1088 8
def r8b1096 := chunk atoms db7 db8 7 1096 8
def r8b1104 := chunk atoms db7 db8 7 1104 8
def r8b1112 := chunk atoms db7 db8 7 1112 8
def r8b1120 := chunk atoms db7 db8 7 1120 8
def r8b1128 := chunk atoms db7 db8 7 1128 8
def r8b1136 := chunk atoms db7 db8 7 1136 8
def r8b1144 := chunk atoms db7 db8 7 1144 8
def r8b1152 := chunk atoms db7 db8 7 1152 8
def r8b1160 := chunk atoms db7 db8 7 1160 8
def r8b1168 := chunk atoms db7 db8 7 1168 8
def r8b1176 := chunk atoms db7 db8 7 1176 8
def r8b1184 := chunk atoms db7 db8 7 1184 8
def r8b1192 := chunk atoms db7 db8 7 1192 8
def r8b1200 := chunk atoms db7 db8 7 1200 8
def r8b1208 := chunk atoms db7 db8 7 1208 8
def r8b1216 := chunk atoms db7 db8 7 1216 8
def r8b1224 := chunk atoms db7 db8 7 1224 8
def r8b1232 := chunk atoms db7 db8 7 1232 8
def r8b1240 := chunk atoms db7 db8 7 1240 8
def r8b1248 := chunk atoms db7 db8 7 1248 8
def r8b1256 := chunk atoms db7 db8 7 1256 8
def r8b1264 := chunk atoms db7 db8 7 1264 8
def r8b1272 := chunk atoms db7 db8 7 1272 8
def r8b1280 := chunk atoms db7 db8 7 1280 8
def r8b1288 := chunk atoms db7 db8 7 1288 8
def r8b1296 := chunk atoms db7 db8 7 1296 8
def r8b1304 := chunk atoms db7 db8 7 1304 8
def r8b1312 := chunk atoms db7 db8 7 1312 8
def r8b1320 := chunk atoms db7 db8 7 1320 8
def r8b1328 := chunk atoms db7 db8 7 1328 8
def r8b1336 := chunk atoms db7 db8 7 1336 8
def r8b1344 := chunk atoms db7 db8 7 1344 8
def r8b1352 := chunk atoms db7 db8 7 1352 8
def r8b1360 := chunk atoms db7 db8 7 1360 8
def r8b1368 := chunk atoms db7 db8 7 1368 8
def r8b1376 := chunk atoms db7 db8 7 1376 8
def r8b1384 := chunk atoms db7 db8 7 1384 8
def r8b1392 := chunk atoms db7 db8 7 1392 8
def r8b1400 := chunk atoms db7 db8 7 1400 8
def r8b1408 := chunk atoms db7 db8 7 1408 8
def r8b1416 := chunk atoms db7 db8 7 1416 8
def r8b1424 := chunk atoms db7 db8 7 1424 8
def r8b1432 := chunk atoms db7 db8 7 1432 8
def r8b1440 := chunk atoms db7 db8 7 1440 8
def r8b1448 := chunk atoms db7 db8 7 1448 8
def r8b1456 := chunk atoms db7 db8 7 1456 8
def r8b1464 := chunk atoms db7 db8 7 1464 8
def r8b1472 := chunk atoms db7 db8 7 1472 8
def r8b1480 := chunk atoms db7 db8 7 1480 8
def r8b1488 := chunk atoms db7 db8 7 1488 8
def r8b1496 := chunk atoms db7 db8 7 1496 8
def r8b1504 := chunk atoms db7 db8 7 1504 8
def r8b1512 := chunk atoms db7 db8 7 1512 8
def r8b1520 := chunk atoms db7 db8 7 1520 8
def r8b1528 := chunk atoms db7 db8 7 1528 8
def r8b1536 := chunk atoms db7 db8 7 1536 8
def r8b1544 := chunk atoms db7 db8 7 1544 8
def r8b1552 := chunk atoms db7 db8 7 1552 8
def r8b1560 := chunk atoms db7 db8 7 1560 8
def r8b1568 := chunk atoms db7 db8 7 1568 8
def r8b1576 := chunk atoms db7 db8 7 1576 8
def r8b1584 := chunk atoms db7 db8 7 1584 8
def r8b1592 := chunk atoms db7 db8 7 1592 8
def r8b1600 := chunk atoms db7 db8 7 1600 8
def r8b1608 := chunk atoms db7 db8 7 1608 8
def r8b1616 := chunk atoms db7 db8 7 1616 8
def r8b1624 := chunk atoms db7 db8 7 1624 8
def r8b1632 := chunk atoms db7 db8 7 1632 8
def r8b1640 := chunk atoms db7 db8 7 1640 8
def r8b1648 := chunk atoms db7 db8 7 1648 8
def r8b1656 := chunk atoms db7 db8 7 1656 8
def r8b1664 := chunk atoms db7 db8 7 1664 8
def r8b1672 := chunk atoms db7 db8 7 1672 8
def r8b1680 := chunk atoms db7 db8 7 1680 8
def r8b1688 := chunk atoms db7 db8 7 1688 8
def r8b1696 := chunk atoms db7 db8 7 1696 1
def j8b0 := joinRange r8b0 r8b8
def j8b1 := joinRange r8b16 r8b24
def j8b2 := joinRange r8b32 r8b40
def j8b3 := joinRange r8b48 r8b56
def j8b4 := joinRange r8b64 r8b72
def j8b5 := joinRange r8b80 r8b88
def j8b6 := joinRange r8b96 r8b104
def j8b7 := joinRange r8b112 r8b120
def j8b8 := joinRange r8b128 r8b136
def j8b9 := joinRange r8b144 r8b152
def j8b10 := joinRange r8b160 r8b168
def j8b11 := joinRange r8b176 r8b184
def j8b12 := joinRange r8b192 r8b200
def j8b13 := joinRange r8b208 r8b216
def j8b14 := joinRange r8b224 r8b232
def j8b15 := joinRange r8b240 r8b248
def j8b16 := joinRange r8b256 r8b264
def j8b17 := joinRange r8b272 r8b280
def j8b18 := joinRange r8b288 r8b296
def j8b19 := joinRange r8b304 r8b312
def j8b20 := joinRange r8b320 r8b328
def j8b21 := joinRange r8b336 r8b344
def j8b22 := joinRange r8b352 r8b360
def j8b23 := joinRange r8b368 r8b376
def j8b24 := joinRange r8b384 r8b392
def j8b25 := joinRange r8b400 r8b408
def j8b26 := joinRange r8b416 r8b424
def j8b27 := joinRange r8b432 r8b440
def j8b28 := joinRange r8b448 r8b456
def j8b29 := joinRange r8b464 r8b472
def j8b30 := joinRange r8b480 r8b488
def j8b31 := joinRange r8b496 r8b504
def j8b32 := joinRange r8b512 r8b520
def j8b33 := joinRange r8b528 r8b536
def j8b34 := joinRange r8b544 r8b552
def j8b35 := joinRange r8b560 r8b568
def j8b36 := joinRange r8b576 r8b584
def j8b37 := joinRange r8b592 r8b600
def j8b38 := joinRange r8b608 r8b616
def j8b39 := joinRange r8b624 r8b632
def j8b40 := joinRange r8b640 r8b648
def j8b41 := joinRange r8b656 r8b664
def j8b42 := joinRange r8b672 r8b680
def j8b43 := joinRange r8b688 r8b696
def j8b44 := joinRange r8b704 r8b712
def j8b45 := joinRange r8b720 r8b728
def j8b46 := joinRange r8b736 r8b744
def j8b47 := joinRange r8b752 r8b760
def j8b48 := joinRange r8b768 r8b776
def j8b49 := joinRange r8b784 r8b792
def j8b50 := joinRange r8b800 r8b808
def j8b51 := joinRange r8b816 r8b824
def j8b52 := joinRange r8b832 r8b840
def j8b53 := joinRange r8b848 r8b856
def j8b54 := joinRange r8b864 r8b872
def j8b55 := joinRange r8b880 r8b888
def j8b56 := joinRange r8b896 r8b904
def j8b57 := joinRange r8b912 r8b920
def j8b58 := joinRange r8b928 r8b936
def j8b59 := joinRange r8b944 r8b952
def j8b60 := joinRange r8b960 r8b968
def j8b61 := joinRange r8b976 r8b984
def j8b62 := joinRange r8b992 r8b1000
def j8b63 := joinRange r8b1008 r8b1016
def j8b64 := joinRange r8b1024 r8b1032
def j8b65 := joinRange r8b1040 r8b1048
def j8b66 := joinRange r8b1056 r8b1064
def j8b67 := joinRange r8b1072 r8b1080
def j8b68 := joinRange r8b1088 r8b1096
def j8b69 := joinRange r8b1104 r8b1112
def j8b70 := joinRange r8b1120 r8b1128
def j8b71 := joinRange r8b1136 r8b1144
def j8b72 := joinRange r8b1152 r8b1160
def j8b73 := joinRange r8b1168 r8b1176
def j8b74 := joinRange r8b1184 r8b1192
def j8b75 := joinRange r8b1200 r8b1208
def j8b76 := joinRange r8b1216 r8b1224
def j8b77 := joinRange r8b1232 r8b1240
def j8b78 := joinRange r8b1248 r8b1256
def j8b79 := joinRange r8b1264 r8b1272
def j8b80 := joinRange r8b1280 r8b1288
def j8b81 := joinRange r8b1296 r8b1304
def j8b82 := joinRange r8b1312 r8b1320
def j8b83 := joinRange r8b1328 r8b1336
def j8b84 := joinRange r8b1344 r8b1352
def j8b85 := joinRange r8b1360 r8b1368
def j8b86 := joinRange r8b1376 r8b1384
def j8b87 := joinRange r8b1392 r8b1400
def j8b88 := joinRange r8b1408 r8b1416
def j8b89 := joinRange r8b1424 r8b1432
def j8b90 := joinRange r8b1440 r8b1448
def j8b91 := joinRange r8b1456 r8b1464
def j8b92 := joinRange r8b1472 r8b1480
def j8b93 := joinRange r8b1488 r8b1496
def j8b94 := joinRange r8b1504 r8b1512
def j8b95 := joinRange r8b1520 r8b1528
def j8b96 := joinRange r8b1536 r8b1544
def j8b97 := joinRange r8b1552 r8b1560
def j8b98 := joinRange r8b1568 r8b1576
def j8b99 := joinRange r8b1584 r8b1592
def j8b100 := joinRange r8b1600 r8b1608
def j8b101 := joinRange r8b1616 r8b1624
def j8b102 := joinRange r8b1632 r8b1640
def j8b103 := joinRange r8b1648 r8b1656
def j8b104 := joinRange r8b1664 r8b1672
def j8b105 := joinRange r8b1680 r8b1688
def j8b106 := joinRange j8b0 j8b1
def j8b107 := joinRange j8b2 j8b3
def j8b108 := joinRange j8b4 j8b5
def j8b109 := joinRange j8b6 j8b7
def j8b110 := joinRange j8b8 j8b9
def j8b111 := joinRange j8b10 j8b11
def j8b112 := joinRange j8b12 j8b13
def j8b113 := joinRange j8b14 j8b15
def j8b114 := joinRange j8b16 j8b17
def j8b115 := joinRange j8b18 j8b19
def j8b116 := joinRange j8b20 j8b21
def j8b117 := joinRange j8b22 j8b23
def j8b118 := joinRange j8b24 j8b25
def j8b119 := joinRange j8b26 j8b27
def j8b120 := joinRange j8b28 j8b29
def j8b121 := joinRange j8b30 j8b31
def j8b122 := joinRange j8b32 j8b33
def j8b123 := joinRange j8b34 j8b35
def j8b124 := joinRange j8b36 j8b37
def j8b125 := joinRange j8b38 j8b39
def j8b126 := joinRange j8b40 j8b41
def j8b127 := joinRange j8b42 j8b43
def j8b128 := joinRange j8b44 j8b45
def j8b129 := joinRange j8b46 j8b47
def j8b130 := joinRange j8b48 j8b49
def j8b131 := joinRange j8b50 j8b51
def j8b132 := joinRange j8b52 j8b53
def j8b133 := joinRange j8b54 j8b55
def j8b134 := joinRange j8b56 j8b57
def j8b135 := joinRange j8b58 j8b59
def j8b136 := joinRange j8b60 j8b61
def j8b137 := joinRange j8b62 j8b63
def j8b138 := joinRange j8b64 j8b65
def j8b139 := joinRange j8b66 j8b67
def j8b140 := joinRange j8b68 j8b69
def j8b141 := joinRange j8b70 j8b71
def j8b142 := joinRange j8b72 j8b73
def j8b143 := joinRange j8b74 j8b75
def j8b144 := joinRange j8b76 j8b77
def j8b145 := joinRange j8b78 j8b79
def j8b146 := joinRange j8b80 j8b81
def j8b147 := joinRange j8b82 j8b83
def j8b148 := joinRange j8b84 j8b85
def j8b149 := joinRange j8b86 j8b87
def j8b150 := joinRange j8b88 j8b89
def j8b151 := joinRange j8b90 j8b91
def j8b152 := joinRange j8b92 j8b93
def j8b153 := joinRange j8b94 j8b95
def j8b154 := joinRange j8b96 j8b97
def j8b155 := joinRange j8b98 j8b99
def j8b156 := joinRange j8b100 j8b101
def j8b157 := joinRange j8b102 j8b103
def j8b158 := joinRange j8b104 j8b105
def j8b159 := joinRange j8b106 j8b107
def j8b160 := joinRange j8b108 j8b109
def j8b161 := joinRange j8b110 j8b111
def j8b162 := joinRange j8b112 j8b113
def j8b163 := joinRange j8b114 j8b115
def j8b164 := joinRange j8b116 j8b117
def j8b165 := joinRange j8b118 j8b119
def j8b166 := joinRange j8b120 j8b121
def j8b167 := joinRange j8b122 j8b123
def j8b168 := joinRange j8b124 j8b125
def j8b169 := joinRange j8b126 j8b127
def j8b170 := joinRange j8b128 j8b129
def j8b171 := joinRange j8b130 j8b131
def j8b172 := joinRange j8b132 j8b133
def j8b173 := joinRange j8b134 j8b135
def j8b174 := joinRange j8b136 j8b137
def j8b175 := joinRange j8b138 j8b139
def j8b176 := joinRange j8b140 j8b141
def j8b177 := joinRange j8b142 j8b143
def j8b178 := joinRange j8b144 j8b145
def j8b179 := joinRange j8b146 j8b147
def j8b180 := joinRange j8b148 j8b149
def j8b181 := joinRange j8b150 j8b151
def j8b182 := joinRange j8b152 j8b153
def j8b183 := joinRange j8b154 j8b155
def j8b184 := joinRange j8b156 j8b157
def j8b185 := joinRange j8b158 r8b1696
def j8b186 := joinRange j8b159 j8b160
def j8b187 := joinRange j8b161 j8b162
def j8b188 := joinRange j8b163 j8b164
def j8b189 := joinRange j8b165 j8b166
def j8b190 := joinRange j8b167 j8b168
def j8b191 := joinRange j8b169 j8b170
def j8b192 := joinRange j8b171 j8b172
def j8b193 := joinRange j8b173 j8b174
def j8b194 := joinRange j8b175 j8b176
def j8b195 := joinRange j8b177 j8b178
def j8b196 := joinRange j8b179 j8b180
def j8b197 := joinRange j8b181 j8b182
def j8b198 := joinRange j8b183 j8b184
def j8b199 := joinRange j8b186 j8b187
def j8b200 := joinRange j8b188 j8b189
def j8b201 := joinRange j8b190 j8b191
def j8b202 := joinRange j8b192 j8b193
def j8b203 := joinRange j8b194 j8b195
def j8b204 := joinRange j8b196 j8b197
def j8b205 := joinRange j8b198 j8b185
def j8b206 := joinRange j8b199 j8b200
def j8b207 := joinRange j8b201 j8b202
def j8b208 := joinRange j8b203 j8b204
def j8b209 := joinRange j8b206 j8b207
def j8b210 := joinRange j8b208 j8b205
def j8b211 := joinRange j8b209 j8b210
theorem valid8 : validDb atoms db8 8 := nextDb valid7 j8b211
def disp9b0 : Array ℕ := #[26,0,0,18,0,0,0,31,0,5,7,1,17,0,2,3,0,1,14,6,1,6,2]
def disp9 : Blocks := #[disp9b0]
def data9b0 : Array ℕ := #[148712900232,144283715208,1023067784,148176029320,147907593864,145357457032,142270449288,148578682504,586860168,69158536,147639158408,144149497480,71222920,838518408,119457416,687523464,148041811592,146296981128,146431198856,144552150664,1,553305736,704300680,922404488,1,1,143075755656,142404667016,637191816,143746844296,85902984,905627272]
def data9b1 : Array ℕ := #[754632328,771409544,146162763400,603637384,148444464776,142538884744,146028545672,147773376136,955958920,147504940680,145089021576,147236505224,148310247048,570082952,146833852040]
def data9 : Blocks := #[data9b0,data9b1]
def db9 : Db := (47,23,disp9,data9)
def r9b0 := chunk atoms db8 db9 8 0 1
def r9b1 := chunk atoms db8 db9 8 1 1
def r9b2 := chunk atoms db8 db9 8 2 1
def r9b3 := chunk atoms db8 db9 8 3 1
def r9b4 := chunk atoms db8 db9 8 4 1
def r9b5 := chunk atoms db8 db9 8 5 1
def r9b6 := chunk atoms db8 db9 8 6 1
def r9b7 := chunk atoms db8 db9 8 7 1
def r9b8 := chunk atoms db8 db9 8 8 1
def r9b9 := chunk atoms db8 db9 8 9 1
def r9b10 := chunk atoms db8 db9 8 10 1
def r9b11 := chunk atoms db8 db9 8 11 1
def r9b12 := chunk atoms db8 db9 8 12 1
def r9b13 := chunk atoms db8 db9 8 13 1
def r9b14 := chunk atoms db8 db9 8 14 1
def r9b15 := chunk atoms db8 db9 8 15 1
def r9b16 := chunk atoms db8 db9 8 16 1
def r9b17 := chunk atoms db8 db9 8 17 1
def r9b18 := chunk atoms db8 db9 8 18 1
def r9b19 := chunk atoms db8 db9 8 19 1
def r9b20 := chunk atoms db8 db9 8 20 1
def r9b21 := chunk atoms db8 db9 8 21 1
def r9b22 := chunk atoms db8 db9 8 22 1
def r9b23 := chunk atoms db8 db9 8 23 1
def r9b24 := chunk atoms db8 db9 8 24 1
def r9b25 := chunk atoms db8 db9 8 25 1
def r9b26 := chunk atoms db8 db9 8 26 1
def r9b27 := chunk atoms db8 db9 8 27 1
def r9b28 := chunk atoms db8 db9 8 28 1
def r9b29 := chunk atoms db8 db9 8 29 1
def r9b30 := chunk atoms db8 db9 8 30 1
def r9b31 := chunk atoms db8 db9 8 31 1
def r9b32 := chunk atoms db8 db9 8 32 1
def r9b33 := chunk atoms db8 db9 8 33 1
def r9b34 := chunk atoms db8 db9 8 34 1
def r9b35 := chunk atoms db8 db9 8 35 1
def r9b36 := chunk atoms db8 db9 8 36 1
def r9b37 := chunk atoms db8 db9 8 37 1
def r9b38 := chunk atoms db8 db9 8 38 1
def r9b39 := chunk atoms db8 db9 8 39 1
def r9b40 := chunk atoms db8 db9 8 40 1
def r9b41 := chunk atoms db8 db9 8 41 1
def r9b42 := chunk atoms db8 db9 8 42 1
def r9b43 := chunk atoms db8 db9 8 43 1
def r9b44 := chunk atoms db8 db9 8 44 1
def r9b45 := chunk atoms db8 db9 8 45 1
def r9b46 := chunk atoms db8 db9 8 46 1
def j9b0 := joinRange r9b0 r9b1
def j9b1 := joinRange r9b2 r9b3
def j9b2 := joinRange r9b4 r9b5
def j9b3 := joinRange r9b6 r9b7
def j9b4 := joinRange r9b8 r9b9
def j9b5 := joinRange r9b10 r9b11
def j9b6 := joinRange r9b12 r9b13
def j9b7 := joinRange r9b14 r9b15
def j9b8 := joinRange r9b16 r9b17
def j9b9 := joinRange r9b18 r9b19
def j9b10 := joinRange r9b20 r9b21
def j9b11 := joinRange r9b22 r9b23
def j9b12 := joinRange r9b24 r9b25
def j9b13 := joinRange r9b26 r9b27
def j9b14 := joinRange r9b28 r9b29
def j9b15 := joinRange r9b30 r9b31
def j9b16 := joinRange r9b32 r9b33
def j9b17 := joinRange r9b34 r9b35
def j9b18 := joinRange r9b36 r9b37
def j9b19 := joinRange r9b38 r9b39
def j9b20 := joinRange r9b40 r9b41
def j9b21 := joinRange r9b42 r9b43
def j9b22 := joinRange r9b44 r9b45
def j9b23 := joinRange j9b0 j9b1
def j9b24 := joinRange j9b2 j9b3
def j9b25 := joinRange j9b4 j9b5
def j9b26 := joinRange j9b6 j9b7
def j9b27 := joinRange j9b8 j9b9
def j9b28 := joinRange j9b10 j9b11
def j9b29 := joinRange j9b12 j9b13
def j9b30 := joinRange j9b14 j9b15
def j9b31 := joinRange j9b16 j9b17
def j9b32 := joinRange j9b18 j9b19
def j9b33 := joinRange j9b20 j9b21
def j9b34 := joinRange j9b22 r9b46
def j9b35 := joinRange j9b23 j9b24
def j9b36 := joinRange j9b25 j9b26
def j9b37 := joinRange j9b27 j9b28
def j9b38 := joinRange j9b29 j9b30
def j9b39 := joinRange j9b31 j9b32
def j9b40 := joinRange j9b33 j9b34
def j9b41 := joinRange j9b35 j9b36
def j9b42 := joinRange j9b37 j9b38
def j9b43 := joinRange j9b39 j9b40
def j9b44 := joinRange j9b41 j9b42
def j9b45 := joinRange j9b44 j9b43
theorem valid9 : validDb atoms db9 9 := nextDb valid8 j9b45
def disp10b0 : Array ℕ := #[0]
def disp10 : Blocks := #[disp10b0]
def data10b0 : Array ℕ := #[3851912,1]
def data10 : Blocks := #[data10b0]
def db10 : Db := (2,1,disp10,data10)
def r10b0 := chunk atoms db9 db10 9 0 1
def r10b1 := chunk atoms db9 db10 9 1 1
def j10b0 := joinRange r10b0 r10b1
theorem valid10 : validDb atoms db10 10 := nextDb valid9 j10b0
def inputs : List W := [aw6,aw3,aw4,aw2,aw5,aw1,aw0]
theorem rootDead : dead 10 inputs := found_dead valid10 (by decide +kernel)
theorem noBuild (h : build basicOps goal 10 inputs.toFinset) : False := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hn : inputs.Nodup := by decide +kernel
  have hnd : ws.Nodup := hn.filter _
  have run : live basicOps goal 10 ws.toFinset := eq.symm ▸ hl
  have cover := cuts_full run
  have only : inputs.sublists.filter (fun s => cuts s == -1) = [inputs] := by decide +kernel
  have mem : ws ∈ inputs.sublists.filter (fun s => cuts s == -1) :=
    List.mem_filter.mpr ⟨List.mem_sublists.mpr (List.filter_sublist ..),by simpa using cover⟩
  rw [only,List.mem_singleton] at mem
  exact rootDead hn (mem ▸ run)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Fk (x : Fin 7 → Bool) := (((268435406 * 2^50 + 914793542729472) * 2^50 + 277076930199552) : ℕ).testBit (tableIndex x)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem lowerM (C : Circuit) (ok : ∀ g ∈ C.gates, legal g)
    (eval : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Fk x) : 10 < C.size := by
  by_contra! cap
  have hr : represents inputs.toFinset inputs := fun z hz => .inr (.inr (List.mem_toFinset.mpr hz))
  have sample : ∀ k : Fin 96, Fk (fun i : Fin 7 => bit k (inputs.getD i.val 0)) = bit k goal := by decide +kernel
  have run := compile C.gates C.output ok inputs inputs.toFinset hr (by
    intro k
    let x (i : Fin 7) := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [inputs]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn,List.getElem_map,x,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt,Option.getD_some]
    change C.eval (inputs.map (bit k)) = _
    rw [← same,eval]
    exact sample k)
  have pad {a b : ℕ} (le : a ≤ b) (p : build basicOps goal a inputs.toFinset) : build basicOps goal b inputs.toFinset := by
    induction le with
    | refl => exact p
    | step _ ih => exact Or.inl ih
  exact noBuild (pad cap run)

end PEqualNP.Outside.V_meta_102314__k11_aux.Mono

namespace PEqualNP.Outside.V_meta_102314__k11_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [16, 15]⟩], 17⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem upper : HasCircuitSize 7 Signed.Fk 11 := by
  refine ⟨witness,?_,by decide +kernel,by decide +kernel⟩
  simp [FanInTwo,witness]

theorem lower (t : ℕ) (h : HasCircuitSize 7 Signed.Fk t) : 11 ≤ t := by
  obtain ⟨C,ok,size,eval⟩ := h
  have signed := Signed.lowerS C ok eval
  by_contra! smaller
  have cap : C.gates.length ≤ 10 := by change C.size ≤ 10; omega
  have bound : Signed.binaryCost C.gates ≤ C.gates.length := List.length_filter_le _ _
  have eq : (C.gates.filter Signed.isBinary).length = C.gates.length := by
    change Signed.binaryCost C.gates = C.gates.length
    omega
  have allBinary := List.length_filter_eq_length_iff.mp eq
  have mono := Mono.lowerM C (by
    intro g hg
    obtain ⟨op,arity⟩ := ok g hg
    refine ⟨?_,arity⟩
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    rcases op with ha | ho | hn
    · exact Or.inl ha
    · exact Or.inr ho
    · have real := allBinary g hg
      simp [Signed.isBinary,hn] at real) eval
  omega

end PEqualNP.Outside.V_meta_102314__k11_aux

theorem PEqualNP.Outside.V_meta_102314__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (((268435406 * 2^50 + 914793542729472) * 2^50 + 277076930199552) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (((268435406 * 2^50 + 914793542729472) * 2^50 + 277076930199552) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102314__k11_aux.upper, PEqualNP.Outside.V_meta_102314__k11_aux.lower⟩
