import Mathlib
import PEqualNP.Defs

-- The signed circuit search is adapted from L_meta_15189.
namespace PEqualNP.Outside.L_meta_84037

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

abbrev W := BitVec 682

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 341 := ((x >>> 341) ^^^ x).setWidth 341
def cuts (ws : List W) : BitVec 341 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 341) ++ (0 : BitVec 341)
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

def differs (i : Fin 341) (w : W) : Prop :=
  w.getLsbD (341+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 341) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra fail
  have ha : ¬ differs i a := fun h => fail (.inl h)
  have hb : ¬ differs i b := fun h => fail (.inr h)
  apply hd
  unfold differs at ha hb
  have ha' : a.getLsbD (341 + i.val) = a.getLsbD i.val := Classical.byContradiction ha
  have hb' : b.getLsbD (341 + i.val) = b.getLsbD i.val := Classical.byContradiction hb
  have hi : 341+i.val < 682 := by omega
  have hi' : i.val < 682 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha', hb']

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 341) :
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
  change (cuts ws)[j] = (BitVec.allOnes 341)[j]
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
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

set_option maxRecDepth 100000 in
theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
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
  · change reachable av (BitVec.allOnes 682 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 682)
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

private def bit (k : Fin 682) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 682) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 682) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change ((0 : BitVec 682))[k.val] = false; simp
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

def Fk (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (3903383688 * 2 ^ 32 + 3903367296) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)


abbrev State := ℕ × List W

def branches (extra : ℕ) (a b : W) (r : List W) : List State :=
  (ops a b).flatMap fun w =>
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
  simp only [List.any_append, any_guard]
  generalize (extra != 0) = b₁
  cases b₁ <;> simp [Bool.or_assoc, Bool.and_assoc]

def children (extra : ℕ) (ws : List W) : List State :=
  (pairs ws).flatMap fun (a,b,r) => branches extra a b r


-- A circuit without spare wire uses can only combine disjoint subcircuits.

theorem tightPotential {α : Type} [DecidableEq α] {ops : α → α → Finset α}
    (wt : α → ℕ) (sub : ∀ a b z, z ∈ ops a b → wt z ≤ wt a + wt b)
    {g : α} {k : ℕ} {s : Finset α} (run : live ops g k s) (tight : s.card = k+1) :
    wt g ≤ ∑ v ∈ s, wt v := by
  induction k generalizing s with
  | zero => change s = {g} at run; simp [run]
  | succ k ih =>
    rcases run with skip | ⟨a,ha,b,hb,ne,z,op,fresh,r,rfl,tail⟩
    · have sz := live_card skip; omega
    · have nz : z ∉ r := fun h => fresh (by simp [h])
      have card := live_card tail
      rw [Finset.card_insert_of_notMem nz] at card
      have h1 := Finset.card_insert_le a (insert b r)
      have h2 := Finset.card_insert_le b r
      have na : a ∉ insert b r := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      have nb : b ∉ r := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        have := Finset.card_insert_le a r
        omega
      have recur := ih tail (by rw [Finset.card_insert_of_notMem nz]; omega)
      rw [Finset.sum_insert nz] at recur
      rw [Finset.sum_insert na, Finset.sum_insert nb]
      have := sub a b z op
      omega

-- The six observations form two triples. A wire constant on each triple has weight zero.
-- A wire insensitive to either selected change has weight at most one.
def fewA (v : Fin 6 → Bool) := (v 0 == v 2) && (v 3 == v 5)
def fewB (v : Fin 6 → Bool) := (v 0 == v 1) && (v 3 == v 4)
def weight6 (b : Fin 6 → Bool) : ℕ :=
  if fewA b && fewB b then 0
  else if fewA b || fewB b then 1
  else if (b 0 == b 4) && (b 0 == b 5) && (b 1 == b 2) && (b 1 == b 3) && (b 0 != b 1)
    then 3 else 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weight6Law : ∀ a b : Fin 6 → Bool,
    weight6 (fun j => a j && b j) ≤ weight6 a + weight6 b ∧
    weight6 (fun j => a j || b j) ≤ weight6 a + weight6 b ∧
    weight6 (fun j => a j && !b j) ≤ weight6 a + weight6 b ∧
    weight6 (fun j => b j && !a j) ≤ weight6 a + weight6 b := by decide +kernel

def weightAt (q : Fin 6 → Fin 682) (a : W) := weight6 (fun i => a[(q i).val])

theorem weightAtLaw (q : Fin 6 → Fin 682) (a b z : W) (h : z ∈ basicOps a b) :
    weightAt q z ≤ weightAt q a + weightAt q b := by
  have hw := weight6Law (fun i => a[(q i).val]) (fun i => b[(q i).val])
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · simpa [weightAt] using hw.1
  · simpa [weightAt] using hw.2.1
  · simpa [weightAt] using hw.2.2.1
  · simpa [weightAt] using hw.2.2.2


abbrev Lane := BitVec 35

def coords (i : Fin 35) : Fin 6 → Fin 682 :=
  ![⟨i,by omega⟩,⟨376+i,by omega⟩,⟨411+i,by omega⟩,
    ⟨341+i,by omega⟩,⟨35+i,by omega⟩,⟨70+i,by omega⟩]

def stripe (v : W) (n : ℕ) : Lane := (v >>> n).setWidth 35

def planeA (v : W) : Lane :=
  ~~~((stripe v 0 ^^^ stripe v 411) ||| (stripe v 341 ^^^ stripe v 70))

def planeB (v : W) : Lane :=
  ~~~((stripe v 0 ^^^ stripe v 376) ||| (stripe v 341 ^^^ stripe v 35))

theorem nXor (a b : Bool) : (!(a ^^ b)) = (a == b) := by cases a <;> cases b <;> rfl

theorem aPlane (i : Fin 35) (v : W) : (planeA v).getLsbD i =
    fewA (fun j => v[(coords i j).val]) := by
  simp (disch := omega) [planeA,stripe,fewA,coords,BitVec.getLsbD_eq_getElem,i.isLt]
  exact congrArg₂ (fun x y : Bool => x && y) (nXor ..) (nXor ..)
theorem bPlane (i : Fin 35) (v : W) : (planeB v).getLsbD i =
    fewB (fun j => v[(coords i j).val]) := by
  simp (disch := omega) [planeB,stripe,fewB,coords,BitVec.getLsbD_eq_getElem,i.isLt]
  exact congrArg₂ (fun x y : Bool => x && y) (nXor ..) (nXor ..)

-- Each bit position carries an independent six-row test. The three masks track sums at most zero, one and two.
def counts : List W → Lane × Lane × Lane
  | [] => (-1,-1,-1)
  | a :: ws =>
    let (z,u,t) := counts ws
    let A := planeA a
    let B := planeB a
    let none := A &&& B
    let one := A ||| B
    (z &&& none,(u &&& none) ||| (z &&& one),(t &&& none) ||| (u &&& one))

theorem counts_ok (i : Fin 35) (ws : List W) :
    let c := counts ws
    let s := (ws.map (weightAt (coords i))).sum
    (c.1.getLsbD i = true → s ≤ 0) ∧
    (c.2.1.getLsbD i = true → s ≤ 1) ∧
    (c.2.2.getLsbD i = true → s ≤ 2) := by
  induction ws with
  | nil => simp
  | cons a ws ih =>
    dsimp only at ih ⊢
    have hz (h : (planeA a &&& planeB a).getLsbD i = true) : weightAt (coords i) a = 0 := by
      simp only [BitVec.getLsbD_and,aPlane,bPlane] at h
      simp [weightAt,weight6,h]
    have hu (h : (planeA a ||| planeB a).getLsbD i = true) : weightAt (coords i) a ≤ 1 := by
      simp only [BitVec.getLsbD_or,aPlane,bPlane] at h
      unfold weightAt weight6
      split <;> simp [h]
    simp only [counts,List.map_cons,List.sum_cons]
    constructor
    · intro h
      rw [BitVec.getLsbD_and, Bool.and_eq_true] at h
      obtain ⟨r,s⟩ := h
      have := ih.1 r
      have := hz s
      omega
    constructor
    · intro h
      rw [BitVec.getLsbD_or,Bool.or_eq_true] at h
      rcases h with h|h <;> rw [BitVec.getLsbD_and, Bool.and_eq_true] at h
      · obtain ⟨r,s⟩ := h; have := ih.2.1 r; have := hz s; omega
      · obtain ⟨r,s⟩ := h; have := ih.1 r; have := hu s; omega
    · intro h
      rw [BitVec.getLsbD_or,Bool.or_eq_true] at h
      rcases h with h|h <;> rw [BitVec.getLsbD_and, Bool.and_eq_true] at h
      · obtain ⟨r,s⟩ := h; have := ih.2.2 r; have := hz s; omega
      · obtain ⟨r,s⟩ := h; have := ih.2.1 r; have := hu s; omega

set_option maxRecDepth 100000 in
theorem goal_three (g : W) (hg : g = goal ∨ g = ~~~goal) (i : Fin 35) :
    weightAt (coords i) g = 3 := by
  have all : ∀ j : Fin 35, weightAt (coords j) goal = 3 ∧
      weightAt (coords j) (~~~goal) = 3 := by decide +kernel
  rcases hg with rfl|rfl
  · exact (all i).1
  · exact (all i).2

theorem clear_if_live {g : W} (hg : g = goal ∨ g = ~~~goal) {k e : ℕ} {ws : List W}
    (hn : ws.Nodup) (room : e+ws.length = k+1) (h : live basicOps g k ws.toFinset) :
    (e == 0 && (counts ws).2.2 != 0) = false := by
  by_cases he : e = 0
  · subst e
    suffices hz : (counts ws).2.2 = 0 by simp [hz]
    apply BitVec.eq_of_getElem_eq
    intro j hj
    let i : Fin 35 := ⟨j,hj⟩
    have small := (counts_ok i ws).2.2
    have card : ws.toFinset.card = k+1 := by rw [List.toFinset_card_of_nodup hn]; omega
    have lb := tightPotential (weightAt (coords i)) (weightAtLaw (coords i)) h card
    rw [goal_three g hg i, List.sum_toFinset _ hn] at lb
    change 3 ≤ (ws.map (weightAt (coords i))).sum at lb
    have zero : (counts ws).2.2.getLsbD i = false := by
      cases hbit : (counts ws).2.2.getLsbD i with
      | false => rfl
      | true => have := small hbit; omega
    simpa [i,BitVec.getLsbD_eq_getElem,hj] using zero
  · simp [he]


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def fast : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => if extra == 0 && (counts ws).2.2 != 0 then false else (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (fast k) a b r)


set_option maxRecDepth 100000 in
theorem fast_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    fast n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [fast, singleton_list hn h]
  | succ k ih =>
    have guard := clear_if_live hg hn room h
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rw [fast, if_neg (by rw [guard]; decide)]
      rcases hg with rfl | rfl <;> simp [singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (fast k) a b r = true := by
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
        apply dispatch_complete (k := k) (extra := extra) (fast k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [fast, guard, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def fastSearch (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && fast n (n+1-ws.length) ws

set_option maxRecDepth 100000 in
theorem fastSearch_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : fastSearch n inputs = true := by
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
    by simp [sz, cuts_full hg hl', fast_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

theorem boundFromFast {budget : ℕ} (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : fastSearch budget inputs = false)
    (sample : ∀ k : Fin 682, Fk (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) :
    budget < binaryCost gs := by
  by_contra hnot
  have low : binaryCost gs ≤ budget := Nat.le_of_not_lt hnot
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 682) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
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
  exact Bool.noConfusion (reject.symm.trans (fastSearch_complete ht budget inputs nd (lift low run)))



open PEqualNP.CircuitLowerBounds
theorem fast_layer (k e : ℕ) (ws : List W) :
    fast (k+1) e ws = (if e == 0 && (counts ws).2.2 != 0 then false else
    ((ws == [goal] || ws == [~~~goal]) || (children e ws).any (fun x => fast k x.1 x.2))) := by
  rw [fast]
  split
  · rfl
  · simp only [children,List.any_flatMap]
    apply congrArg (fun z => (ws == [goal] || ws == [~~~goal]) || z)
    apply congrArg (List.any (pairs ws))
    funext ⟨a,b,r⟩
    exact branch_eq ..


def col0 : W := ((((((((((65536*2^60+68853825536)*2^60+137975824640)*2^60+576461027449766214)*2^60+12385762263695360)*2^60+1572164188782591)*2^60+864761496662442015)*2^60+1152921504069976127)*2^60+1152640098349350975)*2^60+1152920282236397568)*2^60+582362914729475077)

def col1 : W := (((((((((((524297*2^60+478864962115807232)*2^60+48084608531206144)*2^60+46629607065691461)*2^60+813648862378985439)*2^60+409773465650955815)*2^60+506540471447715839)*2^60+1152921504070041599)*2^60+1152921504070041599)*2^60+1152921504606846975)*2^60+1152921504322629144)*2^60+720012989600628405)

def col2 : W := (((((((((((1398496*2^60+21016683822273963)*2^60+432391042249207211)*2^60+432436525737793962)*2^60+585562971672146246)*2^60+755532701704810776)*2^60+44470847280267263)*2^60+864761497199247391)*2^60+1152921504606781503)*2^60+1152640098349350975)*2^60+1152920282520615399)*2^60+1015271429735693647)

def col3 : W := (((((((((((2517874*2^60+792690544353517261)*2^60+814377541604232909)*2^60+813603544044933171)*2^60+410676457314754080)*2^60+1067354376743028988)*2^60+750460666422214687)*2^60+1152851170222407648)*2^60+35958445454655424)*2^60+72057525352005568)*2^60+35994847969859583)*2^60+1147203699357961210)

def col4 : W := (((((((((((3902908*2^60+1005358660483868529)*2^60+1004793511431665521)*2^60+1005284305959673916)*2^60+503417450419706041)*2^60+798048699856471115)*2^60+644131294946525152)*2^60+34359738367)*2^60+1116892724767752191)*2^60+1080863910602473471)*2^60+1116906698207982071)*2^60+571915041556756330)

def col5 : W := (((((((((((4190687*2^60+143267456958727040)*2^60+108139202075458558)*2^60+143129059758571008)*2^60+54069592404658176)*2^60+18257596764257232)*2^60+1006627084484739071)*2^60+1152921470247108608)*2^60+17179869183)*2^60+1152921504573292544)*2^60+34628642985967)*2^60+303959168374538653)

def col6 : W := (((((((((((4193823*2^60+1044623456621624318)*2^60+143622124890489728)*2^60+108192013362495488)*2^60+504508762922491936)*2^60+37384473411588)*2^60+2199023255551)*2^60+1152921504606846975)*2^60+1152921487426977792)*2^60+0)*2^60+586400466961)*2^60+220781935432040514)

def state0 : State := (2, [col0, col1, col2, col3, col4, col5, col6])

def col7 : W := (((((((((((1922793*2^60+499881645938015659)*2^60+480475581926587819)*2^60+479065994827660783)*2^60+822750806601365471)*2^60+1152920405092071231)*2^60+549439154539200511)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)

def state1 : State := (2, [col7, col1, col2, col3, col4, col5, col6])

def col8 : W := (((((((((((524297*2^60+478864962115741696)*2^60+48084539677380608)*2^60+46629469089866821)*2^60+237187834929219225)*2^60+397387703387260455)*2^60+504968307258933248)*2^60+288160007407599584)*2^60+65472)*2^60+281406257496000)*2^60+1222086231576)*2^60+137650074871153328)

def state2 : State := (2, [col8, col1, col2, col3, col4, col5, col6])

def col9 : W := (((((((((((1398496*2^60+21016683822208427)*2^60+432390973395381675)*2^60+432436387761969322)*2^60+9101944222380032)*2^60+743146939441115416)*2^60+42898683091484672)*2^60+536805376)*2^60+536805376)*2^60+0)*2^60+284217831)*2^60+432908515006218570)

def state3 : State := (2, [col9, col1, col2, col3, col4, col5, col6])

def col10 : W := ((((((((((144116292016670720*2^60+2322177418330112)*2^60+140738629730305)*2^60+72620562278516224)*2^60+324259183941648420)*2^60+144682398653595679)*2^60+1152851169685602272)*2^60+35958444917850048)*2^60+72057525352005568)*2^60+35994847685641752)*2^60+714295184351742640)

def state4 : State := (2, [col10, col1, col3, col2, col4, col5, col6])

def col11 : W := (((((((((((3042171*2^60+1127439214452653773)*2^60+860139972717108941)*2^60+860092412480894327)*2^60+1151704757415223295)*2^60+1152868658452336383)*2^60+1112318739216334847)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)

def state5 : State := (2, [col11, col1, col3, col2, col4, col5, col6])

def col12 : W := (((((((((((524297*2^60+334748670099136512)*2^60+45762431112876032)*2^60+46488868435961156)*2^60+741028300100469215)*2^60+85514281709307395)*2^60+361858072794120160)*2^60+70334384439327)*2^60+1116963059152191551)*2^60+1080863979254841407)*2^60+1116926656636987392)*2^60+5717805248885765)

def state6 : State := (2, [col12, col1, col3, col2, col4, col5, col6])

def col13 : W := (((((((((((2517874*2^60+648574252336846541)*2^60+812055364185902797)*2^60+813462805415202866)*2^60+338055895036237856)*2^60+743095192801380568)*2^60+605778267768619008)*2^60+536805376)*2^60+536805376)*2^60+0)*2^60+284217831)*2^60+432908515006218570)

def state7 : State := (2, [col13, col1, col3, col2, col4, col5, col6])

def col14 : W := (((((((((((524296*2^60+333618353618821120)*2^60+45198861441961984)*2^60+45361726610219012)*2^60+164426466375762073)*2^60+72915214181336067)*2^60+2061601079264)*2^60+33822932991)*2^60+1116892724230946815)*2^60+1080863910602473471)*2^60+1116906697923764240)*2^60+139006526550537760)

def state8 : State := (2, [col14, col1, col4, col2, col3, col5, col6])

def col15 : W := (((((((((((3902909*2^60+1150605268980854641)*2^60+1007679258520909681)*2^60+1006552186415146365)*2^60+1152639846422929407)*2^60+1134906951326090863)*2^60+1150669704793161727)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)

def state9 : State := (2, [col15, col1, col4, col2, col3, col5, col6])

def col16 : W := (((((((((((1*2^60+145246608496986112)*2^60+2885747089244160)*2^60+1267880455472449)*2^60+649222396003223366)*2^60+336858251469619748)*2^60+506538409846636575)*2^60+1152921470247108608)*2^60+36028779839094784)*2^60+72057594004373504)*2^60+36014806398864904)*2^60+581006463050090645)

def state10 : State := (2, [col16, col1, col4, col2, col3, col5, col6])

def col17 : W := (((((((((((3378612*2^60+671740306865047409)*2^60+959594649989703537)*2^60+959922579349454904)*2^60+338990984043943968)*2^60+725133485675135048)*2^60+644129233345445888)*2^60+536805376)*2^60+536805376)*2^60+0)*2^60+284217831)*2^60+432908515006218570)

def state11 : State := (2, [col17, col1, col4, col2, col3, col5, col6])

def col18 : W := (((((((((((524297*2^60+46236817896374272)*2^60+36046389238566912)*2^60+46206980605387776)*2^60+18023194602504192)*2^60+224300380553728)*2^60+360290031790718975)*2^60+1152921470247108608)*2^60+16643063807)*2^60+1152921504573292544)*2^60+34628358768136)*2^60+15165841981046933)

def state12 : State := (2, [col18, col1, col5, col2, col3, col4, col6])

def col19 : W := (((((((((((4190687*2^60+575895601178160000)*2^60+120177421368097790)*2^60+143551686218874693)*2^60+849695260181139423)*2^60+427806762034659319)*2^60+1152877524141735935)*2^60+1152921504070041599)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1008806315994120125)

def state13 : State := (2, [col19, col1, col5, col2, col3, col4, col6])

def col20 : W := ((((((((((432628144219432960*2^60+12038219292639232)*2^60+422626460303685)*2^60+795625667776481247)*2^60+409549165270402087)*2^60+146250439656996864)*2^60+33822932991)*2^60+1152921487426977792)*2^60+33554431)*2^60+1152886875963861008)*2^60+704847147619581472)

def state14 : State := (2, [col20, col1, col5, col2, col3, col4, col6])

def col21 : W := (((((((((((3666390*2^60+97030639062352768)*2^60+72092812836891646)*2^60+96922079153183232)*2^60+36046397802153984)*2^60+18033296383703504)*2^60+646337052694020096)*2^60+0)*2^60+536805376)*2^60+0)*2^60+284217831)*2^60+288793326393491720)

def state15 : State := (2, [col21, col1, col5, col2, col3, col4, col6])

def col22 : W := (((((((((((524297*2^60+442765795949815808)*2^60+47873295737421824)*2^60+36063981592412160)*2^60+216207983665741824)*2^60+2200096997380)*2^60+2061601079295)*2^60+1152921504070041599)*2^60+1152921487426977792)*2^60+0)*2^60+586397321232)*2^60+76666746819313664)

def state16 : State := (2, [col22, col1, col6, col2, col3, col4, col5])

def col23 : W := (((((((((((4193823*2^60+1080722622787615742)*2^60+143833437684274048)*2^60+118757638835774789)*2^60+1101949641635735551)*2^60+409808650027370023)*2^60+506540608869892095)*2^60+1152921504606846975)*2^60+1152921504070041599)*2^60+1152921504606846975)*2^60+1152921504325774873)*2^60+864128178213355255)

def state17 : State := (2, [col23, col1, col6, col2, col3, col4, col5])

def col24 : W := ((((((((((36099166165991424*2^60+211312793784320)*2^60+10565625473279301)*2^60+597440878713243615)*2^60+409771265553958435)*2^60+506538409846636544)*2^60+0)*2^60+16643063807)*2^60+1152921504606846975)*2^60+1152920917925307912)*2^60+643346242781314741)

def state18 : State := (2, [col24, col1, col6, col2, col3, col4, col5])

def col25 : W := (((((((((((3669526*2^60+601857660671808510)*2^60+95748829153067904)*2^60+72128031770083328)*2^60+288300779256750112)*2^60+35184376414208)*2^60+137422176256)*2^60+536805376)*2^60+0)*2^60+0)*2^60+3145729)*2^60+144115188612726850)

def state19 : State := (2, [col25, col1, col6, col2, col3, col4, col5])

def col26 : W := (((((((((((279136*2^60+38001887417481)*2^60+144115240156531849)*2^60+144115293310947362)*2^60+9011646693412864)*2^60+743094093286604824)*2^60+2297979285274655)*2^60+864691162814808064)*2^60+35958445454589952)*2^60+71776119094509568)*2^60+35993625883628007)*2^60+1009553624486807882)

def state20 : State := (2, [col26, col2, col3, col1, col4, col5, col6])

def col27 : W := (((((((((((3637234*2^60+813669226288373743)*2^60+1102653343696908271)*2^60+1101924776471779771)*2^60+987227782293487462)*2^60+1079792985161234940)*2^60+792633534417207295)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)

def state21 : State := (2, [col27, col2, col3, col1, col4, col5, col6])

def col28 : W := (((((((((((1119360*2^60+20978681934856482)*2^60+288275802092675362)*2^60+288321232426846600)*2^60+576551324978733382)*2^60+12438608418205952)*2^60+42172867994992608)*2^60+70334384439327)*2^60+1116963059152191551)*2^60+1080863979254841407)*2^60+1116926656636987392)*2^60+5717805248885765)

def state22 : State := (2, [col28, col2, col3, col1, col4, col5, col6])

def col29 : W := (((((((((((2238738*2^60+792652542466099780)*2^60+670262301447701060)*2^60+669488250733985809)*2^60+401664810621341216)*2^60+324260283456424164)*2^60+748162687136940032)*2^60+288160007407599584)*2^60+65472)*2^60+281406257496000)*2^60+1222086231576)*2^60+137650074871153328)

def state23 : State := (2, [col29, col2, col3, col1, col4, col5, col6])

def col30 : W := (((((((((((1115296*2^60+18718086018385185)*2^60+288274631511516449)*2^60+288318886837764136)*2^60+9101761552044032)*2^60+725132386161410056)*2^60+40648944862117856)*2^60+34359672863)*2^60+1116892724767686719)*2^60+1080863910602211391)*2^60+1116906595128766951)*2^60+434264968833086794)

def state24 : State := (2, [col30, col2, col4, col1, col3, col5, col6])

def col31 : W := (((((((((((4186108*2^60+1007657258287757307)*2^60+1148909922169356283)*2^60+1149401944859703742)*2^60+1079878660539808255)*2^60+828449015399871835)*2^60+647953197364674559)*2^60+864761497199312895)*2^60+1152921504606846975)*2^60+1152640098349613055)*2^60+1152920385599830519)*2^60+1152921502459363183)

def state25 : State := (2, [col31, col2, col4, col1, col3, col5, col6])

def col32 : W := (((((((((((283200*2^60+2298597803888778)*2^60+144116410737690762)*2^60+144117638900029826)*2^60+576461210120102214)*2^60+30400315543400720)*2^60+3821902418149407)*2^60+864761462839574528)*2^60+36028779839094784)*2^60+71776187747139584)*2^60+36013687391848448)*2^60+581006460902606853)

def state26 : State := (2, [col32, col2, col4, col1, col3, col5, col6])

def col33 : W := (((((((((((2787612*2^60+986640574465483344)*2^60+716518879920149072)*2^60+716965419121909780)*2^60+494315688867662009)*2^60+72916313695061059)*2^60+603482350084407296)*2^60+65504)*2^60+65472)*2^60+262080)*2^60+103079215120)*2^60+137650072723669536)

def state27 : State := (2, [col33, col2, col4, col1, col3, col5, col6])

def col34 : W := (((((((((((1396928*2^60+20451534844461440)*2^60+35218798946730)*2^60+90271631104000)*2^60+17600778207232)*2^60+18032196871024912)*2^60+42856764210692095)*2^60+864761462839574528)*2^60+17179803711)*2^60+1152640098316058624)*2^60+33406556754407)*2^60+294670491995603213)

def state28 : State := (2, [col34, col2, col5, col1, col3, col4, col6])

def col35 : W := (((((((((((4192255*2^60+143832605936539563)*2^60+540495025525719039)*2^60+575475313865260970)*2^60+639614963298597190)*2^60+755758101598043096)*2^60+1008241167554314239)*2^60+1152921504606781471)*2^60+1152921504606846975)*2^60+1152921504606584895)*2^60+1152921504606846959)*2^60+1024560106114629087)

def state29 : State := (2, [col35, col2, col5, col1, col3, col4, col6])

def col36 : W := (((((((((((1568*2^60+565148977812523)*2^60+432355823450260481)*2^60+432346254106689962)*2^60+585545370893939014)*2^60+737500504833785864)*2^60+1614083069575168)*2^60+34359672863)*2^60+1152921487426977792)*2^60+33292351)*2^60+1152886875963860992)*2^60+720600937740090434)

def state30 : State := (2, [col36, col2, col5, col1, col3, col4, col6])

def col37 : W := (((((((((((2793759*2^60+122815922114265600)*2^60+108103983276511828)*2^60+143038788127467008)*2^60+54051991626450944)*2^60+225399893232320)*2^60+963770320274046976)*2^60+288160007407534080)*2^60+65472)*2^60+281406257233920)*2^60+1222086231560)*2^60+9288676378935440)

def state31 : State := (2, [col37, col2, col5, col1, col3, col4, col6])

def col38 : W := (((((((((((1398272*2^60+20875396577776042)*2^60+45133752959360)*2^60+70437463719936)*2^60+70403103989760)*2^60+35184376414208)*2^60+2199006494719)*2^60+864761497199247391)*2^60+1152921487426977792)*2^60+0)*2^60+549759027201)*2^60+148724341394112578)

def state32 : State := (3, [col38, col2, col1, col3, col4, col5])

def state33 : State := (2, [col38, col2, col6, col1, col3, col4, col5])

def col39 : W := (((((((((((4194047*2^60+1044764743866122239)*2^60+575968033386737579)*2^60+540558101636569514)*2^60+1090001331490648422)*2^60+755534901801808156)*2^60+44470847297028095)*2^60+1152921504606846975)*2^60+1152921504606781503)*2^60+1152640098349350975)*2^60+1152920319162055159)*2^60+1087329023773621583)

def state34 : State := (2, [col39, col2, col6, col1, col3, col4, col5])

def col40 : W := (((((((((((224*2^60+141287244497921)*2^60+432345908496247851)*2^60+432366088274074026)*2^60+585492568568156486)*2^60+755497517328396568)*2^60+44468648273772544)*2^60+0)*2^60+17179803711)*2^60+1152640098349350975)*2^60+1152919732761588198)*2^60+866547088341581069)

def state35 : State := (3, [col40, col2, col1, col3, col4, col5])

def state36 : State := (2, [col40, col2, col6, col1, col3, col4, col5])

def col41 : W := (((((((((((2795551*2^60+1023748060043848276)*2^60+143576991137530368)*2^60+108121575898775552)*2^60+504438359818502176)*2^60+2200096997380)*2^60+16760832)*2^60+288160007407599584)*2^60+0)*2^60+0)*2^60+36641439760)*2^60+72057594037927936)

def state37 : State := (2, [col41, col2, col6, col1, col3, col4, col5])

def col42 : W := (((((((((((2230576*2^60+648518621219292737)*2^60+666814219827562049)*2^60+667095694837809200)*2^60+337774374425499680)*2^60+725080639520899144)*2^60+603528529555996672)*2^60+34359738336)*2^60+17179869120)*2^60+33554368)*2^60+107658400247)*2^60+570701111924638570)

def state38 : State := (2, [col42, col3, col4, col1, col2, col5, col6])

def col43 : W := (((((((((((4190206*2^60+1149530583618093053)*2^60+1152356833208336381)*2^60+1151792155166797887)*2^60+576319533308960441)*2^60+1140322437078600959)*2^60+791063431812743167)*2^60+1152851170222407679)*2^60+1152851153042538495)*2^60+1152921435920924671)*2^60+1152901438519441407)*2^60+1148417628990078970)

def state39 : State := (2, [col43, col3, col4, col1, col2, col5, col6])

def col44 : W := (((((((((((287298*2^60+144171923134224524)*2^60+147563321776670860)*2^60+146507849207123971)*2^60+72902082889254400)*2^60+342273737222129844)*2^60+146932136866218015)*2^60+1152851135862669312)*2^60+35958428274786304)*2^60+72057525318451200)*2^60+35994740311459336)*2^60+576502587433322640)

def state40 : State := (2, [col44, col3, col4, col1, col2, col5, col6])

def col45 : W := (((((((((((1672332*2^60+356840039264575792)*2^60+337979291604103472)*2^60+338188611121864716)*2^60+165643075994206361)*2^60+72968060335571971)*2^60+40602765390528480)*2^60+31)*2^60+1116892707587883071)*2^60+1080863910568919103)*2^60+1116906590549581824)*2^60+1213929632117760)

def state41 : State := (2, [col45, col3, col4, col1, col2, col5, col6])

def col46 : W := (((((((((((2515282*2^60+72111298862645888)*2^60+72057628397685452)*2^60+92323912934756352)*2^60+36028805613881344)*2^60+18015635477891280)*2^60+605736348904570911)*2^60+1152851135862669312)*2^60+17179869120)*2^60+72057525318451200)*2^60+1230960383983)*2^60+298259024144499096)

def state42 : State := (2, [col46, col3, col5, col1, col2, col4, col6])

def col47 : W := (((((((((((4193279*2^60+863846702449598413)*2^60+850459115282006015)*2^60+864408690868747827)*2^60+428717244105530912)*2^60+1067596338029394940)*2^60+1151351402002382847)*2^60+1152921504606846944)*2^60+35958445454655487)*2^60+1152921504606846912)*2^60+36028245652461567)*2^60+1152903843588000767)

def state43 : State := (2, [col47, col3, col5, col1, col2, col4, col6])

def col48 : W := (((((((((((2592*2^60+720579245490871373)*2^60+742319913206547457)*2^60+721279631110176819)*2^60+374647651700872736)*2^60+1049338741265137708)*2^60+144724317517643776)*2^60+34359738336)*2^60+35958428274786304)*2^60+33554368)*2^60+35993617009475600)*2^60+848944675213462114)

def state44 : State := (2, [col48, col3, col5, col1, col2, col4, col6])

def col49 : W := (((((((((((1675405*2^60+71156158096081152)*2^60+36081573677773106)*2^60+50805146823814656)*2^60+18040786790776832)*2^60+241961286365952)*2^60+400890735580168160)*2^60+70334384439296)*2^60+63)*2^60+1080863979254841344)*2^60+33397682601984)*2^60+5700144230039557)

def state45 : State := (2, [col49, col3, col5, col1, col2, col4, col6])

def col50 : W := (((((((((((2517522*2^60+720632399888685772)*2^60+93449756698739328)*2^60+72057663092948992)*2^60+360288021730295840)*2^60+131076)*2^60+2199023239199)*2^60+1152851170222407648)*2^60+35958428274786304)*2^60+0)*2^60+36644585489)*2^60+216207967022743618)

def state46 : State := (2, [col50, col3, col6, col1, col2, col4, col5])

def col51 : W := (((((((((((4194175*2^60+1116681601086455807)*2^60+864549909795983309)*2^60+849737894314479667)*2^60+554897198506950176)*2^60+1067391761216309500)*2^60+750460666422231039)*2^60+1152921504606846975)*2^60+1152921504606846912)*2^60+72057525352005568)*2^60+35995397725741055)*2^60+1151777667767258106)

def state47 : State := (2, [col51, col3, col6, col1, col2, col4, col5])

def col52 : W := (((((((((((352*2^60+72058144464831489)*2^60+720927784905493581)*2^60+741545880951984179)*2^60+50388435584458240)*2^60+1067354376742897912)*2^60+750458467398975488)*2^60+0)*2^60+17179869120)*2^60+72057525352005568)*2^60+35994811325274094)*2^60+930995732335217592)

def state48 : State := (2, [col52, col3, col6, col1, col2, col4, col5])

def col53 : W := (((((((((((1676301*2^60+323991056732938546)*2^60+50172368191750400)*2^60+36134350269546496)*2^60+144220741192196096)*2^60+37384473280512)*2^60+16352)*2^60+70334384439327)*2^60+1116963059152191488)*2^60+0)*2^60+549755881472)*2^60+4573968409296896)

def state49 : State := (2, [col53, col3, col6, col1, col2, col4, col5])

def col54 : W := (((((((((((3899804*2^60+139823107098542848)*2^60+108139167615054704)*2^60+139747927940685824)*2^60+54069583814723584)*2^60+31954556698688)*2^60+644087314481414112)*2^60+0)*2^60+17179869183)*2^60+1080863910568919040)*2^60+13434958696935)*2^60+299420106275946760)

def state50 : State := (2, [col54, col4, col5, col1, col2, col3, col6])

def col55 : W := (((((((((((4193791*2^60+1008803010344052721)*2^60+1004793545892069375)*2^60+1008665437777559100)*2^60+503417459009640633)*2^60+816274342064029659)*2^60+1006671064949850111)*2^60+1152921504606846975)*2^60+1116892724767752191)*2^60+1152921504606846975)*2^60+1116927891892271103)*2^60+576454103655348223)

def state51 : State := (2, [col55, col4, col5, col1, col2, col3, col6])

def col56 : W := (((((((((((3104*2^60+865535553385325681)*2^60+896654343816610817)*2^60+865536378018988092)*2^60+449347866604982457)*2^60+798016745299772427)*2^60+43980465111040)*2^60+34359738367)*2^60+1116892707587883008)*2^60+33554431)*2^60+1116893263249285136)*2^60+272494935280809570)

def state52 : State := (2, [col56, col4, col5, col1, col2, col3, col6])

def col57 : W := (((((((((((290883*2^60+3444349860184192)*2^60+34460403854)*2^60+3381131817885184)*2^60+8589934592)*2^60+18225642207558544)*2^60+362539770003324959)*2^60+1152921470247108608)*2^60+0)*2^60+72057594004373504)*2^60+21193684289032)*2^60+4539062098591893)

def state53 : State := (2, [col57, col4, col5, col1, col2, col3, col6])

def col58 : W := (((((((((((3902492*2^60+897061163194442608)*2^60+139679758194574080)*2^60+108191944173158400)*2^60+432451117344948256)*2^60+35185450024960)*2^60+2199023255520)*2^60+34359738367)*2^60+1116892707587883008)*2^60+0)*2^60+584118698001)*2^60+216243151394832450)

def state54 : State := (2, [col58, col4, col6, col1, col2, col3, col5])

def col59 : W := (((((((((((4194239*2^60+1152920953911050239)*2^60+1008735878127581169)*2^60+1005284375149011004)*2^60+575475095997249721)*2^60+798050898879857743)*2^60+644131294946525183)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1080863910602473471)*2^60+1116906700489751031)*2^60+576453825593964394)

def state55 : State := (2, [col59, col4, col6, col1, col2, col3, col5])

def col60 : W := (((((((((((416*2^60+108297497289425921)*2^60+865113753237091441)*2^60+897092361786515516)*2^60+70966333074757785)*2^60+798013514406446155)*2^60+644129095923269632)*2^60+0)*2^60+17179869183)*2^60+1080863910602473471)*2^60+1116906114089284070)*2^60+355671890161923880)

def state56 : State := (2, [col60, col4, col6, col1, col2, col3, col5])

def col61 : W := (((((((((((291331*2^60+147562293427181710)*2^60+3942366695915648)*2^60+69189337088)*2^60+72057645577543680)*2^60+2199023386628)*2^60+31)*2^60+1152921470247108608)*2^60+36028779839094784)*2^60+0)*2^60+2281768960)*2^60+4538784037208064)

def state57 : State := (2, [col61, col4, col6, col1, col2, col3, col5])

def col62 : W := (((((((((((4190239*2^60+34969409107788672)*2^60+108139202075427712)*2^60+108192013295386624)*2^60+0)*2^60+0)*2^60+2199023255551)*2^60+1152921470247108608)*2^60+0)*2^60+0)*2^60+36644585473)*2^60+4609152743636992)

def state58 : State := (2, [col62, col5, col6, col1, col2, col3, col4])

def col63 : W := (((((((((((4194271*2^60+1152921504472562686)*2^60+143622124890520574)*2^60+143129059825679872)*2^60+558578355327150112)*2^60+18294981237668820)*2^60+1006627084484739071)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504573292544)*2^60+35178398867455)*2^60+520131951062942175)

def state59 : State := (3, [col63, col5, col1, col2, col3, col4])

def state60 : State := (2, [col63, col5, col6, col1, col2, col3, col4])

def col64 : W := (((((((((((448*2^60+108298047850938368)*2^60+30846)*2^60+34937046463184384)*2^60+54069592404658176)*2^60+18257596764257232)*2^60+1006624885461483520)*2^60+0)*2^60+17179869183)*2^60+1152921504573292544)*2^60+34591998400494)*2^60+299350015630901661)

def state61 : State := (2, [col64, col5, col6, col1, col2, col3, col4])

def col65 : W := (((((((((((3584*2^60+1009654047513835646)*2^60+35482922815062016)*2^60+67108864)*2^60+504508762922491936)*2^60+37384473411588)*2^60+0)*2^60+34359738367)*2^60+1152921487426977792)*2^60+0)*2^60+549755881488)*2^60+216172782688403522)

def state62 : State := (3, [col65, col5, col1, col2, col3, col4])

def state63 : State := (2, [col65, col5, col6, col1, col2, col3, col4])

def checkChild (t : State) := fast 7 t.1 t.2
def rest7 (s : State) (i : ℕ) := ((children s.1 s.2).drop i).any checkChild
def span7 (s : State) (i n : ℕ) := (((children s.1 s.2).drop i).take n).any checkChild

theorem restJoin (s : State) (i n : ℕ) (h : span7 s i n = false)
    (t : rest7 s (i+n) = false) : rest7 s i = false := by
  have split : rest7 s i = (span7 s i n || rest7 s (i+n)) := by
    unfold rest7 span7
    rw [← List.drop_drop, ← List.any_append, List.take_append_drop]
  rw [split,h,t]
  rfl

theorem rootBranch (s : State) (e : (s.1 == 0) = false)
    (no : (s.2 == [goal] || s.2 == [~~~goal]) = false)
    (h : rest7 s 0 = false) : fast 8 s.1 s.2 = false := by
  rw [fast_layer]
  have guard : (s.1 == 0 && (counts s.2).2.2 != 0) = false := by rw [e]; rfl
  simp only [guard,Bool.false_eq_true,↓reduceIte,no,Bool.false_or]
  have fn : checkChild = (fun x => fast 7 x.1 x.2) := rfl
  simpa only [rest7,List.drop_zero,fn] using h




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_0 : span7 state0 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_13 : span7 state0 13 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_24 : span7 state0 24 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_38 : span7 state0 38 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_55 : span7 state0 55 44 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_99 : span7 state0 99 29 = false := by decide +kernel

theorem rejectBranch0 : fast 8 state0.1 state0.2 = false := by
  apply rootBranch state0 rfl (by decide +kernel)
  apply restJoin state0 0 13 part0_0
  apply restJoin state0 13 11 part0_13
  apply restJoin state0 24 14 part0_24
  apply restJoin state0 38 17 part0_38
  apply restJoin state0 55 44 part0_55
  apply restJoin state0 99 29 part0_99
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_0 : span7 state1 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_11 : span7 state1 11 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_20 : span7 state1 20 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_26 : span7 state1 26 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_34 : span7 state1 34 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_41 : span7 state1 41 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_48 : span7 state1 48 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_56 : span7 state1 56 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_65 : span7 state1 65 41 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_106 : span7 state1 106 30 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_136 : span7 state1 136 2 = false := by decide +kernel

theorem rejectBranch1 : fast 8 state1.1 state1.2 = false := by
  apply rootBranch state1 rfl (by decide +kernel)
  apply restJoin state1 0 11 part1_0
  apply restJoin state1 11 9 part1_11
  apply restJoin state1 20 6 part1_20
  apply restJoin state1 26 8 part1_26
  apply restJoin state1 34 7 part1_34
  apply restJoin state1 41 7 part1_41
  apply restJoin state1 48 8 part1_48
  apply restJoin state1 56 9 part1_56
  apply restJoin state1 65 41 part1_65
  apply restJoin state1 106 30 part1_106
  apply restJoin state1 136 2 part1_136
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_0 : span7 state2 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_11 : span7 state2 11 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_20 : span7 state2 20 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_36 : span7 state2 36 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_49 : span7 state2 49 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_58 : span7 state2 58 67 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_125 : span7 state2 125 5 = false := by decide +kernel

theorem rejectBranch2 : fast 8 state2.1 state2.2 = false := by
  apply rootBranch state2 rfl (by decide +kernel)
  apply restJoin state2 0 11 part2_0
  apply restJoin state2 11 9 part2_11
  apply restJoin state2 20 16 part2_20
  apply restJoin state2 36 13 part2_36
  apply restJoin state2 49 9 part2_49
  apply restJoin state2 58 67 part2_58
  apply restJoin state2 125 5 part2_125
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_0 : span7 state3 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_13 : span7 state3 13 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_26 : span7 state3 26 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_42 : span7 state3 42 41 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_83 : span7 state3 83 41 = false := by decide +kernel

theorem rejectBranch3 : fast 8 state3.1 state3.2 = false := by
  apply rootBranch state3 rfl (by decide +kernel)
  apply restJoin state3 0 13 part3_0
  apply restJoin state3 13 13 part3_13
  apply restJoin state3 26 16 part3_26
  apply restJoin state3 42 41 part3_42
  apply restJoin state3 83 41 part3_83
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_0 : span7 state4 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_13 : span7 state4 13 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_24 : span7 state4 24 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_38 : span7 state4 38 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_49 : span7 state4 49 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_59 : span7 state4 59 53 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_112 : span7 state4 112 20 = false := by decide +kernel

theorem rejectBranch4 : fast 8 state4.1 state4.2 = false := by
  apply rootBranch state4 rfl (by decide +kernel)
  apply restJoin state4 0 13 part4_0
  apply restJoin state4 13 11 part4_13
  apply restJoin state4 24 14 part4_24
  apply restJoin state4 38 11 part4_38
  apply restJoin state4 49 10 part4_49
  apply restJoin state4 59 53 part4_59
  apply restJoin state4 112 20 part4_112
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_0 : span7 state5 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_11 : span7 state5 11 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_22 : span7 state5 22 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_28 : span7 state5 28 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_35 : span7 state5 35 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_44 : span7 state5 44 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_52 : span7 state5 52 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_59 : span7 state5 59 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_68 : span7 state5 68 53 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_121 : span7 state5 121 17 = false := by decide +kernel

theorem rejectBranch5 : fast 8 state5.1 state5.2 = false := by
  apply rootBranch state5 rfl (by decide +kernel)
  apply restJoin state5 0 11 part5_0
  apply restJoin state5 11 11 part5_11
  apply restJoin state5 22 6 part5_22
  apply restJoin state5 28 7 part5_28
  apply restJoin state5 35 9 part5_35
  apply restJoin state5 44 8 part5_44
  apply restJoin state5 52 7 part5_52
  apply restJoin state5 59 9 part5_59
  apply restJoin state5 68 53 part5_68
  apply restJoin state5 121 17 part5_121
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_0 : span7 state6 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_13 : span7 state6 13 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_26 : span7 state6 26 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_42 : span7 state6 42 40 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_82 : span7 state6 82 44 = false := by decide +kernel

theorem rejectBranch6 : fast 8 state6.1 state6.2 = false := by
  apply rootBranch state6 rfl (by decide +kernel)
  apply restJoin state6 0 13 part6_0
  apply restJoin state6 13 13 part6_13
  apply restJoin state6 26 16 part6_26
  apply restJoin state6 42 40 part6_42
  apply restJoin state6 82 44 part6_82
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_0 : span7 state7 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_13 : span7 state7 13 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_26 : span7 state7 26 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_42 : span7 state7 42 35 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_77 : span7 state7 77 47 = false := by decide +kernel

theorem rejectBranch7 : fast 8 state7.1 state7.2 = false := by
  apply rootBranch state7 rfl (by decide +kernel)
  apply restJoin state7 0 13 part7_0
  apply restJoin state7 13 13 part7_13
  apply restJoin state7 26 16 part7_26
  apply restJoin state7 42 35 part7_42
  apply restJoin state7 77 47 part7_77
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_0 : span7 state8 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_11 : span7 state8 11 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_22 : span7 state8 22 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_36 : span7 state8 36 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_42 : span7 state8 42 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_50 : span7 state8 50 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_59 : span7 state8 59 37 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_96 : span7 state8 96 36 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_132 : span7 state8 132 2 = false := by decide +kernel

theorem rejectBranch8 : fast 8 state8.1 state8.2 = false := by
  apply rootBranch state8 rfl (by decide +kernel)
  apply restJoin state8 0 11 part8_0
  apply restJoin state8 11 11 part8_11
  apply restJoin state8 22 14 part8_22
  apply restJoin state8 36 6 part8_36
  apply restJoin state8 42 8 part8_42
  apply restJoin state8 50 9 part8_50
  apply restJoin state8 59 37 part8_59
  apply restJoin state8 96 36 part8_96
  apply restJoin state8 132 2 part8_132
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_0 : span7 state9 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_11 : span7 state9 11 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_20 : span7 state9 20 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_26 : span7 state9 26 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_34 : span7 state9 34 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_40 : span7 state9 40 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_47 : span7 state9 47 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_54 : span7 state9 54 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_64 : span7 state9 64 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_76 : span7 state9 76 47 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_123 : span7 state9 123 17 = false := by decide +kernel

theorem rejectBranch9 : fast 8 state9.1 state9.2 = false := by
  apply rootBranch state9 rfl (by decide +kernel)
  apply restJoin state9 0 11 part9_0
  apply restJoin state9 11 9 part9_11
  apply restJoin state9 20 6 part9_20
  apply restJoin state9 26 8 part9_26
  apply restJoin state9 34 6 part9_34
  apply restJoin state9 40 7 part9_40
  apply restJoin state9 47 7 part9_47
  apply restJoin state9 54 10 part9_54
  apply restJoin state9 64 12 part9_64
  apply restJoin state9 76 47 part9_76
  apply restJoin state9 123 17 part9_123
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_0 : span7 state10 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_11 : span7 state10 11 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_22 : span7 state10 22 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_38 : span7 state10 38 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_56 : span7 state10 56 65 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_121 : span7 state10 121 5 = false := by decide +kernel

theorem rejectBranch10 : fast 8 state10.1 state10.2 = false := by
  apply rootBranch state10 rfl (by decide +kernel)
  apply restJoin state10 0 11 part10_0
  apply restJoin state10 11 11 part10_11
  apply restJoin state10 22 16 part10_22
  apply restJoin state10 38 18 part10_38
  apply restJoin state10 56 65 part10_56
  apply restJoin state10 121 5 part10_121
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_0 : span7 state11 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_13 : span7 state11 13 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_26 : span7 state11 26 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_42 : span7 state11 42 46 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_88 : span7 state11 88 36 = false := by decide +kernel

theorem rejectBranch11 : fast 8 state11.1 state11.2 = false := by
  apply rootBranch state11 rfl (by decide +kernel)
  apply restJoin state11 0 13 part11_0
  apply restJoin state11 13 13 part11_13
  apply restJoin state11 26 16 part11_26
  apply restJoin state11 42 46 part11_42
  apply restJoin state11 88 36 part11_88
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_0 : span7 state12 0 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_9 : span7 state12 9 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_17 : span7 state12 17 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_28 : span7 state12 28 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_40 : span7 state12 40 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_41 : span7 state12 41 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_46 : span7 state12 46 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_53 : span7 state12 53 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_60 : span7 state12 60 36 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_96 : span7 state12 96 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_105 : span7 state12 105 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_106 : span7 state12 106 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_121 : span7 state12 121 18 = false := by decide +kernel

theorem rejectBranch12 : fast 8 state12.1 state12.2 = false := by
  apply rootBranch state12 rfl (by decide +kernel)
  apply restJoin state12 0 9 part12_0
  apply restJoin state12 9 8 part12_9
  apply restJoin state12 17 11 part12_17
  apply restJoin state12 28 12 part12_28
  apply restJoin state12 40 1 part12_40
  apply restJoin state12 41 5 part12_41
  apply restJoin state12 46 7 part12_46
  apply restJoin state12 53 7 part12_53
  apply restJoin state12 60 36 part12_60
  apply restJoin state12 96 9 part12_96
  apply restJoin state12 105 1 part12_105
  apply restJoin state12 106 15 part12_106
  apply restJoin state12 121 18 part12_121
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_0 : span7 state13 0 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_12 : span7 state13 12 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_26 : span7 state13 26 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_42 : span7 state13 42 45 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_87 : span7 state13 87 37 = false := by decide +kernel

theorem rejectBranch13 : fast 8 state13.1 state13.2 = false := by
  apply rootBranch state13 rfl (by decide +kernel)
  apply restJoin state13 0 12 part13_0
  apply restJoin state13 12 14 part13_12
  apply restJoin state13 26 16 part13_26
  apply restJoin state13 42 45 part13_42
  apply restJoin state13 87 37 part13_87
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_0 : span7 state14 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_11 : span7 state14 11 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_22 : span7 state14 22 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_36 : span7 state14 36 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_52 : span7 state14 52 45 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_97 : span7 state14 97 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_99 : span7 state14 99 32 = false := by decide +kernel

theorem rejectBranch14 : fast 8 state14.1 state14.2 = false := by
  apply rootBranch state14 rfl (by decide +kernel)
  apply restJoin state14 0 11 part14_0
  apply restJoin state14 11 11 part14_11
  apply restJoin state14 22 14 part14_22
  apply restJoin state14 36 16 part14_36
  apply restJoin state14 52 45 part14_52
  apply restJoin state14 97 2 part14_97
  apply restJoin state14 99 32 part14_99
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_0 : span7 state15 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_13 : span7 state15 13 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_22 : span7 state15 22 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_38 : span7 state15 38 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_49 : span7 state15 49 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_62 : span7 state15 62 51 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_113 : span7 state15 113 15 = false := by decide +kernel

theorem rejectBranch15 : fast 8 state15.1 state15.2 = false := by
  apply rootBranch state15 rfl (by decide +kernel)
  apply restJoin state15 0 13 part15_0
  apply restJoin state15 13 9 part15_13
  apply restJoin state15 22 16 part15_22
  apply restJoin state15 38 11 part15_38
  apply restJoin state15 49 13 part15_49
  apply restJoin state15 62 51 part15_62
  apply restJoin state15 113 15 part15_113
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_0 : span7 state16 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_13 : span7 state16 13 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_24 : span7 state16 24 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_42 : span7 state16 42 36 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_78 : span7 state16 78 48 = false := by decide +kernel

theorem rejectBranch16 : fast 8 state16.1 state16.2 = false := by
  apply rootBranch state16 rfl (by decide +kernel)
  apply restJoin state16 0 13 part16_0
  apply restJoin state16 13 11 part16_13
  apply restJoin state16 24 18 part16_24
  apply restJoin state16 42 36 part16_42
  apply restJoin state16 78 48 part16_78
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_0 : span7 state17 0 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_12 : span7 state17 12 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_28 : span7 state17 28 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_44 : span7 state17 44 34 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_78 : span7 state17 78 48 = false := by decide +kernel

theorem rejectBranch17 : fast 8 state17.1 state17.2 = false := by
  apply rootBranch state17 rfl (by decide +kernel)
  apply restJoin state17 0 12 part17_0
  apply restJoin state17 12 16 part17_12
  apply restJoin state17 28 16 part17_28
  apply restJoin state17 44 34 part17_44
  apply restJoin state17 78 48 part17_78
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_0 : span7 state18 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_13 : span7 state18 13 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_28 : span7 state18 28 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_46 : span7 state18 46 38 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_84 : span7 state18 84 42 = false := by decide +kernel

theorem rejectBranch18 : fast 8 state18.1 state18.2 = false := by
  apply rootBranch state18 rfl (by decide +kernel)
  apply restJoin state18 0 13 part18_0
  apply restJoin state18 13 15 part18_13
  apply restJoin state18 28 18 part18_28
  apply restJoin state18 46 38 part18_46
  apply restJoin state18 84 42 part18_84
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_0 : span7 state19 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_13 : span7 state19 13 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_26 : span7 state19 26 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_42 : span7 state19 42 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_50 : span7 state19 50 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_62 : span7 state19 62 39 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_101 : span7 state19 101 29 = false := by decide +kernel

theorem rejectBranch19 : fast 8 state19.1 state19.2 = false := by
  apply rootBranch state19 rfl (by decide +kernel)
  apply restJoin state19 0 13 part19_0
  apply restJoin state19 13 13 part19_13
  apply restJoin state19 26 16 part19_26
  apply restJoin state19 42 8 part19_42
  apply restJoin state19 50 12 part19_50
  apply restJoin state19 62 39 part19_62
  apply restJoin state19 101 29 part19_101
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_0 : span7 state20 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_13 : span7 state20 13 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_24 : span7 state20 24 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_40 : span7 state20 40 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_56 : span7 state20 56 47 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_103 : span7 state20 103 23 = false := by decide +kernel

theorem rejectBranch20 : fast 8 state20.1 state20.2 = false := by
  apply rootBranch state20 rfl (by decide +kernel)
  apply restJoin state20 0 13 part20_0
  apply restJoin state20 13 11 part20_13
  apply restJoin state20 24 16 part20_24
  apply restJoin state20 40 16 part20_40
  apply restJoin state20 56 47 part20_56
  apply restJoin state20 103 23 part20_103
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_0 : span7 state21 0 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_9 : span7 state21 9 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_20 : span7 state21 20 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_26 : span7 state21 26 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_35 : span7 state21 35 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_44 : span7 state21 44 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_52 : span7 state21 52 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_59 : span7 state21 59 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_68 : span7 state21 68 22 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_90 : span7 state21 90 43 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_133 : span7 state21 133 5 = false := by decide +kernel

theorem rejectBranch21 : fast 8 state21.1 state21.2 = false := by
  apply rootBranch state21 rfl (by decide +kernel)
  apply restJoin state21 0 9 part21_0
  apply restJoin state21 9 11 part21_9
  apply restJoin state21 20 6 part21_20
  apply restJoin state21 26 9 part21_26
  apply restJoin state21 35 9 part21_35
  apply restJoin state21 44 8 part21_44
  apply restJoin state21 52 7 part21_52
  apply restJoin state21 59 9 part21_59
  apply restJoin state21 68 22 part21_68
  apply restJoin state21 90 43 part21_90
  apply restJoin state21 133 5 part21_133
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_0 : span7 state22 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_13 : span7 state22 13 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_26 : span7 state22 26 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_42 : span7 state22 42 32 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_74 : span7 state22 74 50 = false := by decide +kernel

theorem rejectBranch22 : fast 8 state22.1 state22.2 = false := by
  apply rootBranch state22 rfl (by decide +kernel)
  apply restJoin state22 0 13 part22_0
  apply restJoin state22 13 13 part22_13
  apply restJoin state22 26 16 part22_26
  apply restJoin state22 42 32 part22_42
  apply restJoin state22 74 50 part22_74
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_0 : span7 state23 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_11 : span7 state23 11 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_24 : span7 state23 24 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_40 : span7 state23 40 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_54 : span7 state23 54 26 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_80 : span7 state23 80 48 = false := by decide +kernel

theorem rejectBranch23 : fast 8 state23.1 state23.2 = false := by
  apply rootBranch state23 rfl (by decide +kernel)
  apply restJoin state23 0 11 part23_0
  apply restJoin state23 11 13 part23_11
  apply restJoin state23 24 16 part23_24
  apply restJoin state23 40 14 part23_40
  apply restJoin state23 54 26 part23_54
  apply restJoin state23 80 48 part23_80
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_0 : span7 state24 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_13 : span7 state24 13 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_24 : span7 state24 24 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_40 : span7 state24 40 22 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_62 : span7 state24 62 45 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_107 : span7 state24 107 23 = false := by decide +kernel

theorem rejectBranch24 : fast 8 state24.1 state24.2 = false := by
  apply rootBranch state24 rfl (by decide +kernel)
  apply restJoin state24 0 13 part24_0
  apply restJoin state24 13 11 part24_13
  apply restJoin state24 24 16 part24_24
  apply restJoin state24 40 22 part24_40
  apply restJoin state24 62 45 part24_62
  apply restJoin state24 107 23 part24_107
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_0 : span7 state25 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_11 : span7 state25 11 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_24 : span7 state25 24 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_40 : span7 state25 40 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_47 : span7 state25 47 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_59 : span7 state25 59 67 = false := by decide +kernel

theorem rejectBranch25 : fast 8 state25.1 state25.2 = false := by
  apply rootBranch state25 rfl (by decide +kernel)
  apply restJoin state25 0 11 part25_0
  apply restJoin state25 11 13 part25_11
  apply restJoin state25 24 16 part25_24
  apply restJoin state25 40 7 part25_40
  apply restJoin state25 47 12 part25_47
  apply restJoin state25 59 67 part25_59
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_0 : span7 state26 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_11 : span7 state26 11 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_26 : span7 state26 26 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_40 : span7 state26 40 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_60 : span7 state26 60 63 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_123 : span7 state26 123 5 = false := by decide +kernel

theorem rejectBranch26 : fast 8 state26.1 state26.2 = false := by
  apply rootBranch state26 rfl (by decide +kernel)
  apply restJoin state26 0 11 part26_0
  apply restJoin state26 11 15 part26_11
  apply restJoin state26 26 14 part26_26
  apply restJoin state26 40 20 part26_40
  apply restJoin state26 60 63 part26_60
  apply restJoin state26 123 5 part26_123
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_0 : span7 state27 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_11 : span7 state27 11 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_22 : span7 state27 22 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_38 : span7 state27 38 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_46 : span7 state27 46 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_54 : span7 state27 54 28 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_82 : span7 state27 82 50 = false := by decide +kernel

theorem rejectBranch27 : fast 8 state27.1 state27.2 = false := by
  apply rootBranch state27 rfl (by decide +kernel)
  apply restJoin state27 0 11 part27_0
  apply restJoin state27 11 11 part27_11
  apply restJoin state27 22 16 part27_22
  apply restJoin state27 38 8 part27_38
  apply restJoin state27 46 8 part27_46
  apply restJoin state27 54 28 part27_54
  apply restJoin state27 82 50 part27_82
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_0 : span7 state28 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_11 : span7 state28 11 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_20 : span7 state28 20 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_36 : span7 state28 36 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_48 : span7 state28 48 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_54 : span7 state28 54 27 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_81 : span7 state28 81 22 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_103 : span7 state28 103 29 = false := by decide +kernel

theorem rejectBranch28 : fast 8 state28.1 state28.2 = false := by
  apply rootBranch state28 rfl (by decide +kernel)
  apply restJoin state28 0 11 part28_0
  apply restJoin state28 11 9 part28_11
  apply restJoin state28 20 16 part28_20
  apply restJoin state28 36 12 part28_36
  apply restJoin state28 48 6 part28_48
  apply restJoin state28 54 27 part28_54
  apply restJoin state28 81 22 part28_81
  apply restJoin state28 103 29 part28_103
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_0 : span7 state29 0 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_9 : span7 state29 9 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_18 : span7 state29 18 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_32 : span7 state29 32 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_46 : span7 state29 46 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_53 : span7 state29 53 28 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_81 : span7 state29 81 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_97 : span7 state29 97 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_98 : span7 state29 98 31 = false := by decide +kernel

theorem rejectBranch29 : fast 8 state29.1 state29.2 = false := by
  apply rootBranch state29 rfl (by decide +kernel)
  apply restJoin state29 0 9 part29_0
  apply restJoin state29 9 9 part29_9
  apply restJoin state29 18 14 part29_18
  apply restJoin state29 32 14 part29_32
  apply restJoin state29 46 7 part29_46
  apply restJoin state29 53 28 part29_53
  apply restJoin state29 81 16 part29_81
  apply restJoin state29 97 1 part29_97
  apply restJoin state29 98 31 part29_98
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_0 : span7 state30 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_11 : span7 state30 11 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_20 : span7 state30 20 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_36 : span7 state30 36 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_47 : span7 state30 47 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_52 : span7 state30 52 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_54 : span7 state30 54 30 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_84 : span7 state30 84 22 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_106 : span7 state30 106 26 = false := by decide +kernel

theorem rejectBranch30 : fast 8 state30.1 state30.2 = false := by
  apply rootBranch state30 rfl (by decide +kernel)
  apply restJoin state30 0 11 part30_0
  apply restJoin state30 11 9 part30_11
  apply restJoin state30 20 16 part30_20
  apply restJoin state30 36 11 part30_36
  apply restJoin state30 47 5 part30_47
  apply restJoin state30 52 2 part30_52
  apply restJoin state30 54 30 part30_54
  apply restJoin state30 84 22 part30_84
  apply restJoin state30 106 26 part30_106
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_0 : span7 state31 0 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_9 : span7 state31 9 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_17 : span7 state31 17 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_30 : span7 state31 30 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_40 : span7 state31 40 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_44 : span7 state31 44 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_53 : span7 state31 53 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_62 : span7 state31 62 39 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_101 : span7 state31 101 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_102 : span7 state31 102 31 = false := by decide +kernel

theorem rejectBranch31 : fast 8 state31.1 state31.2 = false := by
  apply rootBranch state31 rfl (by decide +kernel)
  apply restJoin state31 0 9 part31_0
  apply restJoin state31 9 8 part31_9
  apply restJoin state31 17 13 part31_17
  apply restJoin state31 30 10 part31_30
  apply restJoin state31 40 4 part31_40
  apply restJoin state31 44 9 part31_44
  apply restJoin state31 53 9 part31_53
  apply restJoin state31 62 39 part31_62
  apply restJoin state31 101 1 part31_101
  apply restJoin state31 102 31 part31_102
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_0 : span7 state32 0 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_2 : span7 state32 2 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_5 : span7 state32 5 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_8 : span7 state32 8 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_12 : span7 state32 12 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_16 : span7 state32 16 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_20 : span7 state32 20 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_21 : span7 state32 21 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_22 : span7 state32 22 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_23 : span7 state32 23 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_24 : span7 state32 24 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_26 : span7 state32 26 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_29 : span7 state32 29 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_33 : span7 state32 33 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_36 : span7 state32 36 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_40 : span7 state32 40 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_44 : span7 state32 44 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_47 : span7 state32 47 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_50 : span7 state32 50 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_53 : span7 state32 53 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_57 : span7 state32 57 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_61 : span7 state32 61 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_66 : span7 state32 66 3 = false := by decide +kernel

theorem rejectBranch32 : fast 8 state32.1 state32.2 = false := by
  apply rootBranch state32 rfl (by decide +kernel)
  apply restJoin state32 0 2 part32_0
  apply restJoin state32 2 3 part32_2
  apply restJoin state32 5 3 part32_5
  apply restJoin state32 8 4 part32_8
  apply restJoin state32 12 4 part32_12
  apply restJoin state32 16 4 part32_16
  apply restJoin state32 20 1 part32_20
  apply restJoin state32 21 1 part32_21
  apply restJoin state32 22 1 part32_22
  apply restJoin state32 23 1 part32_23
  apply restJoin state32 24 2 part32_24
  apply restJoin state32 26 3 part32_26
  apply restJoin state32 29 4 part32_29
  apply restJoin state32 33 3 part32_33
  apply restJoin state32 36 4 part32_36
  apply restJoin state32 40 4 part32_40
  apply restJoin state32 44 3 part32_44
  apply restJoin state32 47 3 part32_47
  apply restJoin state32 50 3 part32_50
  apply restJoin state32 53 4 part32_53
  apply restJoin state32 57 4 part32_57
  apply restJoin state32 61 5 part32_61
  apply restJoin state32 66 3 part32_66
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_0 : span7 state33 0 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_9 : span7 state33 9 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_14 : span7 state33 14 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_22 : span7 state33 22 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_37 : span7 state33 37 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_51 : span7 state33 51 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_52 : span7 state33 52 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_57 : span7 state33 57 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_63 : span7 state33 63 25 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_88 : span7 state33 88 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_100 : span7 state33 100 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_110 : span7 state33 110 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_118 : span7 state33 118 26 = false := by decide +kernel

theorem rejectBranch33 : fast 8 state33.1 state33.2 = false := by
  apply rootBranch state33 rfl (by decide +kernel)
  apply restJoin state33 0 9 part33_0
  apply restJoin state33 9 5 part33_9
  apply restJoin state33 14 8 part33_14
  apply restJoin state33 22 15 part33_22
  apply restJoin state33 37 14 part33_37
  apply restJoin state33 51 1 part33_51
  apply restJoin state33 52 5 part33_52
  apply restJoin state33 57 6 part33_57
  apply restJoin state33 63 25 part33_63
  apply restJoin state33 88 12 part33_88
  apply restJoin state33 100 10 part33_100
  apply restJoin state33 110 8 part33_110
  apply restJoin state33 118 26 part33_118
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_0 : span7 state34 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_11 : span7 state34 11 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_21 : span7 state34 21 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_39 : span7 state34 39 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_55 : span7 state34 55 66 = false := by decide +kernel

theorem rejectBranch34 : fast 8 state34.1 state34.2 = false := by
  apply rootBranch state34 rfl (by decide +kernel)
  apply restJoin state34 0 11 part34_0
  apply restJoin state34 11 10 part34_11
  apply restJoin state34 21 18 part34_21
  apply restJoin state34 39 16 part34_39
  apply restJoin state34 55 66 part34_55
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_0 : span7 state35 0 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_5 : span7 state35 5 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_9 : span7 state35 9 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_16 : span7 state35 16 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_22 : span7 state35 22 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_24 : span7 state35 24 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_30 : span7 state35 30 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_37 : span7 state35 37 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_42 : span7 state35 42 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_48 : span7 state35 48 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_56 : span7 state35 56 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_63 : span7 state35 63 3 = false := by decide +kernel

theorem rejectBranch35 : fast 8 state35.1 state35.2 = false := by
  apply rootBranch state35 rfl (by decide +kernel)
  apply restJoin state35 0 5 part35_0
  apply restJoin state35 5 4 part35_5
  apply restJoin state35 9 7 part35_9
  apply restJoin state35 16 6 part35_16
  apply restJoin state35 22 2 part35_22
  apply restJoin state35 24 6 part35_24
  apply restJoin state35 30 7 part35_30
  apply restJoin state35 37 5 part35_37
  apply restJoin state35 42 6 part35_42
  apply restJoin state35 48 8 part35_48
  apply restJoin state35 56 7 part35_56
  apply restJoin state35 63 3 part35_63
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_0 : span7 state36 0 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_9 : span7 state36 9 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_18 : span7 state36 18 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_29 : span7 state36 29 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_47 : span7 state36 47 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_58 : span7 state36 58 30 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_88 : span7 state36 88 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_104 : span7 state36 104 36 = false := by decide +kernel

theorem rejectBranch36 : fast 8 state36.1 state36.2 = false := by
  apply rootBranch state36 rfl (by decide +kernel)
  apply restJoin state36 0 9 part36_0
  apply restJoin state36 9 9 part36_9
  apply restJoin state36 18 11 part36_18
  apply restJoin state36 29 18 part36_29
  apply restJoin state36 47 11 part36_47
  apply restJoin state36 58 30 part36_58
  apply restJoin state36 88 16 part36_88
  apply restJoin state36 104 36 part36_104
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_0 : span7 state37 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_13 : span7 state37 13 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_20 : span7 state37 20 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_35 : span7 state37 35 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_51 : span7 state37 51 70 = false := by decide +kernel

theorem rejectBranch37 : fast 8 state37.1 state37.2 = false := by
  apply rootBranch state37 rfl (by decide +kernel)
  apply restJoin state37 0 13 part37_0
  apply restJoin state37 13 7 part37_13
  apply restJoin state37 20 15 part37_20
  apply restJoin state37 35 16 part37_35
  apply restJoin state37 51 70 part37_51
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_0 : span7 state38 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_13 : span7 state38 13 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_24 : span7 state38 24 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_40 : span7 state38 40 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_60 : span7 state38 60 52 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_112 : span7 state38 112 20 = false := by decide +kernel

theorem rejectBranch38 : fast 8 state38.1 state38.2 = false := by
  apply rootBranch state38 rfl (by decide +kernel)
  apply restJoin state38 0 13 part38_0
  apply restJoin state38 13 11 part38_13
  apply restJoin state38 24 16 part38_24
  apply restJoin state38 40 20 part38_40
  apply restJoin state38 60 52 part38_60
  apply restJoin state38 112 20 part38_112
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_0 : span7 state39 0 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_12 : span7 state39 12 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_28 : span7 state39 28 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_46 : span7 state39 46 71 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_117 : span7 state39 117 5 = false := by decide +kernel

theorem rejectBranch39 : fast 8 state39.1 state39.2 = false := by
  apply rootBranch state39 rfl (by decide +kernel)
  apply restJoin state39 0 12 part39_0
  apply restJoin state39 12 16 part39_12
  apply restJoin state39 28 18 part39_28
  apply restJoin state39 46 71 part39_46
  apply restJoin state39 117 5 part39_117
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_0 : span7 state40 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_11 : span7 state40 11 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_24 : span7 state40 24 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_38 : span7 state40 38 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_49 : span7 state40 49 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_56 : span7 state40 56 41 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_97 : span7 state40 97 32 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_129 : span7 state40 129 5 = false := by decide +kernel

theorem rejectBranch40 : fast 8 state40.1 state40.2 = false := by
  apply rootBranch state40 rfl (by decide +kernel)
  apply restJoin state40 0 11 part40_0
  apply restJoin state40 11 13 part40_11
  apply restJoin state40 24 14 part40_24
  apply restJoin state40 38 11 part40_38
  apply restJoin state40 49 7 part40_49
  apply restJoin state40 56 41 part40_56
  apply restJoin state40 97 32 part40_97
  apply restJoin state40 129 5 part40_129
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_0 : span7 state41 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_13 : span7 state41 13 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_24 : span7 state41 24 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_40 : span7 state41 40 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_47 : span7 state41 47 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_56 : span7 state41 56 30 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_86 : span7 state41 86 46 = false := by decide +kernel

theorem rejectBranch41 : fast 8 state41.1 state41.2 = false := by
  apply rootBranch state41 rfl (by decide +kernel)
  apply restJoin state41 0 13 part41_0
  apply restJoin state41 13 11 part41_13
  apply restJoin state41 24 16 part41_24
  apply restJoin state41 40 7 part41_40
  apply restJoin state41 47 9 part41_47
  apply restJoin state41 56 30 part41_56
  apply restJoin state41 86 46 part41_86
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_0 : span7 state42 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_11 : span7 state42 11 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_20 : span7 state42 20 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_34 : span7 state42 34 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_48 : span7 state42 48 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_55 : span7 state42 55 37 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_92 : span7 state42 92 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_102 : span7 state42 102 26 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_128 : span7 state42 128 7 = false := by decide +kernel

theorem rejectBranch42 : fast 8 state42.1 state42.2 = false := by
  apply rootBranch state42 rfl (by decide +kernel)
  apply restJoin state42 0 11 part42_0
  apply restJoin state42 11 9 part42_11
  apply restJoin state42 20 14 part42_20
  apply restJoin state42 34 14 part42_34
  apply restJoin state42 48 7 part42_48
  apply restJoin state42 55 37 part42_55
  apply restJoin state42 92 10 part42_92
  apply restJoin state42 102 26 part42_102
  apply restJoin state42 128 7 part42_128
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_0 : span7 state43 0 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_12 : span7 state43 12 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_26 : span7 state43 26 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_44 : span7 state43 44 50 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_94 : span7 state43 94 28 = false := by decide +kernel

theorem rejectBranch43 : fast 8 state43.1 state43.2 = false := by
  apply rootBranch state43 rfl (by decide +kernel)
  apply restJoin state43 0 12 part43_0
  apply restJoin state43 12 14 part43_12
  apply restJoin state43 26 18 part43_26
  apply restJoin state43 44 50 part43_44
  apply restJoin state43 94 28 part43_94
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_0 : span7 state44 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_11 : span7 state44 11 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_22 : span7 state44 22 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_38 : span7 state44 38 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_56 : span7 state44 56 41 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_97 : span7 state44 97 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_99 : span7 state44 99 32 = false := by decide +kernel

theorem rejectBranch44 : fast 8 state44.1 state44.2 = false := by
  apply rootBranch state44 rfl (by decide +kernel)
  apply restJoin state44 0 11 part44_0
  apply restJoin state44 11 11 part44_11
  apply restJoin state44 22 16 part44_22
  apply restJoin state44 38 18 part44_38
  apply restJoin state44 56 41 part44_56
  apply restJoin state44 97 2 part44_97
  apply restJoin state44 99 32 part44_99
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_0 : span7 state45 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_13 : span7 state45 13 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_22 : span7 state45 22 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_38 : span7 state45 38 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_47 : span7 state45 47 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_58 : span7 state45 58 44 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_102 : span7 state45 102 28 = false := by decide +kernel

theorem rejectBranch45 : fast 8 state45.1 state45.2 = false := by
  apply rootBranch state45 rfl (by decide +kernel)
  apply restJoin state45 0 13 part45_0
  apply restJoin state45 13 9 part45_13
  apply restJoin state45 22 16 part45_22
  apply restJoin state45 38 9 part45_38
  apply restJoin state45 47 11 part45_47
  apply restJoin state45 58 44 part45_58
  apply restJoin state45 102 28 part45_102
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_0 : span7 state46 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_13 : span7 state46 13 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_26 : span7 state46 26 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_44 : span7 state46 44 40 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_84 : span7 state46 84 42 = false := by decide +kernel

theorem rejectBranch46 : fast 8 state46.1 state46.2 = false := by
  apply rootBranch state46 rfl (by decide +kernel)
  apply restJoin state46 0 13 part46_0
  apply restJoin state46 13 13 part46_13
  apply restJoin state46 26 18 part46_26
  apply restJoin state46 44 40 part46_44
  apply restJoin state46 84 42 part46_84
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_0 : span7 state47 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_11 : span7 state47 11 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_24 : span7 state47 24 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_42 : span7 state47 42 37 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_79 : span7 state47 79 47 = false := by decide +kernel

theorem rejectBranch47 : fast 8 state47.1 state47.2 = false := by
  apply rootBranch state47 rfl (by decide +kernel)
  apply restJoin state47 0 11 part47_0
  apply restJoin state47 11 13 part47_11
  apply restJoin state47 24 18 part47_24
  apply restJoin state47 42 37 part47_42
  apply restJoin state47 79 47 part47_79
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_0 : span7 state48 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_13 : span7 state48 13 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_30 : span7 state48 30 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_48 : span7 state48 48 43 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_91 : span7 state48 91 35 = false := by decide +kernel

theorem rejectBranch48 : fast 8 state48.1 state48.2 = false := by
  apply rootBranch state48 rfl (by decide +kernel)
  apply restJoin state48 0 13 part48_0
  apply restJoin state48 13 17 part48_13
  apply restJoin state48 30 18 part48_30
  apply restJoin state48 48 43 part48_48
  apply restJoin state48 91 35 part48_91
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_0 : span7 state49 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_11 : span7 state49 11 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_22 : span7 state49 22 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_36 : span7 state49 36 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_43 : span7 state49 43 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_52 : span7 state49 52 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_58 : span7 state49 58 31 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_89 : span7 state49 89 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_105 : span7 state49 105 29 = false := by decide +kernel

theorem rejectBranch49 : fast 8 state49.1 state49.2 = false := by
  apply rootBranch state49 rfl (by decide +kernel)
  apply restJoin state49 0 11 part49_0
  apply restJoin state49 11 11 part49_11
  apply restJoin state49 22 14 part49_22
  apply restJoin state49 36 7 part49_36
  apply restJoin state49 43 9 part49_43
  apply restJoin state49 52 6 part49_52
  apply restJoin state49 58 31 part49_58
  apply restJoin state49 89 16 part49_89
  apply restJoin state49 105 29 part49_105
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_0 : span7 state50 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_13 : span7 state50 13 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_22 : span7 state50 22 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_38 : span7 state50 38 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_50 : span7 state50 50 32 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_82 : span7 state50 82 46 = false := by decide +kernel

theorem rejectBranch50 : fast 8 state50.1 state50.2 = false := by
  apply rootBranch state50 rfl (by decide +kernel)
  apply restJoin state50 0 13 part50_0
  apply restJoin state50 13 9 part50_13
  apply restJoin state50 22 16 part50_22
  apply restJoin state50 38 12 part50_38
  apply restJoin state50 50 32 part50_50
  apply restJoin state50 82 46 part50_82
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_0 : span7 state51 0 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_9 : span7 state51 9 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_20 : span7 state51 20 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_32 : span7 state51 32 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_44 : span7 state51 44 19 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_63 : span7 state51 63 24 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_87 : span7 state51 87 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_103 : span7 state51 103 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_104 : span7 state51 104 23 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_127 : span7 state51 127 10 = false := by decide +kernel

theorem rejectBranch51 : fast 8 state51.1 state51.2 = false := by
  apply rootBranch state51 rfl (by decide +kernel)
  apply restJoin state51 0 9 part51_0
  apply restJoin state51 9 11 part51_9
  apply restJoin state51 20 12 part51_20
  apply restJoin state51 32 12 part51_32
  apply restJoin state51 44 19 part51_44
  apply restJoin state51 63 24 part51_63
  apply restJoin state51 87 16 part51_87
  apply restJoin state51 103 1 part51_103
  apply restJoin state51 104 23 part51_104
  apply restJoin state51 127 10 part51_127
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_0 : span7 state52 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_13 : span7 state52 13 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_24 : span7 state52 24 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_42 : span7 state52 42 23 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_65 : span7 state52 65 55 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_120 : span7 state52 120 10 = false := by decide +kernel

theorem rejectBranch52 : fast 8 state52.1 state52.2 = false := by
  apply rootBranch state52 rfl (by decide +kernel)
  apply restJoin state52 0 13 part52_0
  apply restJoin state52 13 11 part52_13
  apply restJoin state52 24 18 part52_24
  apply restJoin state52 42 23 part52_42
  apply restJoin state52 65 55 part52_65
  apply restJoin state52 120 10 part52_120
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_0 : span7 state53 0 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_9 : span7 state53 9 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_19 : span7 state53 19 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_32 : span7 state53 32 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_44 : span7 state53 44 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_54 : span7 state53 54 34 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_88 : span7 state53 88 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_101 : span7 state53 101 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_103 : span7 state53 103 32 = false := by decide +kernel

theorem rejectBranch53 : fast 8 state53.1 state53.2 = false := by
  apply rootBranch state53 rfl (by decide +kernel)
  apply restJoin state53 0 9 part53_0
  apply restJoin state53 9 10 part53_9
  apply restJoin state53 19 13 part53_19
  apply restJoin state53 32 12 part53_32
  apply restJoin state53 44 10 part53_44
  apply restJoin state53 54 34 part53_54
  apply restJoin state53 88 13 part53_88
  apply restJoin state53 101 2 part53_101
  apply restJoin state53 103 32 part53_103
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_0 : span7 state54 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_13 : span7 state54 13 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_26 : span7 state54 26 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_44 : span7 state54 44 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_52 : span7 state54 52 34 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_86 : span7 state54 86 17 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_103 : span7 state54 103 27 = false := by decide +kernel

theorem rejectBranch54 : fast 8 state54.1 state54.2 = false := by
  apply rootBranch state54 rfl (by decide +kernel)
  apply restJoin state54 0 13 part54_0
  apply restJoin state54 13 13 part54_13
  apply restJoin state54 26 18 part54_26
  apply restJoin state54 44 8 part54_44
  apply restJoin state54 52 34 part54_52
  apply restJoin state54 86 17 part54_86
  apply restJoin state54 103 27 part54_103
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_0 : span7 state55 0 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_12 : span7 state55 12 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_28 : span7 state55 28 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_46 : span7 state55 46 37 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_83 : span7 state55 83 45 = false := by decide +kernel

theorem rejectBranch55 : fast 8 state55.1 state55.2 = false := by
  apply rootBranch state55 rfl (by decide +kernel)
  apply restJoin state55 0 12 part55_0
  apply restJoin state55 12 16 part55_12
  apply restJoin state55 28 18 part55_28
  apply restJoin state55 46 37 part55_46
  apply restJoin state55 83 45 part55_83
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_0 : span7 state56 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_13 : span7 state56 13 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_28 : span7 state56 28 18 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_46 : span7 state56 46 38 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_84 : span7 state56 84 44 = false := by decide +kernel

theorem rejectBranch56 : fast 8 state56.1 state56.2 = false := by
  apply rootBranch state56 rfl (by decide +kernel)
  apply restJoin state56 0 13 part56_0
  apply restJoin state56 13 15 part56_13
  apply restJoin state56 28 18 part56_28
  apply restJoin state56 46 38 part56_46
  apply restJoin state56 84 44 part56_84
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_0 : span7 state57 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_13 : span7 state57 13 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_26 : span7 state57 26 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_42 : span7 state57 42 30 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_72 : span7 state57 72 54 = false := by decide +kernel

theorem rejectBranch57 : fast 8 state57.1 state57.2 = false := by
  apply rootBranch state57 rfl (by decide +kernel)
  apply restJoin state57 0 13 part57_0
  apply restJoin state57 13 13 part57_13
  apply restJoin state57 26 16 part57_26
  apply restJoin state57 42 30 part57_42
  apply restJoin state57 72 54 part57_72
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_0 : span7 state58 0 13 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_13 : span7 state58 13 10 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_23 : span7 state58 23 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_43 : span7 state58 43 40 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_83 : span7 state58 83 38 = false := by decide +kernel

theorem rejectBranch58 : fast 8 state58.1 state58.2 = false := by
  apply rootBranch state58 rfl (by decide +kernel)
  apply restJoin state58 0 13 part58_0
  apply restJoin state58 13 10 part58_13
  apply restJoin state58 23 20 part58_23
  apply restJoin state58 43 40 part58_43
  apply restJoin state58 83 38 part58_83
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_0 : span7 state59 0 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_2 : span7 state59 2 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_4 : span7 state59 4 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_7 : span7 state59 7 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_9 : span7 state59 9 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_12 : span7 state59 12 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_13 : span7 state59 13 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_16 : span7 state59 16 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_18 : span7 state59 18 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_22 : span7 state59 22 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_26 : span7 state59 26 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_27 : span7 state59 27 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_30 : span7 state59 30 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_32 : span7 state59 32 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_33 : span7 state59 33 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_34 : span7 state59 34 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_35 : span7 state59 35 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_36 : span7 state59 36 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_38 : span7 state59 38 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_40 : span7 state59 40 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_42 : span7 state59 42 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_44 : span7 state59 44 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_45 : span7 state59 45 1 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_46 : span7 state59 46 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_48 : span7 state59 48 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_51 : span7 state59 51 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_54 : span7 state59 54 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_57 : span7 state59 57 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_60 : span7 state59 60 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_63 : span7 state59 63 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_66 : span7 state59 66 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_69 : span7 state59 69 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_72 : span7 state59 72 2 = false := by decide +kernel

theorem rejectBranch59 : fast 8 state59.1 state59.2 = false := by
  apply rootBranch state59 rfl (by decide +kernel)
  apply restJoin state59 0 2 part59_0
  apply restJoin state59 2 2 part59_2
  apply restJoin state59 4 3 part59_4
  apply restJoin state59 7 2 part59_7
  apply restJoin state59 9 3 part59_9
  apply restJoin state59 12 1 part59_12
  apply restJoin state59 13 3 part59_13
  apply restJoin state59 16 2 part59_16
  apply restJoin state59 18 4 part59_18
  apply restJoin state59 22 4 part59_22
  apply restJoin state59 26 1 part59_26
  apply restJoin state59 27 3 part59_27
  apply restJoin state59 30 2 part59_30
  apply restJoin state59 32 1 part59_32
  apply restJoin state59 33 1 part59_33
  apply restJoin state59 34 1 part59_34
  apply restJoin state59 35 1 part59_35
  apply restJoin state59 36 2 part59_36
  apply restJoin state59 38 2 part59_38
  apply restJoin state59 40 2 part59_40
  apply restJoin state59 42 2 part59_42
  apply restJoin state59 44 1 part59_44
  apply restJoin state59 45 1 part59_45
  apply restJoin state59 46 2 part59_46
  apply restJoin state59 48 3 part59_48
  apply restJoin state59 51 3 part59_51
  apply restJoin state59 54 3 part59_54
  apply restJoin state59 57 3 part59_57
  apply restJoin state59 60 3 part59_60
  apply restJoin state59 63 3 part59_63
  apply restJoin state59 66 3 part59_66
  apply restJoin state59 69 3 part59_69
  apply restJoin state59 72 2 part59_72
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_0 : span7 state60 0 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_9 : span7 state60 9 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_15 : span7 state60 15 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_19 : span7 state60 19 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_27 : span7 state60 27 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_39 : span7 state60 39 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_53 : span7 state60 53 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_64 : span7 state60 64 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_72 : span7 state60 72 15 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_87 : span7 state60 87 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_98 : span7 state60 98 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_106 : span7 state60 106 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part60_114 : span7 state60 114 34 = false := by decide +kernel

theorem rejectBranch60 : fast 8 state60.1 state60.2 = false := by
  apply rootBranch state60 rfl (by decide +kernel)
  apply restJoin state60 0 9 part60_0
  apply restJoin state60 9 6 part60_9
  apply restJoin state60 15 4 part60_15
  apply restJoin state60 19 8 part60_19
  apply restJoin state60 27 12 part60_27
  apply restJoin state60 39 14 part60_39
  apply restJoin state60 53 11 part60_53
  apply restJoin state60 64 8 part60_64
  apply restJoin state60 72 15 part60_72
  apply restJoin state60 87 11 part60_87
  apply restJoin state60 98 8 part60_98
  apply restJoin state60 106 8 part60_106
  apply restJoin state60 114 34 part60_114
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_0 : span7 state61 0 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_11 : span7 state61 11 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_15 : span7 state61 15 12 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_27 : span7 state61 27 16 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_43 : span7 state61 43 20 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_63 : span7 state61 63 28 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part61_91 : span7 state61 91 38 = false := by decide +kernel

theorem rejectBranch61 : fast 8 state61.1 state61.2 = false := by
  apply rootBranch state61 rfl (by decide +kernel)
  apply restJoin state61 0 11 part61_0
  apply restJoin state61 11 4 part61_11
  apply restJoin state61 15 12 part61_15
  apply restJoin state61 27 16 part61_27
  apply restJoin state61 43 20 part61_43
  apply restJoin state61 63 28 part61_63
  apply restJoin state61 91 38 part61_91
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_0 : span7 state62 0 2 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_2 : span7 state62 2 3 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_5 : span7 state62 5 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_11 : span7 state62 11 4 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_15 : span7 state62 15 5 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_20 : span7 state62 20 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_26 : span7 state62 26 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_32 : span7 state62 32 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_38 : span7 state62 38 6 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_44 : span7 state62 44 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_51 : span7 state62 51 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part62_58 : span7 state62 58 8 = false := by decide +kernel

theorem rejectBranch62 : fast 8 state62.1 state62.2 = false := by
  apply rootBranch state62 rfl (by decide +kernel)
  apply restJoin state62 0 2 part62_0
  apply restJoin state62 2 3 part62_2
  apply restJoin state62 5 6 part62_5
  apply restJoin state62 11 4 part62_11
  apply restJoin state62 15 5 part62_15
  apply restJoin state62 20 6 part62_20
  apply restJoin state62 26 6 part62_26
  apply restJoin state62 32 6 part62_32
  apply restJoin state62 38 6 part62_38
  apply restJoin state62 44 7 part62_44
  apply restJoin state62 51 7 part62_51
  apply restJoin state62 58 8 part62_58
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63_0 : span7 state63 0 9 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63_9 : span7 state63 9 7 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63_16 : span7 state63 16 11 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63_27 : span7 state63 27 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63_41 : span7 state63 41 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63_55 : span7 state63 55 8 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63_63 : span7 state63 63 29 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63_92 : span7 state63 92 14 = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part63_106 : span7 state63 106 34 = false := by decide +kernel

theorem rejectBranch63 : fast 8 state63.1 state63.2 = false := by
  apply rootBranch state63 rfl (by decide +kernel)
  apply restJoin state63 0 9 part63_0
  apply restJoin state63 9 7 part63_9
  apply restJoin state63 16 11 part63_16
  apply restJoin state63 27 14 part63_27
  apply restJoin state63 41 14 part63_41
  apply restJoin state63 55 8 part63_55
  apply restJoin state63 63 29 part63_63
  apply restJoin state63 92 14 part63_92
  apply restJoin state63 106 34 part63_106
  decide +kernel

-- The low half holds positive rows and the high half holds negative rows.
def cubeRows : List W := [(((((((((((524297*2^60+478864962115807232)*2^60+48084608531206144)*2^60+46629607065691461)*2^60+813648862378985439)*2^60+409773465650955815)*2^60+506540471447715839)*2^60+1152921504070041599)*2^60+1152921504070041599)*2^60+1152921504606846975)*2^60+1152921504322629144)*2^60+720012989600628405), (((((((((((1398496*2^60+21016683822273963)*2^60+432391042249207211)*2^60+432436525737793962)*2^60+585562971672146246)*2^60+755532701704810776)*2^60+44470847280267263)*2^60+864761497199247391)*2^60+1152921504606781503)*2^60+1152640098349350975)*2^60+1152920282520615399)*2^60+1015271429735693647), (((((((((((2517874*2^60+792690544353517261)*2^60+814377541604232909)*2^60+813603544044933171)*2^60+410676457314754080)*2^60+1067354376743028988)*2^60+750460666422214687)*2^60+1152851170222407648)*2^60+35958445454655424)*2^60+72057525352005568)*2^60+35994847969859583)*2^60+1147203699357961210), (((((((((((3902908*2^60+1005358660483868529)*2^60+1004793511431665521)*2^60+1005284305959673916)*2^60+503417450419706041)*2^60+798048699856471115)*2^60+644131294946525152)*2^60+34359738367)*2^60+1116892724767752191)*2^60+1080863910602473471)*2^60+1116906698207982071)*2^60+571915041556756330), (((((((((((4190687*2^60+143267456958727040)*2^60+108139202075458558)*2^60+143129059758571008)*2^60+54069592404658176)*2^60+18257596764257232)*2^60+1006627084484739071)*2^60+1152921470247108608)*2^60+17179869183)*2^60+1152921504573292544)*2^60+34628642985967)*2^60+303959168374538653), (((((((((((4193823*2^60+1044623456621624318)*2^60+143622124890489728)*2^60+108192013362495488)*2^60+504508762922491936)*2^60+37384473411588)*2^60+2199023255551)*2^60+1152921504606846975)*2^60+1152921487426977792)*2^60+0)*2^60+586400466961)*2^60+220781935432040514)]

set_option maxRecDepth 100000 in
theorem reject9 : fastSearch 9 cubeRows = false := by
  unfold fastSearch
  rw [← List.any_filter]
  have filtered : cubeRows.sublists.filter
      (fun ws => decide (ws.length ≤ 9+1) && (cuts ws == -1)) = [cubeRows] := by decide +kernel
  rw [filtered]
  change (fast 9 4 cubeRows || false) = false
  rw [Bool.or_false,fast_layer]
  have branchesK : children 4 cubeRows = [state0, state1, state2, state3, state4, state5, state6, state7, state8, state9, state10, state11, state12, state13, state14, state15, state16, state17, state18, state19, state20, state21, state22, state23, state24, state25, state26, state27, state28, state29, state30, state31, state32, state33, state34, state35, state36, state37, state38, state39, state40, state41, state42, state43, state44, state45, state46, state47, state48, state49, state50, state51, state52, state53, state54, state55, state56, state57, state58, state59, state60, state61, state62, state63] := by decide +kernel
  have head : (cubeRows == [goal] || cubeRows == [~~~goal]) = false := by decide +kernel
  simp only [Bool.false_and, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,head,Bool.false_or,branchesK,List.any_cons,List.any_nil,rejectBranch0, rejectBranch1, rejectBranch2, rejectBranch3, rejectBranch4, rejectBranch5, rejectBranch6, rejectBranch7, rejectBranch8, rejectBranch9, rejectBranch10, rejectBranch11, rejectBranch12, rejectBranch13, rejectBranch14, rejectBranch15, rejectBranch16, rejectBranch17, rejectBranch18, rejectBranch19, rejectBranch20, rejectBranch21, rejectBranch22, rejectBranch23, rejectBranch24, rejectBranch25, rejectBranch26, rejectBranch27, rejectBranch28, rejectBranch29, rejectBranch30, rejectBranch31, rejectBranch32, rejectBranch33, rejectBranch34, rejectBranch35, rejectBranch36, rejectBranch37, rejectBranch38, rejectBranch39, rejectBranch40, rejectBranch41, rejectBranch42, rejectBranch43, rejectBranch44, rejectBranch45, rejectBranch46, rejectBranch47, rejectBranch48, rejectBranch49, rejectBranch50, rejectBranch51, rejectBranch52, rejectBranch53, rejectBranch54, rejectBranch55, rejectBranch56, rejectBranch57, rejectBranch58, rejectBranch59, rejectBranch60, rejectBranch61, rejectBranch62, rejectBranch63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem floor9 (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Fk x) : 9 < binaryCost gs :=
  boundFromFast cubeRows rfl (by decide) reject9 (by decide +kernel) gs o hg he


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit :=
  ⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [15, 12]⟩],16⟩
theorem upper : Monotone2 witness ∧ witness.size = 11 ∧
    ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = Fk x := by
  refine ⟨?_,rfl,by decide +kernel⟩
  simp [Monotone2,witness]

theorem replacement (s : ℕ) (h : HasCircuitSize 6 Fk s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Fk x := by
  obtain ⟨⟨gs,o⟩,ok,cap,rep⟩ := h
  by_cases hm : Monotone2 (⟨gs,o⟩ : Circuit)
  · exact ⟨_,hm,cap,rep⟩
  have low := floor9 gs o (fun g hg => ok g hg) rep
  have le : binaryCost gs ≤ gs.length := List.length_filter_le _ _
  have ne : binaryCost gs ≠ gs.length := by
    intro same
    have all := List.length_filter_eq_length_iff.mp same
    apply hm
    intro g hg
    obtain ⟨op,arity⟩ := ok g hg
    refine ⟨?_,arity⟩
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    rcases op with ha | ho | hn
    · exact Or.inl ha
    · exact Or.inr ho
    · have real := all g hg
      simp [isBinary,hn] at real
  change gs.length ≤ s at cap
  refine ⟨witness,upper.1,?_,upper.2.2⟩
  rw [upper.2.1]
  omega

end PEqualNP.Outside.L_meta_84037

theorem PEqualNP.Outside.L_meta_84037 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383688 * 2 ^ 32 + 3903367296) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383688 * 2 ^ 32 + 3903367296) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_84037.replacement
