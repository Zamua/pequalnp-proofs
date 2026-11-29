import Mathlib
import PEqualNP.Defs

-- The signed circuit search is adapted from L_meta_15189.
namespace PEqualNP.Outside.L_meta_82071_packed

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

abbrev W := BitVec 636

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 318 := ((x >>> 318) ^^^ x).setWidth 318
def cuts (ws : List W) : BitVec 318 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 318) ++ (0 : BitVec 318)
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

def differs (i : Fin 318) (w : W) : Prop :=
  w.getLsbD (318+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 318) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra fail
  have ha : ¬ differs i a := fun h => fail (.inl h)
  have hb : ¬ differs i b := fun h => fail (.inr h)
  apply hd
  unfold differs at ha hb
  have ha' : a.getLsbD (318 + i.val) = a.getLsbD i.val := Classical.byContradiction ha
  have hb' : b.getLsbD (318 + i.val) = b.getLsbD i.val := Classical.byContradiction hb
  have hi : 318+i.val < 636 := by omega
  have hi' : i.val < 636 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha', hb']

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 318) :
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
  change (cuts ws)[j] = (BitVec.allOnes 318)[j]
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
  · change reachable av (BitVec.allOnes 636 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 636)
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

private def bit (k : Fin 636) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 636) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 636) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change ((0 : BitVec 636))[k.val] = false; simp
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
  Nat.testBit (4007717568 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)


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

def weightAt (q : Fin 6 → Fin 636) (a : W) := weight6 (fun i => a[(q i).val])

theorem weightAtLaw (q : Fin 6 → Fin 636) (a b z : W) (h : z ∈ basicOps a b) :
    weightAt q z ≤ weightAt q a + weightAt q b := by
  have hw := weight6Law (fun i => a[(q i).val]) (fun i => b[(q i).val])
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · simpa [weightAt] using hw.1
  · simpa [weightAt] using hw.2.1
  · simpa [weightAt] using hw.2.2.1
  · simpa [weightAt] using hw.2.2.2


abbrev Lane := BitVec 21

def coords (i : Fin 21) : Fin 6 → Fin 636 :=
  ![⟨i,by omega⟩,⟨339+i,by omega⟩,⟨360+i,by omega⟩,
    ⟨318+i,by omega⟩,⟨21+i,by omega⟩,⟨42+i,by omega⟩]

def stripe (v : W) (n : ℕ) : Lane := (v >>> n).setWidth 21

def planeA (v : W) : Lane :=
  ~~~((stripe v 0 ^^^ stripe v 360) ||| (stripe v 318 ^^^ stripe v 42))

def planeB (v : W) : Lane :=
  ~~~((stripe v 0 ^^^ stripe v 339) ||| (stripe v 318 ^^^ stripe v 21))

theorem nXor (a b : Bool) : (!(a ^^ b)) = (a == b) := by cases a <;> cases b <;> rfl

theorem aPlane (i : Fin 21) (v : W) : (planeA v).getLsbD i =
    fewA (fun j => v[(coords i j).val]) := by
  simp (disch := omega) [planeA,stripe,fewA,coords,BitVec.getLsbD_eq_getElem,i.isLt]
  exact congrArg₂ (fun x y : Bool => x && y) (nXor ..) (nXor ..)
theorem bPlane (i : Fin 21) (v : W) : (planeB v).getLsbD i =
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

theorem counts_ok (i : Fin 21) (ws : List W) :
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
theorem goal_three (g : W) (hg : g = goal ∨ g = ~~~goal) (i : Fin 21) :
    weightAt (coords i) g = 3 := by
  have all : ∀ j : Fin 21, weightAt (coords j) goal = 3 ∧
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
    let i : Fin 21 := ⟨j,hj⟩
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
    (sample : ∀ k : Fin 636, Fk (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) :
    budget < binaryCost gs := by
  by_contra hnot
  have low : binaryCost gs ≤ budget := Nat.le_of_not_lt hnot
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 636) :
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

def col0 : W := ((((((((((17179940416*2^60+36067417499148288)*2^60+10291570872950824)*2^60+20100751573504)*2^60+144405598337764352)*2^60+432345572821893120)*2^60+1150669705325838337)*2^60+1116892776240252924)*2^60+1090715668840463)*2^60+1080863919125315579)*2^60+828732914437721088)
def col1 : W := ((((((((((17191231040*2^60+57894922423492609)*2^60+497001760220553336)*2^60+5483094067560966)*2^60+823411755301834605)*2^60+1100061467883012607)*2^60+1150670804300599295)*2^60+1116963076332060668)*2^60+1090852973576207)*2^60+1080934279279558655)*2^60+837740714988113773)
def col2 : W := ((((((((((18522158698*2^60+900776218671097008)*2^60+15429588730852648)*2^60+396338117951181648)*2^60+144583809488657554)*2^60+448751576404721152)*2^60+1152920405632086017)*2^60+1152851204515039231)*2^60+1152921367302111231)*2^60+1152851144452603899)*2^60+1143913704056454290)
def col3 : W := ((((((((((45859733760*2^60+144190802882287965)*2^60+810650415626110614)*2^60+785209634055105643)*2^60+321503550458687589)*2^60+626258500387864575)*2^60+536870911)*2^60+1152921435887372287)*2^60+1152921504472629263)*2^60+1152921504606846972)*2^60+702403074445930741)
def col4 : W := ((((((((((48290999181*2^60+510736895534595694)*2^60+259215946848338143)*2^60+250456060995831809)*2^60+596665344018567136)*2^60+38163184251830271)*2^60+1152921504069976065)*2^60+1152921504606844928)*2^60+1125899906842608)*2^60+8589918211)*2^60+486663629584945130)
def col5 : W := ((((((((((67907603953*2^60+857788367582007304)*2^60+9020410843365607)*2^60+900191640138694541)*2^60+1116893807636381698)*2^60+57441579845287935)*2^60+1152921504606846974)*2^60+0)*2^60+1125899906842623)*2^60+1152921496016912389)*2^60+460095588717926439)
def col6 : W := ((((((((((68583420414*2^60+286118206794866575)*2^60+882441610343741444)*2^60+18032020762406926)*2^60+6600291131416)*2^60+73078099743604735)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1151795604700004352)*2^60+2)*2^60+368469625249343320)
def state0 : State := (2, [col0, col1, col2, col3, col4, col5, col6])
def col7 : W := ((((((((((18533449322*2^60+922603723595441329)*2^60+502139778078455160)*2^60+401801111267169110)*2^60+823589966452727807)*2^60+1116467471465840639)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)
def state1 : State := (2, [col7, col1, col2, col3, col4, col5, col6])
def col8 : W := ((((((((((11290624*2^60+21827504924344321)*2^60+486710189347602512)*2^60+5462993315987462)*2^60+679006156964070253)*2^60+667715895061119487)*2^60+1098974760958)*2^60+70300091807744)*2^60+137304735744)*2^60+70360154243076)*2^60+9007800550392685)
def state2 : State := (2, [col8, col1, col2, col3, col4, col5, col6])
def col9 : W := ((((((((((1342218282*2^60+864708801171948720)*2^60+5138017857901824)*2^60+396318017199608144)*2^60+178211150893202)*2^60+16406003582828032)*2^60+2250700306247680)*2^60+35958428274786307)*2^60+1151830651633270768)*2^60+71987225327288320)*2^60+315180789618733202)
def state3 : State := (2, [col9, col1, col2, col3, col4, col5, col6])
def col10 : W := ((((((((((2359296*2^60+4398063894529)*2^60+162129870189527056)*2^60+316659348832258)*2^60+28165642062757989)*2^60+576495943655031295)*2^60+532680703)*2^60+1116963007612585980)*2^60+1090852839489551)*2^60+1080934279279558652)*2^60+693625389431226469)
def state4 : State := (2, [col10, col1, col3, col2, col4, col5, col6])
def col11 : W := ((((((((((63048605504*2^60+202081327241886045)*2^60+1145522305657136894)*2^60+790376068773834351)*2^60+1116749663697764205)*2^60+1149824024615845887)*2^60+1150670804304789503)*2^60+1152921504606846975)*2^60+1152921504606715919)*2^60+1152921504606846975)*2^60+846518400002818045)
def state5 : State := (2, [col11, col1, col3, col2, col4, col5, col6])
def col12 : W := ((((((((((17188871744*2^60+57890524359598080)*2^60+334871890031026280)*2^60+5166434718728708)*2^60+795246113239076616)*2^60+523565524227981312)*2^60+1150670803767918592)*2^60+68719474688)*2^60+134086656)*2^60+3)*2^60+144115325556887304)
def state6 : State := (2, [col12, col1, col3, col2, col4, col5, col6])
def col13 : W := ((((((((((45857374464*2^60+144186404818393436)*2^60+648520545436583558)*2^60+784892974706273385)*2^60+293337908395929600)*2^60+49762556732833280)*2^60+4190208)*2^60+35958428274786307)*2^60+1151830651633139712)*2^60+71987225327288320)*2^60+8777685014704272)
def state7 : State := (2, [col13, col1, col3, col2, col4, col5, col6])
def col14 : W := ((((((((((788992*2^60+1266637395222528)*2^60+180319939167518808)*2^60+4864584145960960)*2^60+595953582038126432)*2^60+1147969600684543)*2^60+1150670803767918593)*2^60+1116963076332058624)*2^60+1090852973576192)*2^60+8556380163)*2^60+180215161334992744)
def state8 : State := (2, [col14, col1, col4, col2, col3, col5, col6])
def col15 : W := ((((((((((65481441229*2^60+567365180562865775)*2^60+575897767901372671)*2^60+251074570917431815)*2^60+824123517282275309)*2^60+1137076682534158335)*2^60+1152921504602656767)*2^60+1152921504606846972)*2^60+1125899906842623)*2^60+1080934279313096703)*2^60+1144189183238066159)
def state9 : State := (2, [col15, col1, col4, col2, col3, col5, col6])
def col16 : W := ((((((((((17190442048*2^60+56628285028270081)*2^60+316681821053034528)*2^60+618509921600006)*2^60+227458173263708173)*2^60+1098913498282328064)*2^60+532680702)*2^60+2044)*2^60+15)*2^60+1080934270723178492)*2^60+657525553653121029)
def state10 : State := (2, [col16, col1, col4, col2, col3, col5, col6])
def col17 : W := ((((((((((48290210189*2^60+509470258139373166)*2^60+78896007680819335)*2^60+245591476849870849)*2^60+711761980440704)*2^60+37015214651145728)*2^60+2250700302057472)*2^60+35958428274786304)*2^60+35046933266416)*2^60+33538048)*2^60+306448468249952386)
def state11 : State := (2, [col17, col1, col4, col2, col3, col5, col6])
def col18 : W := ((((((((((17188867136*2^60+55495788030066688)*2^60+9011614749556832)*2^60+5095687983858180)*2^60+792633534954078208)*2^60+19157959322042879)*2^60+1150670804300599294)*2^60+0)*2^60+1090852973576207)*2^60+1080934270723162117)*2^60+153122937086511141)
def state12 : State := (2, [col18, col1, col5, col2, col3, col4, col6])
def col19 : W := ((((((((((67909967857*2^60+860187501975433225)*2^60+497010556314362111)*2^60+900579046222397327)*2^60+1147672027984138095)*2^60+1138345088406257663)*2^60+1152921504606846975)*2^60+1116963076332060668)*2^60+1125899906842623)*2^60+1152921504573308927)*2^60+1144713366619529071)
def state13 : State := (2, [col19, col1, col5, col2, col3, col4, col6])
def col20 : W := ((((((((((2363904*2^60+2399134393425921)*2^60+487990145470996504)*2^60+387406083702786)*2^60+30778220347756397)*2^60+1080903508560969728)*2^60+1)*2^60+1116963076332060668)*2^60+0)*2^60+8556396538)*2^60+684617777901602632)
def state14 : State := (2, [col20, col1, col5, col2, col3, col4, col6])
def col21 : W := ((((((((((50718736817*2^60+802292579551940616)*2^60+8796093808775)*2^60+895095952154836361)*2^60+324260272682303490)*2^60+38283620523245056)*2^60+2250700306247680)*2^60+0)*2^60+35046933266416)*2^60+71987225293750272)*2^60+306972651631415298)
def state15 : State := (2, [col21, col1, col5, col2, col3, col4, col6])
def col22 : W := ((((((((((17190441024*2^60+56345710538358785)*2^60+298649829817491456)*2^60+17592188141574)*2^60+3221225480)*2^60+72092782705181183)*2^60+1150670804300599295)*2^60+1116963076332060668)*2^60+0)*2^60+2)*2^60+72057783058564936)
def state16 : State := (2, [col22, col1, col6, col2, col3, col4, col5])
def col23 : W := ((((((((((68584210430*2^60+287667418680000399)*2^60+1080793540746803324)*2^60+23497522641826318)*2^60+823418352371740541)*2^60+1101046784921436159)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152886457673580559)*2^60+1080934279279558655)*2^60+1134152557178892157)
def state17 : State := (2, [col23, col1, col6, col2, col3, col4, col5])
def col24 : W := ((((((((((790016*2^60+1549211885133824)*2^60+198351930403061880)*2^60+5465501879419392)*2^60+823411752080609125)*2^60+1027968685177831424)*2^60+0)*2^60+0)*2^60+1090852973576207)*2^60+1080934279279558653)*2^60+765682931929548837)
def state18 : State := (2, [col24, col1, col6, col2, col3, col4, col5])
def col25 : W := ((((((((((51392979390*2^60+229772496256507790)*2^60+583791780526249988)*2^60+18014428574265352)*2^60+6597069905936)*2^60+985317038423552)*2^60+2250700306247680)*2^60+35958428274786307)*2^60+1151795604700004352)*2^60+0)*2^60+296411842190778384)
def state19 : State := (2, [col25, col1, col6, col2, col3, col4, col5])
def col26 : W := (((((((((1073741840*2^60+4195328)*2^60+36028797019029568)*2^60+35201620643840)*2^60+13589998568734208)*2^60+536866817)*2^60+1152851135862671359)*2^60+1152921367167893519)*2^60+1152851144452603896)*2^60+693395273895669904)
def state20 : State := (2, [col26, col2, col3, col1, col4, col5, col6])
def col27 : W := ((((((((((64381892458*2^60+1044967020479643133)*2^60+826080004352767934)*2^60+1145518954987257723)*2^60+466052158326701303)*2^60+1061420078223851519)*2^60+1152920405632090111)*2^60+1152921504539740159)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606715127)
def state21 : State := (2, [col27, col2, col3, col1, col4, col5, col6])
def col28 : W := ((((((((((18522158698*2^60+900776217597355168)*2^60+15429588726657320)*2^60+360309320932152080)*2^60+144548607868013714)*2^60+435161577835986944)*2^60+1152920405095219200)*2^60+68652367872)*2^60+134217712)*2^60+3)*2^60+450518430160784386)
def state22 : State := (2, [col28, col2, col3, col1, col4, col5, col6])
def col29 : W := ((((((((((45859733760*2^60+144190801808546125)*2^60+810650415621915286)*2^60+749180837036076075)*2^60+321468348838043749)*2^60+612668501819130367)*2^60+4094)*2^60+70300024700928)*2^60+137304735744)*2^60+70360154243076)*2^60+9007800550260837)
def state23 : State := (2, [col29, col2, col3, col1, col4, col5, col6])
def col30 : W := ((((((((((268444168*2^60+288230376151852064)*2^60+4715809666564104)*2^60+72058010700087296)*2^60+424617780972672)*2^60+564213761441280)*2^60+1152920405095219201)*2^60+1152851204515037184)*2^60+1125762602106864)*2^60+8589918211)*2^60+486663028289326210)
def state24 : State := (2, [col30, col2, col4, col1, col3, col5, col6])
def col31 : W := ((((((((((66544713711*2^60+1123282738053840638)*2^60+269929725912626687)*2^60+574736168246926161)*2^60+740824535726252018)*2^60+486350546895110143)*2^60+1152921504606842881)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152851144452603899)*2^60+1143914305352073210)
def state25 : State := (2, [col31, col2, col4, col1, col3, col5, col6])
def col32 : W := ((((((((((18253714530*2^60+612545842519244944)*2^60+10713779064288544)*2^60+324280107251094352)*2^60+144159191707684882)*2^60+448187362643279872)*2^60+536866816)*2^60+2047)*2^60+1151795604700004367)*2^60+1152851135862685688)*2^60+657250675767128080)
def state26 : State := (2, [col32, col2, col4, col1, col3, col5, col6])
def col33 : W := ((((((((((48022555013*2^60+222506519382743630)*2^60+254500137181774039)*2^60+178398050295744513)*2^60+596240726237594464)*2^60+37598970490388991)*2^60+1098974756864)*2^60+70300091807744)*2^60+137304735744)*2^60+0)*2^60+601295618920)
def state27 : State := (2, [col33, col2, col4, col1, col3, col5, col6])
def col34 : W := ((((((((((18253710432*2^60+612543633832280064)*2^60+9007199523438624)*2^60+288251275868115712)*2^60+144115188612726786)*2^60+2251799847501312)*2^60+1152920405632086016)*2^60+0)*2^60+1125762602106879)*2^60+1152851135862669313)*2^60+451087839707273218)
def state28 : State := (2, [col34, col2, col5, col1, col3, col4, col6])
def col35 : W := ((((((((((68176052219*2^60+1146020952420824248)*2^60+15442800050779631)*2^60+1008278482221760477)*2^60+1117362428512312466)*2^60+503941356402507775)*2^60+1152921504606846975)*2^60+1152851204515039231)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921453067107511)
def state29 : State := (2, [col35, col2, col5, col1, col3, col4, col6])
def col36 : W := ((((((((((268448266*2^60+288232584838816944)*2^60+6422389207414024)*2^60+108086842083065936)*2^60+468620875930768)*2^60+446499776557219840)*2^60+1)*2^60+1152851204515039231)*2^60+1151795604700004352)*2^60+8589934586)*2^60+692825864349181072)
def state30 : State := (2, [col36, col2, col5, col1, col3, col4, col6])
def col37 : W := ((((((((((49653893521*2^60+245244733749727240)*2^60+13211319926983)*2^60+611940364270578829)*2^60+972778619023654912)*2^60+55189779997786623)*2^60+1098974760958)*2^60+0)*2^60+137304735744)*2^60+70360154243076)*2^60+9007749010653221)
def state31 : State := (2, [col37, col2, col5, col1, col3, col4, col6])
def col38 : W := ((((((((((18522157162*2^60+36083987483100288)*2^60+15200886012063744)*2^60+17605073047552)*2^60+2200096997392)*2^60+563104573554176)*2^60+1152920405632086017)*2^60+1152851204515039231)*2^60+1151795604700004352)*2^60+2)*2^60+368469573709603856)
def state32 : State := (2, [col38, col2, col6, col1, col3, col4, col5])
def col39 : W := ((((((((((68583421950*2^60+1150810437982863295)*2^60+882670313062530348)*2^60+414352533640541022)*2^60+144588209682791578)*2^60+521266571574771711)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921367302111231)*2^60+1152851144452603899)*2^60+1143913755596193754)
def state33 : State := (2, [col39, col2, col6, col1, col3, col4, col5])
def col40 : W := ((((((((((1536*2^60+864692231187996720)*2^60+228702718788904)*2^60+396320512878134096)*2^60+144581609391660162)*2^60+448188471831166976)*2^60+0)*2^60+0)*2^60+1125762602106879)*2^60+1152851144452603897)*2^60+775444130346850434)
def state34 : State := (2, [col40, col2, col6, col1, col3, col4, col5])
def col41 : W := ((((((((((50061263252*2^60+250034219311766287)*2^60+867240724331677700)*2^60+18014415689359374)*2^60+4400194134024)*2^60+72514995170050559)*2^60+1098974760958)*2^60+70300091807744)*2^60+0)*2^60+0)*2^60+51539739464)
def state35 : State := (2, [col41, col2, col6, col1, col3, col4, col5])
def col42 : W := ((((((((((43693375744*2^60+144115738368825420)*2^60+216174989727105174)*2^60+171559000452630529)*2^60+19709570830123104)*2^60+36169536655065087)*2^60+1)*2^60+1152921435887370240)*2^60+1125899772624896)*2^60+8589918208)*2^60+36145199424028896)
def state36 : State := (2, [col42, col3, col4, col1, col2, col5, col6])
def col43 : W := ((((((((((50457357197*2^60+510811960048058239)*2^60+853691372747343583)*2^60+864106694598306923)*2^60+898459323647131621)*2^60+628252147984629759)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)
def state37 : State := (2, [col43, col3, col4, col1, col2, col5, col6])
def col44 : W := ((((((((((2166358016*2^60+75064513462545)*2^60+594475425899005440)*2^60+613650633602475114)*2^60+301793979628564485)*2^60+590088963732799488)*2^60+536870910)*2^60+2047)*2^60+1151795604700004367)*2^60+1152921496016928764)*2^60+666257875021901845)
def state38 : State := (2, [col44, col3, col4, col1, col2, col5, col6])
def col45 : W := ((((((((((4597623437*2^60+366621157165770274)*2^60+43040957121232969)*2^60+78897060543201280)*2^60+576955773188444032)*2^60+1993647596765184)*2^60+1152921504069976064)*2^60+68719474688)*2^60+134217712)*2^60+3)*2^60+450518430160916234)
def state39 : State := (2, [col45, col3, col4, col1, col2, col5, col6])
def col46 : W := ((((((((((45316309248*2^60+144186386556129288)*2^60+524422)*2^60+604608252123032585)*2^60+288231475663339520)*2^60+36031820676202495)*2^60+536870910)*2^60+0)*2^60+1125899772624911)*2^60+1152921496016912388)*2^60+9577296038039589)
def state40 : State := (2, [col46, col3, col5, col1, col2, col4, col6])
def col47 : W := ((((((((((68451028465*2^60+857792783908165981)*2^60+819670826468951799)*2^60+1080793022070767599)*2^60+1150165882431729767)*2^60+647668259556950015)*2^60+1152921504606846975)*2^60+1152921435887372287)*2^60+1152921504606846975)*2^60+1152921504606846973)*2^60+1152921367125817591)
def state41 : State := (2, [col47, col3, col5, col1, col2, col4, col6])
def col48 : W := ((((((((((543424512*2^60+4416326158677)*2^60+810650415625586192)*2^60+180601381932073058)*2^60+33272074795348069)*2^60+590226679711662080)*2^60+1)*2^60+1152921435887372287)*2^60+1151795604700004352)*2^60+8589934584)*2^60+692825778407891152)
def state42 : State := (2, [col48, col3, col5, col1, col2, col4, col6])
def col49 : W := ((((((((((22591294705*2^60+713601981025878016)*2^60+9020410842841185)*2^60+295583388015661956)*2^60+828662331973042178)*2^60+21409759169085440)*2^60+1152921504069976064)*2^60+0)*2^60+134217712)*2^60+1)*2^60+450518292679886850)
def state43 : State := (2, [col49, col3, col5, col1, col2, col4, col6])
def col50 : W := ((((((((((45724205312*2^60+144190797510940941)*2^60+576463226406617092)*2^60+18014398509490186)*2^60+4400194002944)*2^60+175926155673599)*2^60+536870911)*2^60+1152921435887372287)*2^60+1151795604700004352)*2^60+0)*2^60+80221519430557776)
def state44 : State := (2, [col50, col3, col6, col1, col2, col4, col5])
def col51 : W := ((((((((((68718948862*2^60+286118212166213599)*2^60+1116628799563234966)*2^60+785227256308022383)*2^60+321505750555816061)*2^60+699160673975795711)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504472629263)*2^60+1152921504606846974)*2^60+990651180264716285)
def state45 : State := (2, [col51, col3, col6, col1, col2, col4, col5])
def col52 : W := ((((((((((135528448*2^60+5371347024)*2^60+234187189219493522)*2^60+767195235545615457)*2^60+321499150264684645)*2^60+626082574232190976)*2^60+0)*2^60+0)*2^60+1125899772624911)*2^60+1152921504606846972)*2^60+622181555015372965)
def state46 : State := (2, [col52, col3, col6, col1, col2, col4, col5])
def col53 : W := ((((((((((22859215102*2^60+141927409283925634)*2^60+305978383937124352)*2^60+17622252916740)*2^60+2200097128472)*2^60+72902173587931136)*2^60+1152921504069976064)*2^60+68719474688)*2^60+0)*2^60+2)*2^60+288248105818785544)
def state47 : State := (2, [col53, col3, col6, col1, col2, col4, col5])
def col54 : W := ((((((((((47481227649*2^60+217862182266736648)*2^60+8813272891591)*2^60+33790212282779649)*2^60+576461851815051264)*2^60+37172357831589887)*2^60+1152921504069976064)*2^60+0)*2^60+1125899906842608)*2^60+1)*2^60+450518842435766306)
def state48 : State := (2, [col54, col4, col5, col1, col2, col3, col6])
def col55 : W := ((((((((((68717375485*2^60+1150663080849866350)*2^60+268227544418812159)*2^60+1116857488851746701)*2^60+1137097299839897570)*2^60+58432406265528319)*2^60+1152921504606846975)*2^60+1152921504606844928)*2^60+1125899906842623)*2^60+1152921504606830599)*2^60+496240375867105263)
def state49 : State := (2, [col55, col4, col5, col1, col2, col3, col6])
def col56 : W := ((((((((((809771532*2^60+292874713267859046)*2^60+259207133575446552)*2^60+216665848713052160)*2^60+20203492203515872)*2^60+990826420240384)*2^60+1)*2^60+1152921504606844928)*2^60+0)*2^60+8589918210)*2^60+36144787149178824)
def state50 : State := (2, [col56, col4, col5, col1, col2, col3, col6])
def col57 : W := ((((((((((20426376304*2^60+639926185315270656)*2^60+9011597570474016)*2^60+866401427855914892)*2^60+540431955821330434)*2^60+20269222013698048)*2^60+536870910)*2^60+0)*2^60+15)*2^60+1152921496016912388)*2^60+9576746282160133)
def state51 : State := (2, [col57, col4, col5, col1, col2, col3, col6])
def col58 : W := ((((((((((48154943884*2^60+220676932034240014)*2^60+6768043824971780)*2^60+18014419984318464)*2^60+6597069897728)*2^60+985317038620671)*2^60+1152921504069976065)*2^60+1152921504606844928)*2^60+0)*2^60+2)*2^60+288249256870020936)
def state52 : State := (2, [col58, col4, col6, col1, col2, col3, col5])
def col59 : W := ((((((((((68719475711*2^60+576178170295222255)*2^60+1134889513367107807)*2^60+250473661773920271)*2^60+596665347239800824)*2^60+110255966956814335)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846960)*2^60+8589918211)*2^60+566883997964267514)
def state53 : State := (2, [col59, col4, col6, col1, col2, col3, col5])
def col60 : W := ((((((((((136055297*2^60+290059963500355680)*2^60+252447903023366363)*2^60+232441641011513345)*2^60+596658746948669408)*2^60+37177867213209600)*2^60+0)*2^60+0)*2^60+1125899906842608)*2^60+8589918209)*2^60+198414372714924194)
def state54 : State := (2, [col60, col4, col6, col1, col2, col3, col5])
def col61 : W := ((((((((((20428476530*2^60+65441274760626561)*2^60+875673566518769664)*2^60+17600778088462)*2^60+3221233688)*2^60+72092782704984064)*2^60+536870910)*2^60+2047)*2^60+1151795604700004352)*2^60+0)*2^60+80220368379322384)
def state55 : State := (2, [col61, col4, col6, col1, col2, col3, col5])
def col62 : W := ((((((((((67771810288*2^60+279356184484384776)*2^60+9020393663496196)*2^60+18032016467439628)*2^60+0)*2^60+262143)*2^60+1152921504606846974)*2^60+0)*2^60+0)*2^60+0)*2^60+288247968337756160)
def state56 : State := (2, [col62, col5, col6, col1, col2, col3, col4])
def col63 : W := ((((((((((68719214079*2^60+864550389892489103)*2^60+882441627523610855)*2^60+900191644433661839)*2^60+1116900407927513114)*2^60+130519679588630527)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1152921496016912391)*2^60+540317245629513599)
def state57 : State := (2, [col63, col5, col6, col1, col2, col3, col4])
def col64 : W := ((((((((((135793665*2^60+578432183097622528)*2^60+17179869411)*2^60+882159623671254913)*2^60+1116893807636381698)*2^60+57441579845025792)*2^60+0)*2^60+0)*2^60+1125899906842623)*2^60+1152921496016912389)*2^60+171847620380170279)
def state58 : State := (2, [col64, col5, col6, col1, col2, col3, col4])
def col65 : W := ((((((((((811610126*2^60+6762022310481799)*2^60+873421216680245248)*2^60+4294967298)*2^60+6600291131416)*2^60+73078099743342592)*2^60+1)*2^60+1152921504606846975)*2^60+1151795604700004352)*2^60+2)*2^60+80221656911587160)
def state59 : State := (2, [col65, col5, col6, col1, col2, col3, col4])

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

theorem rootBranch (s : State) (e : s.1 = 2)
    (no : (s.2 == [goal] || s.2 == [~~~goal]) = false)
    (h : rest7 s 0 = false) : fast 8 s.1 s.2 = false := by
  rw [fast_layer]
  have guard : (s.1 == 0 && (counts s.2).2.2 != 0) = false := by rw [e]; rfl
  simp only [guard,Bool.false_eq_true,↓reduceIte,no,Bool.false_or]
  have fn : checkChild = (fun x => fast 7 x.1 x.2) := rfl
  simpa only [rest7,List.drop_zero,fn] using h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_0 : span7 state0 0 15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_15 : span7 state0 15 21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_36 : span7 state0 36 24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part0_60 : span7 state0 60 58 = false := by decide +kernel
theorem rejectBranch0 : fast 8 state0.1 state0.2 = false := by
  apply rootBranch state0 rfl (by decide +kernel)
  apply restJoin state0 0 15 part0_0
  apply restJoin state0 15 21 part0_15
  apply restJoin state0 36 24 part0_36
  apply restJoin state0 60 58 part0_60
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_0 : span7 state1 0 12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_12 : span7 state1 12 12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_24 : span7 state1 24 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_35 : span7 state1 35 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_46 : span7 state1 46 8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_54 : span7 state1 54 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part1_65 : span7 state1 65 71 = false := by decide +kernel
theorem rejectBranch1 : fast 8 state1.1 state1.2 = false := by
  apply rootBranch state1 rfl (by decide +kernel)
  apply restJoin state1 0 12 part1_0
  apply restJoin state1 12 12 part1_12
  apply restJoin state1 24 11 part1_24
  apply restJoin state1 35 11 part1_35
  apply restJoin state1 46 8 part1_46
  apply restJoin state1 54 11 part1_54
  apply restJoin state1 65 71 part1_65
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_0 : span7 state2 0 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_16 : span7 state2 16 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_34 : span7 state2 34 22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part2_56 : span7 state2 56 64 = false := by decide +kernel
theorem rejectBranch2 : fast 8 state2.1 state2.2 = false := by
  apply rootBranch state2 rfl (by decide +kernel)
  apply restJoin state2 0 16 part2_0
  apply restJoin state2 16 18 part2_16
  apply restJoin state2 34 22 part2_34
  apply restJoin state2 56 64 part2_56
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_0 : span7 state3 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_14 : span7 state3 14 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_34 : span7 state3 34 24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part3_58 : span7 state3 58 60 = false := by decide +kernel
theorem rejectBranch3 : fast 8 state3.1 state3.2 = false := by
  apply rootBranch state3 rfl (by decide +kernel)
  apply restJoin state3 0 14 part3_0
  apply restJoin state3 14 20 part3_14
  apply restJoin state3 34 24 part3_34
  apply restJoin state3 58 60 part3_58
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_0 : span7 state4 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_14 : span7 state4 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_32 : span7 state4 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part4_52 : span7 state4 52 72 = false := by decide +kernel
theorem rejectBranch4 : fast 8 state4.1 state4.2 = false := by
  apply rootBranch state4 rfl (by decide +kernel)
  apply restJoin state4 0 14 part4_0
  apply restJoin state4 14 18 part4_14
  apply restJoin state4 32 20 part4_32
  apply restJoin state4 52 72 part4_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_0 : span7 state5 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_13 : span7 state5 13 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_32 : span7 state5 32 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_48 : span7 state5 48 61 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part5_109 : span7 state5 109 13 = false := by decide +kernel
theorem rejectBranch5 : fast 8 state5.1 state5.2 = false := by
  apply rootBranch state5 rfl (by decide +kernel)
  apply restJoin state5 0 13 part5_0
  apply restJoin state5 13 19 part5_13
  apply restJoin state5 32 16 part5_32
  apply restJoin state5 48 61 part5_48
  apply restJoin state5 109 13 part5_109
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_0 : span7 state6 0 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_16 : span7 state6 16 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_33 : span7 state6 33 21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part6_54 : span7 state6 54 66 = false := by decide +kernel
theorem rejectBranch6 : fast 8 state6.1 state6.2 = false := by
  apply rootBranch state6 rfl (by decide +kernel)
  apply restJoin state6 0 16 part6_0
  apply restJoin state6 16 17 part6_16
  apply restJoin state6 33 21 part6_33
  apply restJoin state6 54 66 part6_54
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_0 : span7 state7 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_14 : span7 state7 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_32 : span7 state7 32 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part7_50 : span7 state7 50 72 = false := by decide +kernel
theorem rejectBranch7 : fast 8 state7.1 state7.2 = false := by
  apply rootBranch state7 rfl (by decide +kernel)
  apply restJoin state7 0 14 part7_0
  apply restJoin state7 14 18 part7_14
  apply restJoin state7 32 18 part7_32
  apply restJoin state7 50 72 part7_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_0 : span7 state8 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_14 : span7 state8 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_32 : span7 state8 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part8_52 : span7 state8 52 70 = false := by decide +kernel
theorem rejectBranch8 : fast 8 state8.1 state8.2 = false := by
  apply rootBranch state8 rfl (by decide +kernel)
  apply restJoin state8 0 14 part8_0
  apply restJoin state8 14 18 part8_14
  apply restJoin state8 32 20 part8_32
  apply restJoin state8 52 70 part8_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_0 : span7 state9 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_13 : span7 state9 13 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_32 : span7 state9 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part9_52 : span7 state9 52 66 = false := by decide +kernel
theorem rejectBranch9 : fast 8 state9.1 state9.2 = false := by
  apply rootBranch state9 rfl (by decide +kernel)
  apply restJoin state9 0 13 part9_0
  apply restJoin state9 13 19 part9_13
  apply restJoin state9 32 20 part9_32
  apply restJoin state9 52 66 part9_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_0 : span7 state10 0 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_16 : span7 state10 16 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_32 : span7 state10 32 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_50 : span7 state10 50 36 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part10_86 : span7 state10 86 38 = false := by decide +kernel
theorem rejectBranch10 : fast 8 state10.1 state10.2 = false := by
  apply rootBranch state10 rfl (by decide +kernel)
  apply restJoin state10 0 16 part10_0
  apply restJoin state10 16 16 part10_16
  apply restJoin state10 32 18 part10_32
  apply restJoin state10 50 36 part10_50
  apply restJoin state10 86 38 part10_86
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_0 : span7 state11 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_14 : span7 state11 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_32 : span7 state11 32 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_49 : span7 state11 49 21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part11_70 : span7 state11 70 54 = false := by decide +kernel
theorem rejectBranch11 : fast 8 state11.1 state11.2 = false := by
  apply rootBranch state11 rfl (by decide +kernel)
  apply restJoin state11 0 14 part11_0
  apply restJoin state11 14 18 part11_14
  apply restJoin state11 32 17 part11_32
  apply restJoin state11 49 21 part11_49
  apply restJoin state11 70 54 part11_70
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_0 : span7 state12 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_14 : span7 state12 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_30 : span7 state12 30 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part12_50 : span7 state12 50 70 = false := by decide +kernel
theorem rejectBranch12 : fast 8 state12.1 state12.2 = false := by
  apply rootBranch state12 rfl (by decide +kernel)
  apply restJoin state12 0 14 part12_0
  apply restJoin state12 14 16 part12_14
  apply restJoin state12 30 20 part12_30
  apply restJoin state12 50 70 part12_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_0 : span7 state13 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_13 : span7 state13 13 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_32 : span7 state13 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part13_52 : span7 state13 52 68 = false := by decide +kernel
theorem rejectBranch13 : fast 8 state13.1 state13.2 = false := by
  apply rootBranch state13 rfl (by decide +kernel)
  apply restJoin state13 0 13 part13_0
  apply restJoin state13 13 19 part13_13
  apply restJoin state13 32 20 part13_32
  apply restJoin state13 52 68 part13_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_0 : span7 state14 0 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_16 : span7 state14 16 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_32 : span7 state14 32 24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part14_56 : span7 state14 56 66 = false := by decide +kernel
theorem rejectBranch14 : fast 8 state14.1 state14.2 = false := by
  apply rootBranch state14 rfl (by decide +kernel)
  apply restJoin state14 0 16 part14_0
  apply restJoin state14 16 16 part14_16
  apply restJoin state14 32 24 part14_32
  apply restJoin state14 56 66 part14_56
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_0 : span7 state15 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_14 : span7 state15 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_32 : span7 state15 32 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part15_50 : span7 state15 50 72 = false := by decide +kernel
theorem rejectBranch15 : fast 8 state15.1 state15.2 = false := by
  apply rootBranch state15 rfl (by decide +kernel)
  apply restJoin state15 0 14 part15_0
  apply restJoin state15 14 18 part15_14
  apply restJoin state15 32 18 part15_32
  apply restJoin state15 50 72 part15_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_0 : span7 state16 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_13 : span7 state16 13 15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_28 : span7 state16 28 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_46 : span7 state16 46 38 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part16_84 : span7 state16 84 44 = false := by decide +kernel
theorem rejectBranch16 : fast 8 state16.1 state16.2 = false := by
  apply rootBranch state16 rfl (by decide +kernel)
  apply restJoin state16 0 13 part16_0
  apply restJoin state16 13 15 part16_13
  apply restJoin state16 28 18 part16_28
  apply restJoin state16 46 38 part16_46
  apply restJoin state16 84 44 part16_84
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_0 : span7 state17 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_13 : span7 state17 13 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_32 : span7 state17 32 22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part17_54 : span7 state17 54 66 = false := by decide +kernel
theorem rejectBranch17 : fast 8 state17.1 state17.2 = false := by
  apply rootBranch state17 rfl (by decide +kernel)
  apply restJoin state17 0 13 part17_0
  apply restJoin state17 13 19 part17_13
  apply restJoin state17 32 22 part17_32
  apply restJoin state17 54 66 part17_54
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_0 : span7 state18 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_14 : span7 state18 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_30 : span7 state18 30 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_50 : span7 state18 50 49 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part18_99 : span7 state18 99 27 = false := by decide +kernel
theorem rejectBranch18 : fast 8 state18.1 state18.2 = false := by
  apply rootBranch state18 rfl (by decide +kernel)
  apply restJoin state18 0 14 part18_0
  apply restJoin state18 14 16 part18_14
  apply restJoin state18 30 20 part18_30
  apply restJoin state18 50 49 part18_50
  apply restJoin state18 99 27 part18_99
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_0 : span7 state19 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_14 : span7 state19 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_30 : span7 state19 30 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part19_48 : span7 state19 48 74 = false := by decide +kernel
theorem rejectBranch19 : fast 8 state19.1 state19.2 = false := by
  apply rootBranch state19 rfl (by decide +kernel)
  apply restJoin state19 0 14 part19_0
  apply restJoin state19 14 16 part19_14
  apply restJoin state19 30 18 part19_30
  apply restJoin state19 48 74 part19_48
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_0 : span7 state20 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_14 : span7 state20 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_30 : span7 state20 30 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_48 : span7 state20 48 35 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part20_83 : span7 state20 83 43 = false := by decide +kernel
theorem rejectBranch20 : fast 8 state20.1 state20.2 = false := by
  apply rootBranch state20 rfl (by decide +kernel)
  apply restJoin state20 0 14 part20_0
  apply restJoin state20 14 16 part20_14
  apply restJoin state20 30 18 part20_30
  apply restJoin state20 48 35 part20_48
  apply restJoin state20 83 43 part20_83
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_0 : span7 state21 0 12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_12 : span7 state21 12 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_28 : span7 state21 28 12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_40 : span7 state21 40 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part21_54 : span7 state21 54 68 = false := by decide +kernel
theorem rejectBranch21 : fast 8 state21.1 state21.2 = false := by
  apply rootBranch state21 rfl (by decide +kernel)
  apply restJoin state21 0 12 part21_0
  apply restJoin state21 12 16 part21_12
  apply restJoin state21 28 12 part21_28
  apply restJoin state21 40 14 part21_40
  apply restJoin state21 54 68 part21_54
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_0 : span7 state22 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_14 : span7 state22 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_30 : span7 state22 30 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part22_50 : span7 state22 50 72 = false := by decide +kernel
theorem rejectBranch22 : fast 8 state22.1 state22.2 = false := by
  apply rootBranch state22 rfl (by decide +kernel)
  apply restJoin state22 0 14 part22_0
  apply restJoin state22 14 16 part22_14
  apply restJoin state22 30 20 part22_30
  apply restJoin state22 50 72 part22_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_0 : span7 state23 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_14 : span7 state23 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_32 : span7 state23 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part23_52 : span7 state23 52 70 = false := by decide +kernel
theorem rejectBranch23 : fast 8 state23.1 state23.2 = false := by
  apply rootBranch state23 rfl (by decide +kernel)
  apply restJoin state23 0 14 part23_0
  apply restJoin state23 14 18 part23_14
  apply restJoin state23 32 20 part23_32
  apply restJoin state23 52 70 part23_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_0 : span7 state24 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_14 : span7 state24 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_32 : span7 state24 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part24_52 : span7 state24 52 72 = false := by decide +kernel
theorem rejectBranch24 : fast 8 state24.1 state24.2 = false := by
  apply rootBranch state24 rfl (by decide +kernel)
  apply restJoin state24 0 14 part24_0
  apply restJoin state24 14 18 part24_14
  apply restJoin state24 32 20 part24_32
  apply restJoin state24 52 72 part24_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_0 : span7 state25 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_13 : span7 state25 13 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_32 : span7 state25 32 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_48 : span7 state25 48 61 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part25_109 : span7 state25 109 13 = false := by decide +kernel
theorem rejectBranch25 : fast 8 state25.1 state25.2 = false := by
  apply rootBranch state25 rfl (by decide +kernel)
  apply restJoin state25 0 13 part25_0
  apply restJoin state25 13 19 part25_13
  apply restJoin state25 32 16 part25_32
  apply restJoin state25 48 61 part25_48
  apply restJoin state25 109 13 part25_109
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_0 : span7 state26 0 15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_15 : span7 state26 15 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_32 : span7 state26 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part26_52 : span7 state26 52 70 = false := by decide +kernel
theorem rejectBranch26 : fast 8 state26.1 state26.2 = false := by
  apply rootBranch state26 rfl (by decide +kernel)
  apply restJoin state26 0 15 part26_0
  apply restJoin state26 15 17 part26_15
  apply restJoin state26 32 20 part26_32
  apply restJoin state26 52 70 part26_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_0 : span7 state27 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_14 : span7 state27 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_32 : span7 state27 32 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part27_50 : span7 state27 50 70 = false := by decide +kernel
theorem rejectBranch27 : fast 8 state27.1 state27.2 = false := by
  apply rootBranch state27 rfl (by decide +kernel)
  apply restJoin state27 0 14 part27_0
  apply restJoin state27 14 18 part27_14
  apply restJoin state27 32 18 part27_32
  apply restJoin state27 50 70 part27_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_0 : span7 state28 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_13 : span7 state28 13 12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_25 : span7 state28 25 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_36 : span7 state28 36 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_53 : span7 state28 53 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part28_66 : span7 state28 66 66 = false := by decide +kernel
theorem rejectBranch28 : fast 8 state28.1 state28.2 = false := by
  apply rootBranch state28 rfl (by decide +kernel)
  apply restJoin state28 0 13 part28_0
  apply restJoin state28 13 12 part28_13
  apply restJoin state28 25 11 part28_25
  apply restJoin state28 36 17 part28_36
  apply restJoin state28 53 13 part28_53
  apply restJoin state28 66 66 part28_66
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_0 : span7 state29 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_13 : span7 state29 13 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_30 : span7 state29 30 10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_40 : span7 state29 40 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part29_59 : span7 state29 59 63 = false := by decide +kernel
theorem rejectBranch29 : fast 8 state29.1 state29.2 = false := by
  apply rootBranch state29 rfl (by decide +kernel)
  apply restJoin state29 0 13 part29_0
  apply restJoin state29 13 17 part29_13
  apply restJoin state29 30 10 part29_30
  apply restJoin state29 40 19 part29_40
  apply restJoin state29 59 63 part29_59
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_0 : span7 state30 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_14 : span7 state30 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_30 : span7 state30 30 22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part30_52 : span7 state30 52 70 = false := by decide +kernel
theorem rejectBranch30 : fast 8 state30.1 state30.2 = false := by
  apply rootBranch state30 rfl (by decide +kernel)
  apply restJoin state30 0 14 part30_0
  apply restJoin state30 14 16 part30_14
  apply restJoin state30 30 22 part30_30
  apply restJoin state30 52 70 part30_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_0 : span7 state31 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_14 : span7 state31 14 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_31 : span7 state31 31 21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part31_52 : span7 state31 52 68 = false := by decide +kernel
theorem rejectBranch31 : fast 8 state31.1 state31.2 = false := by
  apply rootBranch state31 rfl (by decide +kernel)
  apply restJoin state31 0 14 part31_0
  apply restJoin state31 14 17 part31_14
  apply restJoin state31 31 21 part31_31
  apply restJoin state31 52 68 part31_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_0 : span7 state32 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_14 : span7 state32 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_30 : span7 state32 30 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part32_48 : span7 state32 48 74 = false := by decide +kernel
theorem rejectBranch32 : fast 8 state32.1 state32.2 = false := by
  apply rootBranch state32 rfl (by decide +kernel)
  apply restJoin state32 0 14 part32_0
  apply restJoin state32 14 16 part32_14
  apply restJoin state32 30 18 part32_30
  apply restJoin state32 48 74 part32_48
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_0 : span7 state33 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_13 : span7 state33 13 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_30 : span7 state33 30 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_44 : span7 state33 44 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part33_62 : span7 state33 62 62 = false := by decide +kernel
theorem rejectBranch33 : fast 8 state33.1 state33.2 = false := by
  apply rootBranch state33 rfl (by decide +kernel)
  apply restJoin state33 0 13 part33_0
  apply restJoin state33 13 17 part33_13
  apply restJoin state33 30 14 part33_30
  apply restJoin state33 44 18 part33_44
  apply restJoin state33 62 62 part33_62
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_0 : span7 state34 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_14 : span7 state34 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_30 : span7 state34 30 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part34_50 : span7 state34 50 72 = false := by decide +kernel
theorem rejectBranch34 : fast 8 state34.1 state34.2 = false := by
  apply rootBranch state34 rfl (by decide +kernel)
  apply restJoin state34 0 14 part34_0
  apply restJoin state34 14 16 part34_14
  apply restJoin state34 30 20 part34_30
  apply restJoin state34 50 72 part34_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_0 : span7 state35 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_14 : span7 state35 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_32 : span7 state35 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part35_52 : span7 state35 52 68 = false := by decide +kernel
theorem rejectBranch35 : fast 8 state35.1 state35.2 = false := by
  apply rootBranch state35 rfl (by decide +kernel)
  apply restJoin state35 0 14 part35_0
  apply restJoin state35 14 18 part35_14
  apply restJoin state35 32 20 part35_32
  apply restJoin state35 52 68 part35_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_0 : span7 state36 0 15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_15 : span7 state36 15 21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_36 : span7 state36 36 24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part36_60 : span7 state36 60 58 = false := by decide +kernel
theorem rejectBranch36 : fast 8 state36.1 state36.2 = false := by
  apply rootBranch state36 rfl (by decide +kernel)
  apply restJoin state36 0 15 part36_0
  apply restJoin state36 15 21 part36_15
  apply restJoin state36 36 24 part36_36
  apply restJoin state36 60 58 part36_60
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_0 : span7 state37 0 12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_12 : span7 state37 12 12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_24 : span7 state37 24 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_35 : span7 state37 35 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_46 : span7 state37 46 8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_54 : span7 state37 54 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part37_65 : span7 state37 65 71 = false := by decide +kernel
theorem rejectBranch37 : fast 8 state37.1 state37.2 = false := by
  apply rootBranch state37 rfl (by decide +kernel)
  apply restJoin state37 0 12 part37_0
  apply restJoin state37 12 12 part37_12
  apply restJoin state37 24 11 part37_24
  apply restJoin state37 35 11 part37_35
  apply restJoin state37 46 8 part37_46
  apply restJoin state37 54 11 part37_54
  apply restJoin state37 65 71 part37_65
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_0 : span7 state38 0 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_16 : span7 state38 16 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_34 : span7 state38 34 23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part38_57 : span7 state38 57 61 = false := by decide +kernel
theorem rejectBranch38 : fast 8 state38.1 state38.2 = false := by
  apply rootBranch state38 rfl (by decide +kernel)
  apply restJoin state38 0 16 part38_0
  apply restJoin state38 16 18 part38_16
  apply restJoin state38 34 23 part38_34
  apply restJoin state38 57 61 part38_57
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_0 : span7 state39 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_14 : span7 state39 14 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_34 : span7 state39 34 22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part39_56 : span7 state39 56 64 = false := by decide +kernel
theorem rejectBranch39 : fast 8 state39.1 state39.2 = false := by
  apply rootBranch state39 rfl (by decide +kernel)
  apply restJoin state39 0 14 part39_0
  apply restJoin state39 14 20 part39_14
  apply restJoin state39 34 22 part39_34
  apply restJoin state39 56 64 part39_56
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_0 : span7 state40 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_13 : span7 state40 13 15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_28 : span7 state40 28 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_42 : span7 state40 42 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_53 : span7 state40 53 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part40_66 : span7 state40 66 66 = false := by decide +kernel
theorem rejectBranch40 : fast 8 state40.1 state40.2 = false := by
  apply rootBranch state40 rfl (by decide +kernel)
  apply restJoin state40 0 13 part40_0
  apply restJoin state40 13 15 part40_13
  apply restJoin state40 28 14 part40_28
  apply restJoin state40 42 11 part40_42
  apply restJoin state40 53 13 part40_53
  apply restJoin state40 66 66 part40_66
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_0 : span7 state41 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_13 : span7 state41 13 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_30 : span7 state41 30 10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_40 : span7 state41 40 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part41_59 : span7 state41 59 63 = false := by decide +kernel
theorem rejectBranch41 : fast 8 state41.1 state41.2 = false := by
  apply rootBranch state41 rfl (by decide +kernel)
  apply restJoin state41 0 13 part41_0
  apply restJoin state41 13 17 part41_13
  apply restJoin state41 30 10 part41_30
  apply restJoin state41 40 19 part41_40
  apply restJoin state41 59 63 part41_59
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_0 : span7 state42 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_14 : span7 state42 14 17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_31 : span7 state42 31 23 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part42_54 : span7 state42 54 68 = false := by decide +kernel
theorem rejectBranch42 : fast 8 state42.1 state42.2 = false := by
  apply rootBranch state42 rfl (by decide +kernel)
  apply restJoin state42 0 14 part42_0
  apply restJoin state42 14 17 part42_14
  apply restJoin state42 31 23 part42_31
  apply restJoin state42 54 68 part42_54
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_0 : span7 state43 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_14 : span7 state43 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_32 : span7 state43 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part43_52 : span7 state43 52 68 = false := by decide +kernel
theorem rejectBranch43 : fast 8 state43.1 state43.2 = false := by
  apply rootBranch state43 rfl (by decide +kernel)
  apply restJoin state43 0 14 part43_0
  apply restJoin state43 14 18 part43_14
  apply restJoin state43 32 20 part43_32
  apply restJoin state43 52 68 part43_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_0 : span7 state44 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_14 : span7 state44 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_30 : span7 state44 30 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part44_48 : span7 state44 48 74 = false := by decide +kernel
theorem rejectBranch44 : fast 8 state44.1 state44.2 = false := by
  apply rootBranch state44 rfl (by decide +kernel)
  apply restJoin state44 0 14 part44_0
  apply restJoin state44 14 16 part44_14
  apply restJoin state44 30 18 part44_30
  apply restJoin state44 48 74 part44_48
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_0 : span7 state45 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_13 : span7 state45 13 11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_24 : span7 state45 24 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_38 : span7 state45 38 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part45_58 : span7 state45 58 66 = false := by decide +kernel
theorem rejectBranch45 : fast 8 state45.1 state45.2 = false := by
  apply rootBranch state45 rfl (by decide +kernel)
  apply restJoin state45 0 13 part45_0
  apply restJoin state45 13 11 part45_13
  apply restJoin state45 24 14 part45_24
  apply restJoin state45 38 20 part45_38
  apply restJoin state45 58 66 part45_58
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_0 : span7 state46 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_14 : span7 state46 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_30 : span7 state46 30 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part46_50 : span7 state46 50 72 = false := by decide +kernel
theorem rejectBranch46 : fast 8 state46.1 state46.2 = false := by
  apply rootBranch state46 rfl (by decide +kernel)
  apply restJoin state46 0 14 part46_0
  apply restJoin state46 14 16 part46_14
  apply restJoin state46 30 20 part46_30
  apply restJoin state46 50 72 part46_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_0 : span7 state47 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_14 : span7 state47 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_32 : span7 state47 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part47_52 : span7 state47 52 68 = false := by decide +kernel
theorem rejectBranch47 : fast 8 state47.1 state47.2 = false := by
  apply rootBranch state47 rfl (by decide +kernel)
  apply restJoin state47 0 14 part47_0
  apply restJoin state47 14 18 part47_14
  apply restJoin state47 32 20 part47_32
  apply restJoin state47 52 68 part47_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_0 : span7 state48 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_14 : span7 state48 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_32 : span7 state48 32 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part48_50 : span7 state48 50 70 = false := by decide +kernel
theorem rejectBranch48 : fast 8 state48.1 state48.2 = false := by
  apply rootBranch state48 rfl (by decide +kernel)
  apply restJoin state48 0 14 part48_0
  apply restJoin state48 14 18 part48_14
  apply restJoin state48 32 18 part48_32
  apply restJoin state48 50 70 part48_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_0 : span7 state49 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_13 : span7 state49 13 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_32 : span7 state49 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part49_52 : span7 state49 52 68 = false := by decide +kernel
theorem rejectBranch49 : fast 8 state49.1 state49.2 = false := by
  apply rootBranch state49 rfl (by decide +kernel)
  apply restJoin state49 0 13 part49_0
  apply restJoin state49 13 19 part49_13
  apply restJoin state49 32 20 part49_32
  apply restJoin state49 52 68 part49_52
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_0 : span7 state50 0 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_16 : span7 state50 16 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_34 : span7 state50 34 25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part50_59 : span7 state50 59 63 = false := by decide +kernel
theorem rejectBranch50 : fast 8 state50.1 state50.2 = false := by
  apply rootBranch state50 rfl (by decide +kernel)
  apply restJoin state50 0 16 part50_0
  apply restJoin state50 16 18 part50_16
  apply restJoin state50 34 25 part50_34
  apply restJoin state50 59 63 part50_59
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_0 : span7 state51 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_14 : span7 state51 14 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_32 : span7 state51 32 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part51_50 : span7 state51 50 72 = false := by decide +kernel
theorem rejectBranch51 : fast 8 state51.1 state51.2 = false := by
  apply rootBranch state51 rfl (by decide +kernel)
  apply restJoin state51 0 14 part51_0
  apply restJoin state51 14 18 part51_14
  apply restJoin state51 32 18 part51_32
  apply restJoin state51 50 72 part51_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_0 : span7 state52 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_13 : span7 state52 13 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_26 : span7 state52 26 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_44 : span7 state52 44 39 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part52_83 : span7 state52 83 45 = false := by decide +kernel
theorem rejectBranch52 : fast 8 state52.1 state52.2 = false := by
  apply rootBranch state52 rfl (by decide +kernel)
  apply restJoin state52 0 13 part52_0
  apply restJoin state52 13 13 part52_13
  apply restJoin state52 26 18 part52_26
  apply restJoin state52 44 39 part52_44
  apply restJoin state52 83 45 part52_83
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_0 : span7 state53 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_13 : span7 state53 13 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_32 : span7 state53 32 22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part53_54 : span7 state53 54 66 = false := by decide +kernel
theorem rejectBranch53 : fast 8 state53.1 state53.2 = false := by
  apply rootBranch state53 rfl (by decide +kernel)
  apply restJoin state53 0 13 part53_0
  apply restJoin state53 13 19 part53_13
  apply restJoin state53 32 22 part53_32
  apply restJoin state53 54 66 part53_54
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_0 : span7 state54 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_14 : span7 state54 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_30 : span7 state54 30 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_50 : span7 state54 50 49 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part54_99 : span7 state54 99 27 = false := by decide +kernel
theorem rejectBranch54 : fast 8 state54.1 state54.2 = false := by
  apply rootBranch state54 rfl (by decide +kernel)
  apply restJoin state54 0 14 part54_0
  apply restJoin state54 14 16 part54_14
  apply restJoin state54 30 20 part54_30
  apply restJoin state54 50 49 part54_50
  apply restJoin state54 99 27 part54_99
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_0 : span7 state55 0 14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_14 : span7 state55 14 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_30 : span7 state55 30 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part55_50 : span7 state55 50 72 = false := by decide +kernel
theorem rejectBranch55 : fast 8 state55.1 state55.2 = false := by
  apply rootBranch state55 rfl (by decide +kernel)
  apply restJoin state55 0 14 part55_0
  apply restJoin state55 14 16 part55_14
  apply restJoin state55 30 20 part55_30
  apply restJoin state55 50 72 part55_50
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_0 : span7 state56 0 15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_15 : span7 state56 15 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_34 : span7 state56 34 24 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part56_58 : span7 state56 58 60 = false := by decide +kernel
theorem rejectBranch56 : fast 8 state56.1 state56.2 = false := by
  apply rootBranch state56 rfl (by decide +kernel)
  apply restJoin state56 0 15 part56_0
  apply restJoin state56 15 19 part56_15
  apply restJoin state56 34 24 part56_34
  apply restJoin state56 58 60 part56_58
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_0 : span7 state57 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_13 : span7 state57 13 19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_32 : span7 state57 32 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_52 : span7 state57 52 65 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part57_117 : span7 state57 117 9 = false := by decide +kernel
theorem rejectBranch57 : fast 8 state57.1 state57.2 = false := by
  apply rootBranch state57 rfl (by decide +kernel)
  apply restJoin state57 0 13 part57_0
  apply restJoin state57 13 19 part57_13
  apply restJoin state57 32 20 part57_32
  apply restJoin state57 52 65 part57_52
  apply restJoin state57 117 9 part57_117
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_0 : span7 state58 0 16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_16 : span7 state58 16 18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_34 : span7 state58 34 25 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part58_59 : span7 state58 59 59 = false := by decide +kernel
theorem rejectBranch58 : fast 8 state58.1 state58.2 = false := by
  apply rootBranch state58 rfl (by decide +kernel)
  apply restJoin state58 0 16 part58_0
  apply restJoin state58 16 18 part58_16
  apply restJoin state58 34 25 part58_34
  apply restJoin state58 59 59 part58_59
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_0 : span7 state59 0 13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_13 : span7 state59 13 15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_28 : span7 state59 28 20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_48 : span7 state59 48 45 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part59_93 : span7 state59 93 33 = false := by decide +kernel
theorem rejectBranch59 : fast 8 state59.1 state59.2 = false := by
  apply rootBranch state59 rfl (by decide +kernel)
  apply restJoin state59 0 13 part59_0
  apply restJoin state59 13 15 part59_13
  apply restJoin state59 28 20 part59_28
  apply restJoin state59 48 45 part59_48
  apply restJoin state59 93 33 part59_93
  decide +kernel

open PEqualNP.CircuitLowerBounds
-- Positive inputs occupy the low halves and negative inputs the high halves.
-- The first 63 pairs also encode the 21 six-row tests.
def cubeRows : List W := [((((((((((17191231040*2^60+57894922423492609)*2^60+497001760220553336)*2^60+5483094067560966)*2^60+823411755301834605)*2^60+1100061467883012607)*2^60+1150670804300599295)*2^60+1116963076332060668)*2^60+1090852973576207)*2^60+1080934279279558655)*2^60+837740714988113773), ((((((((((18522158698*2^60+900776218671097008)*2^60+15429588730852648)*2^60+396338117951181648)*2^60+144583809488657554)*2^60+448751576404721152)*2^60+1152920405632086017)*2^60+1152851204515039231)*2^60+1152921367302111231)*2^60+1152851144452603899)*2^60+1143913704056454290), ((((((((((45859733760*2^60+144190802882287965)*2^60+810650415626110614)*2^60+785209634055105643)*2^60+321503550458687589)*2^60+626258500387864575)*2^60+536870911)*2^60+1152921435887372287)*2^60+1152921504472629263)*2^60+1152921504606846972)*2^60+702403074445930741), ((((((((((48290999181*2^60+510736895534595694)*2^60+259215946848338143)*2^60+250456060995831809)*2^60+596665344018567136)*2^60+38163184251830271)*2^60+1152921504069976065)*2^60+1152921504606844928)*2^60+1125899906842608)*2^60+8589918211)*2^60+486663629584945130), ((((((((((67907603953*2^60+857788367582007304)*2^60+9020410843365607)*2^60+900191640138694541)*2^60+1116893807636381698)*2^60+57441579845287935)*2^60+1152921504606846974)*2^60+0)*2^60+1125899906842623)*2^60+1152921496016912389)*2^60+460095588717926439), ((((((((((68583420414*2^60+286118206794866575)*2^60+882441610343741444)*2^60+18032020762406926)*2^60+6600291131416)*2^60+73078099743604735)*2^60+1152921504606846975)*2^60+1152921504606846975)*2^60+1151795604700004352)*2^60+2)*2^60+368469625249343320)]

set_option maxRecDepth 100000 in
theorem reject9 : fastSearch 9 cubeRows = false := by
  unfold fastSearch
  rw [← List.any_filter]
  have filtered : cubeRows.sublists.filter
      (fun ws => decide (ws.length ≤ 9+1) && (cuts ws == -1)) = [cubeRows] := by decide +kernel
  rw [filtered]
  change (fast 9 4 cubeRows || false) = false
  rw [Bool.or_false,fast_layer]
  have branchesK : children 4 cubeRows = [state0, state1, state2, state3, state4, state5, state6, state7, state8, state9, state10, state11, state12, state13, state14, state15, state16, state17, state18, state19, state20, state21, state22, state23, state24, state25, state26, state27, state28, state29, state30, state31, state32, state33, state34, state35, state36, state37, state38, state39, state40, state41, state42, state43, state44, state45, state46, state47, state48, state49, state50, state51, state52, state53, state54, state55, state56, state57, state58, state59] := by decide +kernel
  have head : (cubeRows == [goal] || cubeRows == [~~~goal]) = false := by decide +kernel
  simp only [Bool.false_and, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,head,Bool.false_or,branchesK,List.any_cons,List.any_nil,rejectBranch0, rejectBranch1, rejectBranch2, rejectBranch3, rejectBranch4, rejectBranch5, rejectBranch6, rejectBranch7, rejectBranch8, rejectBranch9, rejectBranch10, rejectBranch11, rejectBranch12, rejectBranch13, rejectBranch14, rejectBranch15, rejectBranch16, rejectBranch17, rejectBranch18, rejectBranch19, rejectBranch20, rejectBranch21, rejectBranch22, rejectBranch23, rejectBranch24, rejectBranch25, rejectBranch26, rejectBranch27, rejectBranch28, rejectBranch29, rejectBranch30, rejectBranch31, rejectBranch32, rejectBranch33, rejectBranch34, rejectBranch35, rejectBranch36, rejectBranch37, rejectBranch38, rejectBranch39, rejectBranch40, rejectBranch41, rejectBranch42, rejectBranch43, rejectBranch44, rejectBranch45, rejectBranch46, rejectBranch47, rejectBranch48, rejectBranch49, rejectBranch50, rejectBranch51, rejectBranch52, rejectBranch53, rejectBranch54, rejectBranch55, rejectBranch56, rejectBranch57, rejectBranch58, rejectBranch59]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem floor9 (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Fk x) : 9 < binaryCost gs :=
  boundFromFast cubeRows rfl (by decide) reject9 (by decide +kernel) gs o hg he


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit :=
  ⟨[⟨.or,[4,1]⟩,⟨.or,[5,3]⟩,⟨.and,[6,2]⟩,⟨.and,[8,7]⟩,
    ⟨.or,[9,4]⟩,⟨.and,[10,1]⟩,⟨.or,[11,0]⟩,⟨.or,[11,5]⟩,
    ⟨.and,[13,3]⟩,⟨.or,[14,8]⟩,⟨.and,[15,12]⟩],16⟩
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

end PEqualNP.Outside.L_meta_82071_packed

theorem PEqualNP.Outside.L_meta_82071 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3974152320) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_82071_packed.replacement
