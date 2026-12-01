import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123236_aux

-- Binary gate lower-bound lemmas from PEqualNP.Outside.L_meta_11237.
namespace Engine
abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

abbrev Bound := Nat × List Word × Nat × Word

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j

def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

variable {mask : Nat} {target : Word}

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w



def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb


variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

abbrev Witness := Word × Nat × Nat

def witnessWord (w : Witness) : Word := w.1

def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep

def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Word) (cont : List Word → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagShift (mask : Word) (move : WordMove) (word : Word) : Word :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Word) (move : WordMove) : Nat → Word → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Word) (move : WordMove) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Word) (move : WordMove) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Word} {move : WordMove} {n : Nat} {occupied : Word}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Word} {move : WordMove} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)




def GateWordMono (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)

theorem gateMonoOfAvailable {mask : Nat} {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWordMono mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

def normWord (mask w : Word) : Word :=
  if w < mask ^^^ w then w else mask ^^^ w

theorem xor_cancel_left (mask w : Word) : mask ^^^ (mask ^^^ w) = w := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem normWord_symm (mask w : Word) : normWord mask (mask ^^^ w) = normWord mask w := by
  unfold normWord
  rw [xor_cancel_left]
  by_cases h : w < mask ^^^ w
  · have h' : ¬(mask ^^^ w < w) := Nat.lt_asymm h
    simp [h, h']
  · by_cases h' : mask ^^^ w < w
    · simp [h, h']
    · have eq : w = mask ^^^ w := Nat.le_antisymm (Nat.le_of_not_lt h') (Nat.le_of_not_lt h)
      rw [if_neg h', if_neg h]; exact eq

theorem normWord_eq_or (mask w : Word) : normWord mask w = w ∨ normWord mask w = mask ^^^ w := by
  unfold normWord; split <;> simp

theorem normWord_idem (mask w : Word) : normWord mask (normWord mask w) = normWord mask w := by
  rcases normWord_eq_or mask w with h | h
  · rw [h, h]
  · rw [h, normWord_symm, h]

theorem normWord_zero (mask : Word) : normWord mask 0 = 0 := by
  unfold normWord
  rw [Nat.xor_zero]
  by_cases h : 0 < mask
  · rw [if_pos h]
  · have hm : mask = 0 := Nat.eq_zero_of_not_pos h
    rw [hm]; rfl

theorem normWord_mask (mask : Word) : normWord mask mask = 0 := by
  have h : normWord mask (mask ^^^ 0) = normWord mask 0 := normWord_symm mask 0
  rwa [Nat.xor_zero, normWord_zero] at h

theorem masked_xor {mask w : Word} (hw : Masked mask w) : Masked mask (mask ^^^ w) := by
  apply Nat.eq_of_testBit_eq; intro i
  have bit := congrArg (fun n : Nat => n.testBit i) hw
  simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
  cases hm : mask.testBit i <;> simp_all

theorem masked_norm {mask w : Word} (hw : Masked mask w) : Masked mask (normWord mask w) := by
  rcases normWord_eq_or mask w with h | h
  · rw [h]; exact hw
  · rw [h]; exact masked_xor hw

theorem proper_xor {mask w : Word} (hp : properWord mask w) : properWord mask (mask ^^^ w) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun x => mask ^^^ x) h
    rw [xor_cancel_left, Nat.xor_zero] at this
    exact hp.2 this
  · intro h
    have := congrArg (fun x => mask ^^^ x) h
    rw [xor_cancel_left, Nat.xor_self] at this
    exact hp.1 this

theorem proper_norm {mask w : Word} (hp : properWord mask w) : properWord mask (normWord mask w) := by
  rcases normWord_eq_or mask w with h | h
  · rw [h]; exact hp
  · rw [h]; exact proper_xor hp

theorem demorgan_and {mask a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  have bb := congrArg (fun n : Nat => n.testBit i) mb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba bb ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem demorgan_or {mask a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
    mask ^^^ (a ||| b) = (mask ^^^ a) &&& (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  have bb := congrArg (fun n : Nat => n.testBit i) mb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba bb ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem masked_and_self_xor {mask a : Word} (ma : Masked mask a) : a &&& (mask ^^^ a) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all

theorem masked_or_self_xor {mask a : Word} (ma : Masked mask a) : a ||| (mask ^^^ a) = mask := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all

theorem masked_or_mask {mask a : Word} (ma : Masked mask a) : a ||| mask = mask := by
  apply Nat.eq_of_testBit_eq; intro i
  have ba := congrArg (fun n : Nat => n.testBit i) ma
  simp only [Nat.testBit_and, Nat.testBit_or] at ba ⊢
  cases hm : mask.testBit i <;> cases ha : a.testBit i <;> simp_all

def AvBin (mask : Word) (bank : List Word) (w : Word) : Prop :=
  w = 0 ∨ w = mask ∨ w ∈ bank ∨ (mask ^^^ w) ∈ bank

theorem avBin_not {mask : Word} {bank : List Word} {w : Word}
    (h : AvBin mask bank w) : AvBin mask bank (mask ^^^ w) := by
  rcases h with rfl | hmask | hm | hm
  · exact Or.inr (Or.inl (Nat.xor_zero mask))
  · rw [hmask]; exact Or.inl (Nat.xor_self mask)
  · exact Or.inr (Or.inr (Or.inr (by rwa [xor_cancel_left])))
  · exact Or.inr (Or.inr (Or.inl hm))

theorem avBin_weaken {mask : Word} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvBin mask big x) (av : AvBin mask small w) : AvBin mask big w := by
  rcases av with rfl | rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h
  · simpa [xor_cancel_left] using avBin_not (sub (mask ^^^ w) h)

theorem avBin_of_av {mask : Word} {bank : List Word} {w : Word}
    (h : AvailableWord mask bank w) : AvBin mask bank w := by
  rcases h with rfl | rfl | hm
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl hm))

theorem masked_avBin {mask : Word} {bank : List Word} {w : Word}
    (all : ∀ x ∈ bank, Masked mask x) (av : AvBin mask bank w) : Masked mask w := by
  rcases av with rfl | rfl | hm | hm
  · simp [Masked]
  · simp [Masked]
  · exact all _ hm
  · simpa [xor_cancel_left] using masked_xor (all _ hm)

def GateBin (mask : Word) (bank : List Word) (out : Word) : Prop :=
  ∃ a b, AvBin mask bank a ∧ AvBin mask bank b ∧ (out = a &&& b ∨ out = a ||| b)

theorem gateBin_weaken {mask : Word} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvBin mask big x) (g : GateBin mask small out) : GateBin mask big out := by
  rcases g with ⟨a, b, ha, hb, eq⟩
  exact ⟨a, b, avBin_weaken sub ha, avBin_weaken sub hb, eq⟩

theorem masked_gateBin {mask : Word} {bank : List Word} {out : Word}
    (all : ∀ x ∈ bank, Masked mask x) (g : GateBin mask bank out) : Masked mask out := by
  rcases g with ⟨a, b, ha, hb, rfl | rfl⟩
  · have ma := masked_avBin all ha; have mb := masked_avBin all hb
    simp only [Masked] at ma mb ⊢; rw [Nat.land_assoc, mb]
  · have ma := masked_avBin all ha; have mb := masked_avBin all hb
    apply Nat.eq_of_testBit_eq; intro i
    have ba := congrArg (fun n : Nat => n.testBit i) ma
    have bb := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at ba bb ⊢
    cases hm : mask.testBit i <;> simp_all

def WordBuildsBin (mask : Word) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateBin mask roots w ∧ WordBuildsBin mask (w :: roots) ws

def BinLower (mask : Word) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuildsBin mask roots values →
    AvBin mask (values ++ roots) target → minimum ≤ values.length

theorem buildsBin_weaken {mask : Word} {small big values : List Word}
    (supply : ∀ w ∈ small, AvBin mask big w) (build : WordBuildsBin mask small values) :
    WordBuildsBin mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateBin_weaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
    · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (supply _ hw)

theorem buildsBin_append {mask : Word} {roots first second : List Word}
    (left : WordBuildsBin mask roots first)
    (right : WordBuildsBin mask (first ++ roots) second) :
    WordBuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    exact buildsBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) right

def binOp4 (mask : Word) (op : Nat) (a b : Word) : Word :=
  if op == 0 then a &&& b
  else if op == 1 then a ||| b
  else if op == 2 then a &&& (mask ^^^ b)
  else (mask ^^^ a) &&& b

def normBinOp4 (mask : Word) (op : Nat) (a b : Word) : Word :=
  normWord mask (binOp4 mask op a b)

def swapOp4 (op : Nat) : Nat :=
  if op == 2 then 3 else if op == 3 then 2 else op

theorem swapOp4_lt {op : Nat} (h : op < 4) : swapOp4 op < 4 := by
  unfold swapOp4
  split
  · decide
  · split
    · decide
    · exact h

theorem binOp4_swap (mask : Word) {op : Nat} (hop : op < 4) (a b : Word) :
    binOp4 mask (swapOp4 op) b a = binOp4 mask op a b := by
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [binOp4, swapOp4, Nat.land_comm, Nat.lor_comm]

theorem normBinOp4_swap (mask : Word) {op : Nat} (hop : op < 4) (a b : Word) :
    normBinOp4 mask (swapOp4 op) b a = normBinOp4 mask op a b := by
  unfold normBinOp4; rw [binOp4_swap mask hop]

theorem gateBin_normBinOp4 {mask : Word} {bank : List Word} {op : Nat} {a b : Word}
    (hop : op < 4) (ma : Masked mask a) (mb : Masked mask b)
    (ha : AvBin mask bank a) (hb : AvBin mask bank b) :
    GateBin mask bank (normBinOp4 mask op a b) := by
  have hna := avBin_not ha
  have hnb := avBin_not hb
  have mna := masked_xor ma
  have mnb := masked_xor mb
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  unfold normBinOp4
  rcases normWord_eq_or mask (binOp4 mask op a b) with heq | heq
  · rw [heq]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨a, b, ha, hb, Or.inl rfl⟩
    · exact ⟨a, b, ha, hb, Or.inr rfl⟩
    · exact ⟨a, mask ^^^ b, ha, hnb, Or.inl rfl⟩
    · exact ⟨mask ^^^ a, b, hna, hb, Or.inl rfl⟩
  · rw [heq]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨mask ^^^ a, mask ^^^ b, hna, hnb, Or.inr (demorgan_and ma mb)⟩
    · exact ⟨mask ^^^ a, mask ^^^ b, hna, hnb, Or.inl (demorgan_or ma mb)⟩
    · refine ⟨mask ^^^ a, b, hna, hb, Or.inr ?_⟩
      change mask ^^^ (a &&& (mask ^^^ b)) = (mask ^^^ a) ||| b
      rw [demorgan_and ma mnb, xor_cancel_left]
    · refine ⟨a, mask ^^^ b, ha, hnb, Or.inr ?_⟩
      change mask ^^^ ((mask ^^^ a) &&& b) = a ||| (mask ^^^ b)
      rw [demorgan_and mna mb, xor_cancel_left]

def LiveBin (mask target : Word) : Nat → Finset Word → Prop
  | 0, S => S = {normWord mask target} ∧ properWord mask target
  | k + 1, S =>
    ∃ (U : Finset Word) (a b : Word) (op : Nat),
      op < 4 ∧ S = insert a (insert b U) ∧
      properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      normWord mask a = a ∧ normWord mask b = b ∧
      normBinOp4 mask op a b ∉ insert a (insert b U) ∧
      LiveBin mask target k (insert (normBinOp4 mask op a b) U)

theorem LiveBin.stop {mask target : Word} (hp : properWord mask target) :
    LiveBin mask target 0 {normWord mask target} := ⟨rfl, hp⟩

theorem LiveBin.step {mask target : Word} {k : Nat} {U : Finset Word} {a b : Word} {op : Nat}
    (hop : op < 4) (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (na : normWord mask a = a) (nb : normWord mask b = b)
    (hfresh : normBinOp4 mask op a b ∉ insert a (insert b U))
    (tail : LiveBin mask target k (insert (normBinOp4 mask op a b) U)) :
    LiveBin mask target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, op, hop, rfl, ha, hb, hab, na, nb, hfresh, tail⟩

theorem LiveBin.ind {mask target : Word}
    {motive : ∀ (k : Nat) (S : Finset Word), LiveBin mask target k S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 {normWord mask target} (LiveBin.stop hp))
    (step : ∀ {k : Nat} {U : Finset Word} {a b : Word} {op : Nat}
      (hop : op < 4) (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (na : normWord mask a = a) (nb : normWord mask b = b)
      (hfresh : normBinOp4 mask op a b ∉ insert a (insert b U))
      (tail : LiveBin mask target k (insert (normBinOp4 mask op a b) U)),
      motive k (insert (normBinOp4 mask op a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (LiveBin.step hop ha hb hab na nb hfresh tail))
    {k : Nat} {S : Finset Word} (h : LiveBin mask target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, hop, rfl, ha, hb, hab, na, nb, hf, tail⟩ := h
    exact step hop ha hb hab na nb hf tail (ih tail)

theorem liveBinProps {mask target : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) : ∀ a ∈ S, properWord mask a ∧ normWord mask a = a := by
  induction h using LiveBin.ind with
  | stop hp =>
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨proper_norm hp, normWord_idem mask target⟩
  | step hop ha hb hab na nb hf tail ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨⟨ha, na⟩, ⟨hb, nb⟩, fun w hw => ih w (Finset.mem_insert_of_mem hw)⟩

theorem liveBinSize {mask target : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) : S.card ≤ k + 1 := by
  induction h using LiveBin.ind with
  | stop => simp
  | @step k U a b op hop ha hb hab na nb hf tail ih =>
    have hu : normBinOp4 mask op a b ∉ U := fun hm =>
      hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega

def binWitness (mask : Word) (nws : List Word) (w : Word) : Prop :=
  ∃ op a b, op < 4 ∧ a ∈ nws ∧ b ∈ nws ∧ properWord mask a ∧ properWord mask b ∧
    normWord mask a = a ∧ normWord mask b = b ∧ a ≠ b ∧ w = normBinOp4 mask op a b

theorem classifyGateBin {mask : Word} {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateBin mask bank out) :
    wordRep mask (bank.map (normWord mask)) (normWord mask out) ∨
    binWitness mask (bank.map (normWord mask)) (normWord mask out) := by
  let nbank := bank.map (normWord mask)
  have c0 : wordRep mask nbank 0 := Or.inr fun h => h.1 rfl
  have cnorm (x : Word) (hx : AvBin mask bank x) :
      x = 0 ∨ x = mask ∨ (normWord mask x ∈ nbank ∧ properWord mask (normWord mask x)) := by
    by_cases hz : x = 0
    · exact Or.inl hz
    by_cases hm : x = mask
    · exact Or.inr (Or.inl hm)
    have hp : properWord mask x := ⟨hz, hm⟩
    refine Or.inr (Or.inr ⟨?_, proper_norm hp⟩)
    rcases (hx.resolve_left hz).resolve_left hm with hmem | hmem
    · exact List.mem_map_of_mem hmem
    · rw [← normWord_symm]; exact List.mem_map_of_mem hmem
  rcases g with ⟨a, b, ha, hb, eq⟩
  have ma := masked_avBin all ha
  have mb := masked_avBin all hb
  have trivial_word (w : Word) (hw : AvBin mask bank w) : wordRep mask nbank (normWord mask w) := by
    rcases cnorm w hw with rfl | rfl | ⟨hm, _⟩
    · rw [normWord_zero]; exact c0
    · rw [normWord_mask]; exact c0
    · exact Or.inl hm
  rcases cnorm a ha with rfl | rfl | ⟨hma, pa⟩
  · rcases eq with rfl | rfl
    · simp only [Nat.zero_and, normWord_zero]; exact Or.inl c0
    · simp only [Nat.zero_or]; exact Or.inl (trivial_word b hb)
  · rcases eq with rfl | rfl
    · rw [Nat.land_comm, mb]; exact Or.inl (trivial_word b hb)
    · rw [Nat.lor_comm, masked_or_mask mb, normWord_mask]; exact Or.inl c0
  rcases cnorm b hb with rfl | rfl | ⟨hmb, pb⟩
  · rcases eq with rfl | rfl
    · simp only [Nat.and_zero, normWord_zero]; exact Or.inl c0
    · simp only [Nat.or_zero]; exact Or.inl (trivial_word a ha)
  · rcases eq with rfl | rfl
    · rw [ma]; exact Or.inl (trivial_word a ha)
    · rw [masked_or_mask ma, normWord_mask]; exact Or.inl c0
  let na := normWord mask a
  let nb := normWord mask b
  have mna : Masked mask na := masked_norm ma
  have mnb : Masked mask nb := masked_norm mb
  by_cases same : na = nb
  · have hrel : b = a ∨ b = mask ^^^ a := by
      rcases normWord_eq_or mask a with ea | ea <;> rcases normWord_eq_or mask b with eb | eb
      · left; exact eb.symm.trans (same.symm.trans ea)
      · right
        have h1 : a = mask ^^^ b := ea.symm.trans (same.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1
        rw [xor_cancel_left] at this; exact this.symm
      · right; exact eb.symm.trans (same.symm.trans ea)
      · left
        have h1 : mask ^^^ a = mask ^^^ b := ea.symm.trans (same.trans eb)
        have := congrArg (fun z => mask ^^^ z) h1
        rw [xor_cancel_left, xor_cancel_left] at this; exact this.symm
    rcases hrel with rfl | rfl <;> rcases eq with rfl | rfl
    · rw [Nat.and_self]; exact Or.inl (Or.inl hma)
    · rw [Nat.or_self]; exact Or.inl (Or.inl hma)
    · rw [masked_and_self_xor ma, normWord_zero]; exact Or.inl c0
    · rw [masked_or_self_xor ma, normWord_mask]; exact Or.inl c0
  -- General case: na ≠ nb, map all 8 sign/op combinations to op ∈ {0,1,2,3}!
  have ea : a = na ∨ a = mask ^^^ na := by
    rcases normWord_eq_or mask a with h | h
    · exact Or.inl h.symm
    · right; have := congrArg (fun z => mask ^^^ z) h; rw [xor_cancel_left] at this; exact this.symm
  have eb : b = nb ∨ b = mask ^^^ nb := by
    rcases normWord_eq_or mask b with h | h
    · exact Or.inl h.symm
    · right; have := congrArg (fun z => mask ^^^ z) h; rw [xor_cancel_left] at this; exact this.symm
  have mkWit (op : Nat) (hop : op < 4) (heq : normWord mask out = normBinOp4 mask op na nb) :
      binWitness mask nbank (normWord mask out) :=
    ⟨op, na, nb, hop, hma, hmb, pa, pb, normWord_idem mask a, normWord_idem mask b, same, heq⟩
  right
  rcases eq with hout | hout <;> rcases ea with hea | hea <;> rcases eb with heb | heb
  · exact mkWit 0 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 2 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 3 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 1 (by decide) (by rw [hout, hea, heb, ← demorgan_or mna mnb, normWord_symm]; rfl)
  · exact mkWit 1 (by decide) (by rw [hout, hea, heb]; rfl)
  · exact mkWit 3 (by decide) (by
      have h1 : mask ^^^ ((mask ^^^ na) &&& nb) = na ||| (mask ^^^ nb) := by
        rw [demorgan_and (masked_xor mna) mnb, xor_cancel_left]
      rw [hout, hea, heb, ← h1, normWord_symm]; rfl)
  · exact mkWit 2 (by decide) (by
      have h1 : mask ^^^ (na &&& (mask ^^^ nb)) = (mask ^^^ na) ||| nb := by
        rw [demorgan_and mna (masked_xor mnb), xor_cancel_left]
      rw [hout, hea, heb, ← h1, normWord_symm]; rfl)
  · exact mkWit 0 (by decide) (by rw [hout, hea, heb, ← demorgan_and mna mnb, normWord_symm]; rfl)

theorem pullBin {mask target : Word} {nws : List Word} {z : Word} {k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S)
    (hz : wordRep mask nws z ∨ binWitness mask nws z) (sub : ∀ a ∈ S, a ∈ nws ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ LiveBin mask target k' S' ∧ ∀ a ∈ S', a ∈ nws := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ nws
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a ∈ nws ∨ a = z) with hu | rfl
      · exact hu
      · exact hw
    · have hp := (liveBinProps h z hm).1
      rcases hz with hr | ⟨op, a, b, hop, ha, hb, pa, pb, na, nb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (normBinOp4 mask op a b)
        have ht : LiveBin mask target k (insert (normBinOp4 mask op a b) U) := by
          simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ nws := by
          intro v hv
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hmem
        have hf : normBinOp4 mask op a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨k + 1, insert a (insert b U), Nat.le_refl _,
          LiveBin.step hop pa pb hab na nb hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extractBinLive {mask target : Word} {roots values : List Word}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuildsBin mask roots values)
    (hit : AvBin mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ LiveBin mask target k S ∧ ∀ w ∈ S, w ∈ roots.map (normWord mask) := by
  have hm : normWord mask target ∈ (values ++ roots).map (normWord mask) := by
    rcases (hit.resolve_left p.1).resolve_left p.2 with hmem | hmem
    · exact List.mem_map_of_mem hmem
    · rw [← normWord_symm]; exact List.mem_map_of_mem hmem
  induction values generalizing roots with
  | nil =>
    exact ⟨0, {normWord mask target}, Nat.zero_le _, LiveBin.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact masked_gateBin all builds.1
      · exact all _ hv
    have ht : AvBin mask (ws ++ w :: roots) target := by
      rcases hit with rfl | rfl | hmem | hmem
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hmem)))
    have hm' : normWord mask target ∈ (ws ++ w :: roots).map (normWord mask) := by
      rcases (ht.resolve_left p.1).resolve_left p.2 with hmem | hmem
      · exact List.mem_map_of_mem hmem
      · rw [← normWord_symm]; exact List.mem_map_of_mem hmem
    obtain ⟨k, S, hk, live, sub⟩ := ih next builds.2 ht hm'
    have available : ∀ v ∈ S, v ∈ roots.map (normWord mask) ++ [normWord mask w] := by
      intro v h
      simpa [List.map_cons, or_comm] using sub v h
    obtain ⟨k', S', hk', hl, hsub⟩ := pullBin live (classifyGateBin all builds.1) available
    exact ⟨k', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem agreesNorm {i j mask w : Word} (m : AgreesAt i j mask) (hw : AgreesAt i j w) :
    AgreesAt i j (normWord mask w) := by
  rcases normWord_eq_or mask w with h | h
  · rw [h]; exact hw
  · rw [h]; simp only [AgreesAt, Nat.testBit_xor] at m hw ⊢; rw [m, hw]

theorem liveBinAgrees {mask target : Word} {i j k : Nat} {S : Finset Word}
    (h : LiveBin mask target k S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveBin.ind with
  | stop =>
    have hn := all _ (Finset.mem_singleton_self _)
    rcases normWord_eq_or mask target with h | h
    · rwa [h] at hn
    · rw [h] at hn
      change mask.testBit i = mask.testBit j at m
      change (mask ^^^ target).testBit i = (mask ^^^ target).testBit j at hn
      rw [Nat.testBit_xor, Nat.testBit_xor, m] at hn
      change target.testBit i = target.testBit j
      cases hmj : mask.testBit j <;> cases hti : target.testBit i <;> cases htj : target.testBit j <;> simp_all
  | @step k U a b op hop pa pb hab na nb hf tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · unfold normBinOp4
      apply agreesNorm m
      have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have mm : mask.testBit i = mask.testBit j := m
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl <;>
        simp [binOp4, AgreesAt, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, aa, bb, mm]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem essentialRequiredBin {mask target : Word} {stock : List Word} {entry : Witness}
    {S : Finset Word} {k : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock.map (normWord mask)) (live : LiveBin mask target k S) :
    normWord mask (witnessWord entry) ∈ S := by
  obtain ⟨w, p, n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp, mn⟩, tp⟩, tn⟩, unequal⟩, rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    obtain ⟨orig, omem, rfl⟩ := List.mem_map.mp (sub x hx)
    have horig : orig ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    have h := List.all_eq_true.mp rest orig omem
    have hag : AgreesAt p n orig := by simpa [horig, AgreesAt] using h
    exact agreesNorm (mp.trans mn.symm) hag
  have agree := liveBinAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsInBin {mask target : Word} {stock : List Word} {witnesses : List Witness}
    {S : Finset Word} {k : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock.map (normWord mask)) (live : LiveBin mask target k S) :
    (witnesses.map (fun e => normWord mask (witnessWord e))).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequiredBin (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLowerBin {mask target : Word} {stock : List Word} {witnesses : List Witness} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map (fun e => normWord mask (witnessWord e))).toFinset.card - 1) :
    BinLower mask stock target minimum := by
  intro values build hit
  obtain ⟨k, S, hk, live, sub⟩ := extractBinLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsInBin ok sub live)
  have size := liveBinSize live
  omega

def buildableBin (m g : Word) : Nat → Finset Word → Prop
  | 0, s => g ∈ s ∨ (m ^^^ g) ∈ s
  | n + 1, s => buildableBin m g n s ∨
      ∃ a b, (a ∈ s ∨ m ^^^ a ∈ s) ∧ (b ∈ s ∨ m ^^^ b ∈ s) ∧
        ∃ d : Bool, buildableBin m g n (insert (binWord d a b) s)

theorem supplyPoolBin {m g : Word} {n : Nat} {s q : Finset Word}
    (sub : ∀ w ∈ s, w ∈ q ∨ m ^^^ w ∈ q) (h : buildableBin m g n s) : buildableBin m g n q := by
  induction n generalizing s q with
  | zero =>
    rcases h with h1 | h1
    · exact sub g h1
    · rcases sub (m ^^^ g) h1 with h2 | h2
      · exact Or.inr h2
      · rw [xor_cancel_left] at h2; exact Or.inl h2
  | succ n ih =>
    have subPair {x : Word} (hx : x ∈ s ∨ m ^^^ x ∈ s) : x ∈ q ∨ m ^^^ x ∈ q := by
      rcases hx with h1 | h1
      · exact sub x h1
      · rcases sub (m ^^^ x) h1 with h2 | h2
        · exact Or.inr h2
        · rw [xor_cancel_left] at h2; exact Or.inl h2
    rcases h with h | ⟨a, b, ha, hb, d, h⟩
    · exact Or.inl (ih sub h)
    · refine Or.inr ⟨a, b, subPair ha, subPair hb, d, ih ?_ h⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl (Finset.mem_insert_self _ _)
      · rcases sub w hw with hq | hq
        · exact Or.inl (Finset.mem_insert_of_mem hq)
        · exact Or.inr (Finset.mem_insert_of_mem hq)

theorem buildableBinWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildableBin mask goal n pool) (supply : ∀ w ∈ pool, AvBin mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuildsBin mask bank values ∧
      AvBin mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero =>
    refine ⟨[], Nat.le_refl _, trivial, ?_⟩
    rcases h with h1 | h1
    · exact supply goal h1
    · simpa [xor_cancel_left] using avBin_not (supply _ h1)
  | succ n ih =>
    have supPair {w : Word} (hw : w ∈ pool ∨ mask ^^^ w ∈ pool) : AvBin mask bank w := by
      rcases hw with h1 | h1
      · exact supply w h1
      · simpa [xor_cancel_left] using avBin_not (supply _ h1)
    rcases h with h | ⟨a, b, ha, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · let w := binWord d a b
      have g : GateBin mask bank w :=
        ⟨a, b, supPair ha, supPair hb, by cases d <;> simp [w, binWord]⟩
      have growing : ∀ v ∈ insert w pool, AvBin mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
        · exact avBin_weaken (fun _ hh => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hh)))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih h growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)))) hit

theorem cofBinOp4 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) (a b : Word) :
    binOp4 mask op a b &&& m = binOp4 m op (a &&& m) (b &&& m) := by
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl
  · exact cofBinary m a b false
  · exact cofBinary m a b true
  · change (a &&& (mask ^^^ b)) &&& m = (a &&& m) &&& (m ^^^ (b &&& m))
    rw [← cofNot sub b]; exact cofBinary m a (mask ^^^ b) false
  · change ((mask ^^^ a) &&& b) &&& m = (m ^^^ (a &&& m)) &&& (b &&& m)
    rw [← cofNot sub a]; exact cofBinary m (mask ^^^ a) b false

theorem flNorm {mask m : Word} (sub : mask &&& m = m) (a : Word) :
    maskedFlat m (normWord mask a) ↔ maskedFlat m a := by
  rcases normWord_eq_or mask a with h | h
  · rw [h]
  · rw [h]; exact flNot sub a

theorem flBothOp4 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) {a b : Word}
    (ha : maskedFlat m a) (hb : maskedFlat m b) : maskedFlat m (normBinOp4 mask op a b) := by
  rw [normBinOp4, flNorm sub]
  unfold maskedFlat at *
  rw [cofBinOp4 sub hop]
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;>
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [binOp4, ha, hb]

theorem simpleBinOp4 {mask m : Word} (sub : mask &&& m = m) {op : Nat} (hop : op < 4) {a b : Word}
    (h : maskedFlat m a ∨ maskedFlat m b) :
    binOp4 mask op a b &&& m = 0 ∨ binOp4 mask op a b &&& m = m ∨
    binOp4 mask op a b &&& m = a &&& m ∨ binOp4 mask op a b &&& m = m ^^^ (a &&& m) ∨
    binOp4 mask op a b &&& m = b &&& m ∨ binOp4 mask op a b &&& m = m ^^^ (b &&& m) := by
  rw [cofBinOp4 sub hop]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]; simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by rw [Nat.lor_comm]; exact masked_or_mask (restrictWord m x)
  have top3 (x : Word) : (m ^^^ (x &&& m)) &&& m = m ^^^ (x &&& m) :=
    masked_xor (restrictWord m x)
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  have right3 (x : Word) : m &&& (m ^^^ (x &&& m)) = m ^^^ (x &&& m) := by
    rw [Nat.land_comm]; exact top3 x
  have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> rcases h with (ha | ha) | (hb | hb) <;>
    simp [binOp4, *, top1, top2, top3, right1, right2, right3]

theorem maskedBuildBin {mask goal : Word} {k : Nat} {s : Finset Word}
    (run : LiveBin mask goal k s) (m : Word) (submask : mask &&& m = m)
    (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n + (flatSet m s).card ≤ k ∧ buildableBin m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveBin.ind with
  | stop =>
    refine ⟨0, ?_, ?_⟩
    · have pgn : ¬ maskedFlat m (normWord mask goal) := by rwa [flNorm submask]
      simp only [flatSet, Finset.filter_singleton, pgn, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · rcases normWord_eq_or mask goal with h | h
      · left; simp [projectedStock, visibleWords, h]
      · right; rw [← cofNot submask goal, ← h]; simp [projectedStock, visibleWords]
  | @step k u a b op hop pa pb ab na nb fresh tail ih =>
    let v := normBinOp4 mask op a b
    obtain ⟨n, cap, built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n + (flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    have hv_rel : v &&& m = binOp4 mask op a b &&& m ∨
        v &&& m = m ^^^ (binOp4 mask op a b &&& m) := by
      rcases normWord_eq_or mask (binOp4 mask op a b) with h | h
      · left; simp [v, normBinOp4, h]
      · right; simp [v, normBinOp4, h, cofNot submask]
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k + 1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa, fb, ite_true, ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBothOp4 submask hop fa fb; simp only [vf, ite_true] at cap; omega | omega | tauto
      refine ⟨n, budget, supplyPoolBin ?_ built⟩
      intro w hw
      simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
      rcases hw with rfl | rfl | rfl | h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · have sc := simpleBinOp4 submask hop simple
        rcases hv_rel with e | e <;> rw [e]
        · rcases sc with c | c | c | c | c | c <;> rw [c]
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rcases sc with c | c | c | c | c | c <;> rw [c]
          · exact Or.inl (Or.inr (Or.inl (Nat.xor_zero m)))
          · exact Or.inl (Or.inl (Nat.xor_self m))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inl (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inl (by rw [xor_cancel_left]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa, fb, ite_false] at ca cb
      have ha_in : a &&& m ∈ projectedStock m (insert a (insert b u)) := by simp [projectedStock, prIns]
      have hb_in : b &&& m ∈ projectedStock m (insert a (insert b u)) := by simp [projectedStock, prIns]
      have hna_in : m ^^^ (m ^^^ (a &&& m)) ∈ projectedStock m (insert a (insert b u)) := by
        rwa [xor_cancel_left]
      have hnb_in : m ^^^ (m ^^^ (b &&& m)) ∈ projectedStock m (insert a (insert b u)) := by
        rwa [xor_cancel_left]
      have mkStep {a' b' : Word} {d : Bool}
          (ha' : a' ∈ projectedStock m (insert a (insert b u)) ∨ m ^^^ a' ∈ projectedStock m (insert a (insert b u)))
          (hb' : b' ∈ projectedStock m (insert a (insert b u)) ∨ m ^^^ b' ∈ projectedStock m (insert a (insert b u)))
          (heq : binOp4 mask op a b &&& m = binWord d a' b') :
          ∃ n', n' + (flatSet m (insert a (insert b u))).card ≤ k + 1 ∧
            buildableBin m (goal &&& m) n' (projectedStock m (insert a (insert b u))) := by
        refine ⟨n + 1, by omega, Or.inr ⟨a', b', ha', hb', d, supplyPoolBin ?_ built⟩⟩
        intro w hw
        simp only [projectedStock, prIns, Finset.mem_insert] at hw ⊢
        rcases hw with rfl | rfl | rfl | h
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · rcases hv_rel with e | e
          · exact Or.inl (Or.inl (e.trans heq))
          · exact Or.inr (by rw [e, xor_cancel_left]; exact Or.inl heq)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      have hcase : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by omega
      rcases hcase with rfl | rfl | rfl | rfl
      · exact mkStep (d := false) (Or.inl ha_in) (Or.inl hb_in) (cofBinOp4 (op := 0) submask (by decide) a b)
      · exact mkStep (d := true) (Or.inl ha_in) (Or.inl hb_in) (cofBinOp4 (op := 1) submask (by decide) a b)
      · exact mkStep (d := false) (Or.inl ha_in) (Or.inr hnb_in) (cofBinOp4 (op := 2) submask (by decide) a b)
      · exact mkStep (d := false) (Or.inr hna_in) (Or.inl hb_in) (cofBinOp4 (op := 3) submask (by decide) a b)

def availableBinB (mask : Word) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w || bank.contains (mask ^^^ w)

theorem availableBinB_spec {mask : Word} {bank : List Word} {v : Word} :
    availableBinB mask bank v = true ↔ AvBin mask bank v := by
  simp [availableBinB, AvBin, or_assoc]

def stockWordBin (mask : Word) (stock needed : List Word) (word : Word) : List Word :=
  let v := normWord mask (word &&& mask)
  if availableBinB mask stock v || needed.contains v then needed else v :: needed

def recipeStartBin (mask : Word) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWordBin mask stock seen word)) words) []

def recipeClosureBin (mask : Word) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (normWord mask (out &&& mask)) then
        stockWordBin mask stock (stockWordBin mask stock seen a) b else seen))
    history start

def recipeGateBin (mask : Word) (bank : List Word) (w a b : Word) : Bool :=
  availableBinB mask bank a && availableBinB mask bank b &&
    (w == normWord mask (a &&& b) || w == normWord mask (a ||| b) ||
     w == normWord mask (a &&& (mask ^^^ b)) || w == normWord mask ((mask ^^^ a) &&& b))

theorem recipeGateBin_spec {mask : Word} {bank : List Word} {v a b : Word}
    (ma : Masked mask a) (mb : Masked mask b)
    (h : recipeGateBin mask bank v a b = true) : GateBin mask bank v := by
  simp only [recipeGateBin, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableBinB_spec] at h
  obtain ⟨⟨ha, hb⟩, eq⟩ := h
  rcases eq with ((rfl | rfl) | rfl) | rfl
  · exact gateBin_normBinOp4 (op := 0) (by decide) ma mb ha hb
  · exact gateBin_normBinOp4 (op := 1) (by decide) ma mb ha hb
  · exact gateBin_normBinOp4 (op := 2) (by decide) ma mb ha hb
  · exact gateBin_normBinOp4 (op := 3) (by decide) ma mb ha hb

def replayRecipesBin (mask : Word) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := normWord mask (w &&& mask)
      if needed.contains v && !availableBinB mask bank v &&
          recipeGateBin mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

theorem replayRecipesBinBuilds (mask : Word) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuildsBin mask bank (replayRecipesBin mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuildsBin mask bank
      (if needed.contains (normWord mask (w &&& mask)) && !availableBinB mask bank (normWord mask (w &&& mask)) &&
          recipeGateBin mask bank (normWord mask (w &&& mask)) (a &&& mask) (b &&& mask) then
        normWord mask (w &&& mask) :: replayRecipesBin mask needed recipes (normWord mask (w &&& mask) :: bank)
      else replayRecipesBin mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGateBin_spec (restrictWord mask a) (restrictWord mask b) (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

def dagBoundClosesBin (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStartBin mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosureBin mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipesBin mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableBinB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

def KnownBin (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

def BinViable (mask target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k, k ≤ state.1 ∧ LiveBin mask target k state.2.1.toFinset

theorem boundClosesBinSound {mask target : Word} {state : RowState} {bound : Bound}
    (known : BinLower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : BinViable mask target state) :
    dagBoundClosesBin target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveBin mask target k ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let needed := recipeClosureBin cut stock history (recipeStartBin cut stock ws)
  let replay := replayRecipesBin cut needed history.reverse stock
  simp only [dagBoundClosesBin, dagForceWordEq, dagForceWordsEq, Nat.blt_eq,
    Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have hlen : replay.length + (fuel - flatCount cut ws) < minimum := length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuildBin live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvBin cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableBinB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableBinWords build supply
  have both := buildsBin_append (replayRecipesBinBuilds cut needed history.reverse stock) built
  have hit : AvBin cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact avBin_weaken (fun v hv => Or.inr (Or.inr (Or.inl (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv)))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem buildsBinMap {m n : Word} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word}
    (supply : ∀ v ∈ roots, AvBin n bank (f v))
    {values : List Word} (h : WordBuildsBin m roots values) :
    WordBuildsBin n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
      (src : ∀ v ∈ roots, AvBin n bank (f v))
      (h : AvBin m roots v) : AvBin n bank (f v) := by
    rcases h with rfl | rfl | hv | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
    · have h1 := src _ hv; rw [invert] at h1; simpa [xor_cancel_left] using avBin_not h1
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, b, ha, hb, eq | eq⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (supply _ hw)

theorem lowerBinMap {m n : Word} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvBin n bank (f v))
    (bound : BinLower n bank (f goal) minimum) :
    BinLower m roots goal minimum := by
  intro values build hit
  suffices AvBin n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsBinMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (Or.inl (List.mem_append_left _ (List.mem_map_of_mem hv))))
    · exact avBin_weaken (fun w hw => Or.inr (Or.inr (Or.inl (List.mem_append_right _ hw)))) (supply _ hr)
  · rcases List.mem_append.mp mem with hv | hr
    · have h1 : f (m ^^^ goal) ∈ values.map f ++ bank := List.mem_append_left _ (List.mem_map_of_mem hv)
      rw [invert] at h1
      exact Or.inr (Or.inr (Or.inr h1))
    · have h1 := supply _ hr
      rw [invert] at h1
      exact avBin_weaken (fun w hw => Or.inr (Or.inr (Or.inl (List.mem_append_right _ hw))))
        (by simpa [xor_cancel_left] using avBin_not h1)

theorem suppliesBinOfCheck {oldMask : Word} {old new : List Word} {rename : Word → Word}
    (h : new.all (fun w => availableBinB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvBin oldMask old (rename w) := by
  intro w hw
  exact availableBinB_spec.mp (List.all_eq_true.mp h w hw)

def dagShiftCheckBin (width mask goal oldMask oldGoal : Word) (stock old : List Word) (move : WordMove) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableBinB oldMask old (dagShift mask move w))

theorem dagShiftLowerBin {width mask goal oldMask oldGoal : Word} {stock old : List Word} {min : Nat}
    (move : WordMove) (origin : BinLower oldMask old oldGoal min)
    (ok : dagShiftCheckBin width mask goal oldMask oldGoal stock old move = true) :
    BinLower mask stock goal min := by
  simp only [dagShiftCheckBin, Bool.and_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded, unique⟩, masks⟩, goals⟩, supply⟩ := ok
  obtain ⟨andG, orG, xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr; rw [dagShiftLinear]; simp
  apply lowerBinMap (dagShift mask move) zero masks (fun w => by rw [xorG, masks]) andG orG (suppliesBinOfCheck supply)
  rwa [goals]


def gateTokenBin (a b op keep : Nat) : Nat := ((a * 64 + b) * 4 + op) * 4 + keep

theorem gateTokenBinFields {a b op keep : Nat} (hb : b < 64) (ho : op < 4) (hk : keep < 4) :
    gateTokenBin a b op keep % 4 = keep ∧
    gateTokenBin a b op keep / 4 % 4 = op ∧
    gateTokenBin a b op keep / (4 * 4 * 64) = a ∧
    gateTokenBin a b op keep / (4 * 4) % 64 = b := by
  unfold gateTokenBin; omega

def childStateBin (mask token : Nat) (state : RowState) : Option RowState :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 4
  let a := token / (4 * 4 * 64)
  let b := (token / (4 * 4)) % 64
  if fuel == 0 || b ≥ ws.length || a ≥ b then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := normBinOp4 mask op x y
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def HasChildBin (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧ a < b ∧ b < state.2.1.length ∧ op < 4 ∧ keep < 4 ∧
    childStateBin mask (gateTokenBin a b op keep) state = some child

theorem binaryChildBin {mask fuel a b op : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
    (hop : op < 4) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (normBinOp4 mask op x y)) (fresh : normBinOp4 mask op x y ∉ ws) :
    childStateBin mask (gateTokenBin a b op keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (normBinOp4 mask op x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (normBinOp4 mask op x y, x, y) :: history) := by
  obtain ⟨ke, ope, aa, bb⟩ := gateTokenBinFields (a := a) hb64 hop hk
  simp only [childStateBin, ke, ope, aa, bb, hx, hy]
  simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, properWord]

theorem stepProgressBin {mask fuel k op : Nat} {x y target : Word} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel) (hop : op < 4)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : normBinOp4 mask op x y ∉ insert x (insert y U))
    (tail : LiveBin mask target k (insert (normBinOp4 mask op x y) U)) :
    ∃ child, HasChildBin mask (fuel, ws, history) child ∧ BinViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := normBinOp4 mask op x y
  have p := (liveBinProps tail v (Finset.mem_insert_self _ _)).1
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep; cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, op, keep, ha, hab, hb, hop, keepLt, ?_⟩, ?_⟩
  · have eq := binaryChildBin (fuel := fuel) (history := history) hop hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveBin mask target k (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgressBin {mask target : Word} {state : RowState}
    (width : state.2.1.length ≤ 64) (h : BinViable mask target state) :
    normWord mask target ∈ state.2.1 ∨ ∃ child, HasChildBin mask state child ∧ BinViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨eq, _⟩ := live
    left
    change ws.toFinset = {normWord mask target} at eq
    rw [← List.mem_toFinset, eq]; simp
  | succ k =>
    right
    obtain ⟨U, x, y, op, hop, eq, px, py, xy, nx, ny, fresh, tail⟩ := live
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same; apply xy; rw [← getWord xm, same, getWord ym]
    by_cases hord : ws.idxOf x < ws.idxOf y
    · exact stepProgressBin nd width cap hop eq xy hord fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : normBinOp4 mask (swapOp4 op) y x ∉ insert y (insert x U) := by
        rw [normBinOp4_swap mask hop, Finset.insert_comm]; exact fresh
      have tail' : LiveBin mask target k (insert (normBinOp4 mask (swapOp4 op) y x) U) := by
        rw [normBinOp4_swap mask hop]; exact tail
      exact stepProgressBin nd width cap (swapOp4_lt hop) eq' xy.symm (by omega) fresh' tail'

theorem hcsGateWordMono {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or)
    (hlen : g.inputs.length ≤ 2) :
    GateWordMono (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) := Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateMonoOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen

def isNotOp : PEqualNP.CircuitLowerBounds.GateOp → Bool
  | PEqualNP.CircuitLowerBounds.GateOp.not => true
  | _ => false

def countNonNot : List PEqualNP.CircuitLowerBounds.Gate → Nat
  | [] => 0
  | g :: rest => (if isNotOp g.op then 0 else 1) + countNonNot rest

theorem countNonNot_le_sub {gs : List PEqualNP.CircuitLowerBounds.Gate}
    (h : ∃ g ∈ gs, g.op = PEqualNP.CircuitLowerBounds.GateOp.not) :
    countNonNot gs + 1 ≤ gs.length := by
  induction gs with
  | nil => obtain ⟨_, hm, _⟩ := h; simp at hm
  | cons g gs ih =>
    have hle : ∀ l, countNonNot l ≤ l.length := by
      intro l; induction l with
      | nil => simp [countNonNot]
      | cons x xs ihx => simp only [countNonNot, List.length_cons]; cases isNotOp x.op <;> simp <;> omega
    obtain ⟨g', hm, hop⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [countNonNot, hop, isNotOp, ite_true, Nat.zero_add, List.length_cons]
      have := hle gs; omega
    · have := ih ⟨g', hm, hop⟩
      simp only [countNonNot, List.length_cons]
      cases isNotOp g.op <;> simp <;> omega

theorem hcsBuildsBin {rows : Nat} (raw : List (BitVec rows)) (bank : List Word)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (sub0 : ∀ v ∈ raw, AvBin (fullMask rows) bank v.toNat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length ≤ countNonNot gs ∧ WordBuildsBin (fullMask rows) bank vs ∧
      ∀ v ∈ gs.foldl hcsStep raw, AvBin (fullMask rows) (vs ++ bank) v.toNat := by
  induction gs generalizing raw bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, fun v hv => sub0 v hv⟩
  | cons g gs ih =>
    let v := hcsGateVal raw g
    have hg := hfan g List.mem_cons_self
    have hop := hg.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have avRaw (i : Nat) : AvBin (fullMask rows) bank (raw.getD i 0).toNat := by
      rw [List.getD_eq_getElem?_getD]
      cases h : raw[i]? with
      | none => exact Or.inl rfl
      | some a => exact sub0 a (List.mem_of_getElem? h)
    rcases hop with h_and | h_or | h_not
    · have gm : GateWordMono (fullMask rows) (raw.map BitVec.toNat) v.toNat :=
        hcsGateWordMono raw g (Or.inl h_and) hg.2
      have gbin : GateBin (fullMask rows) bank v.toNat := by
        rcases gm with ⟨a, b, ha, hb, eq⟩
        exact ⟨a, b, avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av ha),
          avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av hb), eq⟩
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) (v.toNat :: bank) u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (sub0 u hu)
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) (v.toNat :: bank) sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨v.toNat :: xs, ?_, ⟨gbin, built⟩, fun u hu => ?_⟩
      · simp only [countNonNot, h_and, isNotOp, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
          simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) (reach u hu)
    · have gm : GateWordMono (fullMask rows) (raw.map BitVec.toNat) v.toNat :=
        hcsGateWordMono raw g (Or.inr h_or) hg.2
      have gbin : GateBin (fullMask rows) bank v.toNat := by
        rcases gm with ⟨a, b, ha, hb, eq⟩
        exact ⟨a, b, avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av ha),
          avBin_weaken (fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact sub0 y hy) (avBin_of_av hb), eq⟩
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) (v.toNat :: bank) u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hx)))) (sub0 u hu)
        · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) (v.toNat :: bank) sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨v.toNat :: xs, ?_, ⟨gbin, built⟩, fun u hu => ?_⟩
      · simp only [countNonNot, h_or, isNotOp, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · exact avBin_weaken (fun x hx => Or.inr (Or.inr (Or.inl (by
          simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hx)))) (reach u hu)
    · have hv : AvBin (fullMask rows) bank v.toNat := by
        obtain ⟨op, ins⟩ := g
        simp only at h_not; subst op
        cases ins with
        | nil =>
          have : v.toNat = fullMask rows ^^^ 0 := by simpa [v, hcsGateVal] using notNat (0 : BitVec rows)
          rw [this]; exact avBin_not (Or.inl rfl)
        | cons a _ =>
          have : v.toNat = fullMask rows ^^^ (raw.getD a 0).toNat := by
            simpa [v, hcsGateVal] using notNat (raw.getD a 0)
          rw [this]; exact avBin_not (avRaw a)
      have sub1 : ∀ u ∈ hcsStep raw g, AvBin (fullMask rows) bank u.toNat := by
        intro u hu
        simp only [hcsStep, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · exact sub0 u hu
        · exact hv
      obtain ⟨xs, len, built, reach⟩ := ih (hcsStep raw g) bank sub1 (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
      refine ⟨xs, ?_, built, reach⟩
      simp only [countNonNot, h_not, isNotOp, ite_true, Nat.zero_add]; exact len
end Engine

namespace Edge123236.CertificateData
def v0 : Nat := 4294967295
def v1 : Nat := 4008242176
def v2 : Nat := 2863311530
def v3 : Nat := 3435973836
def v4 : Nat := 4042322160
def v5 : Nat := 4278255360
def v6 : Nat := 4294901760
def v7 : Nat := 2290649224
def v8 : Nat := 2694881440
def v9 : Nat := 2852170240
def v10 : Nat := 2863267840
def v11 : Nat := 2863179776
def v12 : Nat := 858993459
def v13 : Nat := 572662306
def v14 : Nat := 808464432
def v15 : Nat := 855651072
def v16 : Nat := 858980352
def v17 : Nat := 572530688
def v18 : Nat := 252645135
def v19 : Nat := 168430090
def v20 : Nat := 202116108
def v21 : Nat := 251662080
def v22 : Nat := 252641280
def v23 : Nat := 235408384
def v24 : Nat := 16711935
def v25 : Nat := 11141290
def v26 : Nat := 13369548
def v27 : Nat := 15728880
def v28 : Nat := 16711680
def v29 : Nat := 15204352
def v30 : Nat := 3435921408
def v31 : Nat := 4042260480
def v32 : Nat := 4278190080
def v33 : Nat := 4008181760
def v34 : Nat := 538976288
def v35 : Nat := 570434048
def v36 : Nat := 572653568
def v37 : Nat := 134744072
def v38 : Nat := 167774720
def v39 : Nat := 168427520
def v40 : Nat := 168298496
def v41 : Nat := 202113024
def v42 : Nat := 251658240
def v43 : Nat := 235405312
def v44 : Nat := 11141120
def v45 : Nat := 13369344
def v46 : Nat := 15728640
def v47 : Nat := 1431655765
def v48 : Nat := 1145324612
def v49 : Nat := 1347440720
def v50 : Nat := 1426085120
def v51 : Nat := 1431633920
def v52 : Nat := 1145062400
def v53 : Nat := 3233857728
def v54 : Nat := 3422604288
def v55 : Nat := 3435711488
def v56 : Nat := 4026593280
def v57 : Nat := 3772833792
def v58 : Nat := 3993037824
def v59 : Nat := 1077952576
def v60 : Nat := 1140868096
def v61 : Nat := 1145307136
def v62 : Nat := 1342197760
def v63 : Nat := 1347420160
def v64 : Nat := 1077952512
def v65 : Nat := 8913032
def v66 : Nat := 10485920
def v67 : Nat := 11010048
def v68 : Nat := 2290614272
def v69 : Nat := 2694840320
def v70 : Nat := 2852126720
def v71 : Nat := 2863136768
def v72 : Nat := 50529027
def v73 : Nat := 33686018
def v74 : Nat := 50332416
def v75 : Nat := 50528256
def v76 : Nat := 33554432
def v77 : Nat := 805318656
def v78 : Nat := 808452096
def v79 : Nat := 538976256
def v80 : Nat := 201329664
def v81 : Nat := 201853952
def v82 : Nat := 3342387
def v83 : Nat := 2228258
def v84 : Nat := 3145776
def v85 : Nat := 3342336
def v86 : Nat := 2097152
def v87 : Nat := 855638016
def v88 : Nat := 570433536
def v89 : Nat := 12583104
def v90 : Nat := 13107200
def v91 : Nat := 572522496
def v92 : Nat := 234884096
def v93 : Nat := 14680064
def v94 : Nat := 1431786839
def v95 : Nat := 16515324
def v96 : Nat := 252448524
def v97 : Nat := 858796848
def v98 : Nat := 1431699455
def v99 : Nat := 4007717024
def v100 : Nat := 1145061376
def v101 : Nat := 3435186304
def v102 : Nat := 234883072
def v103 : Nat := 3993036800
def v104 : Nat := 2862655648
def v105 : Nat := 572530720
def v106 : Nat := 3772833952
def v107 : Nat := 14680224
def v108 : Nat := 4007657472
def v109 : Nat := 84215045
def v110 : Nat := 67372036
def v111 : Nat := 83887360
def v112 : Nat := 84213760
def v113 : Nat := 67108864
def v114 : Nat := 167774208
def v115 : Nat := 1426063360
def v116 : Nat := 1140867072
def v117 : Nat := 1145044992
def v118 : Nat := 201328640
def v119 : Nat := 2281736192
def v120 : Nat := 3221274624
def v121 : Nat := 3422552064
def v122 : Nat := 3422603264
def v123 : Nat := 234881024
def v124 : Nat := 858994487
def v125 : Nat := 16713215
def v126 : Nat := 872363007
def v127 : Nat := 252643850
def v128 : Nat := 1431654480
def v129 : Nat := (1844*10000000000000000+6744073709551615)
def v130 : Nat := (1721*10000000000000000+3013553676550144)
def v131 : Nat := (1229*10000000000000000+7829382473034410)
def v132 : Nat := (1475*10000000000000000+7395258967641292)
def v133 : Nat := (1736*10000000000000000+1641481138401520)
def v134 : Nat := (1837*10000000000000000+4966859414961920)
def v135 : Nat := (1844*10000000000000000+6462603027742720)
def v136 : Nat := (1844*10000000000000000+6744069414584320)
def v137 : Nat := (1224*10000000000000000+9977906276641280)
def v138 : Nat := (1469*10000000000000000+9973487531969536)
def v139 : Nat := (1729*10000000000000000+4086455919964160)
def v140 : Nat := (1837*10000000000000000+4686483949813760)
def v141 : Nat := (1837*10000000000000000+4966855136706560)
def v142 : Nat := (1714*10000000000000000+9962471683915776)
def v143 : Nat := (1229*10000000000000000+7829379609722880)
def v144 : Nat := (1475*10000000000000000+7395255531667456)
def v145 : Nat := (1736*10000000000000000+1641477096079360)
def v146 : Nat := (1844*10000000000000000+6462598732840960)
def v147 : Nat := (1721*10000000000000000+3013549702447104)
def v148 : Nat := (614*10000000000000000+8914691236517205)
def v149 : Nat := (491*10000000000000000+9131752989213764)
def v150 : Nat := (578*10000000000000000+7213827046133840)
def v151 : Nat := (612*10000000000000000+4988953138320640)
def v152 : Nat := (614*10000000000000000+8820867675914240)
def v153 : Nat := (614*10000000000000000+8914689804861440)
def v154 : Nat := (491*10000000000000000+8001162977804288)
def v155 : Nat := (983*10000000000000000+8263505978427528)
def v156 : Nat := (1157*10000000000000000+4427654092267680)
def v157 : Nat := (1229*10000000000000000+7641735351828480)
def v158 : Nat := (1229*10000000000000000+5012390698745856)
def v159 : Nat := (368*10000000000000000+9348814741910323)
def v160 : Nat := (245*10000000000000000+9565876494606882)
def v161 : Nat := (347*10000000000000000+2328296227680304)
def v162 : Nat := (367*10000000000000000+4993371882992384)
def v163 : Nat := (368*10000000000000000+9292520605548544)
def v164 : Nat := (368*10000000000000000+9348813882916864)
def v165 : Nat := (245*10000000000000000+9000718894301184)
def v166 : Nat := (1388*10000000000000000+9313184910721216)
def v167 : Nat := (1475*10000000000000000+7170082422194176)
def v168 : Nat := (1475*10000000000000000+4012834782248960)
def v169 : Nat := (108*10000000000000000+5102592571150095)
def v170 : Nat := 723401728380766730
def v171 : Nat := 868082074056920076
def v172 : Nat := (108*10000000000000000+880403494997760)
def v173 : Nat := (108*10000000000000000+5086035472220160)
def v174 : Nat := (108*10000000000000000+5102592318504960)
def v175 : Nat := (100*10000000000000000+8815112825339904)
def v176 : Nat := 281470681808895
def v177 : Nat := 187647121205930
def v178 : Nat := 225176545447116
def v179 : Nat := 264913582878960
def v180 : Nat := 280375465148160
def v181 : Nat := 281470681743360
def v182 : Nat := 255773892411392
def v183 : Nat := (1736*10000000000000000+1376567555522560)
def v184 : Nat := (1620*10000000000000000+4198440851210240)
def v185 : Nat := 71777214294589695
def v186 : Nat := 47851476196393130
def v187 : Nat := 57421771435671756
def v188 : Nat := 67555025218437360
def v189 : Nat := 71776119077928960
def v190 : Nat := 71777214277877760
def v191 : Nat := 63051081992634368
def v192 : Nat := (1721*10000000000000000+2757779784138752)
def v193 : Nat := 3974103040
def v194 : Nat := (462*10000000000000000+9771061636907072)
def v195 : Nat := (489*10000000000000000+9991162510656512)
def v196 : Nat := (491*10000000000000000+9056694140731392)
def v197 : Nat := (491*10000000000000000+9131751843889152)
def v198 : Nat := (231*10000000000000000+4885530818453536)
def v199 : Nat := (244*10000000000000000+9995581255328256)
def v200 : Nat := (245*10000000000000000+9528347070365696)
def v201 : Nat := (245*10000000000000000+9565875921944576)
def v202 : Nat := 578721382704613384
def v203 : Nat := 720586935663331840
def v204 : Nat := 723390690314813440
def v205 : Nat := 723401728212336640
def v206 : Nat := 720584736606519296
def v207 : Nat := (979*10000000000000000+9982325021313024)
def v208 : Nat := (1152*10000000000000000+9390970613309440)
def v209 : Nat := (1224*10000000000000000+9790989299875840)
def v210 : Nat := (1224*10000000000000000+9977903424471040)
def v211 : Nat := (1224*10000000000000000+9975707219787776)
def v212 : Nat := 150117696964744
def v213 : Nat := 211930866303168
def v214 : Nat := 224300372118528
def v215 : Nat := 225176545394688
def v216 : Nat := 220452081369088
def v217 : Nat := (983*10000000000000000+8263503687778304)
def v218 : Nat := (1388*10000000000000000+9313181676863488)
def v219 : Nat := (1469*10000000000000000+9973484109365248)
def v220 : Nat := (1475*10000000000000000+7170078986272768)
def v221 : Nat := (1475*10000000000000000+4012831347113984)
def v222 : Nat := 864704322795998208
def v223 : Nat := (108*10000000000000000+863910820577280)
def v224 : Nat := (108*10000000000000000+880403243335680)
def v225 : Nat := 868082073854803968
def v226 : Nat := (108*10000000000000000+5086035219578880)
def v227 : Nat := (100*10000000000000000+8815112624013312)
def v228 : Nat := 187647121162240
def v229 : Nat := 264913582817280
def v230 : Nat := 280375465082880
def v231 : Nat := 45036683478958240
def v232 : Nat := 54044020174749888
def v233 : Nat := 67553994426286080
def v234 : Nat := 67555025202708480
def v235 : Nat := (576*10000000000000000+4695485306654720)
def v236 : Nat := (578*10000000000000000+7125522518507520)
def v237 : Nat := (578*10000000000000000+7213825698693120)
def v238 : Nat := (462*10000000000000000+9770786758983680)
def v239 : Nat := (983*10000000000000000+8113388281462784)
def v240 : Nat := (1157*10000000000000000+4251045037015040)
def v241 : Nat := (1229*10000000000000000+7641732488560640)
def v242 : Nat := (1229*10000000000000000+4826985550512128)
def v243 : Nat := (925*10000000000000000+9542123273814144)
def v244 : Nat := (1383*10000000000000000+5269164735971328)
def v245 : Nat := (1388*10000000000000000+9101254044418048)
def v246 : Nat := (1388*10000000000000000+9312910032764928)
def v247 : Nat := (347*10000000000000000+2275313511104512)
def v248 : Nat := (367*10000000000000000+4937296789962752)
def v249 : Nat := (368*10000000000000000+9292519746568192)
def v250 : Nat := (245*10000000000000000+8965397083258880)
def v251 : Nat := 16557098929935
def v252 : Nat := 11038065953290
def v253 : Nat := 13245679143948
def v254 : Nat := 16492674420480
def v255 : Nat := 16557098926080
def v256 : Nat := 8796093022208
def v257 : Nat := (122*10000000000000000+9782938247303441)
def v258 : Nat := (224*10000000000000000+2545357980376863)
def v259 : Nat := (101*10000000000000000+2762419733073422)
def v260 : Nat := (129*10000000000000000+6775004922253823)
def v261 : Nat := (123*10000000000000000+45644216991743)
def v262 : Nat := 262705969688302
def v263 : Nat := (122*10000000000000000+9782942255939583)
def v264 : Nat := (860*10000000000000000+8480567731124087)
def v265 : Nat := (860*10000000000000000+8472841084956784)
def v266 : Nat := 506381209866536711
def v267 : Nat := 131352984844151
def v268 : Nat := 361700864190383365
def v269 : Nat := 275951648832250
def v270 : Nat := 361700868401135615
def v271 : Nat := (687*10000000000000000+2316419617283935)
def v272 : Nat := (137*10000000000000000+4463283923456787)
def v273 : Nat := (549*10000000000000000+7853135693827148)
def v274 : Nat := (684*10000000000000000+5575888801652480)
def v275 : Nat := 104861626556255
def v276 : Nat := 193166154182575
def v277 : Nat := 217020518514230019
def v278 : Nat := (455*10000000000000000+7430888798830399)
def v279 : Nat := 69539815505727
def v280 : Nat := (353*10000000000000000+594505478582527)
def v281 : Nat := 268225002664947
def v282 : Nat := 93823560602965
def v283 : Nat := (614*10000000000000000+9102338357723135)
def v284 : Nat := 361711902256336655
def v285 : Nat := (614*10000000000000000+8820870539247615)
def v286 : Nat := (108*10000000000000000+5091554505196805)
def v287 : Nat := 56294136361779
def v288 : Nat := (108*10000000000000000+5099281151364108)
def v289 : Nat := 71833289387619327
def v290 : Nat := (368*10000000000000000+9573991287357439)
def v291 : Nat := (122*10000000000000000+9857997095785813)
def v292 : Nat := (245*10000000000000000+9715994191571626)
def v293 : Nat := 217033764193373967
def v294 : Nat := (368*10000000000000000+9573990428311552)
def v295 : Nat := 868085385476706063
def v296 : Nat := (614*10000000000000000+8925729302470495)
def v297 : Nat := (368*10000000000000000+9362060421054271)
def v298 : Nat := (108*10000000000000000+5367506154029055)
def v299 : Nat := (108*10000000000000000+1144286285725440)
def v300 : Nat := (108*10000000000000000+5367505901322240)
def v301 : Nat := 2147483648
def v302 : Nat := 536870912
def v303 : Nat := 134217728
def v304 : Nat := 8388608
def v305 : Nat := 805306368
def v306 : Nat := 50331648
def v307 : Nat := 3145728
def v308 : Nat := 1073741824
def v309 : Nat := 268435456
def v310 : Nat := 16777216
def v311 : Nat := 4194304
def v312 : Nat := 1048576
def v313 : Nat := 3221225472
def v314 : Nat := 201326592
def v315 : Nat := 12582912
def v316 : Nat := 4026531840
def v317 : Nat := 2827003904
def v318 : Nat := 4243385344
def v319 : Nat := 1413760000
def v320 : Nat := 2827520000
def v321 : Nat := 4243127296
def v322 : Nat := 1413501952
def v323 : Nat := 3766534144
def v324 : Nat := 2692775936
def v325 : Nat := 3902799872
def v326 : Nat := 3363831808
def v327 : Nat := 4008373760
def v328 : Nat := 235539968
def v329 : Nat := 3768639488
def v330 : Nat := 4007718112
def v331 : Nat := (1837*10000000000000000+4686479671623680)
def v332 : Nat := (461*10000000000000000+1686018427387904)
def v333 : Nat := (115*10000000000000000+2921504606846976)
def v334 : Nat := 288230376151711744
def v335 : Nat := 72057594037927936
def v336 : Nat := 18014398509481984
def v337 : Nat := 4503599627370496
def v338 : Nat := 1125899906842624
def v339 : Nat := 281474976710656
def v340 : Nat := 70368744177664
def v341 : Nat := 17592186044416
def v342 : Nat := 4398046511104
def v343 : Nat := 1099511627776
def v344 : Nat := 274877906944
def v345 : Nat := 68719476736
def v346 : Nat := 17179869184
def v347 : Nat := 4294967296
def v348 : Nat := (922*10000000000000000+3372036854775808)
def v349 : Nat := (230*10000000000000000+5843009213693952)
def v350 : Nat := 576460752303423488
def v351 : Nat := 144115188075855872
def v352 : Nat := 36028797018963968
def v353 : Nat := 9007199254740992
def v354 : Nat := 2251799813685248
def v355 : Nat := 562949953421312
def v356 : Nat := 140737488355328
def v357 : Nat := 35184372088832
def v358 : Nat := 2199023255552
def v359 : Nat := 549755813888
def v360 : Nat := 137438953472
def v361 : Nat := 34359738368
def v362 : Nat := 8589934592
def v363 : Nat := (345*10000000000000000+8764513820540928)
def v364 : Nat := 216172782113783808
def v365 : Nat := 13510798882111488
def v366 : Nat := 844424930131968
def v367 : Nat := 52776558133248
def v368 : Nat := 3298534883328
def v369 : Nat := 206158430208
def v370 : Nat := 12884901888
def v371 : Nat := (1383*10000000000000000+5058055282163712)
def v372 : Nat := 864691128455135232
def v373 : Nat := 54043195528445952
def v374 : Nat := 3377699720527872
def v375 : Nat := 211106232532992
def v376 : Nat := 13194139533312
def v377 : Nat := 824633720832
def v378 : Nat := 51539607552
def v379 : Nat := (108*10000000000000000+863910568919040)
def v380 : Nat := 4222124650659840
def v381 : Nat := 16492674416640
def v382 : Nat := 64424509440
def v383 : Nat := (1729*10000000000000000+3822569102704640)
def v384 : Nat := 67553994410557440
def v385 : Nat := 263882790666240
def v386 : Nat := 1030792151040
def v387 : Nat := 71776119061217280
def v388 : Nat := 1095216660480
def h0 : List Nat := [1769,11,13,1,2284,10,12,1,1768,11,12,1,1768,10,13,1]
def h1 : List Nat := [2281,11,15,1,1770,10,14,1,2280,11,14,1,2280,10,15,1]
def h2 : List Nat := [2538,13,15,1,1769,12,14,1,2536,13,14,1,2536,12,15,1]
def h3 : List Nat := [5881,10,5882,10,3568,3568,11,11,5880,10,11,10,5880,3568,5882,15]
def h4 : List Nat := [6393,10,6396,10,7424,6650,12,12,6392,10,12,10,6392,6650,6396,16]
def h5 : List Nat := [6650,6650,6652,100000,3568,11,12,11,6648,6650,12,12,6648,11,6652,11]
def h6 : List Nat := [7417,10,7424,10,6396,3562,13,13,7416,10,13,10,7416,3562,7424,100001]
def h7 : List Nat := [3562,3562,3568,100002,6652,11,13,11,3560,3562,13,13,3560,11,3568,11]
def h8 : List Nat := [3566,4590,4337,100003,3562,12,13,12,4586,4590,13,13,3562,12,4337,12]
def h9 : List Nat := [7409,10,14,10,4340,6638,4340,100004,7408,10,4340,10,7408,6638,14,14]
def h10 : List Nat := [3584,6638,14,14,3568,11,3568,11,3568,6638,3568,100005,7664,11,14,11]
def h11 : List Nat := [6638,6638,14,14,4337,12,4337,12,6634,6638,4337,17,6634,12,14,12]
def h12 : List Nat := [3578,7409,14,14,3562,13,3562,13,3562,7409,3562,18,7658,13,14,13]
def h13 : List Nat := [10,15,10,1,7424,28,15,1,6396,20,15,1,10,15,10,1]
def h14 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,12,12,11,1]
def h15 : List Nat := [16,10,11,1,11,11,11,1,11,10,11,1,5882,15,11,1]
def h16 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,11,11,11,1]
def h17 : List Nat := [15,10,12,1,12,12,12,1,12,10,12,1,6396,15,12,1]
def h18 : List Nat := [0,0,0,0,11,11,11,1,12,11,12,1,11,11,11,1]
def h19 : List Nat := [3562,20,100000,1,13,28,13,1,13,20,13,1,7417,28,100001,1]
def h20 : List Nat := [15,10,15,1,6396,15,13,1,15,10,13,1,7416,15,7424,1]
def h21 : List Nat := [3562,11,4596,1,11,11,11,1,3562,11,13,1,11,11,11,1]
def h22 : List Nat := [3566,12,100002,1,12,12,12,1,4586,12,13,1,12,12,12,1]
def h23 : List Nat := [14,17,14,1,7409,28,17,1,6638,20,17,1,14,17,14,1]
def h24 : List Nat := [15,10,14,1,4340,15,17,1,15,10,15,1,17,15,14,1]
def h25 : List Nat := [17,11,14,1,11,11,11,1,6636,11,17,1,11,11,11,1]
def h26 : List Nat := [6638,12,14,1,12,12,12,1,6634,12,17,1,12,12,12,1]
def h27 : List Nat := [17,17,14,1,3562,13,17,1,7401,7409,17,1,17,13,14,1]
def h28 : List Nat := [10,1,1,1,100000,1,1,1,20,1,1,1,10,1,1,1]
def h29 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,35,1,1,1]
def h30 : List Nat := [16,1,1,1,11,1,1,1,11,1,1,1,20,1,1,1]
def h31 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,31,1,1,1]
def h32 : List Nat := [15,1,1,1,12,1,1,1,12,1,1,1,21,1,1,1]
def h33 : List Nat := [13,1,1,1,11,1,1,1,12,1,1,1,11,1,1,1]
def h34 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,28,1,1,1]
def h35 : List Nat := [15,1,1,1,13,1,1,1,13,1,1,1,22,1,1,1]
def h36 : List Nat := [12,1,1,1,11,1,1,1,13,1,1,1,11,1,1,1]
def h37 : List Nat := [11,1,1,1,12,1,1,1,13,1,1,1,12,1,1,1]
def h38 : List Nat := [14,1,1,1,100001,1,1,1,20,1,1,1,14,1,1,1]
def h39 : List Nat := [15,1,1,1,24,1,1,1,15,1,1,1,17,1,1,1]
def h40 : List Nat := [17,1,1,1,11,1,1,1,20,1,1,1,11,1,1,1]
def h41 : List Nat := [18,1,1,1,12,1,1,1,21,1,1,1,12,1,1,1]
def h42 : List Nat := [17,1,1,1,13,1,1,1,22,1,1,1,13,1,1,1]
def h43 : List Nat := [16,1,1,1,10,1,1,1,19,1,1,1,10,1,1,1]
def h44 : List Nat := [15,1,1,1,10,1,1,1,19,1,1,1,10,1,1,1]
def h45 : List Nat := [14,1,1,1,19,1,1,1,14,1,1,1,23,1,1,1]
def h46 : List Nat := [10,1,1,1,19,1,1,1,19,1,1,1,10,1,1,1]
def h47 : List Nat := [17,1,1,1,11,1,1,1,11,1,1,1,20,1,1,1]
def h48 : List Nat := [18,1,1,1,12,1,1,1,12,1,1,1,21,1,1,1]
def h49 : List Nat := [17,1,1,1,13,1,1,1,13,1,1,1,22,1,1,1]
def h50 : List Nat := [10,1,1,1,33,1,1,1,22,1,1,1,10,1,1,1]
def h51 : List Nat := [12,1,1,1,11,1,1,1,11,1,1,1,12,1,1,1]
def h52 : List Nat := [16,1,1,1,11,1,1,1,11,1,1,1,33,1,1,1]
def h53 : List Nat := [11,1,1,1,12,1,1,1,11,1,1,1,11,1,1,1]
def h54 : List Nat := [15,1,1,1,12,1,1,1,12,1,1,1,37,1,1,1]
def h55 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,20,1,1,1]
def h56 : List Nat := [22,1,1,1,11,1,1,1,13,1,1,1,11,1,1,1]
def h57 : List Nat := [22,1,1,1,12,1,1,1,13,1,1,1,11,1,1,1]
def h58 : List Nat := [14,1,1,1,33,1,1,1,22,1,1,1,14,1,1,1]
def h59 : List Nat := [15,1,1,1,38,1,1,1,15,1,1,1,17,1,1,1]
def h60 : List Nat := [17,1,1,1,11,1,1,1,33,1,1,1,11,1,1,1]
def h61 : List Nat := [18,1,1,1,12,1,1,1,37,1,1,1,12,1,1,1]
def h62 : List Nat := [11,1,1,1,11,1,1,1,11,1,1,1,13,1,1,1]
def h63 : List Nat := [10,1,1,1,24,1,1,1,21,1,1,1,10,1,1,1]
def h64 : List Nat := [10,1,1,1,7424,1,1,1,21,1,1,1,10,1,1,1]
def h65 : List Nat := [13,1,1,1,11,1,1,1,11,1,1,1,20,1,1,1]
def h66 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,12,1,1,1]
def h67 : List Nat := [16,1,1,1,11,1,1,1,11,1,1,1,25,1,1,1]
def h68 : List Nat := [11,1,1,1,13,1,1,1,13,1,1,1,22,1,1,1]
def h69 : List Nat := [15,1,1,1,13,1,1,1,13,1,1,1,25,1,1,1]
def h70 : List Nat := [3566,1,1,1,11,1,1,1,13,1,1,1,11,1,1,1]
def h71 : List Nat := [14,1,1,1,5867,1,1,1,21,1,1,1,14,1,1,1]
def h72 : List Nat := [14,1,1,1,38,1,1,1,21,1,1,1,14,1,1,1]
def h73 : List Nat := [15,1,1,1,25,1,1,1,15,1,1,1,17,1,1,1]
def h74 : List Nat := [17,1,1,1,13,1,1,1,32,1,1,1,13,1,1,1]
def h75 : List Nat := [0,0,0,0,13,13,10,1,0,0,0,0,0,0,0,0]
def h76 : List Nat := [3568,19,15,1,11,15,11,1,11,15,11,1,5881,26,15,1]
def h77 : List Nat := [10,10,10,1,3568,10,11,1,10,10,10,1,3568,10,15,1]
def h78 : List Nat := [6650,19,16,1,12,16,12,1,12,16,12,1,6393,26,16,1]
def h79 : List Nat := [10,10,10,1,7424,10,12,1,10,10,10,1,4336,10,16,1]
def h80 : List Nat := [6650,15,16,1,15,11,12,1,16,15,12,1,15,11,15,1]
def h81 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,10,10,10,1]
def h82 : List Nat := [10,10,10,1,13,10,13,1,10,10,10,1,0,0,0,0]
def h83 : List Nat := [3562,15,13,1,13,11,13,1,13,13,13,1,15,11,13,1]
def h84 : List Nat := [3566,16,13,1,13,12,13,1,13,13,13,1,16,12,13,1]
def h85 : List Nat := [14,18,14,1,6381,26,18,1,6638,19,18,1,14,18,14,1]
def h86 : List Nat := [10,10,10,1,4340,10,18,1,10,10,10,1,18,10,14,1]
def h87 : List Nat := [18,15,14,1,15,11,15,1,5865,15,18,1,15,11,14,1]
def h88 : List Nat := [18,16,14,1,16,12,16,1,6377,16,18,1,16,12,14,1]
def h89 : List Nat := [3578,13,14,1,13,13,13,1,3562,13,18,1,13,13,13,1]
def h90 : List Nat := [10,15,10,1,6396,31,15,1,7424,20,15,1,10,15,10,1]
def h91 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,13,11,1]
def h92 : List Nat := [5882,10,11,1,11,11,11,1,11,10,11,1,5882,15,11,1]
def h93 : List Nat := [6650,20,100000,1,12,31,12,1,12,20,12,1,6393,31,100001,1]
def h94 : List Nat := [15,10,15,1,7424,15,12,1,15,10,12,1,6392,15,6396,1]
def h95 : List Nat := [6650,11,4596,1,11,11,11,1,6650,11,12,1,11,11,11,1]
def h96 : List Nat := [15,10,13,1,13,13,13,1,13,10,13,1,7424,15,13,1]
def h97 : List Nat := [0,0,0,0,11,11,11,1,13,11,13,1,11,11,11,1]
def h98 : List Nat := [3566,4590,13,1,13,12,13,1,13,13,13,1,3562,12,13,1]
def h99 : List Nat := [14,18,14,1,6381,31,18,1,6638,20,18,1,14,18,14,1]
def h100 : List Nat := [15,10,14,1,4340,15,18,1,15,10,15,1,18,15,14,1]
def h101 : List Nat := [18,11,14,1,11,11,11,1,3568,11,18,1,11,11,11,1]
def h102 : List Nat := [18,18,14,1,4337,12,18,1,6377,6381,18,1,18,12,14,1]
def h103 : List Nat := [10,1,1,1,30,1,1,1,21,1,1,1,10,1,1,1]
def h104 : List Nat := [13,1,1,1,11,1,1,1,11,1,1,1,12,1,1,1]
def h105 : List Nat := [21,1,1,1,11,1,1,1,12,1,1,1,11,1,1,1]
def h106 : List Nat := [21,1,1,1,12,1,1,1,11,1,1,1,12,1,1,1]
def h107 : List Nat := [14,1,1,1,30,1,1,1,21,1,1,1,14,1,1,1]
def h108 : List Nat := [17,1,1,1,11,1,1,1,30,1,1,1,11,1,1,1]
def h109 : List Nat := [17,1,1,1,13,1,1,1,36,1,1,1,13,1,1,1]
def h110 : List Nat := [10,16,10,1,5882,35,16,1,7424,21,16,1,10,16,10,1]
def h111 : List Nat := [3568,21,100000,1,11,35,11,1,11,21,11,1,5881,35,100001,1]
def h112 : List Nat := [16,10,16,1,3568,16,11,1,16,10,11,1,5880,16,5882,1]
def h113 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,13,12,1]
def h114 : List Nat := [6396,10,12,1,12,12,12,1,12,10,12,1,6396,16,12,1]
def h115 : List Nat := [6652,100002,12,1,12,11,12,1,12,12,12,1,6652,11,12,1]
def h116 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,12,12,12,1]
def h117 : List Nat := [16,10,13,1,13,13,13,1,13,10,13,1,7424,16,13,1]
def h118 : List Nat := [3568,4590,13,1,13,11,13,1,13,13,13,1,3568,11,13,1]
def h119 : List Nat := [0,0,0,0,12,12,12,1,13,12,13,1,12,12,12,1]
def h120 : List Nat := [14,17,14,1,5867,35,17,1,6638,21,17,1,14,17,14,1]
def h121 : List Nat := [16,10,14,1,4340,16,17,1,16,10,16,1,17,16,14,1]
def h122 : List Nat := [17,17,14,1,3568,11,17,1,5865,5867,17,1,17,11,14,1]
def h123 : List Nat := [18,12,14,1,12,12,12,1,6638,12,17,1,12,12,12,1]
def h124 : List Nat := [17,13,14,1,13,13,13,1,4590,13,17,1,13,13,13,1]
def h125 : List Nat := [10,1,1,1,29,1,1,1,20,1,1,1,10,1,1,1]
def h126 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,21,1,1,1]
def h127 : List Nat := [13,1,1,1,11,1,1,1,11,1,1,1,11,1,1,1]
def h128 : List Nat := [15,1,1,1,12,1,1,1,12,1,1,1,24,1,1,1]
def h129 : List Nat := [20,1,1,1,11,1,1,1,12,1,1,1,11,1,1,1]
def h130 : List Nat := [12,1,1,1,11,1,1,1,11,1,1,1,11,1,1,1]
def h131 : List Nat := [15,1,1,1,13,1,1,1,13,1,1,1,24,1,1,1]
def h132 : List Nat := [14,1,1,1,29,1,1,1,20,1,1,1,14,1,1,1]
def h133 : List Nat := [18,1,1,1,12,1,1,1,29,1,1,1,12,1,1,1]
def h134 : List Nat := [10,10,10,1,17,10,12,1,10,10,10,1,4336,10,16,1]
def h135 : List Nat := [10,10,10,1,18,10,13,1,10,10,10,1,4332,10,18,1]
def h136 : List Nat := [3562,15,18,1,15,11,13,1,18,15,13,1,15,11,15,1]
def h137 : List Nat := [3566,16,18,1,16,12,13,1,18,16,13,1,16,12,16,1]
def h138 : List Nat := [10,10,10,1,0,0,0,0,10,10,10,1,14,10,14,1]
def h139 : List Nat := [14,14,14,1,15,11,14,1,3568,15,14,1,14,11,14,1]
def h140 : List Nat := [14,14,14,1,16,12,14,1,6634,16,14,1,14,12,14,1]
def h141 : List Nat := [14,14,14,1,3562,13,14,1,3562,18,14,1,14,13,14,1]
def h142 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,10,14,1]
def h143 : List Nat := [5881,15,27,1,11,11,15,1,3568,15,19,1,11,11,15,1]
def h144 : List Nat := [6393,16,27,1,12,12,16,1,6650,16,19,1,12,12,16,1]
def h145 : List Nat := [7417,18,27,1,13,13,18,1,3562,18,19,1,13,13,18,1]
def h146 : List Nat := [10,15,10,1,7424,34,15,1,4340,20,15,1,10,15,10,1]
def h147 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,11,1]
def h148 : List Nat := [6650,20,17,1,12,17,12,1,12,17,12,1,6393,34,17,1]
def h149 : List Nat := [15,10,15,1,17,15,12,1,15,10,12,1,6392,15,17,1]
def h150 : List Nat := [6650,11,17,1,11,11,11,1,17,11,12,1,11,11,11,1]
def h151 : List Nat := [3562,20,18,1,13,18,13,1,13,18,13,1,7417,34,18,1]
def h152 : List Nat := [15,10,15,1,18,15,13,1,15,10,13,1,7416,15,18,1]
def h153 : List Nat := [3562,11,18,1,11,11,11,1,18,11,13,1,11,11,11,1]
def h154 : List Nat := [3566,17,18,1,17,12,13,1,18,17,13,1,17,12,17,1]
def h155 : List Nat := [0,0,0,0,11,11,11,1,0,0,0,0,0,0,0,0]
def h156 : List Nat := [14,10,14,1,4340,15,14,1,15,10,14,1,14,14,14,1]
def h157 : List Nat := [14,11,14,1,11,11,11,1,0,0,0,0,11,11,11,1]
def h158 : List Nat := [14,14,14,1,4337,12,14,1,6634,17,14,1,14,12,14,1]
def h159 : List Nat := [3825,3825,11,11,7424,10,7424,10,3824,3825,7424,15,3824,10,11,10]
def h160 : List Nat := [2281,2281,2284,100000,7424,10,12,10,2280,2281,12,12,2280,10,2284,10]
def h161 : List Nat := [6650,11,6652,11,7680,2281,12,12,6648,11,12,11,6648,2281,6652,100001]
def h162 : List Nat := [7417,7417,13,13,2284,10,2284,10,7416,7417,2284,100002,7416,10,13,10]
def h163 : List Nat := [7674,11,13,11,6652,7417,6652,100003,7672,11,6652,11,7672,7417,13,13]
def h164 : List Nat := [4590,4590,13,13,6650,12,6650,12,4586,4590,6650,17,4586,12,13,12]
def h165 : List Nat := [7409,7409,7424,100004,2284,10,14,10,7408,7409,14,14,7408,10,7424,10]
def h166 : List Nat := [7666,11,7680,11,4596,7409,14,14,7664,11,14,11,7664,7409,7680,16]
def h167 : List Nat := [6638,6638,6650,100005,4594,12,14,12,6634,6638,14,14,6634,12,6650,12]
def h168 : List Nat := [7666,13,7674,13,4590,6638,14,14,7658,13,14,13,7658,6638,7674,18]
def h169 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,12,12,10,1]
def h170 : List Nat := [11,15,11,1,7680,25,15,1,6652,19,15,1,11,15,11,1]
def h171 : List Nat := [3825,10,11,1,10,10,10,1,3825,10,15,1,10,10,10,1]
def h172 : List Nat := [0,0,0,0,10,10,10,1,12,10,12,1,10,10,10,1]
def h173 : List Nat := [15,11,12,1,12,12,12,1,12,11,12,1,6652,15,12,1]
def h174 : List Nat := [13,17,13,1,7674,25,17,1,4590,19,17,1,13,17,13,1]
def h175 : List Nat := [17,10,13,1,10,10,10,1,7417,10,17,1,10,10,10,1]
def h176 : List Nat := [15,11,13,1,6652,15,17,1,15,11,15,1,17,15,13,1]
def h177 : List Nat := [4590,12,13,1,12,12,12,1,4590,12,17,1,12,12,12,1]
def h178 : List Nat := [6638,19,100000,1,14,25,14,1,14,19,14,1,7666,25,100001,1]
def h179 : List Nat := [7409,10,6396,1,10,10,10,1,7409,10,14,1,10,10,10,1]
def h180 : List Nat := [15,11,15,1,4596,15,14,1,15,11,14,1,7664,15,7680,1]
def h181 : List Nat := [6638,12,6393,1,12,12,12,1,6638,12,14,1,12,12,12,1]
def h182 : List Nat := [17,13,17,1,4590,17,14,1,17,13,14,1,7658,17,7674,1]
def h183 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,36,1,1,1]
def h184 : List Nat := [11,1,1,1,100000,1,1,1,19,1,1,1,11,1,1,1]
def h185 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,29,1,1,1]
def h186 : List Nat := [14,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h187 : List Nat := [13,1,1,1,100001,1,1,1,19,1,1,1,13,1,1,1]
def h188 : List Nat := [17,1,1,1,10,1,1,1,19,1,1,1,10,1,1,1]
def h189 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,25,1,1,1]
def h190 : List Nat := [12,1,1,1,10,1,1,1,14,1,1,1,10,1,1,1]
def h191 : List Nat := [15,1,1,1,14,1,1,1,14,1,1,1,23,1,1,1]
def h192 : List Nat := [10,1,1,1,12,1,1,1,14,1,1,1,12,1,1,1]
def h193 : List Nat := [17,1,1,1,14,1,1,1,14,1,1,1,23,1,1,1]
def h194 : List Nat := [16,1,1,1,10,1,1,1,10,1,1,1,19,1,1,1]
def h195 : List Nat := [15,1,1,1,11,1,1,1,11,1,1,1,20,1,1,1]
def h196 : List Nat := [13,1,1,1,20,1,1,1,22,1,1,1,13,1,1,1]
def h197 : List Nat := [17,1,1,1,10,1,1,1,10,1,1,1,19,1,1,1]
def h198 : List Nat := [11,1,1,1,20,1,1,1,20,1,1,1,11,1,1,1]
def h199 : List Nat := [12,1,1,1,10,1,1,1,10,1,1,1,12,1,1,1]
def h200 : List Nat := [11,1,1,1,31,1,1,1,23,1,1,1,11,1,1,1]
def h201 : List Nat := [16,1,1,1,10,1,1,1,31,1,1,1,10,1,1,1]
def h202 : List Nat := [10,1,1,1,12,1,1,1,10,1,1,1,10,1,1,1]
def h203 : List Nat := [15,1,1,1,12,1,1,1,12,1,1,1,34,1,1,1]
def h204 : List Nat := [13,1,1,1,31,1,1,1,23,1,1,1,13,1,1,1]
def h205 : List Nat := [17,1,1,1,10,1,1,1,31,1,1,1,10,1,1,1]
def h206 : List Nat := [15,1,1,1,34,1,1,1,15,1,1,1,17,1,1,1]
def h207 : List Nat := [18,1,1,1,12,1,1,1,38,1,1,1,12,1,1,1]
def h208 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,19,1,1,1]
def h209 : List Nat := [23,1,1,1,10,1,1,1,14,1,1,1,10,1,1,1]
def h210 : List Nat := [23,1,1,1,12,1,1,1,14,1,1,1,10,1,1,1]
def h211 : List Nat := [7424,20,15,1,10,15,10,1,10,15,10,1,3826,32,15,1]
def h212 : List Nat := [0,0,0,0,12,12,11,1,0,0,0,0,0,0,0,0]
def h213 : List Nat := [11,11,11,1,7424,10,11,1,7424,15,11,1,11,10,11,1]
def h214 : List Nat := [2281,15,12,1,12,10,12,1,12,12,12,1,15,10,12,1]
def h215 : List Nat := [11,11,11,1,12,11,12,1,11,11,11,1,0,0,0,0]
def h216 : List Nat := [13,17,13,1,7674,32,17,1,4590,20,17,1,13,17,13,1]
def h217 : List Nat := [17,15,13,1,15,10,15,1,3818,15,17,1,15,10,13,1]
def h218 : List Nat := [11,11,11,1,6652,11,17,1,11,11,11,1,17,11,13,1]
def h219 : List Nat := [6638,20,16,1,14,16,14,1,14,16,14,1,7666,32,16,1]
def h220 : List Nat := [7409,15,16,1,15,10,14,1,16,15,14,1,15,10,15,1]
def h221 : List Nat := [11,11,11,1,4596,11,14,1,11,11,11,1,6636,11,16,1]
def h222 : List Nat := [6638,12,16,1,12,12,12,1,16,12,14,1,12,12,12,1]
def h223 : List Nat := [17,13,16,1,16,16,14,1,16,13,14,1,7658,17,16,1]
def h224 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,13,10,1]
def h225 : List Nat := [11,15,11,1,7680,28,15,1,6652,19,15,1,11,15,11,1]
def h226 : List Nat := [6650,19,17,1,12,17,12,1,12,17,12,1,4594,28,17,1]
def h227 : List Nat := [2281,10,17,1,10,10,10,1,17,10,12,1,10,10,10,1]
def h228 : List Nat := [15,11,15,1,17,15,12,1,15,11,12,1,4592,15,17,1]
def h229 : List Nat := [0,0,0,0,10,10,10,1,0,0,0,0,0,0,0,0]
def h230 : List Nat := [13,10,13,1,10,10,10,1,0,0,0,0,10,10,10,1]
def h231 : List Nat := [13,11,13,1,6652,15,13,1,15,11,13,1,13,13,13,1]
def h232 : List Nat := [13,13,13,1,6650,12,13,1,6650,17,13,1,13,12,13,1]
def h233 : List Nat := [6638,19,18,1,14,18,14,1,14,18,14,1,7666,28,18,1]
def h234 : List Nat := [7409,10,18,1,10,10,10,1,18,10,14,1,10,10,10,1]
def h235 : List Nat := [15,11,15,1,18,15,14,1,15,11,14,1,7664,15,18,1]
def h236 : List Nat := [6638,17,18,1,17,12,14,1,18,17,14,1,17,12,17,1]
def h237 : List Nat := [13,13,13,1,6638,13,14,1,13,13,13,1,6638,13,18,1]
def h238 : List Nat := [3826,33,15,1,10,15,10,1,10,15,10,1,7424,20,15,1]
def h239 : List Nat := [0,0,0,0,0,0,0,0,13,13,11,1,0,0,0,0]
def h240 : List Nat := [4594,33,17,1,12,17,12,1,12,17,12,1,6650,20,17,1]
def h241 : List Nat := [2281,15,17,1,15,10,12,1,17,15,12,1,15,10,15,1]
def h242 : List Nat := [11,11,11,1,17,11,12,1,11,11,11,1,6648,11,17,1]
def h243 : List Nat := [0,0,0,0,0,0,0,0,11,11,11,1,0,0,0,0]
def h244 : List Nat := [13,13,13,1,15,10,13,1,7416,15,13,1,13,10,13,1]
def h245 : List Nat := [11,11,11,1,0,0,0,0,11,11,11,1,13,11,13,1]
def h246 : List Nat := [7666,33,16,1,14,16,14,1,14,16,14,1,6638,20,16,1]
def h247 : List Nat := [11,11,11,1,18,11,14,1,11,11,11,1,6636,11,16,1]
def h248 : List Nat := [6638,17,16,1,16,12,14,1,16,16,14,1,17,12,16,1]
def h249 : List Nat := [13,13,13,1,16,13,14,1,13,13,13,1,6638,13,16,1]
def h250 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,10,1]
def h251 : List Nat := [11,15,11,1,4596,29,15,1,7680,19,15,1,11,15,11,1]
def h252 : List Nat := [16,10,11,1,10,10,10,1,3825,10,15,1,10,10,10,1]
def h253 : List Nat := [6650,19,100000,1,12,29,12,1,12,19,12,1,4594,29,100001,1]
def h254 : List Nat := [2281,10,6396,1,10,10,10,1,2281,10,12,1,10,10,10,1]
def h255 : List Nat := [15,11,15,1,7680,15,12,1,15,11,12,1,4592,15,4596,1]
def h256 : List Nat := [13,18,13,1,4590,29,18,1,7674,19,18,1,13,18,13,1]
def h257 : List Nat := [18,10,13,1,10,10,10,1,7416,10,18,1,10,10,10,1]
def h258 : List Nat := [15,11,13,1,6652,15,18,1,15,11,15,1,18,15,13,1]
def h259 : List Nat := [18,18,13,1,6650,12,18,1,4586,4590,18,1,18,12,13,1]
def h260 : List Nat := [0,0,0,0,10,10,10,1,14,10,14,1,10,10,10,1]
def h261 : List Nat := [15,11,14,1,14,14,14,1,14,11,14,1,7680,15,14,1]
def h262 : List Nat := [6650,100002,14,1,14,12,14,1,14,14,14,1,6650,12,14,1]
def h263 : List Nat := [7674,13,14,1,14,14,14,1,14,13,14,1,7674,18,14,1]
def h264 : List Nat := [14,1,1,1,10,1,1,1,10,1,1,1,12,1,1,1]
def h265 : List Nat := [11,1,1,1,27,1,1,1,21,1,1,1,11,1,1,1]
def h266 : List Nat := [16,1,1,1,10,1,1,1,27,1,1,1,10,1,1,1]
def h267 : List Nat := [21,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h268 : List Nat := [13,1,1,1,27,1,1,1,21,1,1,1,13,1,1,1]
def h269 : List Nat := [17,1,1,1,10,1,1,1,27,1,1,1,10,1,1,1]
def h270 : List Nat := [15,1,1,1,35,1,1,1,15,1,1,1,17,1,1,1]
def h271 : List Nat := [15,1,1,1,14,1,1,1,14,1,1,1,37,1,1,1]
def h272 : List Nat := [21,1,1,1,12,1,1,1,10,1,1,1,12,1,1,1]
def h273 : List Nat := [17,1,1,1,14,1,1,1,14,1,1,1,35,1,1,1]
def h274 : List Nat := [10,1,1,1,10,1,1,1,10,1,1,1,12,1,1,1]
def h275 : List Nat := [12,1,1,1,10,1,1,1,10,1,1,1,19,1,1,1]
def h276 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,1,1,1]
def h277 : List Nat := [11,1,1,1,24,1,1,1,23,1,1,1,11,1,1,1]
def h278 : List Nat := [11,1,1,1,4596,1,1,1,23,1,1,1,11,1,1,1]
def h279 : List Nat := [10,1,1,1,12,1,1,1,12,1,1,1,21,1,1,1]
def h280 : List Nat := [2297,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h281 : List Nat := [15,1,1,1,12,1,1,1,12,1,1,1,26,1,1,1]
def h282 : List Nat := [13,1,1,1,3819,1,1,1,23,1,1,1,13,1,1,1]
def h283 : List Nat := [13,1,1,1,35,1,1,1,23,1,1,1,13,1,1,1]
def h284 : List Nat := [18,1,1,1,12,1,1,1,26,1,1,1,12,1,1,1]
def h285 : List Nat := [7424,21,100000,1,10,36,10,1,10,21,10,1,3826,36,100001,1]
def h286 : List Nat := [11,16,11,1,3825,36,16,1,7680,21,16,1,11,16,11,1]
def h287 : List Nat := [16,16,11,1,7424,10,16,1,3824,3825,16,1,16,10,11,1]
def h288 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,12,1]
def h289 : List Nat := [2284,6393,12,1,12,10,12,1,12,12,12,1,2284,10,12,1]
def h290 : List Nat := [16,11,12,1,12,12,12,1,12,11,12,1,6648,16,12,1]
def h291 : List Nat := [13,17,13,1,3819,36,17,1,7674,21,17,1,13,17,13,1]
def h292 : List Nat := [17,17,13,1,2284,10,17,1,3818,3819,17,1,17,10,13,1]
def h293 : List Nat := [16,11,13,1,6652,16,17,1,16,11,16,1,17,16,13,1]
def h294 : List Nat := [18,12,13,1,12,12,12,1,4590,12,17,1,12,12,12,1]
def h295 : List Nat := [7424,100002,14,1,14,10,14,1,14,14,14,1,7424,10,14,1]
def h296 : List Nat := [7680,11,14,1,14,14,14,1,14,11,14,1,7680,16,14,1]
def h297 : List Nat := [0,0,0,0,12,12,12,1,14,12,14,1,12,12,12,1]
def h298 : List Nat := [17,13,14,1,14,14,14,1,14,13,14,1,7674,17,14,1]
def h299 : List Nat := [11,1,1,1,26,1,1,1,19,1,1,1,11,1,1,1]
def h300 : List Nat := [14,1,1,1,10,1,1,1,10,1,1,1,10,1,1,1]
def h301 : List Nat := [19,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h302 : List Nat := [13,1,1,1,26,1,1,1,19,1,1,1,13,1,1,1]
def h303 : List Nat := [12,1,1,1,10,1,1,1,10,1,1,1,10,1,1,1]
def h304 : List Nat := [15,1,1,1,14,1,1,1,14,1,1,1,24,1,1,1]
def h305 : List Nat := [17,1,1,1,14,1,1,1,14,1,1,1,30,1,1,1]
def h306 : List Nat := [11,1,1,1,10,1,1,1,10,1,1,1,11,1,1,1]
def h307 : List Nat := [14,1,1,1,15,1,1,1,14,1,1,1,15,1,1,1]
def h308 : List Nat := [11,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h309 : List Nat := [13,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h310 : List Nat := [14,1,1,1,15,1,1,1,14,1,1,1,16,1,1,1]
def h311 : List Nat := [12049,12049,12050,100000,7680,7680,15648,100001,12048,12049,15648,100002,12048,7680,12050,100003]
def h312 : List Nat := [10505,10505,10508,100004,15648,6650,15648,100005,10504,10505,15648,100006,10504,6650,10508,100007]
def h313 : List Nat := [6650,6650,6652,100008,7680,10505,7680,100009,6648,6650,7680,100010,6648,10505,6652,100011]
def h314 : List Nat := [10,10,10,10,10508,7674,10,10,15640,15641,10,10,10,10,10,10]
def h315 : List Nat := [10,10,10,10,6652,15641,10,10,7672,7674,10,10,10,10,10,10]
def h316 : List Nat := [10,10,10,10,6650,7674,10,10,12810,12814,10,10,10,10,10,10]
def h317 : List Nat := [15633,15633,15648,100012,10508,7666,10508,100013,15632,15633,10508,100014,15632,7666,15648,100015]
def h318 : List Nat := [7666,7666,7680,100016,12820,15633,12820,100017,7664,7666,12820,100018,7664,15633,7680,100019]
def h319 : List Nat := [6638,6638,6650,100020,7666,7666,12818,100021,6634,6638,12818,100022,6634,7666,6650,100023]
def h320 : List Nat := [10,10,10,10,6638,10,12814,10,10,10,10,10,7658,10,7674,10]
def h321 : List Nat := [11,11,11,11,6396,12790,11,11,15616,15617,11,11,11,11,11,11]
def h322 : List Nat := [11,11,11,11,7680,15617,11,11,7680,12790,11,11,11,11,11,11]
def h323 : List Nat := [11,11,11,11,6650,15617,11,11,6650,12790,11,11,11,11,11,11]
def h324 : List Nat := [10,10,10,10,7674,10,11,10,10,10,10,10,11,10,11,10]
def h325 : List Nat := [11,11,11,11,7666,12790,11,11,7666,15617,11,11,11,11,11,11]
def h326 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,13,13,13]
def h327 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,12,12,12,12]
def h328 : List Nat := [0,0,0,0,7681,12,14,12,13,13,13,13,15,12,15,12]
def h329 : List Nat := [13,13,13,13,100000,13,16,13,13,13,13,13,100001,13,24,13]
def h330 : List Nat := [13,13,13,13,22,12,22,12,13,13,13,13,22,12,22,12]
def h331 : List Nat := [15,15,15,15,23,14,23,14,15,15,15,15,23,14,23,14]
def h332 : List Nat := [10,10,10,10,100002,13,10,10,13,13,10,10,10,10,10,10]
def h333 : List Nat := [10,10,10,10,22,12,10,10,13,13,10,10,10,10,10,10]
def h334 : List Nat := [10,10,10,10,23,14,10,10,15,15,10,10,10,10,10,10]
def h335 : List Nat := [10,10,10,10,24,24,10,10,12810,24,10,10,10,10,10,10]
def h336 : List Nat := [13,13,13,13,100003,13,17,13,13,13,13,13,100004,13,26,13]
def h337 : List Nat := [6638,24,26,24,24,24,24,24,26,24,26,24,24,24,24,24]
def h338 : List Nat := [10,10,10,10,26,10,26,10,10,10,10,10,7658,10,26,10]
def h339 : List Nat := [11,11,11,11,100005,13,11,11,13,13,11,11,11,11,11,11]
def h340 : List Nat := [11,11,11,11,22,12,11,11,13,13,11,11,11,11,11,11]
def h341 : List Nat := [11,11,11,11,23,14,11,11,15,15,11,11,11,11,11,11]
def h342 : List Nat := [11,11,11,11,24,24,11,11,6650,24,11,11,11,11,11,11]
def h343 : List Nat := [11,11,11,11,26,26,11,11,7666,26,11,11,11,11,11,11]
def h344 : List Nat := [13,13,13,13,12,16,12,12,12,16,12,12,13,13,13,13]
def h345 : List Nat := [12,15,12,15,14,16,14,14,14,16,14,14,12,12,12,12]
def h346 : List Nat := [10,10,10,10,7680,12,14,12,13,13,13,13,15,12,15,12]
def h347 : List Nat := [10,10,10,10,16,16,10,10,12810,16,10,10,10,10,10,10]
def h348 : List Nat := [6638,16,20,16,16,16,16,16,17,16,17,16,16,16,16,16]
def h349 : List Nat := [11,11,11,11,16,16,11,11,6650,16,11,11,11,11,11,11]
def h350 : List Nat := [13,13,13,13,12,22,12,12,12,18,12,12,13,13,13,13]
def h351 : List Nat := [12,12,12,12,14,23,14,14,14,18,14,14,12,15,12,15]
def h352 : List Nat := [10,10,10,10,7681,12,14,12,13,13,13,13,15,12,15,12]
def h353 : List Nat := [10,10,10,10,24,24,10,10,12810,18,10,10,10,10,10,10]
def h354 : List Nat := [6638,18,20,18,17,24,17,24,17,18,17,18,24,24,20,24]
def h355 : List Nat := [11,11,11,11,24,24,11,11,6650,18,11,11,11,11,11,11]
def h356 : List Nat := [10,10,10,10,10,10,10,10,10,10,10,10,13,13,13,13]
def h357 : List Nat := [10,10,10,10,10,10,10,10,10,10,10,10,12,12,12,12]
def h358 : List Nat := [10,10,10,10,10508,12,14,12,13,13,13,13,15,12,15,12]
def h359 : List Nat := [25,25,18,24,16,19,16,19,16,24,16,24,12810,19,18,19]
def h360 : List Nat := [25,25,20,25,17,19,17,19,17,25,17,25,7658,19,20,19]
def h361 : List Nat := [11,11,11,11,7674,19,11,11,25,25,11,11,11,11,11,11]
def h362 : List Nat := [11,11,11,11,26,26,11,11,6638,26,11,11,11,11,11,11]
def h363 : List Nat := [13,13,13,13,12,17,12,12,12,17,12,12,13,13,13,13]
def h364 : List Nat := [12,15,12,15,14,17,14,14,14,17,14,14,12,12,12,12]
def h365 : List Nat := [6638,17,18,17,16,17,16,17,16,17,16,17,17,17,17,17]
def h366 : List Nat := [10,10,10,10,17,17,10,10,7658,17,10,10,10,10,10,10]
def h367 : List Nat := [11,11,11,11,17,17,11,11,7666,17,11,11,11,11,11,11]
def h368 : List Nat := [11,11,11,11,24,24,11,11,12786,24,11,11,11,11,11,11]
def h369 : List Nat := [10,10,10,10,10477,10,11,10,10,10,10,10,11,10,11,10]
def h370 : List Nat := [13,13,13,13,12,22,12,12,12,20,12,12,13,13,13,13]
def h371 : List Nat := [12,12,12,12,14,23,14,14,14,20,14,14,12,15,12,15]
def h372 : List Nat := [10,10,10,10,10510,12,14,12,13,13,13,13,15,12,15,12]
def h373 : List Nat := [6638,20,18,20,16,24,16,24,16,20,16,20,26,26,18,24]
def h374 : List Nat := [10,10,10,10,26,26,10,10,7658,20,10,10,10,10,10,10]
def h375 : List Nat := [11,11,11,11,26,26,11,11,7666,20,11,11,11,11,11,11]
def h376 : List Nat := [11,11,11,11,11,11,11,11,11,11,11,11,13,13,13,13]
def h377 : List Nat := [11,11,11,11,11,11,11,11,11,11,11,11,12,12,12,12]
def h378 : List Nat := [27,27,18,24,16,21,16,21,16,24,16,24,6650,21,18,21]
def h379 : List Nat := [10,10,10,10,7674,21,10,10,27,27,10,10,10,10,10,10]
def h380 : List Nat := [10,10,10,10,24,24,10,10,6650,24,10,10,10,10,10,10]
def h381 : List Nat := [27,27,20,26,17,21,17,21,17,26,17,26,7666,21,20,21]
def h382 : List Nat := [7681,12,14,12,0,0,0,0,14,12,14,12,12,12,12,12]
def h383 : List Nat := [23,12,23,12,12,12,12,12,23,12,23,12,12,12,12,12]
def h384 : List Nat := [22,14,22,14,14,14,14,14,22,14,22,14,14,14,14,14]
def h385 : List Nat := [10,10,10,10,12,12,10,10,23,12,10,10,10,10,10,10]
def h386 : List Nat := [10,10,10,10,14,14,10,10,22,14,10,10,10,10,10,10]
def h387 : List Nat := [10,10,10,10,6650,24,10,10,12810,12814,10,10,10,10,10,10]
def h388 : List Nat := [6638,6638,6650,100000,7666,24,26,24,6634,6638,26,26,6634,24,6650,24]
def h389 : List Nat := [10,10,10,10,6638,10,26,10,10,10,10,10,7658,10,7674,10]
def h390 : List Nat := [11,11,11,11,12,12,11,11,23,12,11,11,11,11,11,11]
def h391 : List Nat := [11,11,11,11,14,14,11,11,22,14,11,11,11,11,11,11]
def h392 : List Nat := [11,11,11,11,6650,24,11,11,6650,12790,11,11,11,11,11,11]
def h393 : List Nat := [11,11,11,11,7666,26,11,11,7666,15617,11,11,11,11,11,11]
def h394 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,12,12,12]
def h395 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,13,12,12]
def h396 : List Nat := [11019,100001,12,12,12,12,12,12,12,12,12,12,11019,16,12,12]
def h397 : List Nat := [10,10,10,10,12,10,12,10,10,10,10,10,12043,10,12,10]
def h398 : List Nat := [7923,100002,12,12,12,12,12,12,12,12,12,12,7923,17,12,12]
def h399 : List Nat := [11,11,11,11,12,11,12,11,11,11,11,11,12019,11,12,11]
def h400 : List Nat := [15,1,1,1,14,1,1,1,14,1,1,1,15,1,1,1]
def h401 : List Nat := [24,1,1,1,0,0,0,0,14,1,1,1,12,1,1,1]
def h402 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,17,1,1,1]
def h403 : List Nat := [23,1,1,1,12,1,1,1,23,1,1,1,12,1,1,1]
def h404 : List Nat := [22,1,1,1,14,1,1,1,22,1,1,1,14,1,1,1]
def h405 : List Nat := [10,1,1,1,12043,1,1,1,33,1,1,1,10,1,1,1]
def h406 : List Nat := [10,1,1,1,12,1,1,1,23,1,1,1,10,1,1,1]
def h407 : List Nat := [10,1,1,1,14,1,1,1,22,1,1,1,10,1,1,1]
def h408 : List Nat := [10,1,1,1,24,1,1,1,33,1,1,1,10,1,1,1]
def h409 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,16,1,1,1]
def h410 : List Nat := [0,0,0,0,24,1,1,1,26,1,1,1,24,1,1,1]
def h411 : List Nat := [10,1,1,1,26,1,1,1,10,1,1,1,36,1,1,1]
def h412 : List Nat := [11,1,1,1,12019,1,1,1,33,1,1,1,11,1,1,1]
def h413 : List Nat := [11,1,1,1,12,1,1,1,23,1,1,1,11,1,1,1]
def h414 : List Nat := [11,1,1,1,14,1,1,1,22,1,1,1,11,1,1,1]
def h415 : List Nat := [11,1,1,1,24,1,1,1,33,1,1,1,11,1,1,1]
def h416 : List Nat := [10,1,1,1,7674,1,1,1,10,1,1,1,11,1,1,1]
def h417 : List Nat := [11,1,1,1,26,1,1,1,36,1,1,1,11,1,1,1]
def h418 : List Nat := [18,1,1,1,12,1,1,1,12,1,1,1,100000,1,1,1]
def h419 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,1,1,1]
def h420 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,1,1,1]
def h421 : List Nat := [18,1,1,1,12,1,1,1,12,1,1,1,16,1,1,1]
def h422 : List Nat := [10,1,1,1,12,1,1,1,10,1,1,1,31,1,1,1]
def h423 : List Nat := [20,1,1,1,12,1,1,1,12,1,1,1,17,1,1,1]
def h424 : List Nat := [11,1,1,1,12,1,1,1,11,1,1,1,32,1,1,1]
def h425 : List Nat := [24,1,1,1,10,1,1,1,14,1,1,1,12,1,1,1]
def h426 : List Nat := [10,1,1,1,24,1,1,1,26,1,1,1,24,1,1,1]
def h427 : List Nat := [13,1,1,1,12,1,1,1,13,1,1,1,12,1,1,1]
def h428 : List Nat := [15,1,1,1,13,1,1,1,15,1,1,1,13,1,1,1]
def h429 : List Nat := [17,1,1,1,12,1,1,1,12,1,1,1,12,1,1,1]
def h430 : List Nat := [10,1,1,1,19,1,1,1,10,1,1,1,19,1,1,1]
def h431 : List Nat := [16,1,1,1,12,1,1,1,12,1,1,1,12,1,1,1]
def h432 : List Nat := [11,1,1,1,21,1,1,1,11,1,1,1,21,1,1,1]
def h433 : List Nat := [13,18,12,1,12,12,12,1,12,12,12,1,13,16,12,1]
def h434 : List Nat := [15,18,14,1,13,14,13,1,13,13,13,1,15,16,14,1]
def h435 : List Nat := [24,12,14,1,10,10,10,1,14,12,14,1,12,12,12,1]
def h436 : List Nat := [18,12,18,1,12,12,12,1,23,12,16,1,12,12,12,1]
def h437 : List Nat := [18,14,18,1,14,14,14,1,22,14,16,1,14,14,14,1]
def h438 : List Nat := [10,10,10,1,7674,18,10,1,18,18,10,1,10,10,10,1]
def h439 : List Nat := [10,10,10,1,12,12,10,1,23,12,10,1,10,10,10,1]
def h440 : List Nat := [10,10,10,1,14,14,10,1,22,14,10,1,10,10,10,1]
def h441 : List Nat := [10,10,10,1,24,16,10,1,18,18,10,1,10,10,10,1]
def h442 : List Nat := [18,18,18,1,17,18,17,1,17,18,17,1,7666,18,20,1]
def h443 : List Nat := [23,12,23,1,12,12,12,1,23,12,23,1,12,12,12,1]
def h444 : List Nat := [22,14,22,1,14,14,14,1,22,14,22,1,14,14,14,1]
def h445 : List Nat := [18,18,18,1,24,16,24,1,18,18,18,1,24,16,24,1]
def h446 : List Nat := [10,10,10,1,31,10,26,1,10,10,10,1,31,10,31,1]
def h447 : List Nat := [11,11,11,1,15617,18,11,1,18,18,11,1,11,11,11,1]
def h448 : List Nat := [11,11,11,1,12,12,11,1,23,12,11,1,11,11,11,1]
def h449 : List Nat := [11,11,11,1,14,14,11,1,22,14,11,1,11,11,11,1]
def h450 : List Nat := [11,11,11,1,24,16,11,1,18,18,11,1,11,11,11,1]
def h451 : List Nat := [10,10,10,1,31,10,11,1,10,10,10,1,11,10,11,1]
def h452 : List Nat := [11,11,11,1,7666,26,11,1,7666,15617,11,1,11,11,11,1]
def h453 : List Nat := [13,20,12,1,12,12,12,1,12,12,12,1,13,17,12,1]
def h454 : List Nat := [15,20,14,1,13,14,13,1,13,13,13,1,15,17,14,1]
def h455 : List Nat := [26,12,14,1,10,10,10,1,14,12,14,1,12,12,12,1]
def h456 : List Nat := [20,20,18,1,16,20,16,1,16,20,16,1,12818,20,18,1]
def h457 : List Nat := [10,10,10,1,12814,20,10,1,20,20,10,1,10,10,10,1]
def h458 : List Nat := [10,10,10,1,10505,24,10,1,12810,12814,10,1,10,10,10,1]
def h459 : List Nat := [20,12,20,1,12,12,12,1,23,12,17,1,12,12,12,1]
def h460 : List Nat := [20,14,20,1,14,14,14,1,22,14,17,1,14,14,14,1]
def h461 : List Nat := [20,20,20,1,26,24,17,1,26,26,17,1,20,20,20,1]
def h462 : List Nat := [10,10,10,1,26,10,17,1,10,10,10,1,20,10,20,1]
def h463 : List Nat := [11,11,11,1,12790,20,11,1,20,20,11,1,11,11,11,1]
def h464 : List Nat := [11,11,11,1,32,24,11,1,32,32,11,1,11,11,11,1]
def h465 : List Nat := [10,10,10,1,32,10,11,1,10,10,10,1,11,10,11,1]
def h466 : List Nat := [11,11,11,1,26,17,11,1,20,20,11,1,11,11,11,1]
def h467 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,13,13,13]
def h468 : List Nat := [0,0,0,0,12,12,12,12,0,0,0,0,0,0,0,0]
def h469 : List Nat := [13,13,13,13,14,12,14,12,0,0,0,0,12048,12,14,12]
def h470 : List Nat := [13,13,13,13,22,13,16,13,13,13,13,13,22,13,22,13]
def h471 : List Nat := [10,10,10,10,22,13,10,10,13,13,10,10,10,10,10,10]
def h472 : List Nat := [13,13,13,13,22,13,17,13,13,13,13,13,22,13,22,13]
def h473 : List Nat := [6638,24,6650,24,24,24,24,24,6634,24,26,24,24,24,24,24]
def h474 : List Nat := [11,11,11,11,22,13,11,11,13,13,11,11,11,11,11,11]
def h475 : List Nat := [0,0,0,0,14,12,12,12,0,0,0,0,0,0,0,0]
def h476 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,12,13,12]
def h477 : List Nat := [15,12,15,12,12,12,12,12,12048,12,14,12,0,0,0,0]
def h478 : List Nat := [12,12,12,12,23,12,16,12,12,12,12,12,23,12,23,12]
def h479 : List Nat := [10,10,10,10,23,12,10,10,12,12,10,10,10,10,10,10]
def h480 : List Nat := [10,10,10,10,10505,24,10,10,10505,12814,10,10,10,10,10,10]
def h481 : List Nat := [12,12,12,12,23,12,17,12,12,12,12,12,23,12,23,12]
def h482 : List Nat := [6381,6381,26,26,26,24,26,24,26,26,26,26,6377,24,26,24]
def h483 : List Nat := [10,10,10,10,26,10,26,10,10,10,10,10,15625,10,26,10]
def h484 : List Nat := [11,11,11,11,23,12,11,11,12,12,11,11,11,11,11,11]
def h485 : List Nat := [11,11,11,11,6393,24,11,11,10473,10477,11,11,11,11,11,11]
def h486 : List Nat := [11,11,11,11,26,26,11,11,15601,26,11,11,11,11,11,11]
def h487 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,16,13,13,13]
def h488 : List Nat := [13,13,13,13,7680,13,14,13,13,13,13,13,7680,13,15,13]
def h489 : List Nat := [13,13,13,13,7680,12,23,12,13,13,13,13,7680,12,23,12]
def h490 : List Nat := [0,0,0,0,15652,12,16,12,13,13,13,13,10508,12,18,12]
def h491 : List Nat := [6652,22,18,18,23,23,16,16,24,22,16,16,23,23,18,18]
def h492 : List Nat := [10,10,10,10,7674,13,10,10,13,13,10,10,10,10,10,10]
def h493 : List Nat := [10,10,10,10,7674,12,10,10,13,13,10,10,10,10,10,10]
def h494 : List Nat := [10,10,10,10,23,23,10,10,7672,22,10,10,10,10,10,10]
def h495 : List Nat := [10,10,10,10,24,16,10,10,12814,18,10,10,10,10,10,10]
def h496 : List Nat := [13,13,13,13,7666,13,17,13,13,13,13,13,7666,13,100000,13]
def h497 : List Nat := [13,13,13,13,7666,12,10508,12,13,13,13,13,7666,12,6396,12]
def h498 : List Nat := [7666,22,7680,22,23,23,23,23,7664,22,12820,22,23,23,23,23]
def h499 : List Nat := [6638,18,6393,18,24,16,24,16,6638,18,10505,18,24,16,24,16]
def h500 : List Nat := [11,11,11,11,100001,13,11,11,13,13,11,11,11,11,11,11]
def h501 : List Nat := [11,11,11,11,6396,12,11,11,13,13,11,11,11,11,11,11]
def h502 : List Nat := [11,11,11,11,23,23,11,11,7680,22,11,11,11,11,11,11]
def h503 : List Nat := [11,11,11,11,24,16,11,11,12790,18,11,11,11,11,11,11]
def h504 : List Nat := [13,13,13,1,12,17,12,1,12,20,12,1,13,13,13,1]
def h505 : List Nat := [15,20,15,1,14,20,14,1,14,20,14,1,15,20,15,1]
def h506 : List Nat := [13,13,13,1,10508,12,23,1,13,13,13,1,11020,12,23,1]
def h507 : List Nat := [12,12,12,1,16,17,16,1,16,20,16,1,12,20,12,1]
def h508 : List Nat := [10,10,10,1,15648,12,16,1,13,13,13,1,10508,12,18,1]
def h509 : List Nat := [12820,22,18,1,23,23,16,1,24,22,16,1,23,23,18,1]
def h510 : List Nat := [10,10,10,1,10508,12,10,1,13,13,10,1,10,10,10,1]
def h511 : List Nat := [10,10,10,1,23,23,10,1,12812,22,10,1,10,10,10,1]
def h512 : List Nat := [10,10,10,1,24,16,10,1,12814,18,10,1,10,10,10,1]
def h513 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,13,13,1]
def h514 : List Nat := [13,13,13,1,10508,12,17,1,13,13,13,1,20,12,20,1]
def h515 : List Nat := [20,20,20,1,23,23,17,1,12820,22,17,1,20,20,20,1]
def h516 : List Nat := [20,18,20,1,24,16,17,1,10505,18,17,1,20,16,20,1]
def h517 : List Nat := [10,10,10,1,12814,10,17,1,10,10,10,1,20,10,20,1]
def h518 : List Nat := [11,11,11,1,32,12,11,1,13,13,11,1,11,11,11,1]
def h519 : List Nat := [11,11,11,1,23,23,11,1,32,22,11,1,11,11,11,1]
def h520 : List Nat := [11,11,11,1,24,16,11,1,32,18,11,1,11,11,11,1]
def h521 : List Nat := [11,11,11,1,12790,17,11,1,20,20,11,1,11,11,11,1]
def h522 : List Nat := [15,14876,15,22,14,21,14,21,14,23,14,23,15,21,15,21]
def h523 : List Nat := [10,10,10,10,6650,12,16,12,13,13,13,13,6392,12,18,12]
def h524 : List Nat := [6650,22,18,18,23,23,16,16,24,22,16,16,23,23,18,18]
def h525 : List Nat := [10,10,10,10,7674,21,10,10,12782,12814,10,10,10,10,10,10]
def h526 : List Nat := [10,10,10,10,6396,12,10,10,13,13,10,10,10,10,10,10]
def h527 : List Nat := [10,10,10,10,24,16,10,10,6650,18,10,10,10,10,10,10]
def h528 : List Nat := [6670,14862,20,32,17,21,17,21,17,14862,17,32,7666,21,20,21]
def h529 : List Nat := [13,13,13,13,7666,12,10508,12,13,13,13,13,6380,12,32,12]
def h530 : List Nat := [7666,22,32,22,23,23,23,23,7664,22,12820,22,23,23,23,23]
def h531 : List Nat := [6638,18,32,18,24,16,24,16,6634,18,10505,18,24,16,24,16]
def h532 : List Nat := [10,10,10,10,6638,10,12814,10,10,10,10,10,7658,10,32,10]
def h533 : List Nat := [24,12,22,12,12,12,12,12,24,12,22,12,12,12,12,12]
def h534 : List Nat := [15652,12,16,12,0,0,0,0,16,12,16,12,12,12,12,12]
def h535 : List Nat := [22,22,16,16,16,16,16,16,16,16,16,16,6648,22,16,16]
def h536 : List Nat := [10,10,10,10,12,12,10,10,24,12,10,10,10,10,10,10]
def h537 : List Nat := [10,10,10,10,6652,22,10,10,22,22,10,10,10,10,10,10]
def h538 : List Nat := [24,12,24,12,12,12,12,12,24,12,24,12,12,12,12,12]
def h539 : List Nat := [22,22,22,22,12820,22,12820,22,22,22,22,22,7664,22,7680,22]
def h540 : List Nat := [6638,16,6650,16,16,16,16,16,6634,16,12818,16,16,16,16,16]
def h541 : List Nat := [11,11,11,11,12,12,11,11,24,12,11,11,11,11,11,11]
def h542 : List Nat := [11,11,11,11,7680,22,11,11,22,22,11,11,11,11,11,11]
def h543 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,10508,12,12,12]
def h544 : List Nat := [100000,15,12,12,12,12,12,12,12,12,12,12,100001,14,12,12]
def h545 : List Nat := [10,10,10,10,12,10,12,10,10,10,10,10,100002,10,12,10]
def h546 : List Nat := [6381,100003,12,12,12,12,12,12,12,12,12,12,6381,17,12,12]
def h547 : List Nat := [11,11,11,11,12,11,12,11,11,11,11,11,10477,11,12,11]
def h548 : List Nat := [13,15,12,12,12,12,12,12,12,12,12,12,13,15,12,12]
def h549 : List Nat := [15,15,15,15,13,15,13,15,13,13,13,13,14,15,14,15]
def h550 : List Nat := [15652,12,16,12,10,10,10,10,16,12,16,12,12,12,12,12]
def h551 : List Nat := [10,10,10,10,6652,15,10,10,15,15,10,10,10,10,10,10]
def h552 : List Nat := [15,15,15,15,17,15,17,15,15,15,15,15,7664,15,20,15]
def h553 : List Nat := [6638,16,26,16,16,16,16,16,26,16,26,16,16,16,16,16]
def h554 : List Nat := [11,11,11,11,7680,15,11,11,15,15,11,11,11,11,11,11]
def h555 : List Nat := [13,14,12,12,12,12,12,12,12,12,12,12,13,14,12,12]
def h556 : List Nat := [14,14,14,14,13,14,13,14,13,13,13,13,15,14,15,14]
def h557 : List Nat := [23,12,16,12,10,10,10,10,16,12,16,12,12,12,12,12]
def h558 : List Nat := [10,10,10,10,22,14,10,10,14,14,10,10,10,10,10,10]
def h559 : List Nat := [14,14,14,14,17,14,17,14,14,14,14,14,22,14,20,14]
def h560 : List Nat := [11,11,11,11,22,14,11,11,14,14,11,11,11,11,11,11]
def h561 : List Nat := [10505,12,16,12,10,10,10,10,16,12,16,12,12,12,12,12]
def h562 : List Nat := [22,22,16,16,16,16,16,16,16,16,16,16,12816,22,16,16]
def h563 : List Nat := [7670,16,6650,16,16,16,16,16,8690,16,12818,16,16,16,16,16]
def h564 : List Nat := [11,11,11,11,16,16,11,11,12786,16,11,11,11,11,11,11]
def h565 : List Nat := [15,15,19,19,14,14,28,22,15,15,22,22,14,14,19,19]
def h566 : List Nat := [7658,20,19,19,17,17,28,28,28,20,28,28,17,17,19,19]
def h567 : List Nat := [11,11,11,11,28,11,28,11,11,11,11,11,7674,11,19,11]
def h568 : List Nat := [24,12,22,1,12,12,12,1,24,12,22,1,12,12,12,1]
def h569 : List Nat := [17,20,16,1,13,16,13,1,13,13,13,1,17,17,16,1]
def h570 : List Nat := [6393,12,16,1,10,10,10,1,16,12,16,1,12,12,12,1]
def h571 : List Nat := [22,22,16,1,16,16,16,1,16,16,16,1,12816,22,16,1]
def h572 : List Nat := [10,10,10,1,12,12,10,1,24,12,10,1,10,10,10,1]
def h573 : List Nat := [10,10,10,1,6652,22,10,1,22,22,10,1,10,10,10,1]
def h574 : List Nat := [10,10,10,1,16,16,10,1,12810,16,10,1,10,10,10,1]
def h575 : List Nat := [20,12,20,1,12,12,12,1,24,12,17,1,12,12,12,1]
def h576 : List Nat := [20,20,20,1,12820,22,17,1,22,22,17,1,20,20,20,1]
def h577 : List Nat := [20,16,20,1,16,16,16,1,12818,16,17,1,16,16,16,1]
def h578 : List Nat := [11,11,11,1,12,12,11,1,24,12,11,1,11,11,11,1]
def h579 : List Nat := [11,11,11,1,32,22,11,1,22,22,11,1,11,11,11,1]
def h580 : List Nat := [11,11,11,1,16,16,11,1,32,16,11,1,11,11,11,1]
def h581 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,10508,13,13,13]
def h582 : List Nat := [13,13,13,13,6652,13,14,13,13,13,13,13,6652,13,15,13]
def h583 : List Nat := [13,13,13,13,6652,12,23,12,13,13,13,13,6652,12,23,12]
def h584 : List Nat := [13,13,13,13,16,12,16,12,0,0,0,0,10504,12,16,12]
def h585 : List Nat := [6652,22,16,16,16,16,16,16,16,16,16,16,23,23,16,16]
def h586 : List Nat := [10,10,10,10,12814,13,10,10,13,13,10,10,10,10,10,10]
def h587 : List Nat := [10,10,10,10,12814,12,10,10,13,13,10,10,10,10,10,10]
def h588 : List Nat := [10,10,10,10,23,23,10,10,12812,22,10,10,10,10,10,10]
def h589 : List Nat := [10,10,10,10,16,16,10,10,12814,16,10,10,10,10,10,10]
def h590 : List Nat := [13,13,13,13,6638,13,17,13,13,13,13,13,6638,13,100000,13]
def h591 : List Nat := [13,13,13,13,6638,12,12050,12,13,13,13,13,6638,12,15648,12]
def h592 : List Nat := [6638,22,6652,22,23,23,23,23,6636,22,12820,22,23,23,23,23]
def h593 : List Nat := [6638,16,6393,16,16,16,16,16,6638,16,10505,16,16,16,16,16]
def h594 : List Nat := [10,10,10,10,6638,10,12814,10,10,10,10,10,6638,10,7674,10]
def h595 : List Nat := [11,11,11,11,12790,13,11,11,13,13,11,11,11,11,11,11]
def h596 : List Nat := [11,11,11,11,12790,12,11,11,13,13,11,11,11,11,11,11]
def h597 : List Nat := [11,11,11,11,23,23,11,11,6652,22,11,11,11,11,11,11]
def h598 : List Nat := [11,11,11,11,16,16,11,11,12790,16,11,11,11,11,11,11]
def h599 : List Nat := [11,11,11,11,6638,12790,11,11,6638,15617,11,11,11,11,11,11]
def h600 : List Nat := [13,13,13,1,7680,12,23,1,13,13,13,1,12048,12,23,1]
def h601 : List Nat := [17,20,16,1,12,16,12,1,12,12,12,1,17,17,16,1]
def h602 : List Nat := [13,13,13,1,16,12,16,1,10,10,10,1,10504,12,16,1]
def h603 : List Nat := [10507,22,16,1,16,16,16,1,16,16,16,1,23,23,16,1]
def h604 : List Nat := [10,10,10,1,12043,20,10,1,20,20,10,1,10,10,10,1]
def h605 : List Nat := [10,10,10,1,6396,12,10,1,13,13,10,1,10,10,10,1]
def h606 : List Nat := [10,10,10,1,23,23,10,1,12041,22,10,1,10,10,10,1]
def h607 : List Nat := [10,10,10,1,16,16,10,1,10505,16,10,1,10,10,10,1]
def h608 : List Nat := [13,13,13,1,12050,12,17,1,13,13,13,1,20,12,20,1]
def h609 : List Nat := [20,20,20,1,23,23,17,1,12049,22,17,1,20,20,20,1]
def h610 : List Nat := [20,16,20,1,16,16,16,1,10505,16,17,1,16,16,16,1]
def h611 : List Nat := [10,10,10,1,12043,10,17,1,10,10,10,1,20,10,20,1]
def h612 : List Nat := [11,11,11,1,10477,20,11,1,20,20,11,1,11,11,11,1]
def h613 : List Nat := [11,11,11,1,10477,17,11,1,20,20,11,1,11,11,11,1]
def h614 : List Nat := [0,0,0,0,16,12,12,12,0,0,0,0,0,0,0,0]
def h615 : List Nat := [12,12,12,12,24,12,14,12,12,12,12,12,24,12,15,12]
def h616 : List Nat := [10508,12,18,12,12,12,12,12,10504,12,16,12,0,0,0,0]
def h617 : List Nat := [22,22,18,18,24,22,16,16,22,22,16,16,6648,22,18,18]
def h618 : List Nat := [10,10,10,10,24,12,10,10,12,12,10,10,10,10,10,10]
def h619 : List Nat := [10,10,10,10,15641,22,10,10,22,22,10,10,10,10,10,10]
def h620 : List Nat := [10,10,10,10,24,16,10,10,12810,18,10,10,10,10,10,10]
def h621 : List Nat := [12,12,12,12,24,12,17,12,12,12,12,12,24,12,24,12]
def h622 : List Nat := [22,22,22,22,12049,22,12049,22,22,22,22,22,7921,22,7937,22]
def h623 : List Nat := [6638,18,6650,18,24,16,24,16,6634,18,12818,18,24,16,24,16]
def h624 : List Nat := [10,10,10,10,12043,10,12043,10,10,10,10,10,15625,10,15641,10]
def h625 : List Nat := [11,11,11,11,24,12,11,11,12,12,11,11,11,11,11,11]
def h626 : List Nat := [11,11,11,11,7937,22,11,11,22,22,11,11,11,11,11,11]
def h627 : List Nat := [11,11,11,11,24,16,11,11,6650,18,11,11,11,11,11,11]
def h628 : List Nat := [10,10,10,10,7931,10,11,10,10,10,10,10,11,10,11,10]
def h629 : List Nat := [11,11,11,11,7923,12019,11,11,15601,15617,11,11,11,11,11,11]
def h630 : List Nat := [15,15,13,15,15648,15,12,15,15,15,12,15,15648,15,13,15]
def h631 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,16,15,15,15]
def h632 : List Nat := [15,15,15,15,15648,22,14,14,15648,22,14,14,15,15,15,15]
def h633 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,14,14]
def h634 : List Nat := [10508,22,18,18,22,22,16,16,15648,22,16,16,22,22,18,18]
def h635 : List Nat := [0,0,0,0,7684,14,16,14,15,15,15,15,6652,14,18,14]
def h636 : List Nat := [10,10,10,10,15641,15,10,10,15,15,10,10,10,10,10,10]
def h637 : List Nat := [10,10,10,10,22,22,10,10,15640,22,10,10,10,10,10,10]
def h638 : List Nat := [10,10,10,10,15641,14,10,10,15,15,10,10,10,10,10,10]
def h639 : List Nat := [10,10,10,10,15641,16,10,10,12810,18,10,10,10,10,10,10]
def h640 : List Nat := [15,15,15,15,15633,15,17,15,15,15,15,15,15633,15,26,15]
def h641 : List Nat := [15633,22,26,22,22,22,22,22,26,22,26,22,22,22,22,22]
def h642 : List Nat := [15,15,15,15,15633,14,26,14,15,15,15,15,15633,14,26,14]
def h643 : List Nat := [6638,18,26,18,26,16,26,16,26,18,26,18,15633,16,26,16]
def h644 : List Nat := [11,11,11,11,15617,15,11,11,15,15,11,11,11,11,11,11]
def h645 : List Nat := [11,11,11,11,22,22,11,11,15616,22,11,11,11,11,11,11]
def h646 : List Nat := [11,11,11,11,15617,14,11,11,15,15,11,11,11,11,11,11]
def h647 : List Nat := [11,11,11,11,15617,16,11,11,6650,18,11,11,11,11,11,11]
def h648 : List Nat := [11022,14,13,14,14,14,12,14,11022,14,12,14,14,14,13,14]
def h649 : List Nat := [0,0,0,0,0,0,0,0,6652,14,14,14,0,0,0,0]
def h650 : List Nat := [24,23,14,14,14,14,14,14,14,14,14,14,12048,23,14,14]
def h651 : List Nat := [0,0,0,0,0,0,0,0,15,14,15,14,0,0,0,0]
def h652 : List Nat := [23,23,16,16,16,16,16,16,16,16,16,16,10504,22,16,16]
def h653 : List Nat := [7684,14,16,14,0,0,0,0,16,14,16,14,14,14,14,14]
def h654 : List Nat := [10,10,10,10,14,14,10,10,12814,14,10,10,10,10,10,10]
def h655 : List Nat := [10,10,10,10,10508,22,10,10,23,23,10,10,10,10,10,10]
def h656 : List Nat := [10,10,10,10,14,14,10,10,7672,14,10,10,10,10,10,10]
def h657 : List Nat := [10,10,10,10,16,16,10,10,10505,16,10,10,10,10,10,10]
def h658 : List Nat := [6638,14,100000,14,14,14,14,14,6638,14,17,14,14,14,14,14]
def h659 : List Nat := [23,23,23,23,10508,22,26,22,23,23,23,23,15632,22,15648,22]
def h660 : List Nat := [7666,14,7680,14,14,14,14,14,7664,14,12049,14,14,14,14,14]
def h661 : List Nat := [6381,16,6393,16,16,16,16,16,6377,16,26,16,16,16,16,16]
def h662 : List Nat := [10,10,10,10,6381,10,26,10,10,10,10,10,7658,10,7674,10]
def h663 : List Nat := [11,11,11,11,14,14,11,11,12790,14,11,11,11,11,11,11]
def h664 : List Nat := [11,11,11,11,6396,22,11,11,23,23,11,11,11,11,11,11]
def h665 : List Nat := [11,11,11,11,14,14,11,11,7680,14,11,11,11,11,11,11]
def h666 : List Nat := [11,11,11,11,16,16,11,11,10473,16,11,11,11,11,11,11]
def h667 : List Nat := [13,20,13,1,12,20,12,1,12,20,12,1,13,20,13,1]
def h668 : List Nat := [15,20,14,1,14,14,14,1,14,14,14,1,15,17,14,1]
def h669 : List Nat := [24,23,14,1,14,14,14,1,14,14,14,1,26,23,14,1]
def h670 : List Nat := [17,20,16,1,15,16,15,1,15,15,15,1,17,17,16,1]
def h671 : List Nat := [23,23,16,1,16,16,16,1,16,16,16,1,10504,22,16,1]
def h672 : List Nat := [26,14,16,1,10,10,10,1,16,14,16,1,14,14,14,1]
def h673 : List Nat := [10,10,10,1,10508,22,10,1,23,23,10,1,10,10,10,1]
def h674 : List Nat := [10,10,10,1,14,14,10,1,26,14,10,1,10,10,10,1]
def h675 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,14,1]
def h676 : List Nat := [20,20,20,1,26,22,17,1,23,23,17,1,20,20,20,1]
def h677 : List Nat := [20,14,20,1,14,14,14,1,12049,14,17,1,14,14,14,1]
def h678 : List Nat := [20,16,20,1,16,16,16,1,26,16,17,1,16,16,16,1]
def h679 : List Nat := [11,11,11,1,32,22,11,1,23,23,11,1,11,11,11,1]
def h680 : List Nat := [11,11,11,1,14,14,11,1,26,14,11,1,11,11,11,1]
def h681 : List Nat := [15,15,13,15,10508,15,12,15,15,15,12,15,10508,15,13,15]
def h682 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,6652,15,15,15]
def h683 : List Nat := [15,15,15,15,10508,22,14,14,24,22,14,14,15,15,15,15]
def h684 : List Nat := [0,0,0,0,14,14,14,14,0,0,0,0,0,0,0,0]
def h685 : List Nat := [10508,22,16,16,16,16,16,16,16,16,16,16,22,22,16,16]
def h686 : List Nat := [15,15,15,15,16,14,16,14,0,0,0,0,6648,14,16,14]
def h687 : List Nat := [10,10,10,10,100000,15,10,10,15,15,10,10,10,10,10,10]
def h688 : List Nat := [10,10,10,10,22,22,10,10,24,22,10,10,10,10,10,10]
def h689 : List Nat := [15,15,15,15,6381,15,17,15,15,15,15,15,6381,15,26,15]
def h690 : List Nat := [24,22,24,22,22,22,22,22,24,22,24,22,22,22,22,22]
def h691 : List Nat := [15,15,15,15,6381,14,26,14,15,15,15,15,6381,14,26,14]
def h692 : List Nat := [6381,16,26,16,16,16,16,16,26,16,26,16,16,16,16,16]
def h693 : List Nat := [10,10,10,10,26,10,26,10,10,10,10,10,6381,10,26,10]
def h694 : List Nat := [11,11,11,11,10477,15,11,11,15,15,11,11,11,11,11,11]
def h695 : List Nat := [11,11,11,11,22,22,11,11,24,22,11,11,11,11,11,11]
def h696 : List Nat := [11,11,11,11,10477,14,11,11,15,15,11,11,11,11,11,11]
def h697 : List Nat := [11,11,11,11,16,16,11,11,10477,16,11,11,11,11,11,11]
def h698 : List Nat := [11,11,11,11,26,26,11,11,6381,26,11,11,11,11,11,11]
def h699 : List Nat := [13,24,13,22,12,19,12,19,12,22,12,22,13,19,13,19]
def h700 : List Nat := [10,10,10,10,10,10,10,10,10,10,10,10,15,15,15,15]
def h701 : List Nat := [10,10,10,10,14,14,14,14,10,10,10,10,10,10,10,10]
def h702 : List Nat := [10505,22,16,16,16,16,16,16,16,16,16,16,22,22,16,16]
def h703 : List Nat := [15,15,15,15,16,14,16,14,10,10,10,10,6648,14,16,14]
def h704 : List Nat := [28,28,20,26,17,19,17,19,17,26,17,26,7658,19,20,19]
def h705 : List Nat := [15,15,15,15,6381,14,26,14,15,15,15,15,6636,14,26,14]
def h706 : List Nat := [11,11,11,11,7674,19,11,11,28,28,11,11,11,11,11,11]
def h707 : List Nat := [11,11,11,11,6652,14,11,11,15,15,11,11,11,11,11,11]
def h708 : List Nat := [14,14,13,14,12050,14,12,14,14,14,12,14,12050,14,13,14]
def h709 : List Nat := [0,0,0,0,16,14,14,14,0,0,0,0,0,0,0,0]
def h710 : List Nat := [12050,23,14,14,14,14,14,14,14,14,14,14,12050,23,14,14]
def h711 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,14,15,14]
def h712 : List Nat := [23,23,18,18,12050,22,16,16,23,23,16,16,10504,22,18,18]
def h713 : List Nat := [6652,14,18,14,14,14,14,14,6648,14,16,14,0,0,0,0]
def h714 : List Nat := [10,10,10,10,7674,14,10,10,14,14,10,10,10,10,10,10]
def h715 : List Nat := [10,10,10,10,7674,22,10,10,23,23,10,10,10,10,10,10]
def h716 : List Nat := [10,10,10,10,14,14,10,10,7674,14,10,10,10,10,10,10]
def h717 : List Nat := [10,10,10,10,7674,16,10,10,12814,18,10,10,10,10,10,10]
def h718 : List Nat := [14,14,14,14,7666,14,17,14,14,14,14,14,7666,14,100000,14]
def h719 : List Nat := [23,23,23,23,7666,22,26,22,23,23,23,23,7666,22,15648,22]
def h720 : List Nat := [7666,14,6652,14,14,14,14,14,7666,14,12820,14,14,14,14,14]
def h721 : List Nat := [6638,18,6393,18,7666,16,26,16,6638,18,26,18,7666,16,6393,16]
def h722 : List Nat := [10,10,10,10,12043,10,26,10,10,10,10,10,7658,10,7674,10]
def h723 : List Nat := [11,11,11,11,12019,14,11,11,14,14,11,11,11,11,11,11]
def h724 : List Nat := [11,11,11,11,14,14,11,11,12019,14,11,11,11,11,11,11]
def h725 : List Nat := [11,11,11,11,12019,16,11,11,12790,18,11,11,11,11,11,11]
def h726 : List Nat := [26,23,14,1,14,14,14,1,14,14,14,1,26,23,14,1]
def h727 : List Nat := [15,15,15,1,16,17,16,1,16,20,16,1,15,20,15,1]
def h728 : List Nat := [23,23,18,1,15648,22,16,1,23,23,16,1,10504,22,18,1]
def h729 : List Nat := [26,14,18,1,14,14,14,1,26,14,16,1,10,10,10,1]
def h730 : List Nat := [10,10,10,1,10505,16,10,1,12814,18,10,1,10,10,10,1]
def h731 : List Nat := [20,14,20,1,14,14,14,1,12820,14,17,1,14,14,14,1]
def h732 : List Nat := [20,18,20,1,26,16,17,1,26,18,17,1,20,16,20,1]
def h733 : List Nat := [11,11,11,1,32,16,11,1,32,18,11,1,11,11,11,1]
def h734 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,17,13,13,13]
def h735 : List Nat := [13,13,13,13,12820,13,14,13,13,13,13,13,12820,13,15,13]
def h736 : List Nat := [13,13,13,13,12820,12,23,12,13,13,13,13,12820,12,23,12]
def h737 : List Nat := [13,13,13,13,12818,13,16,13,13,13,13,13,12818,13,24,13]
def h738 : List Nat := [13,13,13,13,12818,12,24,12,13,13,13,13,12818,12,24,12]
def h739 : List Nat := [12818,22,24,22,23,23,23,23,24,22,24,22,23,23,23,23]
def h740 : List Nat := [0,0,0,0,10524,12,17,12,13,13,13,13,15648,12,20,12]
def h741 : List Nat := [7680,22,20,20,23,23,17,17,12820,22,17,17,23,23,20,20]
def h742 : List Nat := [6650,24,20,20,24,24,17,17,12818,24,17,17,24,24,20,20]
def h743 : List Nat := [10,10,10,10,12814,10,17,10,10,10,10,10,7674,10,20,10]
def h744 : List Nat := [11,11,11,11,23,23,11,11,12788,22,11,11,11,11,11,11]
def h745 : List Nat := [11,11,11,11,12790,17,11,11,15601,20,11,11,11,11,11,11]
def h746 : List Nat := [26,12,22,12,12,12,12,12,12048,12,22,12,12,12,12,12]
def h747 : List Nat := [10505,12,10508,12,12,12,12,12,10504,12,12050,12,12,12,12,12]
def h748 : List Nat := [22,22,22,22,7680,22,24,22,22,22,22,22,6648,22,6652,22]
def h749 : List Nat := [10,10,10,10,12,12,10,10,15641,12,10,10,10,10,10,10]
def h750 : List Nat := [10524,12,17,12,0,0,0,0,17,12,17,12,12,12,12,12]
def h751 : List Nat := [22,22,17,17,17,17,17,17,17,17,17,17,7664,22,17,17]
def h752 : List Nat := [6638,6638,17,17,17,17,17,17,17,17,17,17,6634,24,17,17]
def h753 : List Nat := [10,10,10,10,17,10,17,10,10,10,10,10,7658,10,17,10]
def h754 : List Nat := [11,11,11,11,12,12,11,11,15617,12,11,11,11,11,11,11]
def h755 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15648,12,12,12]
def h756 : List Nat := [7937,15,12,12,12,12,12,12,12,12,12,12,7937,14,12,12]
def h757 : List Nat := [6393,100000,12,12,12,12,12,12,12,12,12,12,6393,16,12,12]
def h758 : List Nat := [10,10,10,10,12,10,12,10,10,10,10,10,15641,10,12,10]
def h759 : List Nat := [11,11,11,11,12,11,12,11,11,11,11,11,15617,11,12,11]
def h760 : List Nat := [15,18,15,1,14,18,14,1,14,18,14,1,15,18,15,1]
def h761 : List Nat := [18,12,18,1,12,12,12,1,12050,12,16,1,12,12,12,1]
def h762 : List Nat := [18,18,18,1,24,22,16,1,22,22,16,1,18,18,18,1]
def h763 : List Nat := [10,10,10,1,31,22,10,1,22,22,10,1,10,10,10,1]
def h764 : List Nat := [16,18,16,1,13,17,13,1,13,13,13,1,16,16,16,1]
def h765 : List Nat := [24,12,17,1,10,10,10,1,17,12,17,1,12,12,12,1]
def h766 : List Nat := [22,22,17,1,17,17,17,1,17,17,17,1,7664,22,17,1]
def h767 : List Nat := [18,18,17,1,17,16,17,1,17,17,17,1,24,16,17,1]
def h768 : List Nat := [10,10,10,1,17,10,17,1,10,10,10,1,31,10,17,1]
def h769 : List Nat := [11,11,11,1,12019,18,11,1,18,18,11,1,11,11,11,1]
def h770 : List Nat := [11,11,11,1,7680,22,11,1,22,22,11,1,11,11,11,1]
def h771 : List Nat := [11,11,11,1,17,17,11,1,7666,17,11,1,11,11,11,1]
def h772 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15648,13,13,13]
def h773 : List Nat := [13,13,13,13,7680,12,23,12,13,13,13,13,26,12,23,12]
def h774 : List Nat := [13,13,13,13,6650,13,16,13,13,13,13,13,6650,13,24,13]
def h775 : List Nat := [13,13,13,13,6650,12,24,12,13,13,13,13,6650,12,24,12]
def h776 : List Nat := [26,22,24,22,23,23,23,23,24,22,24,22,23,23,23,23]
def h777 : List Nat := [10,10,10,10,23,23,10,10,26,22,10,10,10,10,10,10]
def h778 : List Nat := [13,13,13,13,17,12,17,12,0,0,0,0,15632,12,17,12]
def h779 : List Nat := [7680,22,17,17,17,17,17,17,17,17,17,17,23,23,17,17]
def h780 : List Nat := [6650,24,17,17,17,17,17,17,17,17,17,17,24,24,17,17]
def h781 : List Nat := [10,10,10,10,17,10,17,10,10,10,10,10,7674,10,17,10]
def h782 : List Nat := [11,11,11,11,100000,13,11,11,13,13,11,11,11,11,11,11]
def h783 : List Nat := [11,11,11,11,23,23,11,11,26,22,11,11,11,11,11,11]
def h784 : List Nat := [11,11,11,11,17,17,11,11,15601,17,11,11,11,11,11,11]
def h785 : List Nat := [15,26,15,22,14,21,14,21,14,23,14,23,15,21,15,21]
def h786 : List Nat := [30,30,18,24,16,21,16,21,16,24,16,24,6650,21,18,21]
def h787 : List Nat := [13,13,13,13,6650,12,24,12,13,13,13,13,6392,12,24,12]
def h788 : List Nat := [10,10,10,10,7674,21,10,10,30,30,10,10,10,10,10,10]
def h789 : List Nat := [11,11,11,11,12,12,12,12,11,11,11,11,11,11,11,11]
def h790 : List Nat := [13,13,13,13,17,12,17,12,10,10,10,10,6380,12,17,12]
def h791 : List Nat := [7666,22,17,17,17,17,17,17,17,17,17,17,23,23,17,17]
def h792 : List Nat := [6638,24,17,17,17,17,17,17,17,17,17,17,24,24,17,17]
def h793 : List Nat := [0,0,0,0,17,12,12,12,0,0,0,0,0,0,0,0]
def h794 : List Nat := [12,12,12,12,12049,12,14,12,12,12,12,12,12049,12,15,12]
def h795 : List Nat := [12049,12,22,12,12,12,12,12,12049,12,22,12,12,12,12,12]
def h796 : List Nat := [12,12,12,12,10505,12,16,12,12,12,12,12,10505,12,100000,12]
def h797 : List Nat := [10505,12,6396,12,12,12,12,12,10505,12,15648,12,12,12,12,12]
def h798 : List Nat := [22,22,22,22,10505,22,24,22,22,22,22,22,10505,22,6652,22]
def h799 : List Nat := [10,10,10,10,12043,12,10,10,12,12,10,10,10,10,10,10]
def h800 : List Nat := [10,10,10,10,12,12,10,10,12043,12,10,10,10,10,10,10]
def h801 : List Nat := [15648,12,20,12,12,12,12,12,15632,12,17,12,0,0,0,0]
def h802 : List Nat := [22,22,20,20,12049,22,17,17,22,22,17,17,7664,22,20,20]
def h803 : List Nat := [6638,6638,20,20,10505,24,17,17,10505,6638,17,17,6634,24,20,20]
def h804 : List Nat := [10,10,10,10,12043,10,17,10,10,10,10,10,7658,10,20,10]
def h805 : List Nat := [11,11,11,11,10477,12,11,11,12,12,11,11,11,11,11,11]
def h806 : List Nat := [11,11,11,11,12,12,11,11,10477,12,11,11,11,11,11,11]
def h807 : List Nat := [11,11,11,11,10477,22,11,11,22,22,11,11,11,11,11,11]
def h808 : List Nat := [11,11,11,11,12019,24,11,11,10473,10477,11,11,11,11,11,11]
def h809 : List Nat := [11,11,11,11,10477,17,11,11,7666,20,11,11,11,11,11,11]
def h810 : List Nat := [18,12,18,1,12,12,12,1,15648,12,16,1,12,12,12,1]
def h811 : List Nat := [13,13,13,1,16,16,16,1,16,18,16,1,13,18,13,1]
def h812 : List Nat := [24,12,20,1,12,12,12,1,24,12,17,1,10,10,10,1]
def h813 : List Nat := [22,22,20,1,12820,22,17,1,22,22,17,1,7664,22,20,1]
def h814 : List Nat := [18,18,18,1,24,16,17,1,18,18,17,1,24,16,20,1]
def h815 : List Nat := [10,10,10,1,31,10,17,1,10,10,10,1,31,10,20,1]
def h816 : List Nat := [11,11,11,1,7666,17,11,1,7666,20,11,1,11,11,11,1]
def h817 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,17,15,15,15]
def h818 : List Nat := [15,15,15,15,10508,22,14,14,10508,22,14,14,15,15,15,15]
def h819 : List Nat := [15,15,15,15,10505,15,16,15,15,15,15,15,10505,15,100000,15]
def h820 : List Nat := [10505,22,10508,22,22,22,22,22,10504,22,15648,22,22,22,22,22]
def h821 : List Nat := [15,15,15,15,10505,14,7680,14,15,15,15,15,10505,14,6652,14]
def h822 : List Nat := [10,10,10,10,100001,15,10,10,15,15,10,10,10,10,10,10]
def h823 : List Nat := [10,10,10,10,22,22,10,10,10508,22,10,10,10,10,10,10]
def h824 : List Nat := [10,10,10,10,6652,14,10,10,15,15,10,10,10,10,10,10]
def h825 : List Nat := [10,10,10,10,10505,7674,10,10,10505,12814,10,10,10,10,10,10]
def h826 : List Nat := [15648,22,20,20,22,22,17,17,26,22,17,17,22,22,20,20]
def h827 : List Nat := [0,0,0,0,12836,14,17,14,15,15,15,15,7680,14,20,14]
def h828 : List Nat := [6638,6638,20,20,26,26,17,17,26,26,17,17,6634,7666,20,20]
def h829 : List Nat := [10,10,10,10,26,10,17,10,10,10,10,10,7658,10,20,10]
def h830 : List Nat := [11,11,11,11,22,22,11,11,10476,22,11,11,11,11,11,11]
def h831 : List Nat := [11,11,11,11,6650,15617,11,11,10473,10477,11,11,11,11,11,11]
def h832 : List Nat := [11,11,11,11,26,17,11,11,7666,20,11,11,11,11,11,11]
def h833 : List Nat := [13,18,13,1,12,18,12,1,12,18,12,1,13,18,13,1]
def h834 : List Nat := [15,15,15,1,14,16,14,1,14,18,14,1,15,15,15,1]
def h835 : List Nat := [15,15,15,1,7680,22,14,1,7936,22,14,1,15,15,15,1]
def h836 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,15,15,1]
def h837 : List Nat := [18,18,18,1,22,22,16,1,15648,22,16,1,18,18,18,1]
def h838 : List Nat := [15,15,15,1,7680,14,16,1,15,15,15,1,18,14,18,1]
def h839 : List Nat := [10,10,10,1,22,22,10,1,31,22,10,1,10,10,10,1]
def h840 : List Nat := [10,10,10,1,31,14,10,1,15,15,10,1,10,10,10,1]
def h841 : List Nat := [10,10,10,1,7674,16,10,1,18,18,10,1,10,10,10,1]
def h842 : List Nat := [14,14,14,1,16,16,16,1,16,18,16,1,14,18,14,1]
def h843 : List Nat := [15648,22,20,1,22,22,17,1,26,22,17,1,22,22,20,1]
def h844 : List Nat := [10,10,10,1,12820,14,17,1,15,15,15,1,7680,14,20,1]
def h845 : List Nat := [18,18,18,1,26,16,17,1,18,18,17,1,7666,16,20,1]
def h846 : List Nat := [10,10,10,1,26,10,17,1,10,10,10,1,31,10,20,1]
def h847 : List Nat := [11,11,11,1,22,22,11,1,15616,22,11,1,11,11,11,1]
def h848 : List Nat := [11,11,11,1,7680,14,11,1,15,15,11,1,11,11,11,1]
def h849 : List Nat := [11,11,11,1,15617,16,11,1,18,18,11,1,11,11,11,1]
def h850 : List Nat := [11,11,11,1,26,17,11,1,7666,20,11,1,11,11,11,1]
def h851 : List Nat := [13,15648,13,22,12,19,12,19,12,22,12,22,13,19,13,19]
def h852 : List Nat := [12814,12818,18,31,16,19,16,19,16,12818,16,31,12810,19,18,19]
def h853 : List Nat := [10505,22,31,22,22,22,22,22,10504,22,15648,22,22,22,22,22]
def h854 : List Nat := [15,15,15,15,10505,14,7680,14,15,15,15,15,6648,14,31,14]
def h855 : List Nat := [10,10,10,10,10,10,10,10,10,10,10,10,14,14,14,14]
def h856 : List Nat := [6381,22,20,20,22,22,17,17,26,22,17,17,22,22,20,20]
def h857 : List Nat := [10,10,10,10,6381,14,17,14,15,15,15,15,6636,14,20,14]
def h858 : List Nat := [6638,31,20,20,26,26,17,17,26,26,17,17,6634,7666,20,20]
def h859 : List Nat := [11,11,11,11,7674,19,11,11,7674,12790,11,11,11,11,11,11]
def h860 : List Nat := [11,11,11,11,6650,15617,11,11,6650,31,11,11,11,11,11,11]
def h861 : List Nat := [11,11,11,11,26,17,11,11,6638,20,11,11,11,11,11,11]
def h862 : List Nat := [100000,14,13,14,14,14,12,14,100001,14,12,14,14,14,13,14]
def h863 : List Nat := [0,0,0,0,0,0,0,0,7680,14,14,14,0,0,0,0]
def h864 : List Nat := [26,23,14,14,14,14,14,14,14,14,14,14,26,23,14,14]
def h865 : List Nat := [6650,14,100002,14,14,14,14,14,6650,14,16,14,14,14,14,14]
def h866 : List Nat := [23,23,23,23,15648,22,15648,22,23,23,23,23,10504,22,10508,22]
def h867 : List Nat := [26,14,26,14,14,14,14,14,26,14,26,14,14,14,14,14]
def h868 : List Nat := [10,10,10,10,14,14,10,10,26,14,10,10,10,10,10,10]
def h869 : List Nat := [10,10,10,10,10505,15641,10,10,12810,12814,10,10,10,10,10,10]
def h870 : List Nat := [23,23,17,17,17,17,17,17,17,17,17,17,15632,22,17,17]
def h871 : List Nat := [12836,14,17,14,0,0,0,0,17,14,17,14,14,14,14,14]
def h872 : List Nat := [6381,6381,17,17,17,17,17,17,17,17,17,17,6377,15633,17,17]
def h873 : List Nat := [10,10,10,10,17,10,17,10,10,10,10,10,15625,10,17,10]
def h874 : List Nat := [11,11,11,11,14,14,11,11,100003,14,11,11,11,11,11,11]
def h875 : List Nat := [11,11,11,11,14,14,11,11,26,14,11,11,11,11,11,11]
def h876 : List Nat := [11,11,11,11,6393,15617,11,11,12786,12790,11,11,11,11,11,11]
def h877 : List Nat := [13,13,13,13,14,13,14,13,13,13,13,13,12,13,12,13]
def h878 : List Nat := [13,13,13,13,16,13,16,13,13,13,13,13,10504,13,18,13]
def h879 : List Nat := [26,14,24,14,14,14,14,14,24,14,24,14,14,14,14,14]
def h880 : List Nat := [10,10,10,10,10508,13,10,10,13,13,10,10,10,10,10,10]
def h881 : List Nat := [13,13,13,13,15,13,15,13,13,13,13,13,12,13,12,13]
def h882 : List Nat := [12836,14,17,14,10,10,10,10,17,14,17,14,14,14,14,14]
def h883 : List Nat := [6381,24,17,17,17,17,17,17,17,17,17,17,24,24,17,17]
def h884 : List Nat := [11,11,11,11,6396,13,11,11,13,13,11,11,11,11,11,11]
def h885 : List Nat := [12,12,12,12,14,12,14,12,12,12,12,12,13,12,13,12]
def h886 : List Nat := [12,12,12,12,16,12,16,12,12,12,12,12,23,12,18,12]
def h887 : List Nat := [10,10,10,10,10505,15641,10,10,10505,12814,10,10,10,10,10,10]
def h888 : List Nat := [12,12,12,12,15,12,15,12,12,12,12,12,13,12,13,12]
def h889 : List Nat := [22,14,17,14,10,10,10,10,17,14,17,14,14,14,14,14]
def h890 : List Nat := [11,11,11,11,6393,15617,11,11,10473,10477,11,11,11,11,11,11]
def h891 : List Nat := [15,18,14,1,14,14,14,1,14,14,14,1,15,16,14,1]
def h892 : List Nat := [18,18,18,1,15648,22,16,1,23,23,16,1,18,18,18,1]
def h893 : List Nat := [18,14,18,1,14,14,14,1,26,14,16,1,14,14,14,1]
def h894 : List Nat := [10,10,10,1,15641,18,10,1,18,18,10,1,10,10,10,1]
def h895 : List Nat := [10,10,10,1,31,22,10,1,23,23,10,1,10,10,10,1]
def h896 : List Nat := [10,10,10,1,15641,16,10,1,18,18,10,1,10,10,10,1]
def h897 : List Nat := [16,18,16,1,15,17,15,1,15,15,15,1,16,16,16,1]
def h898 : List Nat := [23,23,17,1,17,17,17,1,17,17,17,1,15632,22,17,1]
def h899 : List Nat := [6638,14,17,1,10,10,10,1,17,14,17,1,14,14,14,1]
def h900 : List Nat := [18,18,17,1,17,16,17,1,17,17,17,1,15633,16,17,1]
def h901 : List Nat := [11,11,11,1,6396,22,11,1,23,23,11,1,11,11,11,1]
def h902 : List Nat := [11,11,11,1,17,17,11,1,15601,17,11,1,11,11,11,1]
def h903 : List Nat := [13,21,13,21,12,30,12,22,12,21,12,21,13,23,13,23]
def h904 : List Nat := [11,11,11,11,11,11,11,11,14,14,14,14,11,11,11,11]
def h905 : List Nat := [6650,21,18,21,16,30,16,30,16,21,16,21,30,30,18,30]
def h906 : List Nat := [10,10,10,10,30,30,10,10,7674,21,10,10,10,10,10,10]
def h907 : List Nat := [11,11,11,11,11,11,11,11,15,15,15,15,11,11,11,11]
def h908 : List Nat := [10521,6638,17,17,17,17,17,17,17,17,17,17,14601,15633,17,17]
def h909 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,7680,15,15,15]
def h910 : List Nat := [15,15,15,15,6393,15,16,15,15,15,15,15,6393,15,100000,15]
def h911 : List Nat := [6393,22,6396,22,22,22,22,22,6392,22,15648,22,22,22,22,22]
def h912 : List Nat := [15,15,15,15,6393,14,12049,14,15,15,15,15,6393,14,12820,14]
def h913 : List Nat := [10,10,10,10,6393,15641,10,10,6393,12814,10,10,10,10,10,10]
def h914 : List Nat := [15648,22,17,17,17,17,17,17,17,17,17,17,22,22,17,17]
def h915 : List Nat := [15,15,15,15,17,14,17,14,0,0,0,0,7664,14,17,14]
def h916 : List Nat := [6393,6638,17,17,17,17,17,17,17,17,17,17,6393,7666,17,17]
def h917 : List Nat := [10,10,10,10,17,10,17,10,10,10,10,10,15641,10,17,10]
def h918 : List Nat := [11,11,11,11,6393,15617,11,11,6393,12790,11,11,11,11,11,11]
def h919 : List Nat := [11,11,11,11,17,17,11,11,15617,17,11,11,11,11,11,11]
def h920 : List Nat := [15,15,15,1,15648,22,14,1,12048,22,14,1,15,15,15,1]
def h921 : List Nat := [18,18,18,1,22,22,16,1,12050,22,16,1,18,18,18,1]
def h922 : List Nat := [15,15,15,1,12049,14,16,1,15,15,15,1,18,14,18,1]
def h923 : List Nat := [16,18,16,1,14,17,14,1,14,14,14,1,16,16,16,1]
def h924 : List Nat := [7667,22,17,1,17,17,17,1,17,17,17,1,22,22,17,1]
def h925 : List Nat := [15,15,15,1,17,14,17,1,10,10,10,1,7664,14,17,1]
def h926 : List Nat := [18,18,17,1,17,16,17,1,17,17,17,1,7666,16,17,1]
def h927 : List Nat := [11,11,11,1,22,22,11,1,12018,22,11,1,11,11,11,1]
def h928 : List Nat := [11,11,11,1,6652,14,11,1,15,15,11,1,11,11,11,1]
def h929 : List Nat := [11,11,11,1,12019,16,11,1,18,18,11,1,11,11,11,1]
def h930 : List Nat := [14,14,13,14,26,14,12,14,14,14,12,14,26,14,13,14]
def h931 : List Nat := [0,0,0,0,17,14,14,14,0,0,0,0,0,0,0,0]
def h932 : List Nat := [14,14,14,14,26,14,16,14,14,14,14,14,26,14,26,14]
def h933 : List Nat := [23,23,23,23,12050,22,12050,22,23,23,23,23,11018,22,11022,22]
def h934 : List Nat := [10,10,10,10,26,14,10,10,14,14,10,10,10,10,10,10]
def h935 : List Nat := [10,10,10,10,11022,22,10,10,23,23,10,10,10,10,10,10]
def h936 : List Nat := [10,10,10,10,11019,12043,10,10,12810,12814,10,10,10,10,10,10]
def h937 : List Nat := [23,23,20,20,26,22,17,17,23,23,17,17,15632,22,20,20]
def h938 : List Nat := [7680,14,20,14,14,14,14,14,7664,14,17,14,0,0,0,0]
def h939 : List Nat := [6650,6381,20,20,26,26,17,17,26,26,17,17,6650,15633,20,20]
def h940 : List Nat := [10,10,10,10,26,10,17,10,10,10,10,10,7674,10,20,10]
def h941 : List Nat := [11,11,11,11,26,14,11,11,14,14,11,11,11,11,11,11]
def h942 : List Nat := [11,11,11,11,12790,22,11,11,23,23,11,11,11,11,11,11]
def h943 : List Nat := [11,11,11,11,12019,12019,11,11,12786,12790,11,11,11,11,11,11]
def h944 : List Nat := [10,10,10,10,10991,10,11,10,10,10,10,10,11,10,11,10]
def h945 : List Nat := [11,11,11,11,26,17,11,11,15601,20,11,11,11,11,11,11]
def h946 : List Nat := [15648,18,13,18,12050,12050,12,100000,15648,18,12,18,12050,12050,13,24]
def h947 : List Nat := [7680,18,15,18,12049,12049,14,100001,7680,18,14,18,12049,12049,15,26]
def h948 : List Nat := [12049,24,26,24,7680,7680,15648,100002,12048,24,15648,24,12048,7680,26,26]
def h949 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,17,17,17,17]
def h950 : List Nat := [10508,6393,18,18,12050,6650,16,16,12050,6393,16,16,10508,6650,18,18]
def h951 : List Nat := [6650,26,18,18,12049,6393,16,16,12049,26,16,16,6648,6393,18,18]
def h952 : List Nat := [10,10,10,10,12043,12043,10,10,7674,18,10,10,10,10,10,10]
def h953 : List Nat := [10,10,10,10,10508,7674,10,10,12042,24,10,10,10,10,10,10]
def h954 : List Nat := [10,10,10,10,6652,15641,10,10,12041,26,10,10,10,10,10,10]
def h955 : List Nat := [10,10,10,10,12043,16,10,10,12814,18,10,10,10,10,10,10]
def h956 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,16,16,16,16]
def h957 : List Nat := [15648,24,20,20,12050,6638,17,17,12050,24,17,17,15648,6638,20,20]
def h958 : List Nat := [7680,6638,20,20,12049,6381,17,17,12049,6638,17,17,7680,6381,20,20]
def h959 : List Nat := [0,0,0,0,7670,16,17,16,6638,18,17,17,6650,16,20,16]
def h960 : List Nat := [10,10,10,10,12043,10,17,10,10,10,10,10,7674,10,20,10]
def h961 : List Nat := [11,11,11,11,12019,12019,11,11,12790,18,11,11,11,11,11,11]
def h962 : List Nat := [11,11,11,11,6396,12790,11,11,12018,24,11,11,11,11,11,11]
def h963 : List Nat := [11,11,11,11,7680,15617,11,11,12017,26,11,11,11,11,11,11]
def h964 : List Nat := [11,11,11,11,12019,16,11,11,6650,18,11,11,11,11,11,11]
def h965 : List Nat := [11,11,11,11,12019,17,11,11,6638,20,11,11,11,11,11,11]
def h966 : List Nat := [18,1,1,1,0,0,0,0,12,1,1,1,24,1,1,1]
def h967 : List Nat := [18,1,1,1,37,1,1,1,18,1,1,1,22,1,1,1]
def h968 : List Nat := [24,1,1,1,12,1,1,1,24,1,1,1,12,1,1,1]
def h969 : List Nat := [18,1,1,1,12,1,1,1,34,1,1,1,12,1,1,1]
def h970 : List Nat := [18,1,1,1,24,1,1,1,22,1,1,1,18,1,1,1]
def h971 : List Nat := [10,1,1,1,37,1,1,1,18,1,1,1,10,1,1,1]
def h972 : List Nat := [10,1,1,1,12,1,1,1,24,1,1,1,10,1,1,1]
def h973 : List Nat := [10,1,1,1,31,1,1,1,22,1,1,1,10,1,1,1]
def h974 : List Nat := [10,1,1,1,24,1,1,1,18,1,1,1,10,1,1,1]
def h975 : List Nat := [20,1,1,1,12,1,1,1,24,1,1,1,12,1,1,1]
def h976 : List Nat := [20,1,1,1,37,1,1,1,22,1,1,1,20,1,1,1]
def h977 : List Nat := [0,0,0,0,24,1,1,1,18,1,1,1,20,1,1,1]
def h978 : List Nat := [10,1,1,1,31,1,1,1,10,1,1,1,20,1,1,1]
def h979 : List Nat := [11,1,1,1,37,1,1,1,18,1,1,1,11,1,1,1]
def h980 : List Nat := [11,1,1,1,12,1,1,1,24,1,1,1,11,1,1,1]
def h981 : List Nat := [11,1,1,1,32,1,1,1,22,1,1,1,11,1,1,1]
def h982 : List Nat := [11,1,1,1,24,1,1,1,18,1,1,1,11,1,1,1]
def h983 : List Nat := [10,1,1,1,31,1,1,1,10,1,1,1,11,1,1,1]
def h984 : List Nat := [11,1,1,1,37,1,1,1,20,1,1,1,11,1,1,1]
def h985 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,18,1,1,1]
def h986 : List Nat := [26,1,1,1,12,1,1,1,12,1,1,1,34,1,1,1]
def h987 : List Nat := [17,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h988 : List Nat := [16,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h989 : List Nat := [18,1,1,1,37,1,1,1,18,1,1,1,23,1,1,1]
def h990 : List Nat := [24,1,1,1,14,1,1,1,35,1,1,1,14,1,1,1]
def h991 : List Nat := [18,1,1,1,0,0,0,0,14,1,1,1,26,1,1,1]
def h992 : List Nat := [0,0,0,0,0,0,0,0,18,1,1,1,0,0,0,0]
def h993 : List Nat := [26,1,1,1,14,1,1,1,14,1,1,1,26,1,1,1]
def h994 : List Nat := [17,1,1,1,14,1,1,1,15,1,1,1,14,1,1,1]
def h995 : List Nat := [18,1,1,1,37,1,1,1,23,1,1,1,18,1,1,1]
def h996 : List Nat := [18,1,1,1,14,1,1,1,26,1,1,1,14,1,1,1]
def h997 : List Nat := [10,1,1,1,14,1,1,1,31,1,1,1,10,1,1,1]
def h998 : List Nat := [10,1,1,1,31,1,1,1,23,1,1,1,10,1,1,1]
def h999 : List Nat := [10,1,1,1,14,1,1,1,26,1,1,1,10,1,1,1]
def h1000 : List Nat := [16,1,1,1,14,1,1,1,15,1,1,1,14,1,1,1]
def h1001 : List Nat := [20,1,1,1,26,1,1,1,23,1,1,1,20,1,1,1]
def h1002 : List Nat := [20,1,1,1,14,1,1,1,35,1,1,1,14,1,1,1]
def h1003 : List Nat := [0,0,0,0,26,1,1,1,18,1,1,1,20,1,1,1]
def h1004 : List Nat := [10,1,1,1,26,1,1,1,10,1,1,1,20,1,1,1]
def h1005 : List Nat := [11,1,1,1,14,1,1,1,32,1,1,1,11,1,1,1]
def h1006 : List Nat := [11,1,1,1,32,1,1,1,23,1,1,1,11,1,1,1]
def h1007 : List Nat := [11,1,1,1,14,1,1,1,26,1,1,1,11,1,1,1]
def h1008 : List Nat := [11,1,1,1,32,1,1,1,18,1,1,1,11,1,1,1]
def h1009 : List Nat := [11,1,1,1,26,1,1,1,20,1,1,1,11,1,1,1]
def h1010 : List Nat := [6396,16,13,16,16,16,12,16,6396,16,12,16,16,16,13,16]
def h1011 : List Nat := [6652,16,15,16,16,16,14,16,6652,16,14,16,16,16,15,16]
def h1012 : List Nat := [24,24,24,24,7680,24,26,24,24,24,24,24,26,24,26,24]
def h1013 : List Nat := [0,0,0,0,0,0,0,0,6650,16,16,16,0,0,0,0]
def h1014 : List Nat := [10505,24,16,16,16,16,16,16,16,16,16,16,10504,24,16,16]
def h1015 : List Nat := [26,26,16,16,16,16,16,16,16,16,16,16,12816,26,16,16]
def h1016 : List Nat := [10,10,10,10,16,16,10,10,100000,16,10,10,10,10,10,10]
def h1017 : List Nat := [10,10,10,10,10508,24,10,10,24,24,10,10,10,10,10,10]
def h1018 : List Nat := [10,10,10,10,15641,26,10,10,26,26,10,10,10,10,10,10]
def h1019 : List Nat := [0,0,0,0,0,0,0,0,6638,16,17,16,0,0,0,0]
def h1020 : List Nat := [24,24,17,17,17,17,17,17,17,17,17,17,15632,24,17,17]
def h1021 : List Nat := [7666,26,17,17,17,17,17,17,17,17,17,17,7664,26,17,17]
def h1022 : List Nat := [7670,16,17,16,0,0,0,0,17,16,17,16,16,16,16,16]
def h1023 : List Nat := [11,11,11,11,16,16,11,11,100001,16,11,11,11,11,11,11]
def h1024 : List Nat := [11,11,11,11,12790,24,11,11,24,24,11,11,11,11,11,11]
def h1025 : List Nat := [11,11,11,11,7680,26,11,11,26,26,11,11,11,11,11,11]
def h1026 : List Nat := [13,19,13,19,12,28,12,24,12,19,12,19,13,24,13,24]
def h1027 : List Nat := [15,19,15,19,14,28,14,26,14,19,14,19,15,26,15,26]
def h1028 : List Nat := [10,10,10,10,10,10,10,10,16,16,16,16,10,10,10,10]
def h1029 : List Nat := [12561,24,16,16,16,16,16,16,16,16,16,16,12560,24,16,16]
def h1030 : List Nat := [10,10,10,10,10,10,10,10,17,17,17,17,10,10,10,10]
def h1031 : List Nat := [7670,16,17,16,10,10,10,10,17,16,17,16,16,16,16,16]
def h1032 : List Nat := [11,11,11,11,28,28,11,11,7674,19,11,11,11,11,11,11]
def h1033 : List Nat := [13,21,13,21,12,29,12,24,12,21,12,21,13,24,13,24]
def h1034 : List Nat := [15,21,15,21,14,29,14,26,14,21,14,21,15,26,15,26]
def h1035 : List Nat := [24,24,24,24,15648,24,26,24,24,24,24,24,26,24,26,24]
def h1036 : List Nat := [11,11,11,11,11,11,11,11,16,16,16,16,11,11,11,11]
def h1037 : List Nat := [10,10,10,10,29,29,10,10,7674,21,10,10,10,10,10,10]
def h1038 : List Nat := [11,11,11,11,11,11,11,11,17,17,17,17,11,11,11,11]
def h1039 : List Nat := [15890,26,17,17,17,17,17,17,17,17,17,17,15888,26,17,17]
def h1040 : List Nat := [10521,16,17,16,10,10,10,10,17,16,17,16,16,16,16,16]
def h1041 : List Nat := [10,10,10,10,17,10,17,10,10,10,10,10,15882,10,17,10]
def h1042 : List Nat := [17,17,13,17,15648,17,12,17,17,17,12,17,15648,17,13,17]
def h1043 : List Nat := [17,17,15,17,7680,17,14,17,17,17,14,17,7680,17,15,17]
def h1044 : List Nat := [26,24,26,24,7680,7680,26,26,7936,24,26,24,26,26,26,26]
def h1045 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,6650,17,100000,17]
def h1046 : List Nat := [10505,10505,18,18,15648,12818,16,16,15648,10505,16,16,10504,12818,18,18]
def h1047 : List Nat := [26,26,18,18,7680,26,16,16,26,26,16,16,6652,26,18,18]
def h1048 : List Nat := [10,10,10,10,7674,17,10,10,17,17,10,10,10,10,10,10]
def h1049 : List Nat := [10,10,10,10,7674,7674,10,10,15640,24,10,10,10,10,10,10]
def h1050 : List Nat := [10,10,10,10,7674,16,10,10,12810,18,10,10,10,10,10,10]
def h1051 : List Nat := [0,0,0,0,16,16,16,16,0,0,0,0,0,0,0,0]
def h1052 : List Nat := [15648,24,17,17,17,17,17,17,17,17,17,17,15648,6638,17,17]
def h1053 : List Nat := [7680,26,17,17,17,17,17,17,17,17,17,17,7680,26,17,17]
def h1054 : List Nat := [6638,18,17,17,17,16,17,16,0,0,0,0,6634,16,17,16]
def h1055 : List Nat := [11,11,11,11,15617,17,11,11,17,17,11,11,11,11,11,11]
def h1056 : List Nat := [11,11,11,11,6396,12790,11,11,15616,24,11,11,11,11,11,11]
def h1057 : List Nat := [11,11,11,11,15617,16,11,11,12786,18,11,11,11,11,11,11]
def h1058 : List Nat := [24,24,24,1,7680,24,26,1,24,24,24,1,26,24,26,1]
def h1059 : List Nat := [18,18,16,1,16,16,16,1,16,16,16,1,18,18,16,1]
def h1060 : List Nat := [10,10,10,1,12043,18,10,1,18,18,10,1,10,10,10,1]
def h1061 : List Nat := [10,10,10,1,31,24,10,1,24,24,10,1,10,10,10,1]
def h1062 : List Nat := [10,10,10,1,31,26,10,1,26,26,10,1,10,10,10,1]
def h1063 : List Nat := [10,10,10,1,16,16,10,1,18,16,10,1,10,10,10,1]
def h1064 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,16,16,16,1]
def h1065 : List Nat := [20,20,17,1,17,17,17,1,17,17,17,1,20,20,17,1]
def h1066 : List Nat := [0,0,0,0,16,16,16,1,10,10,10,1,16,16,16,1]
def h1067 : List Nat := [10,10,10,1,17,10,17,1,10,10,10,1,20,10,17,1]
def h1068 : List Nat := [11,11,11,1,32,24,11,1,24,24,11,1,11,11,11,1]
def h1069 : List Nat := [11,11,11,1,32,26,11,1,26,26,11,1,11,11,11,1]
def h1070 : List Nat := [11,11,11,1,16,16,11,1,18,16,11,1,11,11,11,1]
def h1071 : List Nat := [11,11,11,1,17,17,11,1,20,17,11,1,11,11,11,1]
def h1072 : List Nat := [16,16,13,16,10508,16,12,16,16,16,12,16,10508,16,13,16]
def h1073 : List Nat := [16,16,15,16,12820,16,14,16,16,16,14,16,12820,16,15,16]
def h1074 : List Nat := [24,24,24,24,10508,24,10508,24,24,24,24,24,11020,24,26,24]
def h1075 : List Nat := [0,0,0,0,17,16,16,16,0,0,0,0,0,0,0,0]
def h1076 : List Nat := [10508,24,16,16,16,16,16,16,16,16,16,16,10508,24,16,16]
def h1077 : List Nat := [12820,26,16,16,16,16,16,16,16,16,16,16,12820,6393,16,16]
def h1078 : List Nat := [10,10,10,10,12814,16,10,10,16,16,10,10,10,10,10,10]
def h1079 : List Nat := [10,10,10,10,6652,15641,10,10,12812,26,10,10,10,10,10,10]
def h1080 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,6638,16,100000,16]
def h1081 : List Nat := [24,24,20,20,10508,24,17,17,24,24,17,17,15632,24,20,20]
def h1082 : List Nat := [7666,7666,20,20,12820,15633,17,17,12820,7666,17,17,7664,15633,20,20]
def h1083 : List Nat := [6650,16,20,16,16,16,16,16,6634,16,17,16,0,0,0,0]
def h1084 : List Nat := [10,10,10,10,12814,10,17,10,10,10,10,10,7658,10,20,10]
def h1085 : List Nat := [11,11,11,11,12790,16,11,11,16,16,11,11,11,11,11,11]
def h1086 : List Nat := [11,11,11,11,10477,10477,11,11,12788,26,11,11,11,11,11,11]
def h1087 : List Nat := [11,11,11,11,12790,17,11,11,7666,20,11,11,11,11,11,11]
def h1088 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,17,17,16,1]
def h1089 : List Nat := [0,0,0,0,16,16,16,1,17,16,17,1,10,10,10,1]
end Edge123236.CertificateData
open Edge123236.CertificateData
namespace Edge123236.Checker
open Engine

def sepB (m g i j : Nat) (s : RowState) :=
  (m.testBit i == m.testBit j) && (g.testBit i != g.testBit j) &&
    s.2.1.all fun a => a.testBit i == a.testBit j

theorem sep_sound {m g i j s} (h : sepB m g i j s=true) : ¬ BinViable m g s := by
  simp only [sepB,Bool.and_eq_true] at h
  obtain ⟨⟨hm,hg⟩,ha⟩ := h
  intro ⟨_,k,_,live⟩
  have eq := liveBinAgrees live (beq_iff_eq.mp hm) (fun w hw => beq_iff_eq.mp (List.all_eq_true.mp ha w (List.mem_toFinset.mp hw)))
  simp [AgreesAt] at eq
  simp [eq] at hg

def testCode (m g : Nat) (bs : List Bound) (dest : Nat → RowState → Bool) (s : RowState) (c : Nat) : Bool :=
  if c < 10 then s.2.1.length > s.1+1
  else if c < 1000 then (bs[c-10]?).any (fun b => dagBoundClosesBin g s b)
  else if c < 100000 then sepB m g ((c-1000)/256) ((c-1000)%256) s
  else dest (c-100000) s

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem test_sound {m g bs dest s c} (known : KnownBin bs) (ms : ∀ b∈bs,m &&& b.1=b.1)
    (prev : ∀ i s, dest i s=true → ¬BinViable m g s)
    (h : testCode m g bs dest s c=true) : ¬ BinViable m g s := by
  unfold testCode at h
  split at h
  · intro ⟨nd,k,cap,live⟩
    have card:=liveBinSize live
    rw [List.toFinset_card_of_nodup nd] at card
    have too := of_decide_eq_true h
    omega
  · split at h
    · cases e : bs[c-10]? with
      | none => simp [e] at h
      | some b =>
        have yes : dagBoundClosesBin g s b=true := by simpa only [e,Option.any_some] using h
        intro viable
        have no:=boundClosesBinSound (known b (List.mem_of_getElem? e)) (ms b (List.mem_of_getElem? e)) viable
        exact Bool.noConfusion (yes.symm.trans no)
    · split at h
      · exact sep_sound h
      · exact prev _ _ h

def pairOK (m g : Nat) (bs : List Bound) (dest : Nat → RowState → Bool)
    (s : RowState) (a b : Nat) (hints : List Nat) : Bool :=
  (List.range 4).all fun op => (List.range 4).all fun keep =>
    match childStateBin m (gateTokenBin a b op keep) s with
    | none => true
    | some t => testCode m g bs dest t (hints.getD (4*op+keep) 0)

theorem node_ok {m g bs dest s} (known : KnownBin bs) (ms : ∀ b∈bs,m &&& b.1=b.1)
    (prev : ∀ i s, dest i s=true → ¬BinViable m g s)
    (wide : s.2.1.length ≤ 64) (absent : normWord m g ∉ s.2.1)
    (pairs : ∀ b : Fin s.2.1.length, ∀ a : Fin b.val,
      ∃ hints, pairOK m g bs dest s a.val b.val hints=true) : ¬BinViable m g s := by
  intro viable
  rcases wordProgressBin wide viable with hit|⟨child,h,v⟩
  · exact absent hit
  obtain ⟨a,b,op,k,_,ab,bl,ol,kl,e⟩:=h
  obtain ⟨hints,yes⟩:=pairs ⟨b,bl⟩ ⟨a,ab⟩
  obtain yes:=List.all_eq_true.mp yes op (List.mem_range.mpr ol)
  obtain yes:=List.all_eq_true.mp yes k (List.mem_range.mpr kl)
  rw [e] at yes
  exact test_sound known ms prev yes v

theorem root_lower {m g fuel : Nat} {raw : List Word} {wits : List Witness}
    (proper : properWord m g) (rm : ∀ w∈raw,Masked m w)
    (nd : (raw.map (normWord m)).Nodup)
    (ess : wits.all (essentialB m g raw)=true) (all : wits.map witnessWord=raw)
    (closed : ¬ BinViable m g (fuel,raw.map (normWord m),[])) :
    BinLower m raw g (fuel+1) := by
  intro vs built hit
  by_contra! small
  obtain ⟨k,S,le,live,sub⟩:=extractBinLive rm built hit proper
  have eq : (raw.map (normWord m)).toFinset=S := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
      rw [←all] at ha
      obtain ⟨e,he,rfl⟩:=List.mem_map.mp ha
      exact essentialRequiredBin (List.all_eq_true.mp ess e he) sub live
    · intro h; exact List.mem_toFinset.mpr (sub x h)
  exact closed ⟨nd,k,by change k ≤ fuel; omega, eq ▸ live⟩

end Edge123236.Checker

namespace Edge123236.Checker
open Engine
def byPair (m g : Nat) (bs : List Bound) (dest : Nat → RowState → Bool)
    (s : RowState) (h : Array (List Nat)) :=
  (List.range s.2.1.length).all fun b => (List.range b).all fun a =>
    pairOK m g bs dest s a b (h[b*(b-1)/2+a]?.getD [])
theorem byPair_ok {m g bs dest s} (known : KnownBin bs) (ms : ∀ b∈bs,m &&& b.1=b.1)
    (prev : ∀ i s, dest i s=true → ¬BinViable m g s)
    (wide : s.2.1.length ≤ 64) (absent : normWord m g ∉ s.2.1) {h}
    (ok : byPair m g bs dest s h=true) : ¬BinViable m g s := by
  apply node_ok known ms prev wide absent
  intro b a
  exact ⟨_,List.all_eq_true.mp (List.all_eq_true.mp ok b (List.mem_range.mpr b.isLt)) a (List.mem_range.mpr a.isLt)⟩
end Edge123236.Checker

namespace Edge123236.LowerBounds.Treeg7
open Edge123236.Checker
open Engine
def M : Word := 255
def G : Word := 232
def R : List Word := [170,204,240]
def W : List Witness := [(170,3,2),(204,3,1),(240,5,1)]
def cuts : List Bound := [(85,[68,80],1,64),(170,[136,160],1,168),(51,[34,48],1,32),(204,[136,192],1,200),(15,[10,12],1,8),(240,[160,192],1,224)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (3,[85,51,15],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h0,h1,h2]) known masks (dest:=D0)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 4 := by
  apply root_lower (wits:=W) (fuel:=3)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge123236.LowerBounds.Treeg7

namespace Edge123236.LowerBounds.Treeg48
open Edge123236.Checker
open Engine
def M : Word := v0
def G : Word := v1
def R : List Word := [v2,v3,v4,v5,v6]
def W : List Witness := [(v2,13,12),(v3,10,8),(v4,13,9),(v5,10,2),(v6,19,3)]
def cuts : List Bound := [(v2,[v7,v8,v9,v10],5,v11),(v12,[v13,v14,v15,v16],5,v17),(v18,[v19,v20,v21,v22],5,v23),(v24,[v25,v26,v27,v28],5,v29),(v6,[v10,v30,v31,v32],5,v33),(v13,[v34,v35,v36],4,v17),(v19,[v37,v38,v39],4,v40),(v22,[v39,v41,v42],4,v43),(v28,[v44,v45,v46],4,v29),(v47,[v48,v49,v50,v51],3,v52),(v3,[v7,v53,v54,v30],3,v55),(v4,[v8,v53,v56,v31],3,v57),(v5,[v9,v54,v56,v32],3,v58),(65535,[43690,52428,61680,65280],3,60416),(v48,[v59,v60,v61],2,v52),(v49,[v59,v62,v63],2,v64),(v25,[v65,v66,v44],2,v67),(v10,[v68,v69,v70],2,v71),(v72,[v73,v74,v75],2,v76),(v14,[v34,v77,v78],2,v79),(v20,[v37,v80,v41],2,v81),(v82,[v83,v84,v85],2,v86),(v15,[v35,v77,v87],2,v88),(v26,[v65,v89,v45],2,v90),(v16,[v36,v78,v87],2,v91),(983055,[655370,786444,983040],2,524288),(v21,[v38,v80,v42],2,v92),(v27,[v66,v89,v46],2,v93),(65280,[43520,52224,61440],2,60416)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (7,[v47,v12,v18,v24,65535],[])
def S1 : RowState := (6,[v72,v47,v12,v18,v24,65535],[(v72,v12,v18)])
def S2 : RowState := (5,[196611,v47,v12,v18,v24,65535],[(196611,v72,v24),(v72,v12,v18)])
def S3 : RowState := (4,[v12,v18,v24,65535,v94],[(v94,196611,v47),(196611,v72,v24),(v72,v12,v18)])
def S4 : RowState := (4,[262143,v47,v12,v18,v24],[(262143,196611,65535),(196611,v72,v24),(v72,v12,v18)])
def S5 : RowState := (5,[v95,v47,v12,v18,v24,65535],[(v95,v72,v24),(v72,v12,v18)])
def S6 : RowState := (5,[983055,v72,v47,v12,v24,65535],[(983055,v18,v24),(v72,v12,v18)])
def S7 : RowState := (6,[v25,v47,v12,v18,v24,65535],[(v25,v47,v24)])
def S8 : RowState := (6,[v82,v47,v12,v18,v24,65535],[(v82,v12,v24)])
def S9 : RowState := (5,[196611,v47,v12,v18,v24,65535],[(196611,v82,v18),(v82,v12,v24)])
def S10 : RowState := (4,[v12,v18,v24,65535,v94],[(v94,196611,v47),(196611,v82,v18),(v82,v12,v24)])
def S11 : RowState := (4,[262143,v47,v12,v18,v24],[(262143,196611,65535),(196611,v82,v18),(v82,v12,v24)])
def S12 : RowState := (5,[v96,v47,v12,v18,v24,65535],[(v96,v82,v18),(v82,v12,v24)])
def S13 : RowState := (6,[983055,v47,v12,v18,v24,65535],[(983055,v18,v24)])
def S14 : RowState := (5,[196611,v47,v12,v18,v24,65535],[(196611,983055,v12),(983055,v18,v24)])
def S15 : RowState := (4,[v12,v18,v24,65535,v94],[(v94,196611,v47),(196611,983055,v12),(983055,v18,v24)])
def S16 : RowState := (4,[262143,v47,v12,v18,v24],[(262143,196611,65535),(196611,983055,v12),(983055,v18,v24)])
def S17 : RowState := (5,[v97,v47,v12,v18,v24,65535],[(v97,983055,v12),(983055,v18,v24)])
def S18 : RowState := (5,[983055,v72,v47,v12,v24,65535],[(v72,v12,v18),(983055,v18,v24)])
def S19 : RowState := (6,[v47,v12,v18,v24,65535,v98],[(v98,v47,65535)])
def S20 : RowState := (6,[v16,v47,v12,v18,v24,65535],[(v16,v12,65535)])
def D20 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed20 (known : KnownBin cuts) : ¬BinViable M G S20 := by
  apply byPair_ok (h:=#[h146,h147,h92,h148,h149,h150,h151,h152,h153,h154,h155,h156,h157,h158,h141]) known masks (dest:=D20)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D19 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed19 (known : KnownBin cuts) : ¬BinViable M G S19 := by
  apply byPair_ok (h:=#[h77,h134,h80,h135,h136,h137,h138,h139,h140,h141,h142,h143,h144,h145,h81]) known masks (dest:=D19)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D18 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed18 (known : KnownBin cuts) : ¬BinViable M G S18 := by
  apply byPair_ok (h:=#[h62,h63,h64,h65,h66,h67,h66,h68,h69,h70,h71,h72,h73,h60,h74]) known masks (dest:=D18)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D17 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed17 (known : KnownBin cuts) : ¬BinViable M G S17 := by
  apply byPair_ok (h:=#[h125,h126,h30,h127,h128,h129,h130,h131,h129,h37,h132,h39,h40,h133,h74]) known masks (dest:=D17)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D16 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed16 (known : KnownBin cuts) : ¬BinViable M G S16 := by
  apply byPair_ok (h:=#[h46,h47,h30,h48,h32,h33,h49,h35,h36,h37]) known masks (dest:=D16)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D15 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed15 (known : KnownBin cuts) : ¬BinViable M G S15 := by
  apply byPair_ok (h:=#[h33,h36,h37,h40,h41,h42,h43,h44,h44,h45]) known masks (dest:=D15)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D14 : Nat → RowState → Bool
  | 0,s => s==S15
  | 1,s => s==S16
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed14 (known : KnownBin cuts) : ¬BinViable M G S14 := by
  apply byPair_ok (h:=#[h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42]) known masks (dest:=D14)
  · intro i s h
    unfold D14 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed15 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed16 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D13 : Nat → RowState → Bool
  | 0,s => s==S14
  | 1,s => s==S17
  | 2,s => s==S18
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed13 (known : KnownBin cuts) : ¬BinViable M G S13 := by
  apply byPair_ok (h:=#[h110,h111,h112,h113,h114,h115,h116,h117,h118,h119,h120,h121,h122,h123,h124]) known masks (dest:=D13)
  · intro i s h
    unfold D13 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed14 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed17 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed18 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D12 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed12 (known : KnownBin cuts) : ¬BinViable M G S12 := by
  apply byPair_ok (h:=#[h103,h104,h67,h55,h32,h105,h53,h69,h36,h106,h107,h73,h108,h41,h109]) known masks (dest:=D12)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D11 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed11 (known : KnownBin cuts) : ¬BinViable M G S11 := by
  apply byPair_ok (h:=#[h46,h47,h30,h48,h32,h33,h49,h35,h36,h37]) known masks (dest:=D11)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D10 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed10 (known : KnownBin cuts) : ¬BinViable M G S10 := by
  apply byPair_ok (h:=#[h33,h36,h37,h40,h41,h42,h43,h44,h44,h45]) known masks (dest:=D10)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D9 : Nat → RowState → Bool
  | 0,s => s==S10
  | 1,s => s==S11
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed9 (known : KnownBin cuts) : ¬BinViable M G S9 := by
  apply byPair_ok (h:=#[h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42]) known masks (dest:=D9)
  · intro i s h
    unfold D9 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed10 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed11 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D8 : Nat → RowState → Bool
  | 0,s => s==S9
  | 1,s => s==S12
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed8 (known : KnownBin cuts) : ¬BinViable M G S8 := by
  apply byPair_ok (h:=#[h90,h91,h92,h93,h94,h95,h16,h96,h97,h98,h99,h100,h101,h102,h89]) known masks (dest:=D8)
  · intro i s h
    unfold D8 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed9 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed12 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D7 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed7 (known : KnownBin cuts) : ¬BinViable M G S7 := by
  apply byPair_ok (h:=#[h75,h76,h77,h78,h79,h80,h81,h82,h83,h84,h85,h86,h87,h88,h89]) known masks (dest:=D7)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D6 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed6 (known : KnownBin cuts) : ¬BinViable M G S6 := by
  apply byPair_ok (h:=#[h62,h63,h64,h65,h66,h67,h66,h68,h69,h70,h71,h72,h73,h60,h74]) known masks (dest:=D6)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D5 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed5 (known : KnownBin cuts) : ¬BinViable M G S5 := by
  apply byPair_ok (h:=#[h50,h51,h52,h53,h54,h33,h55,h35,h56,h57,h58,h59,h60,h61,h42]) known masks (dest:=D5)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D4 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed4 (known : KnownBin cuts) : ¬BinViable M G S4 := by
  apply byPair_ok (h:=#[h46,h47,h30,h48,h32,h33,h49,h35,h36,h37]) known masks (dest:=D4)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D3 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed3 (known : KnownBin cuts) : ¬BinViable M G S3 := by
  apply byPair_ok (h:=#[h33,h36,h37,h40,h41,h42,h43,h44,h44,h45]) known masks (dest:=D3)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D2 : Nat → RowState → Bool
  | 0,s => s==S3
  | 1,s => s==S4
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed2 (known : KnownBin cuts) : ¬BinViable M G S2 := by
  apply byPair_ok (h:=#[h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42]) known masks (dest:=D2)
  · intro i s h
    unfold D2 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed3 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed4 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D1 : Nat → RowState → Bool
  | 0,s => s==S2
  | 1,s => s==S5
  | 2,s => s==S6
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed1 (known : KnownBin cuts) : ¬BinViable M G S1 := by
  apply byPair_ok (h:=#[h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27]) known masks (dest:=D1)
  · intro i s h
    unfold D1 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed2 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed5 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed6 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D0 : Nat → RowState → Bool
  | 0,s => s==S1
  | 1,s => s==S7
  | 2,s => s==S8
  | 3,s => s==S13
  | 4,s => s==S19
  | 5,s => s==S20
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]) known masks (dest:=D0)
  · intro i s h
    unfold D0 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed1 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed7 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed8 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed13 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed19 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed20 known
    · contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 8 := by
  apply root_lower (wits:=W) (fuel:=7)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge123236.LowerBounds.Treeg48

namespace Edge123236.LowerBounds.Treeg46
open Edge123236.Checker
open Engine
def M : Word := v0
def G : Word := v99
def R : List Word := [v2,v3,v4,v5,v6]
def W : List Witness := [(v2,5,4),(v3,11,9),(v4,5,1),(v5,11,3),(v6,22,6)]
def cuts : List Bound := [(v47,[v48,v49,v50,v51],5,v100),(v3,[v7,v53,v54,v30],5,v101),(v18,[v19,v20,v21,v22],5,v102),(v5,[v9,v54,v56,v32],5,v103),(65535,[43690,52428,61680,65280],5,59552),(v48,[v59,v60,v61],4,v100),(52428,[34952,49344,52224],4,51328),(v21,[v38,v80,v42],4,v102),(65280,[43520,52224,61440],4,59392),(v2,[v7,v8,v9,v10],3,v104),(v12,[v13,v14,v15,v16],3,v105),(v4,[v8,v53,v56,v31],3,v106),(v24,[v25,v26,v27,v28],3,v107),(v6,[v10,v30,v31,v32],3,v108),(v13,[v34,v35,v36],2,v105),(v109,[v110,v111,v112],2,v113),(v49,[v59,v62,v63],2,v64),(v19,[v37,v38,v39],2,v114),(v50,[v60,v62,v115],2,v116),(21845,[17476,20560,21760],2,16384),(v51,[v61,v63,v115],2,v117),(43690,[34952,41120,43520],2,43168),(v20,[v37,v80,v41],2,v118),(v54,[v119,v120,v121],2,v122),(v16,[v36,v78,v87],2,v91),(v27,[v66,v89,v46],2,v107),(3855,[2570,3084,3840],2,2048),(v22,[v39,v41,v42],2,v123),(61680,[41120,49344,61440],2,57504)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (7,[v47,v12,v18,v24,65535],[])
def S1 : RowState := (6,[v109,v47,v12,v18,v24,65535],[(v109,v47,v18)])
def S2 : RowState := (5,[1285,v47,v12,v18,v24,65535],[(1285,v109,65535),(v109,v47,v18)])
def S3 : RowState := (4,[v124,v47,v18,v24,65535],[(v124,1285,v12),(1285,v109,65535),(v109,v47,v18)])
def S4 : RowState := (4,[v125,v47,v12,v18,65535],[(v125,1285,v24),(1285,v109,65535),(v109,v47,v18)])
def S5 : RowState := (5,[64250,v47,v12,v18,v24,65535],[(64250,v109,65535),(v109,v47,v18)])
def S6 : RowState := (6,[v20,v47,v12,v18,v24,65535],[(v20,v12,v18)])
def S7 : RowState := (6,[v50,v47,v12,v18,v24,65535],[(v50,v47,v24)])
def S8 : RowState := (6,[v126,v47,v12,v18,v24,65535],[(v126,v12,v24)])
def S9 : RowState := (6,[21845,v47,v12,v18,v24,65535],[(21845,v47,65535)])
def S10 : RowState := (5,[1285,v47,v12,v18,v24,65535],[(1285,21845,v18),(21845,v47,65535)])
def S11 : RowState := (4,[v124,v47,v18,v24,65535],[(v124,1285,v12),(1285,21845,v18),(21845,v47,65535)])
def S12 : RowState := (4,[v125,v47,v12,v18,65535],[(v125,1285,v24),(1285,21845,v18),(21845,v47,65535)])
def S13 : RowState := (5,[v127,v47,v12,v18,v24,65535],[(v127,21845,v18),(21845,v47,65535)])
def S14 : RowState := (5,[3855,21845,v47,v12,v18,v24],[(3855,v18,65535),(21845,v47,65535)])
def S15 : RowState := (6,[3855,v47,v12,v18,v24,65535],[(3855,v18,65535)])
def S16 : RowState := (5,[1285,v47,v12,v18,v24,65535],[(1285,3855,v47),(3855,v18,65535)])
def S17 : RowState := (4,[v124,v47,v18,v24,65535],[(v124,1285,v12),(1285,3855,v47),(3855,v18,65535)])
def S18 : RowState := (4,[v125,v47,v12,v18,65535],[(v125,1285,v24),(1285,3855,v47),(3855,v18,65535)])
def S19 : RowState := (5,[v128,v47,v12,v18,v24,65535],[(v128,3855,v47),(3855,v18,65535)])
def S20 : RowState := (5,[3855,21845,v47,v12,v18,v24],[(21845,v47,65535),(3855,v18,65535)])
def D20 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed20 (known : KnownBin cuts) : ¬BinViable M G S20 := by
  apply byPair_ok (h:=#[h274,h275,h276,h277,h278,h266,h276,h279,h280,h281,h282,h283,h269,h206,h284]) known masks (dest:=D20)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D19 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed19 (known : KnownBin cuts) : ¬BinViable M G S19 := by
  apply byPair_ok (h:=#[h126,h299,h43,h300,h301,h128,h302,h188,h39,h284,h303,h301,h304,h192,h305]) known masks (dest:=D19)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D18 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed18 (known : KnownBin cuts) : ¬BinViable M G S18 := by
  apply byPair_ok (h:=#[h197,h198,h43,h48,h186,h32,h49,h190,h191,h192]) known masks (dest:=D18)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D17 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed17 (known : KnownBin cuts) : ¬BinViable M G S17 := by
  apply byPair_ok (h:=#[h194,h195,h186,h196,h188,h41,h195,h190,h192,h193]) known masks (dest:=D17)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D16 : Nat → RowState → Bool
  | 0,s => s==S17
  | 1,s => s==S18
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed16 (known : KnownBin cuts) : ¬BinViable M G S16 := by
  apply byPair_ok (h:=#[h183,h184,h43,h185,h186,h32,h187,h188,h39,h41,h189,h190,h191,h192,h193]) known masks (dest:=D16)
  · intro i s h
    unfold D16 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed17 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed18 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D15 : Nat → RowState → Bool
  | 0,s => s==S16
  | 1,s => s==S19
  | 2,s => s==S20
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed15 (known : KnownBin cuts) : ¬BinViable M G S15 := by
  apply byPair_ok (h:=#[h285,h286,h287,h288,h289,h290,h291,h292,h293,h294,h116,h295,h296,h297,h298]) known masks (dest:=D15)
  · intro i s h
    unfold D15 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed16 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed19 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed20 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D14 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed14 (known : KnownBin cuts) : ¬BinViable M G S14 := by
  apply byPair_ok (h:=#[h274,h275,h276,h277,h278,h266,h276,h279,h280,h281,h282,h283,h269,h206,h284]) known masks (dest:=D14)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D13 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed13 (known : KnownBin cuts) : ¬BinViable M G S13 := by
  apply byPair_ok (h:=#[h264,h265,h266,h208,h267,h32,h268,h269,h270,h41,h202,h190,h271,h272,h273]) known masks (dest:=D13)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D12 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed12 (known : KnownBin cuts) : ¬BinViable M G S12 := by
  apply byPair_ok (h:=#[h197,h198,h43,h48,h186,h32,h49,h190,h191,h192]) known masks (dest:=D12)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D11 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed11 (known : KnownBin cuts) : ¬BinViable M G S11 := by
  apply byPair_ok (h:=#[h194,h195,h186,h196,h188,h41,h195,h190,h192,h193]) known masks (dest:=D11)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D10 : Nat → RowState → Bool
  | 0,s => s==S11
  | 1,s => s==S12
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed10 (known : KnownBin cuts) : ¬BinViable M G S10 := by
  apply byPair_ok (h:=#[h183,h184,h43,h185,h186,h32,h187,h188,h39,h41,h189,h190,h191,h192,h193]) known masks (dest:=D10)
  · intro i s h
    unfold D10 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed11 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed12 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D9 : Nat → RowState → Bool
  | 0,s => s==S10
  | 1,s => s==S13
  | 2,s => s==S14
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed9 (known : KnownBin cuts) : ¬BinViable M G S9 := by
  apply byPair_ok (h:=#[h250,h251,h252,h253,h254,h255,h256,h257,h258,h259,h81,h260,h261,h262,h263]) known masks (dest:=D9)
  · intro i s h
    unfold D9 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed10 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed13 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed14 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D8 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed8 (known : KnownBin cuts) : ¬BinViable M G S8 := by
  apply byPair_ok (h:=#[h238,h239,h213,h240,h241,h242,h243,h244,h245,h232,h246,h220,h247,h248,h249]) known masks (dest:=D8)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D7 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed7 (known : KnownBin cuts) : ¬BinViable M G S7 := by
  apply byPair_ok (h:=#[h224,h225,h171,h226,h227,h228,h229,h230,h231,h232,h233,h234,h235,h236,h237]) known masks (dest:=D7)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D6 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed6 (known : KnownBin cuts) : ¬BinViable M G S6 := by
  apply byPair_ok (h:=#[h211,h212,h213,h16,h214,h215,h216,h217,h218,h177,h219,h220,h221,h222,h223]) known masks (dest:=D6)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D5 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed5 (known : KnownBin cuts) : ¬BinViable M G S5 := by
  apply byPair_ok (h:=#[h199,h200,h201,h202,h186,h203,h204,h205,h206,h207,h208,h209,h191,h210,h193]) known masks (dest:=D5)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D4 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed4 (known : KnownBin cuts) : ¬BinViable M G S4 := by
  apply byPair_ok (h:=#[h197,h198,h43,h48,h186,h32,h49,h190,h191,h192]) known masks (dest:=D4)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D3 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed3 (known : KnownBin cuts) : ¬BinViable M G S3 := by
  apply byPair_ok (h:=#[h194,h195,h186,h196,h188,h41,h195,h190,h192,h193]) known masks (dest:=D3)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D2 : Nat → RowState → Bool
  | 0,s => s==S3
  | 1,s => s==S4
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed2 (known : KnownBin cuts) : ¬BinViable M G S2 := by
  apply byPair_ok (h:=#[h183,h184,h43,h185,h186,h32,h187,h188,h39,h41,h189,h190,h191,h192,h193]) known masks (dest:=D2)
  · intro i s h
    unfold D2 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed3 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed4 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D1 : Nat → RowState → Bool
  | 0,s => s==S2
  | 1,s => s==S5
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed1 (known : KnownBin cuts) : ¬BinViable M G S1 := by
  apply byPair_ok (h:=#[h169,h170,h171,h81,h172,h173,h174,h175,h176,h177,h178,h179,h180,h181,h182]) known masks (dest:=D1)
  · intro i s h
    unfold D1 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed2 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed5 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D0 : Nat → RowState → Bool
  | 0,s => s==S1
  | 1,s => s==S6
  | 2,s => s==S7
  | 3,s => s==S8
  | 4,s => s==S9
  | 5,s => s==S15
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h159,h160,h161,h162,h163,h164,h165,h166,h167,h168]) known masks (dest:=D0)
  · intro i s h
    unfold D0 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed1 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed6 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed7 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed8 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed9 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed15 known
    · contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 8 := by
  apply root_lower (wits:=W) (fuel:=7)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge123236.LowerBounds.Treeg46

namespace Edge123236.LowerBounds.Treeg29
open Edge123236.Checker
open Engine
def M : Word := 65535
def G : Word := 60128
def R : List Word := [43690,52428,61680,65280]
def W : List Witness := [(43690,5,4),(52428,6,4),(61680,5,1),(65280,9,1)]
def cuts : List Bound := [(13107,[8738,12336,13056],2,8736),(52428,[34952,49344,52224],2,51392),(255,[170,204,240],2,224),(65280,[43520,52224,61440],2,59904),(8738,[8224,8704],1,8736),(85,[68,80],1,64)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (3,[21845,13107,3855,255],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h306,h307,h308,h309,h308,h309]) known masks (dest:=D0)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 4 := by
  apply root_lower (wits:=W) (fuel:=3)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge123236.LowerBounds.Treeg29

namespace Edge123236.LowerBounds.Treeg31
open Edge123236.Checker
open Engine
def M : Word := 65535
def G : Word := 60640
def R : List Word := [43690,52428,61680,65280]
def W : List Witness := [(43690,5,4),(52428,6,4),(61680,5,1),(65280,10,2)]
def cuts : List Bound := [(21845,[17476,20560,21760],2,17472),(43690,[34952,41120,43520],2,43168),(255,[170,204,240],2,224),(65280,[43520,52224,61440],2,60416),(17476,[16448,17408],1,17472),(1285,[1028,1280],1,1024),(51,[34,48],1,32)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (3,[21845,13107,3855,255],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h308,h308,h310,h308,h309,h309]) known masks (dest:=D0)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 4 := by
  apply root_lower (wits:=W) (fuel:=3)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge123236.LowerBounds.Treeg31

namespace Edge123236.LowerBounds.Treeg52
open Edge123236.Checker
open Engine
def M : Word := v129
def G : Word := v130
def R : List Word := [v131,v132,v133,v134,v135,v136]
def W : List Witness := [(v131,21,20),(v132,22,20),(v133,21,17),(v134,26,18),(v135,21,5),(v136,37,5)]
def cuts : List Bound := [(v134,[v137,v138,v139,v140,v141],8,v142),(v136,[v143,v144,v145,v141,v146],8,v147),(v148,[v149,v150,v151,v152,v153],6,v154),(v131,[v155,v156,v137,v157,v143],6,v158),(v159,[v160,v161,v162,v163,v164],6,v165),(v132,[v155,v166,v138,v167,v144],6,v168),(v169,[v170,v171,v172,v173,v174],6,v175),(v176,[v177,v178,v179,v180,v181],6,v182),(v133,[v156,v166,v139,v183,v145],5,v184),(v185,[v186,v187,v188,v189,v190],5,v191),(v135,[v157,v167,v183,v140,v146],5,v192),(v0,[v2,v3,v4,v5,v6],5,v193),(v149,[v194,v195,v196,v197],5,v154),(v160,[v198,v199,v200,v201],5,v165),(v170,[v202,v203,v204,v205],5,v206),(v137,[v207,v208,v209,v210],5,v211),(v178,[v212,v213,v214,v215],5,v216),(v144,[v217,v218,v219,v220],5,v221),(v172,[v203,v222,v223,v224],5,v175),(v174,[v205,v225,v224,v226],5,v227),(v181,[v228,v215,v229,v230],5,v182),(v188,[v231,v232,v233,v234],4,v191),(v6,[v10,v30,v31,v32],4,v193),(v150,[v194,v235,v236,v237],3,v238),(v157,[v239,v240,v209,v241],3,v242),(v166,[v243,v244,v245,v218],3,v246),(v163,[v200,v247,v248,v249],3,v250),(v251,[v252,v253,v254,v255],3,v256)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (9,[v148,v159,v169,v185,v176,v0],[])
def S1 : RowState := (8,[v257,v148,v159,v169,v185,v176,v0],[(v257,v148,v159)])
def S2 : RowState := (7,[v258,v148,v159,v185,v176,v0],[(v258,v257,v169),(v257,v148,v159)])
def S3 : RowState := (7,[v259,v148,v159,v185,v176,v0],[(v259,v257,v169),(v257,v148,v159)])
def S4 : RowState := (7,[v260,v148,v159,v169,v176,v0],[(v260,v257,v185),(v257,v148,v159)])
def S5 : RowState := (7,[v261,v148,v159,v169,v185,v0],[(v261,v257,v176),(v257,v148,v159)])
def S6 : RowState := (7,[v262,v148,v159,v169,v185,v0],[(v262,v257,v176),(v257,v148,v159)])
def S7 : RowState := (7,[v263,v148,v159,v169,v185,v176],[(v263,v257,v0),(v257,v148,v159)])
def S8 : RowState := (8,[v148,v159,v169,v185,v176,v0,v264],[(v264,v148,v159)])
def S9 : RowState := (7,[v251,v148,v159,v169,v185,v176,v0,v264],[(v251,v169,v176),(v264,v148,v159)])
def S10 : RowState := (6,[v148,v159,v169,v185,v176,v0,v265],[(v265,v251,v264),(v251,v169,v176),(v264,v148,v159)])
def S11 : RowState := (7,[v266,v148,v159,v169,v185,v176,v0],[(v266,v169,v264),(v264,v148,v159)])
def S12 : RowState := (7,[v267,v148,v159,v169,v185,v176,v0],[(v267,v176,v264),(v264,v148,v159)])
def S13 : RowState := (8,[v149,v148,v159,v169,v185,v176,v0],[(v149,v148,v159)])
def S14 : RowState := (8,[v160,v148,v159,v169,v185,v176,v0],[(v160,v148,v159)])
def S15 : RowState := (8,[v268,v148,v159,v169,v185,v176,v0],[(v268,v148,v169)])
def S16 : RowState := (7,[v269,v148,v159,v169,v185,v176,v0],[(v269,v268,v176),(v268,v148,v169)])
def S17 : RowState := (7,[v270,v148,v159,v169,v185,v176],[(v270,v268,v0),(v268,v148,v169)])
def S18 : RowState := (8,[v148,v159,v169,v185,v176,v0,v271],[(v271,v148,v169)])
def S19 : RowState := (7,[v272,v148,v169,v185,v176,v0],[(v272,v159,v271),(v271,v148,v169)])
def S20 : RowState := (7,[v273,v148,v169,v185,v176,v0],[(v273,v159,v271),(v271,v148,v169)])
def S21 : RowState := (7,[v148,v159,v169,v176,v0,v274],[(v274,v185,v271),(v271,v148,v169)])
def S22 : RowState := (7,[v275,v148,v159,v169,v185,v176,v0],[(v275,v176,v271),(v271,v148,v169)])
def S23 : RowState := (8,[v150,v148,v159,v169,v185,v176,v0],[(v150,v148,v169)])
def S24 : RowState := (7,[v276,v148,v159,v169,v185,v176,v0],[(v276,v150,v176),(v150,v148,v169)])
def S25 : RowState := (8,[v170,v148,v159,v169,v185,v176,v0],[(v170,v148,v169)])
def S26 : RowState := (8,[v277,v148,v159,v169,v185,v176,v0],[(v277,v159,v169)])
def S27 : RowState := (8,[v278,v148,v159,v169,v185,v176,v0],[(v278,v159,v169)])
def S28 : RowState := (7,[v279,v148,v159,v169,v185,v176,v0],[(v279,v278,v176),(v278,v159,v169)])
def S29 : RowState := (8,[v161,v148,v159,v169,v185,v176,v0],[(v161,v159,v169)])
def S30 : RowState := (7,[v280,v148,v159,v169,v176,v0],[(v280,v161,v185),(v161,v159,v169)])
def S31 : RowState := (8,[v171,v148,v159,v169,v185,v176,v0],[(v171,v159,v169)])
def S32 : RowState := (7,[v281,v148,v159,v169,v185,v176,v0],[(v281,v171,v176),(v171,v159,v169)])
def S33 : RowState := (8,[v282,v148,v159,v169,v185,v176,v0],[(v282,v148,v176)])
def S34 : RowState := (8,[v148,v159,v169,v185,v176,v0,v283],[(v283,v148,v176)])
def S35 : RowState := (7,[v284,v148,v159,v169,v185,v176,v0],[(v284,v169,v283),(v283,v148,v176)])
def S36 : RowState := (8,[v152,v148,v159,v169,v185,v176,v0],[(v152,v148,v176)])
def S37 : RowState := (7,[v285,v148,v159,v169,v185,v176],[(v285,v152,v0),(v152,v148,v176)])
def S38 : RowState := (8,[v177,v148,v159,v169,v185,v176,v0],[(v177,v148,v176)])
def S39 : RowState := (7,[v286,v148,v159,v169,v185,v176,v0],[(v286,v177,v169),(v177,v148,v176)])
def S40 : RowState := (8,[v287,v148,v159,v169,v185,v176,v0],[(v287,v159,v176)])
def S41 : RowState := (7,[v288,v148,v159,v169,v185,v176,v0],[(v288,v287,v169),(v287,v159,v176)])
def S42 : RowState := (7,[v289,v148,v159,v169,v176,v0],[(v289,v287,v185),(v287,v159,v176)])
def S43 : RowState := (8,[v290,v148,v159,v169,v185,v176,v0],[(v290,v159,v176)])
def S44 : RowState := (7,[v291,v159,v169,v185,v176,v0],[(v291,v290,v148),(v290,v159,v176)])
def S45 : RowState := (7,[v292,v159,v169,v185,v176,v0],[(v292,v290,v148),(v290,v159,v176)])
def S46 : RowState := (7,[v293,v148,v159,v169,v185,v176,v0],[(v293,v290,v169),(v290,v159,v176)])
def S47 : RowState := (7,[v294,v148,v159,v169,v185,v176],[(v294,v290,v0),(v290,v159,v176)])
def S48 : RowState := (8,[v163,v148,v159,v169,v185,v176,v0],[(v163,v159,v176)])
def S49 : RowState := (7,[v295,v148,v159,v169,v185,v176,v0],[(v295,v163,v169),(v163,v159,v176)])
def S50 : RowState := (8,[v178,v148,v159,v169,v185,v176,v0],[(v178,v159,v176)])
def S51 : RowState := (8,[v251,v148,v159,v169,v185,v176,v0],[(v251,v169,v176)])
def S52 : RowState := (7,[v251,v148,v159,v169,v185,v176,v0,v296],[(v296,v251,v148),(v251,v169,v176)])
def S53 : RowState := (7,[v251,v297,v148,v159,v169,v185,v176,v0],[(v297,v251,v159),(v251,v169,v176)])
def S54 : RowState := (7,[v251,v148,v159,v169,v185,v176,v0,v264],[(v264,v148,v159),(v251,v169,v176)])
def S55 : RowState := (6,[v148,v159,v169,v185,v176,v0,v265],[(v265,v251,v264),(v264,v148,v159),(v251,v169,v176)])
def S56 : RowState := (8,[v298,v148,v159,v169,v185,v176,v0],[(v298,v169,v176)])
def S57 : RowState := (7,[v299,v148,v159,v169,v176,v0],[(v299,v298,v185),(v298,v169,v176)])
def S58 : RowState := (7,[v300,v148,v159,v169,v185,v176],[(v300,v298,v0),(v298,v169,v176)])
def S59 : RowState := (8,[v173,v148,v159,v169,v185,v176,v0],[(v173,v169,v176)])
def S60 : RowState := (7,[v251,v148,v159,v169,v185,v176,v0],[(v251,v173,v169),(v173,v169,v176)])
def S61 : RowState := (8,[v179,v148,v159,v169,v185,v176,v0],[(v179,v169,v176)])
def S62 : RowState := (7,[v251,v148,v159,v169,v185,v176,v0],[(v251,v179,v176),(v179,v169,v176)])
def D62 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed62 (known : KnownBin cuts) : ¬BinViable M G S62 := by
  apply byPair_ok (h:=#[h833,h760,h1058,h1088,h1059,h1059,h1060,h1061,h1062,h1063,h81,h1065,h1065,h1089,h1067,h769,h1068,h1069,h1070,h451,h1071]) known masks (dest:=D62)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D61 : Nat → RowState → Bool
  | 0,s => s==S62
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed61 (known : KnownBin cuts) : ¬BinViable M G S61 := by
  apply byPair_ok (h:=#[h1072,h1073,h1074,h1075,h1076,h1077,h1078,h1017,h1079,h589,h1080,h1081,h1082,h1083,h1084,h1085,h1024,h1086,h598,h369,h1087]) known masks (dest:=D61)
  · intro i s h
    unfold D61 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed62 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D60 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed60 (known : KnownBin cuts) : ¬BinViable M G S60 := by
  apply byPair_ok (h:=#[h833,h760,h1058,h81,h1059,h1059,h1060,h1061,h1062,h1063,h1064,h1065,h1065,h1066,h1067,h769,h1068,h1069,h1070,h451,h1071]) known masks (dest:=D60)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D59 : Nat → RowState → Bool
  | 0,s => s==S60
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed59 (known : KnownBin cuts) : ¬BinViable M G S59 := by
  apply byPair_ok (h:=#[h1042,h1043,h1044,h1045,h1046,h1047,h1048,h1049,h1018,h1050,h1051,h1052,h1053,h1054,h781,h1055,h1056,h1025,h1057,h324,h919]) known masks (dest:=D59)
  · intro i s h
    unfold D59 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed60 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D58 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed58 (known : KnownBin cuts) : ¬BinViable M G S58 := by
  apply byPair_ok (h:=#[h1033,h1034,h1035,h1036,h1014,h1015,h1037,h1017,h1018,h347,h1038,h1020,h1039,h1040,h1041]) known masks (dest:=D58)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D57 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed57 (known : KnownBin cuts) : ¬BinViable M G S57 := by
  apply byPair_ok (h:=#[h1026,h1027,h1012,h1028,h1029,h1015,h1030,h1020,h1021,h1031,h1032,h1024,h1025,h564,h367]) known masks (dest:=D57)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D56 : Nat → RowState → Bool
  | 0,s => s==S57
  | 1,s => s==S58
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed56 (known : KnownBin cuts) : ¬BinViable M G S56 := by
  apply byPair_ok (h:=#[h1010,h1011,h1012,h1013,h1014,h1015,h1016,h1017,h1018,h347,h1019,h1020,h1021,h1022,h753,h1023,h1024,h1025,h564,h324,h367]) known masks (dest:=D56)
  · intro i s h
    unfold D56 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed57 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed58 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D55 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed55 (known : KnownBin cuts) : ¬BinViable M G S55 := by
  apply byPair_ok (h:=#[h425,h403,h404,h406,h407,h408,h403,h404,h426,h411,h413,h414,h415,h416,h417,h427,h428,h429,h430,h431,h432]) known masks (dest:=D55)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D54 : Nat → RowState → Bool
  | 0,s => s==S55
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed54 (known : KnownBin cuts) : ¬BinViable M G S54 := by
  apply byPair_ok (h:=#[h309,h400,h401,h402,h403,h404,h405,h406,h407,h408,h409,h403,h404,h410,h411,h412,h413,h414,h415,h416,h417,h418,h419,h420,h421,h422,h423,h424]) known masks (dest:=D54)
  · intro i s h
    unfold D54 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed55 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D53 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed53 (known : KnownBin cuts) : ¬BinViable M G S53 := by
  apply byPair_ok (h:=#[h419,h989,h990,h991,h992,h993,h402,h994,h995,h996,h971,h997,h998,h999,h971,h409,h1000,h1001,h1002,h1003,h1004,h979,h1005,h1006,h1007,h1008,h983,h1009]) known masks (dest:=D53)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D52 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed52 (known : KnownBin cuts) : ¬BinViable M G S52 := by
  apply byPair_ok (h:=#[h966,h967,h968,h402,h969,h970,h971,h972,h973,h974,h409,h975,h976,h977,h978,h979,h980,h981,h982,h983,h984,h420,h985,h986,h987,h422,h988,h424]) known masks (dest:=D52)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D51 : Nat → RowState → Bool
  | 0,s => s==S52
  | 1,s => s==S53
  | 2,s => s==S54
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed51 (known : KnownBin cuts) : ¬BinViable M G S51 := by
  apply byPair_ok (h:=#[h946,h947,h948,h949,h950,h951,h952,h953,h954,h955,h956,h957,h958,h959,h960,h961,h962,h963,h964,h324,h965]) known masks (dest:=D51)
  · intro i s h
    unfold D51 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed52 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed53 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed54 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D50 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed50 (known : KnownBin cuts) : ¬BinViable M G S50 := by
  apply byPair_ok (h:=#[h930,h931,h864,h932,h933,h867,h934,h935,h868,h936,h711,h937,h938,h939,h940,h941,h942,h875,h943,h944,h945]) known masks (dest:=D50)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D49 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed49 (known : KnownBin cuts) : ¬BinViable M G S49 := by
  apply byPair_ok (h:=#[h833,h834,h920,h836,h921,h922,h438,h839,h840,h841,h923,h924,h925,h926,h768,h769,h927,h928,h929,h451,h771]) known masks (dest:=D49)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D48 : Nat → RowState → Bool
  | 0,s => s==S49
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed48 (known : KnownBin cuts) : ¬BinViable M G S48 := by
  apply byPair_ok (h:=#[h630,h909,h632,h910,h911,h912,h636,h637,h638,h913,h684,h914,h915,h916,h917,h644,h645,h646,h918,h324,h919]) known masks (dest:=D48)
  · intro i s h
    unfold D48 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed49 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D47 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed47 (known : KnownBin cuts) : ¬BinViable M G S47 := by
  apply byPair_ok (h:=#[h903,h904,h864,h905,h866,h867,h906,h655,h868,h869,h907,h870,h882,h908,h873]) known masks (dest:=D47)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D46 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed46 (known : KnownBin cuts) : ¬BinViable M G S46 := by
  apply byPair_ok (h:=#[h833,h891,h726,h675,h892,h893,h894,h895,h674,h896,h897,h898,h899,h900,h768,h447,h901,h680,h849,h451,h902]) known masks (dest:=D46)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D45 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed45 (known : KnownBin cuts) : ¬BinViable M G S45 := by
  apply byPair_ok (h:=#[h885,h886,h384,h479,h386,h887,h888,h889,h872,h873,h484,h391,h890,h369,h784]) known masks (dest:=D45)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D44 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed44 (known : KnownBin cuts) : ¬BinViable M G S44 := by
  apply byPair_ok (h:=#[h877,h878,h879,h880,h868,h335,h881,h882,h883,h873,h884,h875,h368,h369,h784]) known masks (dest:=D44)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D43 : Nat → RowState → Bool
  | 0,s => s==S44
  | 1,s => s==S45
  | 2,s => s==S46
  | 3,s => s==S47
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed43 (known : KnownBin cuts) : ¬BinViable M G S43 := by
  apply byPair_ok (h:=#[h862,h863,h864,h865,h866,h867,h716,h655,h868,h869,h651,h870,h871,h872,h873,h874,h664,h875,h876,h369,h784]) known masks (dest:=D43)
  · intro i s h
    unfold D43 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed44 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed45 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed46 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed47 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D42 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed42 (known : KnownBin cuts) : ¬BinViable M G S42 := by
  apply byPair_ok (h:=#[h851,h700,h818,h852,h853,h854,h855,h856,h857,h858,h859,h830,h707,h860,h861]) known masks (dest:=D42)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D41 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed41 (known : KnownBin cuts) : ¬BinViable M G S41 := by
  apply byPair_ok (h:=#[h833,h834,h835,h836,h837,h838,h438,h839,h840,h841,h842,h843,h844,h845,h846,h447,h847,h848,h849,h451,h850]) known masks (dest:=D41)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D40 : Nat → RowState → Bool
  | 0,s => s==S41
  | 1,s => s==S42
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed40 (known : KnownBin cuts) : ¬BinViable M G S40 := by
  apply byPair_ok (h:=#[h681,h817,h818,h819,h820,h821,h822,h823,h824,h825,h633,h826,h827,h828,h829,h694,h830,h696,h831,h369,h832]) known masks (dest:=D40)
  · intro i s h
    unfold D40 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed41 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed42 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D39 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed39 (known : KnownBin cuts) : ¬BinViable M G S39 := by
  apply byPair_ok (h:=#[h433,h760,h568,h116,h810,h762,h438,h572,h763,h441,h811,h812,h813,h814,h815,h447,h578,h770,h450,h451,h816]) known masks (dest:=D39)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D38 : Nat → RowState → Bool
  | 0,s => s==S39
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed38 (known : KnownBin cuts) : ¬BinViable M G S38 := by
  apply byPair_ok (h:=#[h793,h794,h795,h796,h797,h798,h799,h800,h537,h480,h476,h801,h802,h803,h804,h805,h806,h807,h808,h369,h809]) known masks (dest:=D38)
  · intro i s h
    unfold D38 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed39 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D37 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed37 (known : KnownBin cuts) : ¬BinViable M G S37 := by
  apply byPair_ok (h:=#[h376,h785,h773,h786,h787,h776,h788,h526,h777,h380,h789,h790,h791,h792,h753]) known masks (dest:=D37)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D36 : Nat → RowState → Bool
  | 0,s => s==S37
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed36 (known : KnownBin cuts) : ¬BinViable M G S36 := by
  apply byPair_ok (h:=#[h772,h488,h773,h774,h775,h776,h492,h493,h777,h380,h468,h778,h779,h780,h781,h782,h596,h783,h342,h324,h784]) known masks (dest:=D36)
  · intro i s h
    unfold D36 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed37 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D35 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed35 (known : KnownBin cuts) : ¬BinViable M G S35 := by
  apply byPair_ok (h:=#[h433,h760,h568,h116,h761,h762,h438,h572,h763,h441,h764,h765,h766,h767,h768,h769,h578,h770,h450,h451,h771]) known masks (dest:=D35)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D34 : Nat → RowState → Bool
  | 0,s => s==S35
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed34 (known : KnownBin cuts) : ¬BinViable M G S34 := by
  apply byPair_ok (h:=#[h746,h747,h748,h749,h537,h387,h750,h751,h752,h753,h754,h542,h392,h324,h367,h755,h756,h757,h758,h395,h759]) known masks (dest:=D34)
  · intro i s h
    unfold D34 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed35 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D33 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed33 (known : KnownBin cuts) : ¬BinViable M G S33 := by
  apply byPair_ok (h:=#[h734,h735,h736,h737,h738,h739,h586,h587,h588,h335,h327,h740,h741,h742,h743,h595,h596,h744,h368,h324,h745]) known masks (dest:=D33)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D32 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed32 (known : KnownBin cuts) : ¬BinViable M G S32 := by
  apply byPair_ok (h:=#[h667,h668,h726,h727,h728,h729,h457,h673,h674,h730,h675,h676,h731,h732,h462,h463,h679,h680,h733,h465,h466]) known masks (dest:=D32)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D31 : Nat → RowState → Bool
  | 0,s => s==S32
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed31 (known : KnownBin cuts) : ¬BinViable M G S31 := by
  apply byPair_ok (h:=#[h708,h709,h710,h711,h712,h713,h714,h715,h716,h717,h718,h719,h720,h721,h722,h723,h664,h724,h725,h324,h393]) known masks (dest:=D31)
  · intro i s h
    unfold D31 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed32 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D30 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed30 (known : KnownBin cuts) : ¬BinViable M G S30 := by
  apply byPair_ok (h:=#[h699,h700,h683,h701,h702,h703,h704,h690,h705,h553,h706,h695,h707,h349,h362]) known masks (dest:=D30)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D29 : Nat → RowState → Bool
  | 0,s => s==S30
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed29 (known : KnownBin cuts) : ¬BinViable M G S29 := by
  apply byPair_ok (h:=#[h681,h682,h683,h684,h685,h686,h687,h688,h638,h347,h689,h690,h691,h692,h693,h694,h695,h696,h697,h369,h698]) known masks (dest:=D29)
  · intro i s h
    unfold D29 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed30 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D28 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed28 (known : KnownBin cuts) : ¬BinViable M G S28 := by
  apply byPair_ok (h:=#[h667,h668,h669,h670,h671,h672,h604,h673,h674,h607,h675,h676,h677,h678,h462,h612,h679,h680,h580,h465,h466]) known masks (dest:=D28)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D27 : Nat → RowState → Bool
  | 0,s => s==S28
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed27 (known : KnownBin cuts) : ¬BinViable M G S27 := by
  apply byPair_ok (h:=#[h648,h649,h650,h651,h652,h653,h654,h655,h656,h657,h658,h659,h660,h661,h662,h663,h664,h665,h666,h324,h393]) known masks (dest:=D27)
  · intro i s h
    unfold D27 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed28 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D26 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed26 (known : KnownBin cuts) : ¬BinViable M G S26 := by
  apply byPair_ok (h:=#[h630,h631,h632,h633,h634,h635,h636,h637,h638,h639,h640,h641,h642,h643,h483,h644,h645,h646,h647,h324,h486]) known masks (dest:=D26)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D25 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed25 (known : KnownBin cuts) : ¬BinViable M G S25 := by
  apply byPair_ok (h:=#[h614,h615,h533,h476,h616,h617,h618,h536,h619,h620,h621,h538,h622,h623,h624,h625,h541,h626,h627,h628,h629]) known masks (dest:=D25)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D24 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed24 (known : KnownBin cuts) : ¬BinViable M G S24 := by
  apply byPair_ok (h:=#[h504,h505,h600,h601,h602,h603,h604,h605,h606,h607,h513,h608,h609,h610,h611,h612,h518,h519,h580,h465,h613]) known masks (dest:=D24)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D23 : Nat → RowState → Bool
  | 0,s => s==S24
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed23 (known : KnownBin cuts) : ¬BinViable M G S23 := by
  apply byPair_ok (h:=#[h581,h582,h583,h468,h584,h585,h586,h587,h588,h589,h590,h591,h592,h593,h594,h595,h596,h597,h598,h324,h599]) known masks (dest:=D23)
  · intro i s h
    unfold D23 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed24 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D22 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed22 (known : KnownBin cuts) : ¬BinViable M G S22 := by
  apply byPair_ok (h:=#[h453,h505,h568,h569,h570,h571,h457,h572,h573,h574,h116,h575,h576,h577,h517,h463,h578,h579,h580,h465,h521]) known masks (dest:=D22)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D21 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed21 (known : KnownBin cuts) : ¬BinViable M G S21 := by
  apply byPair_ok (h:=#[h533,h561,h562,h538,h539,h563,h541,h542,h564,h325,h357,h565,h356,h566,h567]) known masks (dest:=D21)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D20 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed20 (known : KnownBin cuts) : ¬BinViable M G S20 := by
  apply byPair_ok (h:=#[h555,h556,h557,h558,h385,h347,h559,h383,h540,h320,h560,h390,h349,h324,h325]) known masks (dest:=D20)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D19 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed19 (known : KnownBin cuts) : ¬BinViable M G S19 := by
  apply byPair_ok (h:=#[h548,h549,h550,h551,h536,h347,h552,h538,h553,h483,h554,h541,h349,h324,h486]) known masks (dest:=D19)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D18 : Nat → RowState → Bool
  | 0,s => s==S19
  | 1,s => s==S20
  | 2,s => s==S21
  | 3,s => s==S22
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed18 (known : KnownBin cuts) : ¬BinViable M G S18 := by
  apply byPair_ok (h:=#[h533,h534,h535,h536,h537,h347,h538,h539,h540,h320,h541,h542,h349,h324,h325,h543,h544,h395,h545,h546,h547]) known masks (dest:=D18)
  · intro i s h
    unfold D18 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed19 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed20 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed21 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed22 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D17 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed17 (known : KnownBin cuts) : ¬BinViable M G S17 := by
  apply byPair_ok (h:=#[h376,h522,h489,h377,h523,h524,h525,h526,h494,h527,h528,h529,h530,h531,h532]) known masks (dest:=D17)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D16 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed16 (known : KnownBin cuts) : ¬BinViable M G S16 := by
  apply byPair_ok (h:=#[h504,h505,h506,h507,h508,h509,h457,h510,h511,h512,h513,h514,h515,h516,h517,h463,h518,h519,h520,h465,h521]) known masks (dest:=D16)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D15 : Nat → RowState → Bool
  | 0,s => s==S16
  | 1,s => s==S17
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed15 (known : KnownBin cuts) : ¬BinViable M G S15 := by
  apply byPair_ok (h:=#[h487,h488,h489,h327,h490,h491,h492,h493,h494,h495,h496,h497,h498,h499,h320,h500,h501,h502,h503,h324,h325]) known masks (dest:=D15)
  · intro i s h
    unfold D15 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed16 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed17 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D14 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed14 (known : KnownBin cuts) : ¬BinViable M G S14 := by
  apply byPair_ok (h:=#[h475,h476,h477,h478,h383,h331,h479,h385,h334,h480,h481,h383,h331,h482,h483,h484,h390,h341,h485,h369,h486]) known masks (dest:=D14)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D13 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed13 (known : KnownBin cuts) : ¬BinViable M G S13 := by
  apply byPair_ok (h:=#[h467,h468,h469,h470,h330,h384,h471,h333,h386,h335,h472,h330,h384,h473,h389,h474,h340,h391,h342,h324,h393]) known masks (dest:=D13)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D12 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed12 (known : KnownBin cuts) : ¬BinViable M G S12 := by
  apply byPair_ok (h:=#[h453,h454,h455,h456,h443,h444,h457,h439,h440,h458,h116,h459,h460,h461,h462,h463,h448,h449,h464,h465,h466]) known masks (dest:=D12)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D11 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed11 (known : KnownBin cuts) : ¬BinViable M G S11 := by
  apply byPair_ok (h:=#[h433,h434,h435,h116,h436,h437,h438,h439,h440,h441,h442,h443,h444,h445,h446,h447,h448,h449,h450,h451,h452]) known masks (dest:=D11)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D10 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed10 (known : KnownBin cuts) : ¬BinViable M G S10 := by
  apply byPair_ok (h:=#[h425,h403,h404,h406,h407,h408,h403,h404,h426,h411,h413,h414,h415,h416,h417,h427,h428,h429,h430,h431,h432]) known masks (dest:=D10)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D9 : Nat → RowState → Bool
  | 0,s => s==S10
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed9 (known : KnownBin cuts) : ¬BinViable M G S9 := by
  apply byPair_ok (h:=#[h309,h400,h401,h402,h403,h404,h405,h406,h407,h408,h409,h403,h404,h410,h411,h412,h413,h414,h415,h416,h417,h418,h419,h420,h421,h422,h423,h424]) known masks (dest:=D9)
  · intro i s h
    unfold D9 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed10 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D8 : Nat → RowState → Bool
  | 0,s => s==S9
  | 1,s => s==S11
  | 2,s => s==S12
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed8 (known : KnownBin cuts) : ¬BinViable M G S8 := by
  apply byPair_ok (h:=#[h382,h383,h384,h385,h386,h387,h383,h384,h388,h389,h390,h391,h392,h324,h393,h394,h395,h396,h397,h398,h399]) known masks (dest:=D8)
  · intro i s h
    unfold D8 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed9 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed11 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed12 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D7 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed7 (known : KnownBin cuts) : ¬BinViable M G S7 := by
  apply byPair_ok (h:=#[h376,h377,h346,h378,h330,h331,h379,h333,h334,h380,h381,h330,h331,h337,h338]) known masks (dest:=D7)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D6 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed6 (known : KnownBin cuts) : ¬BinViable M G S6 := by
  apply byPair_ok (h:=#[h370,h371,h372,h373,h330,h331,h374,h333,h334,h335,h375,h340,h341,h368,h369]) known masks (dest:=D6)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D5 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed5 (known : KnownBin cuts) : ¬BinViable M G S5 := by
  apply byPair_ok (h:=#[h363,h364,h358,h365,h330,h331,h366,h333,h334,h335,h367,h340,h341,h368,h369]) known masks (dest:=D5)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D4 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed4 (known : KnownBin cuts) : ¬BinViable M G S4 := by
  apply byPair_ok (h:=#[h356,h357,h358,h359,h330,h331,h360,h330,h331,h337,h361,h340,h341,h342,h362]) known masks (dest:=D4)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D3 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed3 (known : KnownBin cuts) : ¬BinViable M G S3 := by
  apply byPair_ok (h:=#[h350,h351,h352,h353,h333,h334,h354,h330,h331,h338,h355,h340,h341,h324,h343]) known masks (dest:=D3)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D2 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed2 (known : KnownBin cuts) : ¬BinViable M G S2 := by
  apply byPair_ok (h:=#[h344,h345,h346,h347,h333,h334,h348,h330,h331,h338,h349,h340,h341,h324,h343]) known masks (dest:=D2)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D1 : Nat → RowState → Bool
  | 0,s => s==S2
  | 1,s => s==S3
  | 2,s => s==S4
  | 3,s => s==S5
  | 4,s => s==S6
  | 5,s => s==S7
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed1 (known : KnownBin cuts) : ¬BinViable M G S1 := by
  apply byPair_ok (h:=#[h326,h327,h328,h329,h330,h331,h332,h333,h334,h335,h336,h330,h331,h337,h338,h339,h340,h341,h342,h324,h343]) known masks (dest:=D1)
  · intro i s h
    unfold D1 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed2 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed3 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed4 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed5 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed6 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed7 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D0 : Nat → RowState → Bool
  | 0,s => s==S1
  | 1,s => s==S8
  | 2,s => s==S13
  | 3,s => s==S14
  | 4,s => s==S15
  | 5,s => s==S18
  | 6,s => s==S23
  | 7,s => s==S25
  | 8,s => s==S26
  | 9,s => s==S27
  | 10,s => s==S29
  | 11,s => s==S31
  | 12,s => s==S33
  | 13,s => s==S34
  | 14,s => s==S36
  | 15,s => s==S38
  | 16,s => s==S40
  | 17,s => s==S43
  | 18,s => s==S48
  | 19,s => s==S50
  | 20,s => s==S51
  | 21,s => s==S56
  | 22,s => s==S59
  | 23,s => s==S61
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h311,h312,h313,h314,h315,h316,h317,h318,h319,h320,h321,h322,h323,h324,h325]) known masks (dest:=D0)
  · intro i s h
    unfold D0 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed1 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed8 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed13 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed14 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed15 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed18 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed23 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed25 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed26 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed27 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed29 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed31 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed33 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed34 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed36 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed38 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed40 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed43 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed48 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed50 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed51 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed56 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed59 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed61 known
    · contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 10 := by
  apply root_lower (wits:=W) (fuel:=9)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge123236.LowerBounds.Treeg52

namespace Edge123236.LowerBounds.Combined
open Edge123236.Checker
open Engine
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound0 : BinLower 15 [10,12] 8 1 := by
  apply essentialLowerBin (witnesses:=[(10,3,2),(12,3,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound1 : BinLower 15 [10,12] 14 1 := by
  apply essentialLowerBin (witnesses:=[(10,1,0),(12,2,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound2 : BinLower 255 [170,204,240] 232 4 := by
  apply Edge123236.LowerBounds.Treeg7.lower
  have b0 : BinLower 85 [68,80] 64 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([(1,0)],[(64,3),(16,2),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  have b1 : BinLower 170 [136,160] 168 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([],[(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound1)
    decide +kernel
  have b2 : BinLower 51 [34,48] 32 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([(3,0)],[(48,2)])]) (origin:=restrictionBound0)
    decide +kernel
  have b3 : BinLower 204 [136,192] 200 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([],[(192,4),(12,2)])]) (origin:=restrictionBound1)
    decide +kernel
  have b4 : BinLower 15 [10,12] 8 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([(15,0)],[])]) (origin:=restrictionBound0)
    decide +kernel
  have b5 : BinLower 240 [160,192] 224 1 := by
    apply dagShiftLowerBin (width:=8) (move:=[([],[(240,4)])]) (origin:=restrictionBound1)
    decide +kernel
  intro b hb
  simp only [Edge123236.LowerBounds.Treeg7.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound3 : BinLower 65535 [43690,52428,61680,65280] 65248 5 := by
  have b0 : BinLower 21845 [17476,20560,21760] 21568 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,5,4),(52428,6,4),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(21845,[17476,20560,21760],4,21568)) b0 (by decide) v
    have yes : dagBoundClosesBin 65248 (4,[21845,13107,3855,255],[]) (21845,[17476,20560,21760],4,21568)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound4 : BinLower 65535 [43690,52428,61680,65280] 43136 5 := by
  have b0 : BinLower 43690 [34952,41120,43520] 43136 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,7,6),(52428,7,5),(61680,7,3),(65280,11,3)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(43690,[34952,41120,43520],4,43136)) b0 (by decide) v
    have yes : dagBoundClosesBin 43136 (4,[21845,13107,3855,255],[]) (43690,[34952,41120,43520],4,43136)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound5 : BinLower 65535 [43690,52428,61680,65280] 59584 5 := by
  have b0 : BinLower 43690 [34952,41120,43520] 43136 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,11,10),(52428,6,4),(61680,6,2),(65280,11,3)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(43690,[34952,41120,43520],4,43136)) b0 (by decide) v
    have yes : dagBoundClosesBin 59584 (4,[21845,13107,3855,255],[]) (43690,[34952,41120,43520],4,43136)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound6 : BinLower 65535 [43690,52428,61680,65280] 59392 5 := by
  have b0 : BinLower 65280 [43520,52224,61440] 59392 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(65280,8)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,11,10),(52428,11,9),(61680,13,9),(65280,11,3)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(65280,[43520,52224,61440],4,59392)) b0 (by decide) v
    have yes : dagBoundClosesBin 59392 (4,[21845,13107,3855,255],[]) (65280,[43520,52224,61440],4,59392)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound7 : BinLower 65535 [43690,52428,61680,65280] 61160 5 := by
  have b0 : BinLower 3855 [2570,3084,3840] 3592 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(15,0)],[(3840,4)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,3,2),(52428,3,1),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(3855,[2570,3084,3840],4,3592)) b0 (by decide) v
    have yes : dagBoundClosesBin 61160 (4,[21845,13107,3855,255],[]) (3855,[2570,3084,3840],4,3592)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound8 : BinLower 65535 [43690,52428,61680,65280] 43168 3 := by
  apply essentialLowerBin (witnesses:=[(43690,5,4),(52428,11,9),(61680,5,1),(65280,11,3)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound9 : BinLower 65535 [43690,52428,61680,65280] 65264 3 := by
  apply essentialLowerBin (witnesses:=[(43690,9,8),(52428,10,8),(61680,4,0),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound10 : BinLower 65535 [43690,52428,61680,65280] 61152 3 := by
  apply essentialLowerBin (witnesses:=[(43690,5,4),(52428,6,4),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound11 : BinLower 65535 [43690,52428,61680,65280] 61164 3 := by
  apply essentialLowerBin (witnesses:=[(43690,5,4),(52428,2,0),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound12 : BinLower 65535 [43690,52428,61680,65280] 60416 3 := by
  apply essentialLowerBin (witnesses:=[(43690,13,12),(52428,10,8),(61680,13,9),(65280,10,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound13 : BinLower 255 [170,204,240] 236 2 := by
  apply essentialLowerBin (witnesses:=[(170,5,4),(204,2,0),(240,5,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound14 : BinLower 255 [170,204,240] 168 2 := by
  apply essentialLowerBin (witnesses:=[(170,3,2),(204,3,1),(240,5,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound15 : BinLower 255 [170,204,240] 224 2 := by
  apply essentialLowerBin (witnesses:=[(170,5,4),(204,6,4),(240,5,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound16 : BinLower 255 [170,204,240] 254 2 := by
  apply essentialLowerBin (witnesses:=[(170,1,0),(204,2,0),(240,4,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound17 : BinLower 255 [170,204,240] 128 2 := by
  apply essentialLowerBin (witnesses:=[(170,7,6),(204,7,5),(240,7,3)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound18 : BinLower v0 [v2,v3,v4,v5,v6] v1 8 := by
  apply Edge123236.LowerBounds.Treeg48.lower
  have b0 : BinLower v2 [v7,v8,v9,v10] v11 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v301,16),(v302,15),(v303,14),(v76,13),(v304,12),(v86,11),(524288,10),(131072,9),(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound3)
    decide +kernel
  have b1 : BinLower v12 [v13,v14,v15,v16] v17 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v305,14),(v306,12),(v307,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound4)
    decide +kernel
  have b2 : BinLower v18 [v19,v20,v21,v22] v23 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v42,12),(983040,8),(3840,4)])]) (origin:=restrictionBound5)
    decide +kernel
  have b3 : BinLower v24 [v25,v26,v27,v28] v29 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(255,0)],[(v28,8)])]) (origin:=restrictionBound6)
    decide +kernel
  have b4 : BinLower v6 [v10,v30,v31,v32] v33 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v6,16)])]) (origin:=restrictionBound7)
    decide +kernel
  have b5 : BinLower v13 [v34,v35,v36] v17 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v302,22),(v76,19),(v86,16),(131072,13),(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound2)
    decide +kernel
  have b6 : BinLower v19 [v37,v38,v39] v40 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v303,20),(v76,19),(524288,14),(131072,13),(2048,8),(512,7),(8,2),(2,1)])]) (origin:=restrictionBound2)
    decide +kernel
  have b7 : BinLower v22 [v39,v41,v42] v43 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v42,20),(983040,16)])]) (origin:=restrictionBound2)
    decide +kernel
  have b8 : BinLower v28 [v44,v45,v46] v29 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v28,16)])]) (origin:=restrictionBound2)
    decide +kernel
  have b9 : BinLower v47 [v48,v49,v50,v51] v52 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v308,15),(v309,14),(v113,13),(v310,12),(v311,11),(v312,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound8)
    decide +kernel
  have b10 : BinLower v3 [v7,v53,v54,v30] v55 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v313,16),(v314,14),(v315,12),(786432,10),(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound9)
    decide +kernel
  have b11 : BinLower v4 [v8,v53,v56,v31] v57 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v316,16),(v46,12),(61440,8),(240,4)])]) (origin:=restrictionBound10)
    decide +kernel
  have b12 : BinLower v5 [v9,v54,v56,v32] v58 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v32,16),(65280,8)])]) (origin:=restrictionBound11)
    decide +kernel
  have b13 : BinLower 65535 [43690,52428,61680,65280] 60416 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(65535,0)],[])]) (origin:=restrictionBound12)
    decide +kernel
  have b14 : BinLower v48 [v59,v60,v61] v52 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v308,23),(v113,20),(v311,17),(262144,14),(16384,11),(1024,8),(64,5),(4,2)])]) (origin:=restrictionBound13)
    decide +kernel
  have b15 : BinLower v49 [v59,v62,v63] v64 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v308,23),(v309,22),(v311,17),(v312,16),(16384,11),(4096,10),(64,5),(16,4)])]) (origin:=restrictionBound14)
    decide +kernel
  have b17 : BinLower v25 [v65,v66,v44] v67 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v304,16),(v86,15),(524288,14),(131072,13),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound15)
    decide +kernel
  have b21 : BinLower v10 [v68,v69,v70] v71 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v301,24),(v302,23),(v303,22),(v76,21),(v304,20),(v86,19),(524288,18),(131072,17)])]) (origin:=restrictionBound16)
    decide +kernel
  have b22 : BinLower v72 [v73,v74,v75] v76 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v306,18),(196608,12),(768,6)])]) (origin:=restrictionBound17)
    decide +kernel
  have b23 : BinLower v14 [v34,v77,v78] v79 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v305,22),(v307,16),(12288,10),(48,4)])]) (origin:=restrictionBound14)
    decide +kernel
  have b24 : BinLower v20 [v37,v80,v41] v81 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v314,20),(786432,14),(3072,8),(12,2)])]) (origin:=restrictionBound13)
    decide +kernel
  have b25 : BinLower v82 [v83,v84,v85] v86 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v307,14),(196608,12),(48,2)])]) (origin:=restrictionBound17)
    decide +kernel
  have b26 : BinLower v15 [v35,v77,v87] v88 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v305,22),(v306,20),(12288,10),(768,8)])]) (origin:=restrictionBound14)
    decide +kernel
  have b27 : BinLower v26 [v65,v89,v45] v90 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v315,16),(786432,14),(192,4),(12,2)])]) (origin:=restrictionBound15)
    decide +kernel
  have b29 : BinLower v16 [v36,v78,v87] v91 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v305,22),(v306,20),(v307,18),(196608,16)])]) (origin:=restrictionBound14)
    decide +kernel
  have b31 : BinLower 983055 [655370,786444,983040] 524288 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(983040,12)])]) (origin:=restrictionBound17)
    decide +kernel
  have b32 : BinLower v21 [v38,v80,v42] v92 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v42,20),(3840,8)])]) (origin:=restrictionBound13)
    decide +kernel
  have b33 : BinLower v27 [v66,v89,v46] v93 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v46,16),(240,4)])]) (origin:=restrictionBound15)
    decide +kernel
  have b35 : BinLower 65280 [43520,52224,61440] 60416 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(65280,8)])]) (origin:=restrictionBound13)
    decide +kernel
  intro b hb
  simp only [Edge123236.LowerBounds.Treeg48.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b17
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b29
  · exact b31
  · exact b32
  · exact b33
  · exact b35
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound19 : BinLower 65535 [43690,52428,61680,65280] 64744 5 := by
  have b0 : BinLower 21845 [17476,20560,21760] 21568 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,3,2),(52428,3,1),(61680,5,1),(65280,10,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(21845,[17476,20560,21760],4,21568)) b0 (by decide) v
    have yes : dagBoundClosesBin 64744 (4,[21845,13107,3855,255],[]) (21845,[17476,20560,21760],4,21568)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound20 : BinLower 65535 [43690,52428,61680,65280] 57472 5 := by
  have b0 : BinLower 61680 [41120,49344,61440] 57472 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(61440,8),(240,4)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,7,6),(52428,7,5),(61680,7,3),(65280,13,5)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(61680,[41120,49344,61440],4,57472)) b0 (by decide) v
    have yes : dagBoundClosesBin 57472 (4,[21845,13107,3855,255],[]) (61680,[41120,49344,61440],4,57472)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound21 : BinLower 65535 [43690,52428,61680,65280] 59552 5 := by
  have b0 : BinLower 52428 [34952,49344,52224] 51328 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,5,4),(52428,11,9),(61680,5,1),(65280,11,3)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(52428,[34952,49344,52224],4,51328)) b0 (by decide) v
    have yes : dagBoundClosesBin 59552 (4,[21845,13107,3855,255],[]) (52428,[34952,49344,52224],4,51328)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound22 : BinLower 65535 [43690,52428,61680,65280] 64748 3 := by
  apply essentialLowerBin (witnesses:=[(43690,5,4),(52428,2,0),(61680,5,1),(65280,12,4)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound23 : BinLower 65535 [43690,52428,61680,65280] 43144 3 := by
  apply essentialLowerBin (witnesses:=[(43690,3,2),(52428,3,1),(61680,13,9),(65280,13,5)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound24 : BinLower 65535 [43690,52428,61680,65280] 61162 3 := by
  apply essentialLowerBin (witnesses:=[(43690,1,0),(52428,6,4),(61680,6,2),(65280,10,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound25 : BinLower 65535 [43690,52428,61680,65280] 57504 3 := by
  apply essentialLowerBin (witnesses:=[(43690,5,4),(52428,14,12),(61680,5,1),(65280,14,6)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound26 : BinLower 255 [170,204,240] 234 2 := by
  apply essentialLowerBin (witnesses:=[(170,1,0),(204,6,4),(240,6,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound27 : BinLower 255 [170,204,240] 200 2 := by
  apply essentialLowerBin (witnesses:=[(170,3,2),(204,3,1),(240,6,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound28 : BinLower v0 [v2,v3,v4,v5,v6] v99 8 := by
  apply Edge123236.LowerBounds.Treeg46.lower
  have b0 : BinLower v47 [v48,v49,v50,v51] v100 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v308,15),(v309,14),(v113,13),(v310,12),(v311,11),(v312,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound4)
    decide +kernel
  have b1 : BinLower v3 [v7,v53,v54,v30] v101 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v313,16),(v314,14),(v315,12),(786432,10),(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound19)
    decide +kernel
  have b2 : BinLower v18 [v19,v20,v21,v22] v102 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v42,12),(983040,8),(3840,4)])]) (origin:=restrictionBound20)
    decide +kernel
  have b3 : BinLower v5 [v9,v54,v56,v32] v103 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v32,16),(65280,8)])]) (origin:=restrictionBound7)
    decide +kernel
  have b4 : BinLower 65535 [43690,52428,61680,65280] 59552 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(65535,0)],[])]) (origin:=restrictionBound21)
    decide +kernel
  have b5 : BinLower v48 [v59,v60,v61] v100 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v308,23),(v113,20),(v311,17),(262144,14),(16384,11),(1024,8),(64,5),(4,2)])]) (origin:=restrictionBound2)
    decide +kernel
  have b6 : BinLower 52428 [34952,49344,52224] 51328 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound2)
    decide +kernel
  have b7 : BinLower v21 [v38,v80,v42] v102 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v42,20),(3840,8)])]) (origin:=restrictionBound2)
    decide +kernel
  have b8 : BinLower 65280 [43520,52224,61440] 59392 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(65280,8)])]) (origin:=restrictionBound2)
    decide +kernel
  have b9 : BinLower v2 [v7,v8,v9,v10] v104 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v301,16),(v302,15),(v303,14),(v76,13),(v304,12),(v86,11),(524288,10),(131072,9),(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound22)
    decide +kernel
  have b10 : BinLower v12 [v13,v14,v15,v16] v105 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v305,14),(v306,12),(v307,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound23)
    decide +kernel
  have b11 : BinLower v4 [v8,v53,v56,v31] v106 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v316,16),(v46,12),(61440,8),(240,4)])]) (origin:=restrictionBound24)
    decide +kernel
  have b12 : BinLower v24 [v25,v26,v27,v28] v107 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(255,0)],[(v28,8)])]) (origin:=restrictionBound25)
    decide +kernel
  have b13 : BinLower v6 [v10,v30,v31,v32] v108 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v6,16)])]) (origin:=restrictionBound10)
    decide +kernel
  have b14 : BinLower v13 [v34,v35,v36] v105 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v302,22),(v76,19),(v86,16),(131072,13),(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound26)
    decide +kernel
  have b15 : BinLower v109 [v110,v111,v112] v113 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v113,19),(v310,18),(262144,13),(65536,12),(1024,7),(256,6),(4,1)])]) (origin:=restrictionBound17)
    decide +kernel
  have b16 : BinLower v49 [v59,v62,v63] v64 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v308,23),(v309,22),(v311,17),(v312,16),(16384,11),(4096,10),(64,5),(16,4)])]) (origin:=restrictionBound14)
    decide +kernel
  have b17 : BinLower v19 [v37,v38,v39] v114 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v303,20),(v76,19),(524288,14),(131072,13),(2048,8),(512,7),(8,2),(2,1)])]) (origin:=restrictionBound27)
    decide +kernel
  have b19 : BinLower v50 [v60,v62,v115] v116 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v308,23),(v309,22),(v113,21),(v310,20),(16384,11),(4096,10),(1024,9),(256,8)])]) (origin:=restrictionBound14)
    decide +kernel
  have b21 : BinLower 21845 [17476,20560,21760] 16384 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound17)
    decide +kernel
  have b22 : BinLower v51 [v61,v63,v115] v117 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v308,23),(v309,22),(v113,21),(v310,20),(v311,19),(v312,18),(262144,17),(65536,16)])]) (origin:=restrictionBound14)
    decide +kernel
  have b23 : BinLower 43690 [34952,41120,43520] 43168 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound13)
    decide +kernel
  have b25 : BinLower v20 [v37,v80,v41] v118 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v314,20),(786432,14),(3072,8),(12,2)])]) (origin:=restrictionBound27)
    decide +kernel
  have b29 : BinLower v54 [v119,v120,v121] v122 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v313,24),(v314,22),(49152,12),(3072,10)])]) (origin:=restrictionBound16)
    decide +kernel
  have b30 : BinLower v16 [v36,v78,v87] v91 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v305,22),(v306,20),(v307,18),(196608,16)])]) (origin:=restrictionBound14)
    decide +kernel
  have b31 : BinLower v27 [v66,v89,v46] v107 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v46,16),(240,4)])]) (origin:=restrictionBound26)
    decide +kernel
  have b32 : BinLower 3855 [2570,3084,3840] 2048 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(3840,4)])]) (origin:=restrictionBound17)
    decide +kernel
  have b33 : BinLower v22 [v39,v41,v42] v123 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v42,20),(983040,16)])]) (origin:=restrictionBound15)
    decide +kernel
  have b34 : BinLower 61680 [41120,49344,61440] 57504 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(61440,8),(240,4)])]) (origin:=restrictionBound26)
    decide +kernel
  intro b hb
  simp only [Edge123236.LowerBounds.Treeg46.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b19
  · exact b21
  · exact b22
  · exact b23
  · exact b25
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound29 : BinLower 65535 [43690,52428,61680,65280] 59616 5 := by
  have b0 : BinLower 65280 [43520,52224,61440] 59392 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(65280,8)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,5,4),(52428,6,4),(61680,5,1),(65280,11,3)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(65280,[43520,52224,61440],4,59392)) b0 (by decide) v
    have yes : dagBoundClosesBin 59616 (4,[21845,13107,3855,255],[]) (65280,[43520,52224,61440],4,59392)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound30 : BinLower v0 [v2,v3,v4,v5,v6] v317 6 := by
  have b0 : BinLower v2 [v7,v8,v9,v10] v317 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v301,16),(v302,15),(v303,14),(v76,13),(v304,12),(v86,11),(524288,10),(131072,9),(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound29)
    decide +kernel
  apply root_lower (wits:=[(v2,11,10),(v3,11,9),(v4,13,9),(v5,11,3),(v6,23,7)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v2,[v7,v8,v9,v10],5,v317)) b0 (by decide) v
    have yes : dagBoundClosesBin v317 (5,[v47,v12,v18,v24,65535],[]) (v2,[v7,v8,v9,v10],5,v317)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound31 : BinLower 65535 [43690,52428,61680,65280] 60064 5 := by
  have b0 : BinLower 52428 [34952,49344,52224] 51328 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,5,4),(52428,14,12),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(52428,[34952,49344,52224],4,51328)) b0 (by decide) v
    have yes : dagBoundClosesBin 60064 (4,[21845,13107,3855,255],[]) (52428,[34952,49344,52224],4,51328)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound32 : BinLower v0 [v2,v3,v4,v5,v6] v318 6 := by
  have b0 : BinLower v47 [v48,v49,v50,v51] v319 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v308,15),(v309,14),(v113,13),(v310,12),(v311,11),(v312,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound31)
    decide +kernel
  apply root_lower (wits:=[(v2,13,12),(v3,10,8),(v4,13,9),(v5,10,2),(v6,18,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v47,[v48,v49,v50,v51],5,v319)) b0 (by decide) v
    have yes : dagBoundClosesBin v318 (5,[v47,v12,v18,v24,65535],[]) (v47,[v48,v49,v50,v51],5,v319)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound33 : BinLower v0 [v2,v3,v4,v5,v6] v320 6 := by
  have b0 : BinLower v2 [v7,v8,v9,v10] v320 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v301,16),(v302,15),(v303,14),(v76,13),(v304,12),(v86,11),(524288,10),(131072,9),(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound31)
    decide +kernel
  apply root_lower (wits:=[(v2,11,10),(v3,11,9),(v4,29,25),(v5,11,3),(v6,19,3)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v2,[v7,v8,v9,v10],5,v320)) b0 (by decide) v
    have yes : dagBoundClosesBin v320 (5,[v47,v12,v18,v24,65535],[]) (v2,[v7,v8,v9,v10],5,v320)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound34 : BinLower v0 [v2,v3,v4,v5,v6] v321 6 := by
  have b0 : BinLower v47 [v48,v49,v50,v51] v322 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v308,15),(v309,14),(v113,13),(v310,12),(v311,11),(v312,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound29)
    decide +kernel
  apply root_lower (wits:=[(v2,19,18),(v3,10,8),(v4,12,8),(v5,10,2),(v6,19,3)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v47,[v48,v49,v50,v51],5,v322)) b0 (by decide) v
    have yes : dagBoundClosesBin v321 (5,[v47,v12,v18,v24,65535],[]) (v47,[v48,v49,v50,v51],5,v322)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound35 : BinLower 65535 [43690,52428,61680,65280] 51328 5 := by
  have b0 : BinLower 52428 [34952,49344,52224] 51328 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,7,6),(52428,7,5),(61680,7,3),(65280,11,3)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(52428,[34952,49344,52224],4,51328)) b0 (by decide) v
    have yes : dagBoundClosesBin 51328 (4,[21845,13107,3855,255],[]) (52428,[34952,49344,52224],4,51328)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound36 : BinLower v0 [v2,v3,v4,v5,v6] v323 6 := by
  have b0 : BinLower v2 [v7,v8,v9,v10] v324 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v301,16),(v302,15),(v303,14),(v76,13),(v304,12),(v86,11),(524288,10),(131072,9),(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound35)
    decide +kernel
  apply root_lower (wits:=[(v2,23,22),(v3,14,12),(v4,14,10),(v5,14,6),(v6,23,7)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v2,[v7,v8,v9,v10],5,v324)) b0 (by decide) v
    have yes : dagBoundClosesBin v323 (5,[v47,v12,v18,v24,65535],[]) (v2,[v7,v8,v9,v10],5,v324)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound37 : BinLower v0 [v2,v3,v4,v5,v6] v325 6 := by
  have b0 : BinLower v3 [v7,v53,v54,v30] v326 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v313,16),(v314,14),(v315,12),(786432,10),(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound6)
    decide +kernel
  apply root_lower (wits:=[(v2,21,20),(v3,27,25),(v4,21,17),(v5,27,19),(v6,21,5)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v3,[v7,v53,v54,v30],5,v326)) b0 (by decide) v
    have yes : dagBoundClosesBin v325 (5,[v47,v12,v18,v24,65535],[]) (v3,[v7,v53,v54,v30],5,v326)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound38 : BinLower 65535 [43690,52428,61680,65280] 60128 4 := by
  apply Edge123236.LowerBounds.Treeg29.lower
  have b0 : BinLower 13107 [8738,12336,13056] 8736 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound14)
    decide +kernel
  have b1 : BinLower 52428 [34952,49344,52224] 51392 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound13)
    decide +kernel
  have b2 : BinLower 255 [170,204,240] 224 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(255,0)],[])]) (origin:=restrictionBound15)
    decide +kernel
  have b3 : BinLower 65280 [43520,52224,61440] 59904 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(65280,8)])]) (origin:=restrictionBound26)
    decide +kernel
  have b8 : BinLower 8738 [8224,8704] 8736 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound1)
    decide +kernel
  have b10 : BinLower 85 [68,80] 64 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(64,3),(16,2),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  intro b hb
  simp only [Edge123236.LowerBounds.Treeg29.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b8
  · exact b10
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound39 : BinLower v0 [v2,v3,v4,v5,v6] v327 5 := by
  have b0 : BinLower v18 [v19,v20,v21,v22] v328 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v42,12),(983040,8),(3840,4)])]) (origin:=restrictionBound38)
    decide +kernel
  apply root_lower (wits:=[(v2,9,8),(v3,10,8),(v4,22,18),(v5,9,1),(v6,17,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v18,[v19,v20,v21,v22],4,v328)) b0 (by decide) v
    have yes : dagBoundClosesBin v327 (4,[v47,v12,v18,v24,65535],[]) (v18,[v19,v20,v21,v22],4,v328)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound40 : BinLower v0 [v2,v3,v4,v5,v6] v329 5 := by
  have b0 : BinLower v4 [v8,v53,v56,v31] v329 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v316,16),(v46,12),(61440,8),(240,4)])]) (origin:=restrictionBound38)
    decide +kernel
  apply root_lower (wits:=[(v2,13,12),(v3,14,12),(v4,13,9),(v5,13,5),(v6,21,5)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v4,[v8,v53,v56,v31],4,v329)) b0 (by decide) v
    have yes : dagBoundClosesBin v329 (4,[v47,v12,v18,v24,65535],[]) (v4,[v8,v53,v56,v31],4,v329)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound41 : BinLower 65535 [43690,52428,61680,65280] 60640 4 := by
  apply Edge123236.LowerBounds.Treeg31.lower
  have b0 : BinLower 21845 [17476,20560,21760] 17472 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound14)
    decide +kernel
  have b1 : BinLower 43690 [34952,41120,43520] 43168 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound13)
    decide +kernel
  have b2 : BinLower 255 [170,204,240] 224 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(255,0)],[])]) (origin:=restrictionBound15)
    decide +kernel
  have b3 : BinLower 65280 [43520,52224,61440] 60416 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(65280,8)])]) (origin:=restrictionBound13)
    decide +kernel
  have b8 : BinLower 17476 [16448,17408] 17472 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(16384,11),(1024,8),(64,5),(4,2)])]) (origin:=restrictionBound1)
    decide +kernel
  have b10 : BinLower 1285 [1028,1280] 1024 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(1024,7),(256,6),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  have b14 : BinLower 51 [34,48] 32 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(48,2)])]) (origin:=restrictionBound0)
    decide +kernel
  intro b hb
  simp only [Edge123236.LowerBounds.Treeg31.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b8
  · exact b10
  · exact b14
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound42 : BinLower v0 [v2,v3,v4,v5,v6] v330 5 := by
  have b0 : BinLower 65535 [43690,52428,61680,65280] 60640 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(65535,0)],[])]) (origin:=restrictionBound41)
    decide +kernel
  apply root_lower (wits:=[(v2,5,4),(v3,6,4),(v4,5,1),(v5,10,2),(v6,25,9)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(65535,[43690,52428,61680,65280],4,60640)) b0 (by decide) v
    have yes : dagBoundClosesBin v330 (4,[v47,v12,v18,v24,65535],[]) (65535,[43690,52428,61680,65280],4,60640)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound43 : BinLower v0 [v2,v3,v4,v5,v6] v193 5 := by
  have b0 : BinLower v6 [v10,v30,v31,v32] v193 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v6,16)])]) (origin:=restrictionBound41)
    decide +kernel
  apply root_lower (wits:=[(v2,21,20),(v3,22,20),(v4,21,17),(v5,26,18),(v6,21,5)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v6,[v10,v30,v31,v32],4,v193)) b0 (by decide) v
    have yes : dagBoundClosesBin v193 (4,[v47,v12,v18,v24,65535],[]) (v6,[v10,v30,v31,v32],4,v193)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound44 : BinLower 65535 [43690,52428,61680,65280] 32768 3 := by
  apply essentialLowerBin (witnesses:=[(43690,15,14),(52428,15,13),(61680,15,11),(65280,15,7)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound45 : BinLower v129 [v131,v132,v133,v134,v135,v136] v130 10 := by
  apply Edge123236.LowerBounds.Treeg52.lower
  have b0 : BinLower v134 [v137,v138,v139,v140,v141] v142 8 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v331,32),(v230,24),(v32,16),(65280,8)])]) (origin:=restrictionBound18)
    decide +kernel
  have b1 : BinLower v136 [v143,v144,v145,v141,v146] v147 8 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v136,32)])]) (origin:=restrictionBound28)
    decide +kernel
  have b2 : BinLower v148 [v149,v150,v151,v152,v153] v154 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(1,0)],[(v332,31),(v333,30),(v334,29),(v335,28),(v336,27),(v337,26),(v338,25),(v339,24),(v340,23),(v341,22),(v342,21),(v343,20),(v344,19),(v345,18),(v346,17),(v347,16),(v308,15),(v309,14),(v113,13),(v310,12),(v311,11),(v312,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound30)
    decide +kernel
  have b3 : BinLower v131 [v155,v156,v137,v157,v143] v158 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v348,32),(v349,31),(v350,30),(v351,29),(v352,28),(v353,27),(v354,26),(v355,25),(v356,24),(v357,23),(v256,22),(v358,21),(v359,20),(v360,19),(v361,18),(v362,17),(v301,16),(v302,15),(v303,14),(v76,13),(v304,12),(v86,11),(524288,10),(131072,9),(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound32)
    decide +kernel
  have b4 : BinLower v159 [v160,v161,v162,v163,v164] v165 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(3,0)],[(v363,30),(v364,28),(v365,26),(v366,24),(v367,22),(v368,20),(v369,18),(v370,16),(v305,14),(v306,12),(v307,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound33)
    decide +kernel
  have b5 : BinLower v132 [v155,v166,v138,v167,v144] v168 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v371,32),(v372,30),(v373,28),(v374,26),(v375,24),(v376,22),(v377,20),(v378,18),(v313,16),(v314,14),(v315,12),(786432,10),(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound34)
    decide +kernel
  have b6 : BinLower v169 [v170,v171,v172,v173,v174] v175 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(15,0)],[(v379,28),(v380,24),(v381,20),(v382,16),(v42,12),(983040,8),(3840,4)])]) (origin:=restrictionBound36)
    decide +kernel
  have b7 : BinLower v176 [v177,v178,v179,v180,v181] v182 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(65535,0)],[(v181,16)])]) (origin:=restrictionBound37)
    decide +kernel
  have b8 : BinLower v133 [v156,v166,v139,v183,v145] v184 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v383,32),(v384,28),(v385,24),(v386,20),(v316,16),(v46,12),(61440,8),(240,4)])]) (origin:=restrictionBound39)
    decide +kernel
  have b9 : BinLower v185 [v186,v187,v188,v189,v190] v191 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(255,0)],[(v387,24),(v388,16),(v28,8)])]) (origin:=restrictionBound40)
    decide +kernel
  have b10 : BinLower v135 [v157,v167,v183,v140,v146] v192 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v146,32),(v6,16)])]) (origin:=restrictionBound42)
    decide +kernel
  have b11 : BinLower v0 [v2,v3,v4,v5,v6] v193 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(v0,0)],[])]) (origin:=restrictionBound43)
    decide +kernel
  have b12 : BinLower v149 [v194,v195,v196,v197] v154 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v332,47),(v334,44),(v336,41),(v338,38),(v340,35),(v342,32),(v344,29),(v346,26),(v308,23),(v113,20),(v311,17),(262144,14),(16384,11),(1024,8),(64,5),(4,2)])]) (origin:=restrictionBound29)
    decide +kernel
  have b13 : BinLower v160 [v198,v199,v200,v201] v165 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v349,46),(v351,43),(v353,40),(v355,37),(v357,34),(v358,31),(v360,28),(v362,25),(v302,22),(v76,19),(v86,16),(131072,13),(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound31)
    decide +kernel
  have b14 : BinLower v170 [v202,v203,v204,v205] v206 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v350,44),(v351,43),(v354,38),(v355,37),(v256,32),(v358,31),(v361,26),(v362,25),(v303,20),(v76,19),(524288,14),(131072,13),(2048,8),(512,7),(8,2),(2,1)])]) (origin:=restrictionBound35)
    decide +kernel
  have b15 : BinLower v137 [v207,v208,v209,v210] v211 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v348,48),(v349,47),(v350,46),(v351,45),(v356,36),(v357,35),(v256,34),(v358,33),(v301,24),(v302,23),(v303,22),(v76,21),(32768,12),(8192,11),(2048,10),(512,9)])]) (origin:=restrictionBound3)
    decide +kernel
  have b18 : BinLower v178 [v212,v213,v214,v215] v216 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v375,32),(v376,30),(v377,28),(v378,26),(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound6)
    decide +kernel
  have b19 : BinLower v144 [v217,v218,v219,v220] v221 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v371,48),(v372,46),(v373,44),(v374,42),(v375,40),(v376,38),(v377,36),(v378,34)])]) (origin:=restrictionBound19)
    decide +kernel
  have b20 : BinLower v172 [v203,v222,v223,v224] v175 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v379,44),(v381,32),(v42,20),(3840,8)])]) (origin:=restrictionBound5)
    decide +kernel
  have b21 : BinLower v174 [v205,v225,v224,v226] v227 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v379,44),(v380,40),(v381,36),(v382,32)])]) (origin:=restrictionBound20)
    decide +kernel
  have b24 : BinLower v181 [v228,v215,v229,v230] v182 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v181,32)])]) (origin:=restrictionBound21)
    decide +kernel
  have b25 : BinLower v188 [v231,v232,v233,v234] v191 4 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v384,40),(v386,28),(v46,16),(240,4)])]) (origin:=restrictionBound38)
    decide +kernel
  have b26 : BinLower v6 [v10,v30,v31,v32] v193 4 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v6,16)])]) (origin:=restrictionBound41)
    decide +kernel
  have b28 : BinLower v150 [v194,v235,v236,v237] v238 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v332,47),(v333,46),(v336,41),(v337,40),(v340,35),(v341,34),(v344,29),(v345,28),(v308,23),(v309,22),(v311,17),(v312,16),(16384,11),(4096,10),(64,5),(16,4)])]) (origin:=restrictionBound8)
    decide +kernel
  have b32 : BinLower v157 [v239,v240,v209,v241] v242 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v348,48),(v349,47),(v350,46),(v351,45),(v352,44),(v353,43),(v354,42),(v355,41),(v301,24),(v302,23),(v303,22),(v76,21),(v304,20),(v86,19),(524288,18),(131072,17)])]) (origin:=restrictionBound22)
    decide +kernel
  have b38 : BinLower v166 [v243,v244,v245,v218] v246 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v371,48),(v373,42),(v375,36),(v377,30),(v313,24),(v315,18),(49152,12),(192,6)])]) (origin:=restrictionBound9)
    decide +kernel
  have b42 : BinLower v163 [v200,v247,v248,v249] v250 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v363,46),(v364,44),(v365,42),(v366,40),(v305,22),(v306,20),(v307,18),(196608,16)])]) (origin:=restrictionBound23)
    decide +kernel
  have b45 : BinLower v251 [v252,v253,v254,v255] v256 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(15,0)],[(v381,28),(v382,24),(3840,4)])]) (origin:=restrictionBound44)
    decide +kernel
  intro b hb
  simp only [Edge123236.LowerBounds.Treeg52.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b24
  · exact b25
  · exact b26
  · exact b28
  · exact b32
  · exact b38
  · exact b42
  · exact b45
end Edge123236.LowerBounds.Combined

namespace Edge123236
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Engine
def F (x : Fin 6 → Bool) := Nat.testBit (v99 * 2 ^ 32 + v193) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def witness : Circuit := ⟨[⟨.or, [1,0]⟩,⟨.and, [3,2]⟩,⟨.and, [5,4]⟩,⟨.or, [7,0]⟩,⟨.or, [8,1]⟩,⟨.and, [9,5]⟩,⟨.and, [10,3]⟩,⟨.or, [11,4]⟩,⟨.or, [12,2]⟩,⟨.and, [13,6]⟩,⟨.and, [15,14]⟩],16⟩
theorem mono : Monotone2 witness := by simp [Monotone2,witness]
def hcsBitsNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, x => (if x 0 then 1 else 0) + 2 * hcsBitsNat (fun i : Fin k => x i.succ)

theorem hcsBitsNat_lt : ∀ {k : Nat} (x : Fin k → Bool), hcsBitsNat x < 2 ^ k
  | 0, _ => by simp [hcsBitsNat]
  | k + 1, x => by
    have ih := hcsBitsNat_lt (fun i : Fin k => x i.succ)
    simp only [hcsBitsNat, Nat.pow_succ]
    cases x 0
    · simp; omega
    · simp; omega

theorem hcsBitsNat_testBit : ∀ {k : Nat} (x : Fin k → Bool) (i : Fin k),
    (hcsBitsNat x).testBit i.val = x i
  | 0, _, i => Fin.elim0 i
  | k + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [hcsBitsNat, Fin.val_zero]
      cases x 0
      · simp [Nat.testBit_zero]
      · have hmod : (1 + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) % 2 = 1 := by omega
        simp [Nat.testBit_zero, hmod]
    · intro j
      have ih := hcsBitsNat_testBit (fun m : Fin k => x m.succ) j
      have hdiv : ((if x 0 then 1 else 0) + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) / 2 =
          hcsBitsNat (fun m : Fin k => x m.succ) := by
        cases x 0
        · simp
        · simp; omega
      simpa only [hcsBitsNat, Fin.val_succ, Nat.testBit_succ, hdiv] using ih

theorem hcsWitnessEval {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (C : PEqualNP.CircuitLowerBounds.Circuit) (f : (Fin n → Bool) → Bool)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (hEval : (C.gates.foldl hcsStep raw).getD C.output 0 = goal) :
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro x
  let r := hcsBitsNat x
  have hr : r < 2 ^ n := hcsBitsNat_lt x
  have hx : x = fun j : Fin n => r.testBit j.val := by
    funext j
    exact (hcsBitsNat_testBit x j).symm
  rw [hx]
  have hbank : raw.map (fun v => v.getLsbD r) = List.ofFn fun j : Fin n => r.testBit j.val :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hfg : goal.getLsbD r = f (fun j : Fin n => r.testBit j.val) :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hbits := hcsFoldBits raw ⟨r, hr⟩ C.gates hfan
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn fun j : Fin n => r.testBit j.val)).getD C.output false =
      f (fun j : Fin n => r.testBit j.val)
  rw [← hbank, ← hbits, ← hcsGetDBit, hEval, hfg]

def bank : List (BitVec 64) := [BitVec.ofNat 64 v131,BitVec.ofNat 64 v132,BitVec.ofNat 64 v133,BitVec.ofNat 64 v134,BitVec.ofNat 64 v135,BitVec.ofNat 64 v136]
def goal : BitVec 64 := BitVec.ofNat 64 v130
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem rawOK : hcsCheckPow (fun r => (bank.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 6 => r.testBit j.val) 6 0 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem targetOK : hcsCheckPow (fun r => goal.getLsbD r == F (fun j : Fin 6 => r.testBit j.val)) 6 0 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem eval_witness : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = F x := by
  exact hcsWitnessEval bank goal witness F (by simp [FanInTwo,witness]) rawOK targetOK (by decide +kernel)
end Edge123236

namespace Edge123236
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Engine
theorem binaryCostBound {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (binClaim : BinLower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : Nat)
    (hfan : ∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2)
    (hev : ∀ x : Fin n → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = f x) :
    min ≤ countNonNot gates := by
  have hfanSet : ∀ g ∈ gates, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2 := by
    intro g hg
    rcases hfan g hg with ⟨hop, hlen⟩
    refine ⟨?_, hlen⟩
    rcases hop with h1 | h1 | h1 <;> simp [h1]
  let eb := gates.foldl hcsStep raw
  have same : eb.getD o 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let y : Fin n → Bool := fun k => j.testBit k.val
    have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
      beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
    have hfg : goal.getLsbD j = f y :=
      beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
    have hbits := hcsFoldBits raw ⟨j, hj⟩ gates hfanSet
    have hevj : (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, o⟩ (List.ofFn y)).getD o false = f y := hev y
    change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn y)).getD o false = f y at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  obtain ⟨vs, len, built, reach⟩ := hcsBuildsBin raw (raw.map BitVec.toNat) gates
    (fun v hv => Or.inr (Or.inr (Or.inl (List.mem_map_of_mem hv)))) hfanSet
  have av : AvBin (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases hget : eb[o]? with
    | none => exact Or.inl rfl
    | some v => exact reach v (List.mem_of_getElem? hget)
  have lb := binClaim vs built av
  omega
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower : BinLower (fullMask 64) (bank.map BitVec.toNat) goal.toNat 10 := by
  convert Edge123236.LowerBounds.Combined.restrictionBound45 using 1 <;> decide +kernel
end Edge123236
end PEqualNP.Outside.L_meta_123236_aux

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Outside.L_meta_123236 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3974103040) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3974103040) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s h
  obtain ⟨C, legal, cap, ev⟩ := h
  by_cases big : 11 ≤ s
  · exact ⟨PEqualNP.Outside.L_meta_123236_aux.Edge123236.witness, PEqualNP.Outside.L_meta_123236_aux.Edge123236.mono, big, PEqualNP.Outside.L_meta_123236_aux.Edge123236.eval_witness⟩
  · refine ⟨C, ?_, cap, ev⟩
    have fan : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
      simpa only [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff] using legal
    have lb := PEqualNP.Outside.L_meta_123236_aux.Edge123236.binaryCostBound (n:=6) PEqualNP.Outside.L_meta_123236_aux.Edge123236.bank PEqualNP.Outside.L_meta_123236_aux.Edge123236.goal 10 PEqualNP.Outside.L_meta_123236_aux.Edge123236.F
      PEqualNP.Outside.L_meta_123236_aux.Edge123236.rawOK PEqualNP.Outside.L_meta_123236_aux.Edge123236.targetOK PEqualNP.Outside.L_meta_123236_aux.Edge123236.lower C.gates C.output fan ev
    intro g hg
    obtain ⟨hop,hlen⟩ := fan g hg
    refine ⟨?_,hlen⟩
    rcases hop with h | h | h
    · simp [h]
    · simp [h]
    · have loss := PEqualNP.Outside.L_meta_123236_aux.Engine.countNonNot_le_sub (show ∃ v ∈ C.gates, v.op = .not from ⟨g,hg,h⟩)
      change C.gates.length ≤ s at cap
      omega
