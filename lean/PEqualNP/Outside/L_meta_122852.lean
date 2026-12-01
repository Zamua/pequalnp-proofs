import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_122852_aux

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

namespace Edge122852.CertificateData
def v0 : Nat := 4294967295
def v1 : Nat := 4294900896
def v2 : Nat := 2863311530
def v3 : Nat := 3435973836
def v4 : Nat := 4042322160
def v5 : Nat := 4278255360
def v6 : Nat := 4294901760
def v7 : Nat := 1431655765
def v8 : Nat := 1145324612
def v9 : Nat := 1347440720
def v10 : Nat := 1426085120
def v11 : Nat := 1431633920
def v12 : Nat := 1431589888
def v13 : Nat := 858993459
def v14 : Nat := 572662306
def v15 : Nat := 808464432
def v16 : Nat := 855651072
def v17 : Nat := 858980352
def v18 : Nat := 858927136
def v19 : Nat := 252645135
def v20 : Nat := 168430090
def v21 : Nat := 202116108
def v22 : Nat := 251662080
def v23 : Nat := 252641280
def v24 : Nat := 252578816
def v25 : Nat := 16711935
def v26 : Nat := 11141290
def v27 : Nat := 13369548
def v28 : Nat := 15728880
def v29 : Nat := 16711680
def v30 : Nat := 16646304
def v31 : Nat := 4294897312
def v32 : Nat := 1431585792
def v33 : Nat := 858923552
def v34 : Nat := 252579328
def v35 : Nat := 4294635168
def v36 : Nat := 2290649224
def v37 : Nat := 3233857728
def v38 : Nat := 3422604288
def v39 : Nat := 3435921408
def v40 : Nat := 3435711616
def v41 : Nat := 252317184
def v42 : Nat := 1431323648
def v43 : Nat := 16384160
def v44 : Nat := 3342387
def v45 : Nat := 2228258
def v46 : Nat := 3145776
def v47 : Nat := 3342336
def v48 : Nat := 3276832
def v49 : Nat := 2694881440
def v50 : Nat := 4026593280
def v51 : Nat := 4042260480
def v52 : Nat := 4042317984
def v53 : Nat := 538976288
def v54 : Nat := 570434048
def v55 : Nat := 572653568
def v56 : Nat := 572662304
def v57 : Nat := 808452096
def v58 : Nat := 855638016
def v59 : Nat := 858914816
def v60 : Nat := 252643850
def v61 : Nat := (1844*10000000000000000+6744073709551615)
def v62 : Nat := (1844*10000000000000000+6744069414252192)
def v63 : Nat := (1229*10000000000000000+7829382473034410)
def v64 : Nat := (1475*10000000000000000+7395258967641292)
def v65 : Nat := (1736*10000000000000000+1641481138401520)
def v66 : Nat := (1837*10000000000000000+4966859414961920)
def v67 : Nat := (1844*10000000000000000+6462603027742720)
def v68 : Nat := (1844*10000000000000000+6744069414584320)
def v69 : Nat := (368*10000000000000000+9348814741910323)
def v70 : Nat := (245*10000000000000000+9565876494606882)
def v71 : Nat := (347*10000000000000000+2328296227680304)
def v72 : Nat := (367*10000000000000000+4993371882992384)
def v73 : Nat := (368*10000000000000000+9292520605548544)
def v74 : Nat := (368*10000000000000000+9348813882916864)
def v75 : Nat := (368*10000000000000000+9348810446873120)
def v76 : Nat := (108*10000000000000000+5102592571150095)
def v77 : Nat := 723401728380766730
def v78 : Nat := 868082074056920076
def v79 : Nat := (108*10000000000000000+880403494997760)
def v80 : Nat := (108*10000000000000000+5086035472220160)
def v81 : Nat := (108*10000000000000000+5102592318504960)
def v82 : Nat := (108*10000000000000000+5102588275854848)
def v83 : Nat := 71777214294589695
def v84 : Nat := 47851476196393130
def v85 : Nat := 57421771435671756
def v86 : Nat := 67555025218437360
def v87 : Nat := 71776119077928960
def v88 : Nat := 71777214277877760
def v89 : Nat := 71777209999294624
def v90 : Nat := (614*10000000000000000+8914691236517205)
def v91 : Nat := (491*10000000000000000+9131752989213764)
def v92 : Nat := (578*10000000000000000+7213827046133840)
def v93 : Nat := (612*10000000000000000+4988953138320640)
def v94 : Nat := (614*10000000000000000+8820867675914240)
def v95 : Nat := (614*10000000000000000+8914689804861440)
def v96 : Nat := (614*10000000000000000+8914686941217792)
def v97 : Nat := 281470681808895
def v98 : Nat := 187647121205930
def v99 : Nat := 225176545447116
def v100 : Nat := 264913582878960
def v101 : Nat := 280375465148160
def v102 : Nat := 281470681743360
def v103 : Nat := 281466386837152
def v104 : Nat := 217020518514230019
def v105 : Nat := 144680345676153346
def v106 : Nat := 216176080698999552
def v107 : Nat := 217017207094444032
def v108 : Nat := 217020518463700992
def v109 : Nat := 217020514219196928
def v110 : Nat := (983*10000000000000000+8263505978427528)
def v111 : Nat := (1388*10000000000000000+9313184910721216)
def v112 : Nat := (1469*10000000000000000+9973487531969536)
def v113 : Nat := (1475*10000000000000000+7170082422194176)
def v114 : Nat := (1475*10000000000000000+7395255531667456)
def v115 : Nat := (1475*10000000000000000+7395258967379072)
def v116 : Nat := (122*10000000000000000+9782938247303441)
def v117 : Nat := (115*10000000000000000+7442765409226768)
def v118 : Nat := (122*10000000000000000+4997790627664128)
def v119 : Nat := (122*10000000000000000+9764173535182848)
def v120 : Nat := (122*10000000000000000+9782937960972288)
def v121 : Nat := (122*10000000000000000+9782933952266240)
def v122 : Nat := 93823560602965
def v123 : Nat := 75058848482372
def v124 : Nat := 88304527626320
def v125 : Nat := 93458488382720
def v126 : Nat := 93823560581120
def v127 : Nat := 93819265631232
def v128 : Nat := 56294136361779
def v129 : Nat := 37529424241186
def v130 : Nat := 52982716575792
def v131 : Nat := 56075093029632
def v132 : Nat := 56294136348672
def v133 : Nat := 56289841390112
def v134 : Nat := (1157*10000000000000000+4427654092267680)
def v135 : Nat := (1729*10000000000000000+4086455919964160)
def v136 : Nat := (1736*10000000000000000+1376567555522560)
def v137 : Nat := (1736*10000000000000000+1641477096079360)
def v138 : Nat := (1736*10000000000000000+1641481138397344)
def v139 : Nat := (1229*10000000000000000+7829379609722880)
def v140 : Nat := (1837*10000000000000000+4966855136706560)
def v141 : Nat := (1844*10000000000000000+6462598732840960)
def v142 : Nat := (1844*10000000000000000+6744065119617024)
def v143 : Nat := (231*10000000000000000+4885530818453536)
def v144 : Nat := (244*10000000000000000+9995581255328256)
def v145 : Nat := (245*10000000000000000+9528347070365696)
def v146 : Nat := (245*10000000000000000+9565875921944576)
def v147 : Nat := (245*10000000000000000+9565876494606880)
def v148 : Nat := (925*10000000000000000+9542123273814144)
def v149 : Nat := (979*10000000000000000+9982325021313024)
def v150 : Nat := (983*10000000000000000+8113388281462784)
def v151 : Nat := (983*10000000000000000+8263503687778304)
def v152 : Nat := (983*10000000000000000+8263505978427520)
def v153 : Nat := (491*10000000000000000+9131751843889152)
def v154 : Nat := (578*10000000000000000+7213825698693120)
def v155 : Nat := (612*10000000000000000+4988951712235520)
def v156 : Nat := (614*10000000000000000+8820866244280320)
def v157 : Nat := (614*10000000000000000+8914685509894144)
def v158 : Nat := (347*10000000000000000+2275313511104512)
def v159 : Nat := (367*10000000000000000+4937296789962752)
def v160 : Nat := (368*10000000000000000+9292519746568192)
def v161 : Nat := (368*10000000000000000+9292520605483008)
def v162 : Nat := (1388*10000000000000000+9101254044418048)
def v163 : Nat := (1469*10000000000000000+9749187159851008)
def v164 : Nat := (1475*10000000000000000+7170078986272768)
def v165 : Nat := (1475*10000000000000000+7170082421932032)
def v166 : Nat := 723401728212336640
def v167 : Nat := 868082073854803968
def v168 : Nat := (108*10000000000000000+880403243335680)
def v169 : Nat := (108*10000000000000000+5086035219578880)
def v170 : Nat := (108*10000000000000000+5102588023537664)
def v171 : Nat := 187647121162240
def v172 : Nat := 225176545394688
def v173 : Nat := 264913582817280
def v174 : Nat := 280375465082880
def v175 : Nat := 281466386776064
def v176 : Nat := 18764712120593
def v177 : Nat := 262705969688302
def v178 : Nat := (108*10000000000000000+5102592571148810)
def v179 : Nat := (614*10000000000000000+8895926524396612)
def v180 : Nat := 281470681787050
def v181 : Nat := (614*10000000000000000+8914691236495360)
def v182 : Nat := 4294901416
def v183 : Nat := 858927648
def v184 : Nat := 805306368
def v185 : Nat := 50331648
def v186 : Nat := 3145728
def v187 : Nat := 4294900448
def v188 : Nat := 4294900384
def v189 : Nat := 1073741824
def v190 : Nat := 268435456
def v191 : Nat := 67108864
def v192 : Nat := 16777216
def v193 : Nat := 4194304
def v194 : Nat := 1048576
def v195 : Nat := 251658240
def v196 : Nat := 3221225472
def v197 : Nat := 201326592
def v198 : Nat := 12582912
def v199 : Nat := 4026531840
def v200 : Nat := 15728640
def v201 : Nat := 536870912
def v202 : Nat := 33554432
def v203 : Nat := 2097152
def v204 : Nat := 4294967032
def v205 : Nat := 252644872
def v206 : Nat := 4294967274
def v207 : Nat := 4294967294
def v208 : Nat := (345*10000000000000000+8764513820540928)
def v209 : Nat := 216172782113783808
def v210 : Nat := 13510798882111488
def v211 : Nat := 844424930131968
def v212 : Nat := 52776558133248
def v213 : Nat := 3298534883328
def v214 : Nat := 206158430208
def v215 : Nat := 12884901888
def v216 : Nat := (108*10000000000000000+863910568919040)
def v217 : Nat := 4222124650659840
def v218 : Nat := 16492674416640
def v219 : Nat := 64424509440
def v220 : Nat := 71776119061217280
def v221 : Nat := 1095216660480
def v222 : Nat := (461*10000000000000000+1686018427387904)
def v223 : Nat := (115*10000000000000000+2921504606846976)
def v224 : Nat := 288230376151711744
def v225 : Nat := 72057594037927936
def v226 : Nat := 18014398509481984
def v227 : Nat := 4503599627370496
def v228 : Nat := 1125899906842624
def v229 : Nat := 281474976710656
def v230 : Nat := 70368744177664
def v231 : Nat := 17592186044416
def v232 : Nat := 4398046511104
def v233 : Nat := 1099511627776
def v234 : Nat := 274877906944
def v235 : Nat := 68719476736
def v236 : Nat := 17179869184
def v237 : Nat := 4294967296
def v238 : Nat := (1383*10000000000000000+5058055282163712)
def v239 : Nat := 864691128455135232
def v240 : Nat := 54043195528445952
def v241 : Nat := 3377699720527872
def v242 : Nat := 211106232532992
def v243 : Nat := 13194139533312
def v244 : Nat := 824633720832
def v245 : Nat := 51539607552
def v246 : Nat := (1729*10000000000000000+3822569102704640)
def v247 : Nat := 67553994410557440
def v248 : Nat := 263882790666240
def v249 : Nat := 1030792151040
def v250 : Nat := (230*10000000000000000+5843009213693952)
def v251 : Nat := 144115188075855872
def v252 : Nat := 9007199254740992
def v253 : Nat := 562949953421312
def v254 : Nat := 35184372088832
def v255 : Nat := 2199023255552
def v256 : Nat := 137438953472
def v257 : Nat := 8589934592
def v258 : Nat := (922*10000000000000000+3372036854775808)
def v259 : Nat := 576460752303423488
def v260 : Nat := 36028797018963968
def v261 : Nat := 2251799813685248
def v262 : Nat := 140737488355328
def v263 : Nat := 8796093022208
def v264 : Nat := 549755813888
def v265 : Nat := 34359738368
def v266 : Nat := 2147483648
def v267 : Nat := 134217728
def v268 : Nat := 8388608
def v269 : Nat := ((3402823*10000000000000000+6692093846346337)*10000000000000000+4607431768211455)
def v270 : Nat := ((2268549*10000000000000000+1128062564230891)*10000000000000000+6404954512140970)
def v271 : Nat := ((2722258*10000000000000000+9353675077077069)*10000000000000000+9685945414569164)
def v272 : Nat := ((3202657*10000000000000000+5710205973031847)*10000000000000000+218759311257840)
def v273 : Nat := ((3389583*10000000000000000+1101852236049269)*10000000000000000+9998064329424640)
def v274 : Nat := ((3402771*10000000000000000+7470330688224263)*10000000000000000+7262502835978240)
def v275 : Nat := ((3402823*10000000000000000+6684171030096755)*10000000000000000+7013907638845440)
def v276 : Nat := ((3402823*10000000000000000+6692093846344492)*10000000000000000+7863358058659840)
def v277 : Nat := ((3402823*10000000000000000+6692093846344492)*10000000000000000+6455961699937952)
def v278 : Nat := ((51*10000000000000000+9221763158122073)*10000000000000000+7344928932233215)
def v279 : Nat := ((34*10000000000000000+6147842105414715)*10000000000000000+8229952621488810)
def v280 : Nat := ((41*10000000000000000+5377410526497658)*10000000000000000+9875943145786572)
def v281 : Nat := ((48*10000000000000000+8679306501761951)*10000000000000000+7501109583278320)
def v282 : Nat := ((51*10000000000000000+7201445013537941)*10000000000000000+1518684072574720)
def v283 : Nat := ((51*10000000000000000+9221763037231336)*10000000000000000+4474373467013120)
def v284 : Nat := ((51*10000000000000000+9221763158122073)*10000000000000000+7063458250424320)
def v285 : Nat := ((51*10000000000000000+9221763158120229)*10000000000000000+600833747840672)
def v286 : Nat := ((51*10000000000000000+9221763037231336)*10000000000000000+4192902785269760)
def v287 : Nat := (120890737*10000000000000000+2870555465154560)
def v288 : Nat := ((1134274*10000000000000000+5564031282115445)*10000000000000000+8202477256070485)
def v289 : Nat := ((680564*10000000000000000+7338418769269267)*10000000000000000+4921486353642291)
def v290 : Nat := ((200166*10000000000000000+981887873314490)*10000000000000000+4388672456953615)
def v291 : Nat := ((13240*10000000000000000+5590241610297067)*10000000000000000+4609367438786815)
def v292 : Nat := (7922816249581*10000000000000000+7593524129366015)
def v293 : Nat := ((11579208923731*10000000000000000+6195423570985008)*10000000000000000+6879078532699846)
def v294 : Nat := 10000000000000000
def v295 : Nat := 6564056403945758
def v296 : Nat := 4007913129639935
def v297 : Nat := ((7719472615821*10000000000000000+796949047323339)*10000000000000000+1252719021799897)
def v298 : Nat := 7709370935963838
def v299 : Nat := 9338608753093290
def v300 : Nat := ((9263367138985*10000000000000000+2956338856788006)*10000000000000000+9503262826159877)
def v301 : Nat := 3251245123156606
def v302 : Nat := 7206330503711948
def v303 : Nat := ((10898078987041*10000000000000000+5242751596221184)*10000000000000000+6474426854305738)
def v304 : Nat := 295582497831302
def v305 : Nat := 242741769072880
def v306 : Nat := ((11534153636090*10000000000000000+6404779899502576)*10000000000000000+7474879783545372)
def v307 : Nat := 5449021165019899
def v308 : Nat := 4186870666100480
def v309 : Nat := ((11579032241721*10000000000000000+952336529717160)*10000000000000000+2204972621862721)
def v310 : Nat := 655690686009265
def v311 : Nat := 3394915770695680
def v312 : Nat := ((11579208921035*10000000000000000+6248762697446947)*10000000000000000+9460718930955228)
def v313 : Nat := 6384911150127064
def v314 : Nat := 965525260206080
def v315 : Nat := ((11579208923731*10000000000000000+6195417293883273)*10000000000000000+3012270897744776)
def v316 : Nat := 935383608680015
def v317 : Nat := 6426807153786880
def v318 : Nat := ((11579208923731*10000000000000000+6195423570985008)*10000000000000000+6879078529297022)
def v319 : Nat := 9871962557599420
def v320 : Nat := 9400481361428480
def v321 : Nat := ((11579208923731*10000000000000000+6195423570985008)*10000000000000000+6879078515685728)
def v322 : Nat := 2968899295908462
def v323 : Nat := 2582337947740672
def v324 : Nat := ((2315841784746*10000000000000000+3239084714197001)*10000000000000000+7375815706539969)
def v325 : Nat := 3312811280789151
def v326 : Nat := 6801582625927987
def v327 : Nat := ((1543894523164*10000000000000000+2159389809464667)*10000000000000000+8250543804359979)
def v328 : Nat := 5541874187192767
def v329 : Nat := 7867721750618658
def v330 : Nat := ((2179615797408*10000000000000000+3048550319244236)*10000000000000000+9294885370861147)
def v331 : Nat := 6059116499566260
def v332 : Nat := 4048548353814576
def v333 : Nat := ((2306830727218*10000000000000000+1280955979900515)*10000000000000000+3494975956709074)
def v334 : Nat := 5089804233003979
def v335 : Nat := 8837374133220096
def v336 : Nat := ((2315806448344*10000000000000000+2190467305943432)*10000000000000000+440994524372544)
def v337 : Nat := 2131138137201853
def v338 : Nat := 678983154139136
def v339 : Nat := ((2315841784207*10000000000000000+1249752539489389)*10000000000000000+5892143786191045)
def v340 : Nat := 7276982230025412
def v341 : Nat := 8193105052041216
def v342 : Nat := ((2315841784746*10000000000000000+3239083458776654)*10000000000000000+6602454179548955)
def v343 : Nat := 2187076721736003
def v344 : Nat := 1285361430757376
def v345 : Nat := ((2315841784746*10000000000000000+3239084714197001)*10000000000000000+7375815705859404)
def v346 : Nat := 5974392511519884
def v347 : Nat := 1880096272285696
def v348 : Nat := ((2315841784746*10000000000000000+3239084714197001)*10000000000000000+7375815703137145)
def v349 : Nat := 6486029558137205
def v350 : Nat := 3805734516892160
def v351 : Nat := ((2171101673199*10000000000000000+6786641919559689)*10000000000000000+1289827224881221)
def v352 : Nat := 2480760575739829
def v353 : Nat := 7001483711807488
def v354 : Nat := ((135693854574*10000000000000000+9799165119972480)*10000000000000000+5705614201555076)
def v355 : Nat := 3280047535983739
def v356 : Nat := 3562592731987968
def v357 : Nat := ((8480865910*10000000000000000+9362447819998280)*10000000000000000+356600887597192)
def v358 : Nat := 2705002970998983
def v359 : Nat := 7097662045749248
def v360 : Nat := ((530054119*10000000000000000+4335152988749892)*10000000000000000+5022287555474824)
def v361 : Nat := 5169062685687436
def v362 : Nat := 4818603877859328
def v363 : Nat := ((33128382*10000000000000000+4645947061796868)*10000000000000000+2813892972217176)
def v364 : Nat := 5323066417855464
def v365 : Nat := 7801162742366208
def v366 : Nat := ((2070523*10000000000000000+9040371691362304)*10000000000000000+2675868310763573)
def v367 : Nat := 5332691651115966
def v368 : Nat := 5487572671397888
def v369 : Nat := ((129407*10000000000000000+7440023230710144)*10000000000000000+167241769422723)
def v370 : Nat := 3458293228194747
def v371 : Nat := 9092973291962368
def v372 : Nat := ((8087*10000000000000000+9840001451919384)*10000000000000000+10452610588920)
def v373 : Nat := 2091143326762171
def v374 : Nat := 7443310830747648
def v375 : Nat := ((505*10000000000000000+4990000090744961)*10000000000000000+5000653288161807)
def v376 : Nat := 5130696457922635
def v377 : Nat := 7340206926921728
def v378 : Nat := ((31*10000000000000000+5936875005671560)*10000000000000000+937540830510112)
def v379 : Nat := 9695668528620164
def v380 : Nat := 7333762932932608
def v381 : Nat := ((1*10000000000000000+9746054687854472)*10000000000000000+5058596301906882)
def v382 : Nat := 605979283038760
def v383 : Nat := 2958360183308288
def v384 : Nat := ((1234128417990904*10000000000000000+5316162268869180)*10000000000000000+1287873705189922)
def v385 : Nat := 5184897511456768
def v386 : Nat := ((77133026124431*10000000000000000+5332260141804323)*10000000000000000+7580492106574370)
def v387 : Nat := 1574056094466048
def v388 : Nat := ((4820814132776*10000000000000000+9708266258862770)*10000000000000000+2348780756660898)
def v389 : Nat := 1348378505904128
def v390 : Nat := ((301300883298*10000000000000000+5606766641178923)*10000000000000000+1396798797291306)
def v391 : Nat := 1334273656619008
def v392 : Nat := ((18831305206*10000000000000000+1600422915073682)*10000000000000000+6962299924830706)
def v393 : Nat := 6333392103538688
def v394 : Nat := ((1176956575*10000000000000000+3850026432192105)*10000000000000000+1685143745301919)
def v395 : Nat := 1645837006471168
def v396 : Nat := ((73559785*10000000000000000+9615626652012006)*10000000000000000+5730321484081369)
def v397 : Nat := 9477864812904448
def v398 : Nat := ((4597486*10000000000000000+6225976665750750)*10000000000000000+4108145092755085)
def v399 : Nat := 6217366550806528
def v400 : Nat := ((287342*10000000000000000+9139123541609421)*10000000000000000+9006759068297192)
def v401 : Nat := 8513585409425408
def v402 : Nat := ((17958*10000000000000000+9321195221350588)*10000000000000000+8687922441768574)
def v403 : Nat := 5532099088089088
def v404 : Nat := ((1122*10000000000000000+4332574701334411)*10000000000000000+8042995152610535)
def v405 : Nat := 9095756193005568
def v406 : Nat := ((70*10000000000000000+1520785918833400)*10000000000000000+7377687197038158)
def v407 : Nat := 4943484762062848
def v408 : Nat := ((4*10000000000000000+3845049119927087)*10000000000000000+5461105449814884)
def v409 : Nat := 9058967797628928
def v410 : Nat := ((2740315569995442*10000000000000000+9716319090613430)*10000000000000000+3066185487351808)
def v411 : Nat := ((171269723124715*10000000000000000+1857269943163339)*10000000000000000+3941636592959488)
def v412 : Nat := ((10704357695294*10000000000000000+6991079371447708)*10000000000000000+7121352287059968)
def v413 : Nat := ((669022355955*10000000000000000+9186942460715481)*10000000000000000+7945084517941248)
def v414 : Nat := ((41813897247*10000000000000000+2449183903794717)*10000000000000000+6121567782371328)
def v415 : Nat := ((2613368577*10000000000000000+9528073993987169)*10000000000000000+8507597986398208)
def v416 : Nat := ((163335536*10000000000000000+1220504624624198)*10000000000000000+1156724874149888)
def v417 : Nat := ((10208471*10000000000000000+76281539039012)*10000000000000000+3822295304634368)
def v418 : Nat := ((638029*10000000000000000+4379767596189938)*10000000000000000+2738893456539648)
def v419 : Nat := ((39876*10000000000000000+8398735474761871)*10000000000000000+1421180841033728)
def v420 : Nat := ((2492*10000000000000000+3024920967172616)*10000000000000000+9463823802564608)
def v421 : Nat := ((155*10000000000000000+7689057560448288)*10000000000000000+5591488987660288)
def v422 : Nat := ((9*10000000000000000+7355566097528018)*10000000000000000+349468061728768)
def v423 : Nat := (6084722881095501*10000000000000000+1271841753858048)
def v424 : Nat := (380295180068468*10000000000000000+8204490109616128)
def v425 : Nat := (23768448754279*10000000000000000+3012780631851008)
def v426 : Nat := (1485528047142*10000000000000000+4563298789490688)
def v427 : Nat := (92845502946*10000000000000000+4035206174343168)
def v428 : Nat := (5802843934*10000000000000000+1502200385896448)
def v429 : Nat := (362677745*10000000000000000+8843887524118528)
def v430 : Nat := (22667359*10000000000000000+1177742970257408)
def v431 : Nat := (1416709*10000000000000000+9448608935641088)
def v432 : Nat := (88544*10000000000000000+3715538058477568)
def v433 : Nat := (5534*10000000000000000+232221128654848)
def v434 : Nat := ((3859736307910*10000000000000000+5398474523661669)*10000000000000000+5626359510899948)
def v435 : Nat := 8854685467981919
def v436 : Nat := 4669304376546645
def v437 : Nat := ((681129936690*10000000000000000+952671974763824)*10000000000000000+404651678394108)
def v438 : Nat := 6268473906114456
def v439 : Nat := 3765171360567055
def v440 : Nat := ((45055287640*10000000000000000+9790643671482431)*10000000000000000+9404198749154474)
def v441 : Nat := 1115035238925858
def v442 : Nat := 9821042463539455
def v443 : Nat := ((176682010*10000000000000000+5243087041267848)*10000000000000000+4674105910837125)
def v444 : Nat := 5908365717936493
def v445 : Nat := 612997358944255
def v446 : Nat := ((2695*10000000000000000+9946660873538060)*10000000000000000+7418359601744618)
def v447 : Nat := 179145253818694
def v448 : Nat := 3042387869433855
def v449 : Nat := ((6277101735*10000000000000000+3866807634955070)*10000000000000000+5628672795265742)
def v450 : Nat := 7581105975853055
def h0 : List Nat := [1769,11,13,1,2284,10,12,1,1768,11,12,1,1768,10,13,1]
def h1 : List Nat := [2281,11,15,1,1770,10,14,1,2280,11,14,1,2280,10,15,1]
def h2 : List Nat := [2538,13,15,1,1769,12,14,1,2536,13,14,1,2536,12,15,1]
def h3 : List Nat := [1769,1769,1770,100000,3312,10,11,10,1768,1769,11,11,1768,10,1770,10]
def h4 : List Nat := [2281,2281,2284,100001,3312,10,12,10,2280,2281,12,12,2280,10,2284,10]
def h5 : List Nat := [2538,2538,2540,100002,3568,11,12,11,2536,2538,12,12,2536,11,2540,11]
def h6 : List Nat := [3305,3305,3312,100003,2284,10,13,10,3304,3305,13,13,3304,10,3312,10]
def h7 : List Nat := [3562,3562,3568,100004,2540,11,13,11,3560,3562,13,13,3560,11,3568,11]
def h8 : List Nat := [4076,4076,4080,100005,2538,12,13,12,4072,4076,13,13,4072,12,4080,12]
def h9 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,11,11,10,1]
def h10 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,10,10,10,1]
def h11 : List Nat := [0,0,0,0,10,10,10,1,11,10,11,1,10,10,10,1]
def h12 : List Nat := [2538,14,100000,1,12,18,12,1,12,14,12,1,4080,18,100001,1]
def h13 : List Nat := [2281,10,100002,1,10,10,10,1,2281,10,12,1,10,10,10,1]
def h14 : List Nat := [2538,11,100003,1,11,11,11,1,2538,11,12,1,11,11,11,1]
def h15 : List Nat := [3562,14,100004,1,13,18,13,1,13,14,13,1,4076,18,100005,1]
def h16 : List Nat := [3305,10,100006,1,10,10,10,1,3305,10,13,1,10,10,10,1]
def h17 : List Nat := [3562,11,100007,1,11,11,11,1,3562,11,13,1,11,11,11,1]
def h18 : List Nat := [4076,4076,4080,1,2538,12,13,1,4072,4076,13,1,4072,12,4080,1]
def h19 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,27,1,1,1]
def h20 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,21,1,1,1]
def h21 : List Nat := [12,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h22 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,18,1,1,1]
def h23 : List Nat := [11,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h24 : List Nat := [10,1,1,1,11,1,1,1,12,1,1,1,11,1,1,1]
def h25 : List Nat := [14,1,1,1,13,1,1,1,13,1,1,1,100000,1,1,1]
def h26 : List Nat := [14,1,1,1,10,1,1,1,14,1,1,1,10,1,1,1]
def h27 : List Nat := [15,1,1,1,11,1,1,1,15,1,1,1,11,1,1,1]
def h28 : List Nat := [16,1,1,1,12,1,1,1,16,1,1,1,12,1,1,1]
def h29 : List Nat := [14,1,1,1,10,1,1,1,10,1,1,1,14,1,1,1]
def h30 : List Nat := [15,1,1,1,11,1,1,1,11,1,1,1,15,1,1,1]
def h31 : List Nat := [16,1,1,1,12,1,1,1,12,1,1,1,16,1,1,1]
def h32 : List Nat := [11,1,1,1,10,1,1,1,10,1,1,1,11,1,1,1]
def h33 : List Nat := [10,1,1,1,11,1,1,1,10,1,1,1,10,1,1,1]
def h34 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,1,1,1]
def h35 : List Nat := [16,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h36 : List Nat := [16,1,1,1,11,1,1,1,12,1,1,1,10,1,1,1]
def h37 : List Nat := [16,1,1,1,13,1,1,1,13,1,1,1,23,1,1,1]
def h38 : List Nat := [23,1,1,1,10,1,1,1,23,1,1,1,10,1,1,1]
def h39 : List Nat := [29,1,1,1,11,1,1,1,29,1,1,1,11,1,1,1]
def h40 : List Nat := [11,1,1,1,11,1,1,1,11,1,1,1,12,1,1,1]
def h41 : List Nat := [12,1,1,1,11,1,1,1,11,1,1,1,15,1,1,1]
def h42 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,10,1,1,1]
def h43 : List Nat := [11,1,1,1,12,1,1,1,12,1,1,1,16,1,1,1]
def h44 : List Nat := [100000,1,1,1,11,1,1,1,12,1,1,1,11,1,1,1]
def h45 : List Nat := [14,1,1,1,13,1,1,1,13,1,1,1,3562,1,1,1]
def h46 : List Nat := [14,1,1,1,13,1,1,1,13,1,1,1,4076,1,1,1]
def h47 : List Nat := [29,1,1,1,11,1,1,1,26,1,1,1,11,1,1,1]
def h48 : List Nat := [28,1,1,1,12,1,1,1,26,1,1,1,12,1,1,1]
def h49 : List Nat := [10,1,1,1,10,1,1,1,10,1,1,1,11,1,1,1]
def h50 : List Nat := [10,1,1,1,10,1,1,1,10,1,1,1,12,1,1,1]
def h51 : List Nat := [10,1,1,1,11,1,1,1,11,1,1,1,12,1,1,1]
def h52 : List Nat := [15,1,1,1,13,1,1,1,13,1,1,1,3305,1,1,1]
def h53 : List Nat := [14,1,1,1,13,1,1,1,13,1,1,1,3820,1,1,1]
def h54 : List Nat := [12,1,1,1,10,1,1,1,10,1,1,1,14,1,1,1]
def h55 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,11,1,1,1]
def h56 : List Nat := [10,1,1,1,12,1,1,1,12,1,1,1,16,1,1,1]
def h57 : List Nat := [100000,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h58 : List Nat := [15,1,1,1,13,1,1,1,13,1,1,1,4076,1,1,1]
def h59 : List Nat := [22,1,1,1,12,1,1,1,22,1,1,1,12,1,1,1]
def h60 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,30,1,1,1]
def h61 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,24,1,1,1]
def h62 : List Nat := [13,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h63 : List Nat := [14,1,1,1,12,1,1,1,12,1,1,1,100000,1,1,1]
def h64 : List Nat := [11,1,1,1,10,1,1,1,13,1,1,1,10,1,1,1]
def h65 : List Nat := [10,1,1,1,11,1,1,1,13,1,1,1,11,1,1,1]
def h66 : List Nat := [17,1,1,1,13,1,1,1,13,1,1,1,17,1,1,1]
def h67 : List Nat := [16,1,1,1,12,1,1,1,12,1,1,1,17,1,1,1]
def h68 : List Nat := [17,1,1,1,12,1,1,1,12,1,1,1,26,1,1,1]
def h69 : List Nat := [26,1,1,1,10,1,1,1,26,1,1,1,10,1,1,1]
def h70 : List Nat := [32,1,1,1,11,1,1,1,32,1,1,1,11,1,1,1]
def h71 : List Nat := [17,1,1,1,10,1,1,1,13,1,1,1,10,1,1,1]
def h72 : List Nat := [17,1,1,1,11,1,1,1,13,1,1,1,10,1,1,1]
def h73 : List Nat := [11,1,1,1,11,1,1,1,11,1,1,1,13,1,1,1]
def h74 : List Nat := [13,1,1,1,11,1,1,1,11,1,1,1,15,1,1,1]
def h75 : List Nat := [14,1,1,1,12,1,1,1,12,1,1,1,2538,1,1,1]
def h76 : List Nat := [14,1,1,1,12,1,1,1,12,1,1,1,4080,1,1,1]
def h77 : List Nat := [32,1,1,1,11,1,1,1,23,1,1,1,11,1,1,1]
def h78 : List Nat := [11,1,1,1,13,1,1,1,13,1,1,1,17,1,1,1]
def h79 : List Nat := [100000,1,1,1,11,1,1,1,13,1,1,1,11,1,1,1]
def h80 : List Nat := [31,1,1,1,13,1,1,1,13,1,1,1,23,1,1,1]
def h81 : List Nat := [10,1,1,1,10,1,1,1,10,1,1,1,13,1,1,1]
def h82 : List Nat := [10,1,1,1,11,1,1,1,11,1,1,1,13,1,1,1]
def h83 : List Nat := [15,1,1,1,12,1,1,1,12,1,1,1,2281,1,1,1]
def h84 : List Nat := [14,1,1,1,12,1,1,1,12,1,1,1,2800,1,1,1]
def h85 : List Nat := [13,1,1,1,10,1,1,1,10,1,1,1,14,1,1,1]
def h86 : List Nat := [15,1,1,1,12,1,1,1,12,1,1,1,4080,1,1,1]
def h87 : List Nat := [10,1,1,1,13,1,1,1,13,1,1,1,17,1,1,1]
def h88 : List Nat := [100000,1,1,1,10,1,1,1,13,1,1,1,10,1,1,1]
def h89 : List Nat := [25,1,1,1,13,1,1,1,13,1,1,1,25,1,1,1]
def h90 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,12,12,10,1]
def h91 : List Nat := [2540,14,100000,1,11,21,11,1,11,14,11,1,3568,21,100001,1]
def h92 : List Nat := [1769,10,100002,1,10,10,10,1,1769,10,11,1,10,10,10,1]
def h93 : List Nat := [0,0,0,0,10,10,10,1,12,10,12,1,10,10,10,1]
def h94 : List Nat := [2540,100003,12,1,12,11,12,1,12,12,12,1,2540,11,12,1]
def h95 : List Nat := [4076,14,100004,1,13,21,13,1,13,14,13,1,3562,21,100005,1]
def h96 : List Nat := [3562,3562,3568,1,2540,11,13,1,3560,3562,13,1,3560,11,3568,1]
def h97 : List Nat := [4076,12,100007,1,12,12,12,1,4076,12,13,1,12,12,12,1]
def h98 : List Nat := [12,1,1,1,10,1,1,1,10,1,1,1,11,1,1,1]
def h99 : List Nat := [15,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h100 : List Nat := [15,1,1,1,11,1,1,1,10,1,1,1,11,1,1,1]
def h101 : List Nat := [15,1,1,1,13,1,1,1,13,1,1,1,20,1,1,1]
def h102 : List Nat := [20,1,1,1,10,1,1,1,20,1,1,1,10,1,1,1]
def h103 : List Nat := [28,1,1,1,12,1,1,1,28,1,1,1,12,1,1,1]
def h104 : List Nat := [11,1,1,1,10,1,1,1,10,1,1,1,14,1,1,1]
def h105 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,12,1,1,1]
def h106 : List Nat := [10,1,1,1,11,1,1,1,11,1,1,1,15,1,1,1]
def h107 : List Nat := [100000,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h108 : List Nat := [16,1,1,1,13,1,1,1,13,1,1,1,3305,1,1,1]
def h109 : List Nat := [16,1,1,1,13,1,1,1,13,1,1,1,3562,1,1,1]
def h110 : List Nat := [19,1,1,1,11,1,1,1,19,1,1,1,11,1,1,1]
def h111 : List Nat := [14,1,1,1,13,1,1,1,3820,1,1,1,13,1,1,1]
def h112 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,33,1,1,1]
def h113 : List Nat := [14,1,1,1,11,1,1,1,11,1,1,1,100000,1,1,1]
def h114 : List Nat := [13,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h115 : List Nat := [12,1,1,1,10,1,1,1,13,1,1,1,10,1,1,1]
def h116 : List Nat := [10,1,1,1,12,1,1,1,13,1,1,1,12,1,1,1]
def h117 : List Nat := [15,1,1,1,11,1,1,1,11,1,1,1,16,1,1,1]
def h118 : List Nat := [15,1,1,1,11,1,1,1,11,1,1,1,17,1,1,1]
def h119 : List Nat := [12,1,1,1,10,1,1,1,10,1,1,1,12,1,1,1]
def h120 : List Nat := [17,1,1,1,11,1,1,1,11,1,1,1,26,1,1,1]
def h121 : List Nat := [10,1,1,1,12,1,1,1,10,1,1,1,10,1,1,1]
def h122 : List Nat := [35,1,1,1,12,1,1,1,12,1,1,1,31,1,1,1]
def h123 : List Nat := [17,1,1,1,12,1,1,1,13,1,1,1,10,1,1,1]
def h124 : List Nat := [12,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h125 : List Nat := [14,1,1,1,11,1,1,1,11,1,1,1,2540,1,1,1]
def h126 : List Nat := [14,1,1,1,11,1,1,1,11,1,1,1,3568,1,1,1]
def h127 : List Nat := [13,1,1,1,12,1,1,1,12,1,1,1,16,1,1,1]
def h128 : List Nat := [35,1,1,1,12,1,1,1,12,1,1,1,20,1,1,1]
def h129 : List Nat := [12,1,1,1,13,1,1,1,13,1,1,1,17,1,1,1]
def h130 : List Nat := [34,1,1,1,13,1,1,1,13,1,1,1,20,1,1,1]
def h131 : List Nat := [100000,1,1,1,12,1,1,1,13,1,1,1,12,1,1,1]
def h132 : List Nat := [10,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h133 : List Nat := [16,1,1,1,11,1,1,1,11,1,1,1,1769,1,1,1]
def h134 : List Nat := [14,1,1,1,11,1,1,1,11,1,1,1,2800,1,1,1]
def h135 : List Nat := [16,1,1,1,11,1,1,1,11,1,1,1,3568,1,1,1]
def h136 : List Nat := [2284,15,100000,1,10,27,10,1,10,15,10,1,3312,27,100001,1]
def h137 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,12,12,11,1]
def h138 : List Nat := [1770,100002,11,1,11,10,11,1,11,11,11,1,1770,10,11,1]
def h139 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,11,11,11,1]
def h140 : List Nat := [2284,100003,12,1,12,10,12,1,12,12,12,1,2284,10,12,1]
def h141 : List Nat := [0,0,0,0,11,11,11,1,12,11,12,1,11,11,11,1]
def h142 : List Nat := [4076,15,100004,1,13,27,13,1,13,15,13,1,3305,27,100005,1]
def h143 : List Nat := [3305,3305,3312,1,2284,10,13,1,3304,3305,13,1,3304,10,3312,1]
def h144 : List Nat := [3562,11,100006,1,11,11,11,1,3562,11,13,1,11,11,11,1]
def h145 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,1,1,1]
def h146 : List Nat := [12,1,1,1,10,1,1,1,10,1,1,1,10,1,1,1]
def h147 : List Nat := [14,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h148 : List Nat := [11,1,1,1,10,1,1,1,10,1,1,1,10,1,1,1]
def h149 : List Nat := [14,1,1,1,13,1,1,1,13,1,1,1,19,1,1,1]
def h150 : List Nat := [15,1,1,1,10,1,1,1,10,1,1,1,100000,1,1,1]
def h151 : List Nat := [13,1,1,1,11,1,1,1,12,1,1,1,11,1,1,1]
def h152 : List Nat := [12,1,1,1,11,1,1,1,13,1,1,1,11,1,1,1]
def h153 : List Nat := [11,1,1,1,12,1,1,1,13,1,1,1,12,1,1,1]
def h154 : List Nat := [14,1,1,1,10,1,1,1,15,1,1,1,10,1,1,1]
def h155 : List Nat := [14,1,1,1,10,1,1,1,16,1,1,1,10,1,1,1]
def h156 : List Nat := [14,1,1,1,10,1,1,1,17,1,1,1,10,1,1,1]
def h157 : List Nat := [17,1,1,1,10,1,1,1,10,1,1,1,32,1,1,1]
def h158 : List Nat := [12,1,1,1,11,1,1,1,11,1,1,1,12,1,1,1]
def h159 : List Nat := [32,1,1,1,11,1,1,1,11,1,1,1,25,1,1,1]
def h160 : List Nat := [11,1,1,1,12,1,1,1,11,1,1,1,11,1,1,1]
def h161 : List Nat := [35,1,1,1,12,1,1,1,12,1,1,1,25,1,1,1]
def h162 : List Nat := [17,1,1,1,11,1,1,1,13,1,1,1,11,1,1,1]
def h163 : List Nat := [17,1,1,1,12,1,1,1,13,1,1,1,11,1,1,1]
def h164 : List Nat := [15,1,1,1,10,1,1,1,10,1,1,1,2284,1,1,1]
def h165 : List Nat := [15,1,1,1,10,1,1,1,10,1,1,1,3312,1,1,1]
def h166 : List Nat := [35,1,1,1,12,1,1,1,12,1,1,1,19,1,1,1]
def h167 : List Nat := [34,1,1,1,13,1,1,1,13,1,1,1,19,1,1,1]
def h168 : List Nat := [11,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h169 : List Nat := [16,1,1,1,10,1,1,1,10,1,1,1,1770,1,1,1]
def h170 : List Nat := [15,1,1,1,10,1,1,1,10,1,1,1,2800,1,1,1]
def h171 : List Nat := [16,1,1,1,10,1,1,1,10,1,1,1,3312,1,1,1]
def h172 : List Nat := [32,1,1,1,11,1,1,1,11,1,1,1,22,1,1,1]
def h173 : List Nat := [31,1,1,1,13,1,1,1,13,1,1,1,22,1,1,1]
def h174 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,13,10,1]
def h175 : List Nat := [3568,14,100000,1,11,24,11,1,11,14,11,1,2540,24,100001,1]
def h176 : List Nat := [4080,14,100003,1,12,24,12,1,12,14,12,1,2538,24,100004,1]
def h177 : List Nat := [2281,10,100005,1,10,10,10,1,2281,10,12,1,10,10,10,1]
def h178 : List Nat := [2538,2538,2540,1,3568,11,12,1,2536,2538,12,1,2536,11,2540,1]
def h179 : List Nat := [0,0,0,0,10,10,10,1,13,10,13,1,10,10,10,1]
def h180 : List Nat := [3568,100006,13,1,13,11,13,1,13,13,13,1,3568,11,13,1]
def h181 : List Nat := [4080,100007,13,1,13,12,13,1,13,13,13,1,4080,12,13,1]
def h182 : List Nat := [13,1,1,1,10,1,1,1,10,1,1,1,11,1,1,1]
def h183 : List Nat := [15,1,1,1,12,1,1,1,12,1,1,1,20,1,1,1]
def h184 : List Nat := [31,1,1,1,13,1,1,1,13,1,1,1,29,1,1,1]
def h185 : List Nat := [13,1,1,1,10,1,1,1,10,1,1,1,12,1,1,1]
def h186 : List Nat := [16,1,1,1,11,1,1,1,11,1,1,1,23,1,1,1]
def h187 : List Nat := [34,1,1,1,13,1,1,1,13,1,1,1,28,1,1,1]
def h188 : List Nat := [16,1,1,1,12,1,1,1,10,1,1,1,12,1,1,1]
def h189 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,1,1,1]
def h190 : List Nat := [17,1,1,1,12,1,1,1,12,1,1,1,2281,1,1,1]
def h191 : List Nat := [17,1,1,1,12,1,1,1,12,1,1,1,2538,1,1,1]
def h192 : List Nat := [14,1,1,1,12,1,1,1,2800,1,1,1,12,1,1,1]
def h193 : List Nat := [17,1,1,1,11,1,1,1,11,1,1,1,1769,1,1,1]
def h194 : List Nat := [17,1,1,1,11,1,1,1,11,1,1,1,2540,1,1,1]
def h195 : List Nat := [22,1,1,1,12,1,1,1,12,1,1,1,22,1,1,1]
def h196 : List Nat := [3312,15,100000,1,10,30,10,1,10,15,10,1,2284,30,100001,1]
def h197 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,13,11,1]
def h198 : List Nat := [4080,15,100003,1,12,30,12,1,12,15,12,1,2281,30,100004,1]
def h199 : List Nat := [2281,2281,2284,1,3312,10,12,1,2280,2281,12,1,2280,10,2284,1]
def h200 : List Nat := [2538,11,100005,1,11,11,11,1,2538,11,12,1,11,11,11,1]
def h201 : List Nat := [3312,100006,13,1,13,10,13,1,13,13,13,1,3312,10,13,1]
def h202 : List Nat := [0,0,0,0,11,11,11,1,13,11,13,1,11,11,11,1]
def h203 : List Nat := [13,1,1,1,10,1,1,1,10,1,1,1,10,1,1,1]
def h204 : List Nat := [14,1,1,1,12,1,1,1,12,1,1,1,19,1,1,1]
def h205 : List Nat := [25,1,1,1,13,1,1,1,13,1,1,1,23,1,1,1]
def h206 : List Nat := [16,1,1,1,10,1,1,1,10,1,1,1,29,1,1,1]
def h207 : List Nat := [13,1,1,1,11,1,1,1,11,1,1,1,12,1,1,1]
def h208 : List Nat := [29,1,1,1,11,1,1,1,11,1,1,1,22,1,1,1]
def h209 : List Nat := [16,1,1,1,11,1,1,1,12,1,1,1,11,1,1,1]
def h210 : List Nat := [34,1,1,1,13,1,1,1,13,1,1,1,22,1,1,1]
def h211 : List Nat := [16,1,1,1,12,1,1,1,11,1,1,1,12,1,1,1]
def h212 : List Nat := [17,1,1,1,10,1,1,1,10,1,1,1,1770,1,1,1]
def h213 : List Nat := [17,1,1,1,10,1,1,1,10,1,1,1,2284,1,1,1]
def h214 : List Nat := [29,1,1,1,11,1,1,1,11,1,1,1,25,1,1,1]
def h215 : List Nat := [28,1,1,1,12,1,1,1,12,1,1,1,25,1,1,1]
def h216 : List Nat := [3312,16,100000,1,10,33,10,1,10,16,10,1,1770,33,100001,1]
def h217 : List Nat := [3568,16,100002,1,11,33,11,1,11,16,11,1,1769,33,100003,1]
def h218 : List Nat := [1769,1769,1770,1,3312,10,11,1,1768,1769,11,1,1768,10,1770,1]
def h219 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,13,12,1]
def h220 : List Nat := [2284,100004,12,1,12,10,12,1,12,12,12,1,2284,10,12,1]
def h221 : List Nat := [2540,100005,12,1,12,11,12,1,12,12,12,1,2540,11,12,1]
def h222 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,12,12,12,1]
def h223 : List Nat := [3568,100007,13,1,13,11,13,1,13,13,13,1,3568,11,13,1]
def h224 : List Nat := [0,0,0,0,12,12,12,1,13,12,13,1,12,12,12,1]
def h225 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,16,1,1,1]
def h226 : List Nat := [14,1,1,1,11,1,1,1,11,1,1,1,22,1,1,1]
def h227 : List Nat := [14,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h228 : List Nat := [22,1,1,1,12,1,1,1,12,1,1,1,20,1,1,1]
def h229 : List Nat := [25,1,1,1,13,1,1,1,13,1,1,1,20,1,1,1]
def h230 : List Nat := [15,1,1,1,10,1,1,1,10,1,1,1,28,1,1,1]
def h231 : List Nat := [13,1,1,1,11,1,1,1,11,1,1,1,11,1,1,1]
def h232 : List Nat := [28,1,1,1,12,1,1,1,12,1,1,1,19,1,1,1]
def h233 : List Nat := [15,1,1,1,11,1,1,1,12,1,1,1,11,1,1,1]
def h234 : List Nat := [12,1,1,1,11,1,1,1,11,1,1,1,11,1,1,1]
def h235 : List Nat := [31,1,1,1,13,1,1,1,13,1,1,1,19,1,1,1]
def h236 : List Nat := [11,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h237 : List Nat := [13,1,1,1,12,1,1,1,13,1,1,1,12,1,1,1]
def h238 : List Nat := [15,1,1,1,14,1,1,1,16,1,1,1,14,1,1,1]
def h239 : List Nat := [3569,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h240 : List Nat := [2281,10,12,10,10,10,10,10,12,10,12,10,10,10,10,10]
def h241 : List Nat := [2283,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h242 : List Nat := [3563,10,13,10,10,10,10,10,13,10,13,10,10,10,10,10]
def h243 : List Nat := [3562,11,13,11,11,11,11,11,13,11,13,11,11,11,11,11]
def h244 : List Nat := [4076,12,13,12,12,12,12,12,13,12,13,12,12,12,12,12]
def h245 : List Nat := [5353,10,5368,10,10,10,10,10,5352,10,14,10,10,10,10,10]
def h246 : List Nat := [5610,11,5624,11,11,11,11,11,5608,11,14,11,11,11,11,11]
def h247 : List Nat := [6124,12,6136,12,12,12,12,12,6120,12,14,12,12,12,12,12]
def h248 : List Nat := [7152,13,7160,13,13,13,13,13,7144,13,14,13,13,13,13,13]
def h249 : List Nat := [13,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h250 : List Nat := [14,1,1,1,15,1,1,1,14,1,1,1,15,1,1,1]
def h251 : List Nat := [2286,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h252 : List Nat := [3572,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h253 : List Nat := [3305,10,13,10,10,10,10,10,13,10,13,10,10,10,10,10]
def h254 : List Nat := [3566,12,13,12,12,12,12,12,13,12,13,12,12,12,12,12]
def h255 : List Nat := [11,11,10,10,10,10,10,10,10,10,10,10,11,11,10,10]
def h256 : List Nat := [2281,2281,12,12,12,12,12,12,12,12,12,12,2280,13,12,12]
def h257 : List Nat := [11,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h258 : List Nat := [3305,3305,16,16,16,13,14,13,16,16,14,14,3304,13,16,13]
def h259 : List Nat := [3566,12,16,12,12,12,12,12,16,12,14,12,12,12,12,12]
def h260 : List Nat := [5353,5353,5368,100000,3312,13,15,13,5352,5353,15,15,5352,13,5368,13]
def h261 : List Nat := [6124,12,6136,12,12,12,12,12,6120,12,15,12,12,12,12,12]
def h262 : List Nat := [7152,16,7160,16,16,14,15,14,7144,16,15,15,16,14,16,14]
def h263 : List Nat := [18,1,1,1,12,1,1,1,12,1,1,1,100000,1,1,1]
def h264 : List Nat := [18,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h265 : List Nat := [18,1,1,1,14,1,1,1,14,1,1,1,3562,1,1,1]
def h266 : List Nat := [18,1,1,1,13,1,1,1,16,1,1,1,13,1,1,1]
def h267 : List Nat := [3566,1,1,1,12,1,1,1,16,1,1,1,12,1,1,1]
def h268 : List Nat := [0,0,0,0,13,1,1,1,15,1,1,1,13,1,1,1]
def h269 : List Nat := [19,1,1,1,12,1,1,1,15,1,1,1,12,1,1,1]
def h270 : List Nat := [19,1,1,1,15,1,1,1,15,1,1,1,16,1,1,1]
def h271 : List Nat := [15,1,1,1,12,1,1,1,12,1,1,1,12,1,1,1]
def h272 : List Nat := [17,1,1,1,14,1,1,1,14,1,1,1,7160,1,1,1]
def h273 : List Nat := [13,1,1,1,12,1,1,1,12,1,1,1,12,1,1,1]
def h274 : List Nat := [10,1,1,1,13,1,1,1,15,1,1,1,13,1,1,1]
def h275 : List Nat := [5370,100000,10,10,10,10,10,10,10,10,10,10,9736,13,10,10]
def h276 : List Nat := [2281,2281,11,11,11,11,11,11,11,11,11,11,2280,13,11,11]
def h277 : List Nat := [6138,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h278 : List Nat := [3305,3305,12,12,12,12,12,12,12,12,12,12,3304,13,12,12]
def h279 : List Nat := [3562,10,12,10,10,10,10,10,12,10,12,10,10,10,10,10]
def h280 : List Nat := [3566,11,12,11,11,11,11,11,12,11,12,11,11,11,11,11]
def h281 : List Nat := [5353,5353,5368,100001,9480,13,14,13,5352,5353,14,14,5352,13,5368,13]
def h282 : List Nat := [6126,10,100002,10,10,10,10,10,9736,10,14,10,10,10,10,10]
def h283 : List Nat := [6124,11,6136,11,11,11,11,11,6120,11,14,11,11,11,11,11]
def h284 : List Nat := [7152,12,7160,12,12,12,12,12,7144,12,14,12,12,12,12,12]
def h285 : List Nat := [9449,9449,9480,100003,5368,13,15,13,9448,9449,15,15,9448,13,9480,13]
def h286 : List Nat := [9706,10,9736,10,10,10,10,10,9704,10,15,10,10,10,10,10]
def h287 : List Nat := [10220,11,10248,11,11,11,11,11,10216,11,15,11,11,11,11,11]
def h288 : List Nat := [11248,12,11272,12,12,12,12,12,11240,12,15,12,12,12,12,12]
def h289 : List Nat := [13304,13304,13320,100004,7152,14,15,14,13288,13304,15,15,13288,14,13320,14]
def h290 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,10,10,10,10]
def h291 : List Nat := [6138,17,11,11,11,11,11,11,11,11,11,11,10248,18,11,11]
def h292 : List Nat := [2281,13,11,11,11,11,11,11,11,11,11,11,13,13,11,11]
def h293 : List Nat := [3562,17,12,12,12,12,12,12,12,12,12,12,3560,18,12,12]
def h294 : List Nat := [3305,13,12,12,12,12,12,12,12,12,12,12,13,13,12,12]
def h295 : List Nat := [6126,17,100000,17,14,18,14,14,14,17,14,14,13320,18,100001,18]
def h296 : List Nat := [5353,13,5370,13,13,13,13,13,5353,13,14,13,13,13,13,13]
def h297 : List Nat := [9706,17,9736,17,15,18,15,15,15,17,15,15,9704,18,9736,18]
def h298 : List Nat := [9449,13,100002,13,13,13,13,13,9449,13,15,13,13,13,13,13]
def h299 : List Nat := [13304,13304,13320,100003,7152,14,15,14,13288,13304,15,15,13288,14,13320,14]
def h300 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,20,17,13,13]
def h301 : List Nat := [17,17,11,11,11,11,11,11,11,11,11,11,10248,17,11,11]
def h302 : List Nat := [17,17,12,12,12,12,12,12,12,12,12,12,3560,17,12,12]
def h303 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,18,17,14,14]
def h304 : List Nat := [10,10,10,10,13,13,13,13,14,13,14,13,13,13,13,13]
def h305 : List Nat := [6126,11,14,11,11,11,11,11,14,11,14,11,11,11,11,11]
def h306 : List Nat := [3576,12,14,12,12,12,12,12,14,12,14,12,12,12,12,12]
def h307 : List Nat := [17,17,17,17,15,17,15,15,15,17,15,15,9704,17,21,17]
def h308 : List Nat := [9449,13,21,13,13,13,13,13,21,13,15,13,13,13,13,13]
def h309 : List Nat := [10220,11,21,11,11,11,11,11,21,11,15,11,11,11,11,11]
def h310 : List Nat := [11248,12,21,12,12,12,12,12,21,12,15,12,12,12,12,12]
def h311 : List Nat := [9720,14,21,14,14,14,14,14,21,14,15,14,14,14,14,14]
def h312 : List Nat := [10,10,10,10,13,13,13,13,10,10,10,10,10,10,10,10]
def h313 : List Nat := [18,18,11,11,11,11,11,11,11,11,11,11,3572,18,11,11]
def h314 : List Nat := [18,18,12,12,12,12,12,12,12,12,12,12,3562,18,12,12]
def h315 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,17,17,14,14]
def h316 : List Nat := [5368,13,14,13,13,13,13,13,14,13,14,13,10,10,10,10]
def h317 : List Nat := [6124,11,14,11,11,11,11,11,14,11,14,11,11,11,11,11]
def h318 : List Nat := [7152,12,14,12,12,12,12,12,14,12,14,12,12,12,12,12]
def h319 : List Nat := [18,18,18,18,15,18,15,15,15,18,15,15,9706,18,9736,18]
def h320 : List Nat := [9449,13,100000,13,13,13,13,13,9449,13,15,13,13,13,13,13]
def h321 : List Nat := [9710,11,10248,11,11,11,11,11,10730,11,15,11,11,11,11,11]
def h322 : List Nat := [11248,12,11272,12,12,12,12,12,3562,12,15,12,12,12,12,12]
def h323 : List Nat := [13304,14,13320,14,14,14,14,14,13288,14,15,14,14,14,14,14]
def h324 : List Nat := [10,10,10,1,24,24,18,1,10,10,10,1,10,10,10,1]
def h325 : List Nat := [2281,32,11,1,11,11,11,1,11,11,11,1,2282,24,11,1]
def h326 : List Nat := [18,18,11,1,11,11,11,1,11,11,11,1,3572,18,11,1]
def h327 : List Nat := [3305,32,12,1,12,12,12,1,12,12,12,1,3306,24,12,1]
def h328 : List Nat := [18,18,12,1,12,12,12,1,12,12,12,1,3562,18,12,1]
def h329 : List Nat := [3566,11,12,1,11,11,11,1,12,11,12,1,11,11,11,1]
def h330 : List Nat := [5368,13320,14,1,14,14,14,1,14,14,14,1,5352,24,14,1]
def h331 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,17,17,14,1]
def h332 : List Nat := [6124,11,14,1,11,11,11,1,14,11,14,1,11,11,11,1]
def h333 : List Nat := [7152,12,14,1,12,12,12,1,14,12,14,1,12,12,12,1]
def h334 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,13,13,1]
def h335 : List Nat := [18,18,15,1,15,15,15,1,15,15,15,1,23,18,15,1]
def h336 : List Nat := [10248,11,15,1,11,11,11,1,15,11,15,1,11,11,11,1]
def h337 : List Nat := [11272,12,15,1,12,12,12,1,15,12,15,1,12,12,12,1]
def h338 : List Nat := [5384,14,15,1,14,14,14,1,15,14,15,1,14,14,14,1]
def h339 : List Nat := [10,10,10,10,10,10,10,10,10,10,10,10,15,15,15,15]
def h340 : List Nat := [10248,10248,11,11,11,11,11,11,11,11,11,11,6136,24,11,11]
def h341 : List Nat := [21,17,11,11,11,11,11,11,11,11,11,11,6136,18,11,11]
def h342 : List Nat := [11272,11272,12,12,12,12,12,12,12,12,12,12,7160,24,12,12]
def h343 : List Nat := [21,17,12,12,12,12,12,12,12,12,12,12,3560,18,12,12]
def h344 : List Nat := [13320,13320,5370,100000,14,24,14,14,14,13320,14,14,7152,24,5370,24]
def h345 : List Nat := [21,17,21,17,14,18,14,14,14,17,14,14,7152,18,100001,18]
def h346 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13,13,13,13]
def h347 : List Nat := [10,10,10,10,15,15,15,15,15,15,15,15,9480,18,15,15]
def h348 : List Nat := [10248,11,15,11,11,11,11,11,15,11,15,11,11,11,11,11]
def h349 : List Nat := [11272,12,15,12,12,12,12,12,15,12,15,12,12,12,12,12]
def h350 : List Nat := [13320,100002,15,15,15,14,15,14,15,15,15,15,13320,14,15,14]
def h351 : List Nat := [10,1,1,1,10,1,1,1,10,1,1,1,17,1,1,1]
def h352 : List Nat := [10,1,1,1,10,1,1,1,10,1,1,1,15,1,1,1]
def h353 : List Nat := [23,1,1,1,11,1,1,1,11,1,1,1,100000,1,1,1]
def h354 : List Nat := [23,1,1,1,11,1,1,1,11,1,1,1,24,1,1,1]
def h355 : List Nat := [21,1,1,1,11,1,1,1,11,1,1,1,4592,1,1,1]
def h356 : List Nat := [23,1,1,1,12,1,1,1,12,1,1,1,3562,1,1,1]
def h357 : List Nat := [23,1,1,1,12,1,1,1,12,1,1,1,24,1,1,1]
def h358 : List Nat := [21,1,1,1,12,1,1,1,12,1,1,1,3560,1,1,1]
def h359 : List Nat := [3566,1,1,1,11,1,1,1,12,1,1,1,11,1,1,1]
def h360 : List Nat := [0,0,0,0,14,1,1,1,14,1,1,1,24,1,1,1]
def h361 : List Nat := [21,1,1,1,14,1,1,1,14,1,1,1,13320,1,1,1]
def h362 : List Nat := [6136,1,1,1,11,1,1,1,14,1,1,1,11,1,1,1]
def h363 : List Nat := [7160,1,1,1,12,1,1,1,14,1,1,1,12,1,1,1]
def h364 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,19,1,1,1]
def h365 : List Nat := [10,1,1,1,15,1,1,1,15,1,1,1,23,1,1,1]
def h366 : List Nat := [23,1,1,1,11,1,1,1,15,1,1,1,11,1,1,1]
def h367 : List Nat := [23,1,1,1,12,1,1,1,15,1,1,1,12,1,1,1]
def h368 : List Nat := [13,1,1,1,14,1,1,1,15,1,1,1,14,1,1,1]
def h369 : List Nat := [14,1,1,1,11,1,1,1,11,1,1,1,11,1,1,1]
def h370 : List Nat := [17,1,1,1,16,1,1,1,16,1,1,1,16,1,1,1]
def h371 : List Nat := [3562,1,1,1,12,1,1,1,12,1,1,1,31,1,1,1]
def h372 : List Nat := [21,1,1,1,12,1,1,1,12,1,1,1,7160,1,1,1]
def h373 : List Nat := [10,1,1,1,14,1,1,1,14,1,1,1,24,1,1,1]
def h374 : List Nat := [24,1,1,1,11,1,1,1,11,1,1,1,11,1,1,1]
def h375 : List Nat := [21,1,1,1,14,1,1,1,14,1,1,1,6120,1,1,1]
def h376 : List Nat := [19,1,1,1,11,1,1,1,11,1,1,1,11,1,1,1]
def h377 : List Nat := [13,13,13,1,13,13,13,1,13,13,13,1,14,14,14,1]
def h378 : List Nat := [17,21,17,1,18,25,18,1,18,23,18,1,17,21,17,1]
def h379 : List Nat := [10,10,10,1,10,10,10,1,10,10,10,1,15,15,15,1]
def h380 : List Nat := [6136,23,11,1,11,11,11,1,11,11,11,1,2281,25,11,1]
def h381 : List Nat := [2281,23,11,1,11,11,11,1,11,11,11,1,2282,24,11,1]
def h382 : List Nat := [21,17,11,1,11,11,11,1,11,11,11,1,4592,18,11,1]
def h383 : List Nat := [7160,23,12,1,12,12,12,1,12,12,12,1,3562,25,12,1]
def h384 : List Nat := [3305,23,12,1,12,12,12,1,12,12,12,1,3306,24,12,1]
def h385 : List Nat := [21,17,12,1,12,12,12,1,12,12,12,1,3560,18,12,1]
def h386 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,15,14,1]
def h387 : List Nat := [13,13,13,1,14,14,14,1,14,14,14,1,30,24,14,1]
def h388 : List Nat := [21,17,14,1,14,14,14,1,14,14,14,1,5384,18,14,1]
def h389 : List Nat := [6136,11,14,1,11,11,11,1,14,11,14,1,11,11,11,1]
def h390 : List Nat := [7160,12,14,1,12,12,12,1,14,12,14,1,12,12,12,1]
def h391 : List Nat := [5370,30,13,1,13,13,13,1,13,13,13,1,2286,25,13,1]
def h392 : List Nat := [10248,28,11,1,11,11,11,1,11,11,11,1,2281,25,11,1]
def h393 : List Nat := [2281,13,11,1,11,11,11,1,11,11,11,1,13,13,11,1]
def h394 : List Nat := [11272,28,12,1,12,12,12,1,12,12,12,1,3562,25,12,1]
def h395 : List Nat := [3305,13,12,1,12,12,12,1,12,12,12,1,13,13,12,1]
def h396 : List Nat := [21,17,14,1,14,14,14,1,14,14,14,1,13320,18,14,1]
def h397 : List Nat := [5370,13,14,1,13,13,13,1,14,13,14,1,13,13,13,1]
def h398 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,14,1]
def h399 : List Nat := [9736,17,15,1,15,15,15,1,15,15,15,1,9736,18,15,1]
def h400 : List Nat := [100000,13,15,1,13,13,13,1,15,13,15,1,13,13,13,1]
def h401 : List Nat := [0,0,0,0,14,14,14,1,15,14,15,1,14,14,14,1]
def h402 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,13,13]
def h403 : List Nat := [100000,19,10,10,10,10,10,10,10,10,10,10,19,19,10,10]
def h404 : List Nat := [5370,13,10,10,10,10,10,10,10,10,10,10,13,13,10,10]
def h405 : List Nat := [6136,19,11,11,11,11,11,11,11,11,11,11,19,19,11,11]
def h406 : List Nat := [3572,10,11,10,10,10,10,10,11,10,11,10,10,10,10,10]
def h407 : List Nat := [7160,19,12,12,12,12,12,12,12,12,12,12,19,19,12,12]
def h408 : List Nat := [0,0,0,0,13,13,13,13,14,13,14,13,13,13,13,13]
def h409 : List Nat := [5355,10,14,10,10,10,10,10,14,10,14,10,10,10,10,10]
def h410 : List Nat := [6136,11,14,11,11,11,11,11,14,11,14,11,11,11,11,11]
def h411 : List Nat := [7160,12,14,12,12,12,12,12,14,12,14,12,12,12,12,12]
def h412 : List Nat := [13304,19,100001,19,15,19,15,15,15,19,15,15,19,19,19,19]
def h413 : List Nat := [13304,14,100003,14,14,14,14,14,13304,14,15,14,14,14,14,14]
def h414 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,25,25,13,1]
def h415 : List Nat := [17,23,10,1,10,10,10,1,10,10,10,1,17,3568,10,1]
def h416 : List Nat := [5370,13,10,1,10,10,10,1,10,10,10,1,13,13,10,1]
def h417 : List Nat := [10248,23,11,1,11,11,11,1,11,11,11,1,100000,100001,11,1]
def h418 : List Nat := [3572,10,11,1,10,10,10,1,11,10,11,1,10,10,10,1]
def h419 : List Nat := [11272,23,12,1,12,12,12,1,12,12,12,1,3562,3562,12,1]
def h420 : List Nat := [3562,10,12,1,10,10,10,1,12,10,12,1,10,10,10,1]
def h421 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,24,24,14,1]
def h422 : List Nat := [10,10,10,1,13,13,13,1,14,13,14,1,13,13,13,1]
def h423 : List Nat := [5355,10,14,1,10,10,10,1,14,10,14,1,10,10,10,1]
def h424 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,19,19,15,1]
def h425 : List Nat := [14,13,14,1,13,13,13,1,15,13,15,1,13,13,13,1]
def h426 : List Nat := [9736,10,15,1,10,10,10,1,15,10,15,1,10,10,10,1]
def h427 : List Nat := [13,13,13,1,14,14,14,1,15,14,15,1,14,14,14,1]
def h428 : List Nat := [25,22,13,1,11,11,11,1,11,11,11,1,11,11,11,1]
def h429 : List Nat := [17,22,10,1,10,10,10,1,10,10,10,1,17,31,10,1]
def h430 : List Nat := [3562,22,12,1,12,12,12,1,12,12,12,1,11272,31,12,1]
def h431 : List Nat := [7162,10,12,1,10,10,10,1,12,10,12,1,10,10,10,1]
def h432 : List Nat := [24,22,14,1,11,11,11,1,11,11,11,1,11,11,11,1]
def h433 : List Nat := [19,19,15,1,11,11,11,1,11,11,11,1,11,11,11,1]
def h434 : List Nat := [0,0,0,0,11,1,1,1,0,0,0,0,0,0,0,0]
def h435 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,25,1,1,1]
def h436 : List Nat := [25,1,1,1,11,1,1,1,11,1,1,1,11,1,1,1]
def h437 : List Nat := [23,1,1,1,10,1,1,1,10,1,1,1,3568,1,1,1]
def h438 : List Nat := [21,1,1,1,10,1,1,1,10,1,1,1,21,1,1,1]
def h439 : List Nat := [30,1,1,1,10,1,1,1,10,1,1,1,13,1,1,1]
def h440 : List Nat := [26,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h441 : List Nat := [27,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h442 : List Nat := [10,1,1,1,13,1,1,1,14,1,1,1,13,1,1,1]
def h443 : List Nat := [27,1,1,1,10,1,1,1,14,1,1,1,10,1,1,1]
def h444 : List Nat := [29,1,1,1,12,1,1,1,14,1,1,1,12,1,1,1]
def h445 : List Nat := [14,1,1,1,13,1,1,1,15,1,1,1,13,1,1,1]
def h446 : List Nat := [23,1,1,1,10,1,1,1,15,1,1,1,10,1,1,1]
def h447 : List Nat := [14,14,14,1,14,14,14,1,14,14,14,1,15,15,15,1]
def h448 : List Nat := [9736,32,10,1,10,10,10,1,10,10,10,1,3568,24,10,1]
def h449 : List Nat := [21,19,10,1,10,10,10,1,10,10,10,1,19,19,10,1]
def h450 : List Nat := [10248,26,11,1,11,11,11,1,11,11,11,1,6136,24,11,1]
def h451 : List Nat := [6136,19,11,1,11,11,11,1,11,11,11,1,19,19,11,1]
def h452 : List Nat := [11272,26,12,1,12,12,12,1,12,12,12,1,3562,24,12,1]
def h453 : List Nat := [7160,19,12,1,12,12,12,1,12,12,12,1,19,19,12,1]
def h454 : List Nat := [15,15,14,1,14,14,14,1,14,14,14,1,5368,24,14,1]
def h455 : List Nat := [14,14,14,1,15,15,15,1,15,15,15,1,19,19,15,1]
def h456 : List Nat := [100000,14,15,1,14,14,14,1,15,14,15,1,14,14,14,1]
def h457 : List Nat := [13,13,13,1,13,13,13,1,13,13,13,1,15,15,15,1]
def h458 : List Nat := [13,13,13,1,14,14,14,1,14,14,14,1,15,15,15,1]
def h459 : List Nat := [27,23,10,1,10,10,10,1,10,10,10,1,27,25,10,1]
def h460 : List Nat := [30,23,10,1,10,10,10,1,10,10,10,1,30,24,10,1]
def h461 : List Nat := [2281,23,11,1,11,11,11,1,11,11,11,1,6136,24,11,1]
def h462 : List Nat := [2281,19,11,1,11,11,11,1,11,11,11,1,19,19,11,1]
def h463 : List Nat := [3305,23,12,1,12,12,12,1,12,12,12,1,3562,24,12,1]
def h464 : List Nat := [3305,19,12,1,12,12,12,1,12,12,12,1,19,19,12,1]
def h465 : List Nat := [15,15,13,1,13,13,13,1,13,13,13,1,5353,25,13,1]
def h466 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,13,1]
def h467 : List Nat := [9736,28,10,1,10,10,10,1,10,10,10,1,3568,25,10,1]
def h468 : List Nat := [13,13,13,1,15,15,15,1,15,15,15,1,19,19,15,1]
def h469 : List Nat := [5368,17,100000,17,13,20,13,13,13,17,13,13,9480,20,100001,20]
def h470 : List Nat := [6136,17,11,11,11,11,11,11,11,11,11,11,10248,20,11,11]
def h471 : List Nat := [3562,17,12,12,12,12,12,12,12,12,12,12,3560,20,12,12]
def h472 : List Nat := [5355,5355,14,14,14,13,14,13,14,14,14,14,5354,13,14,13]
def h473 : List Nat := [9706,17,9736,17,15,20,15,15,15,17,15,15,9704,20,9736,20]
def h474 : List Nat := [9449,9449,9480,100002,3312,13,15,13,9448,9449,15,15,9448,13,9480,13]
def h475 : List Nat := [9720,14,100003,14,14,14,14,14,13290,14,15,14,14,14,14,14]
def h476 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,17,17,13,13]
def h477 : List Nat := [20,20,11,11,11,11,11,11,11,11,11,11,6136,20,11,11]
def h478 : List Nat := [20,20,12,12,12,12,12,12,12,12,12,12,3562,20,12,12]
def h479 : List Nat := [5353,13,14,13,13,13,13,13,10,10,10,10,13,13,13,13]
def h480 : List Nat := [20,20,20,20,15,20,15,15,15,20,15,15,9706,20,9736,20]
def h481 : List Nat := [9449,13,9480,13,13,13,13,13,9448,13,15,13,13,13,13,13]
def h482 : List Nat := [9720,14,100000,14,14,14,14,14,13290,14,15,14,14,14,14,14]
def h483 : List Nat := [10,10,10,1,24,24,20,1,10,10,10,1,10,10,10,1]
def h484 : List Nat := [5353,9480,13,1,13,13,13,1,13,13,13,1,5352,25,13,1]
def h485 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,17,17,13,1]
def h486 : List Nat := [6126,28,11,1,11,11,11,1,11,11,11,1,6122,25,11,1]
def h487 : List Nat := [20,20,11,1,11,11,11,1,11,11,11,1,3572,20,11,1]
def h488 : List Nat := [3576,28,12,1,12,12,12,1,12,12,12,1,3562,25,12,1]
def h489 : List Nat := [20,20,12,1,12,12,12,1,12,12,12,1,3562,20,12,1]
def h490 : List Nat := [20,20,15,1,15,15,15,1,15,15,15,1,23,20,15,1]
def h491 : List Nat := [5384,13,15,1,13,13,13,1,15,13,15,1,13,13,13,1]
def h492 : List Nat := [17,21,17,1,20,24,20,1,20,23,20,1,17,21,17,1]
def h493 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,15,13,1]
def h494 : List Nat := [21,17,13,1,13,13,13,1,13,13,13,1,9480,20,13,1]
def h495 : List Nat := [10248,27,11,1,11,11,11,1,11,11,11,1,6136,24,11,1]
def h496 : List Nat := [21,17,11,1,11,11,11,1,11,11,11,1,4592,20,11,1]
def h497 : List Nat := [11272,27,12,1,12,12,12,1,12,12,12,1,3562,24,12,1]
def h498 : List Nat := [21,17,12,1,12,12,12,1,12,12,12,1,3560,20,12,1]
def h499 : List Nat := [5355,27,14,1,14,14,14,1,14,14,14,1,6126,24,14,1]
def h500 : List Nat := [5355,13,14,1,13,13,13,1,14,13,14,1,13,13,13,1]
def h501 : List Nat := [6126,11,14,1,11,11,11,1,14,11,14,1,11,11,11,1]
def h502 : List Nat := [3576,12,14,1,12,12,12,1,14,12,14,1,12,12,12,1]
def h503 : List Nat := [9736,17,15,1,15,15,15,1,15,15,15,1,9736,20,15,1]
def h504 : List Nat := [0,0,0,0,13,13,13,1,15,13,15,1,13,13,13,1]
def h505 : List Nat := [14,14,13,1,13,13,13,1,13,13,13,1,27,25,13,1]
def h506 : List Nat := [21,17,13,1,13,13,13,1,13,13,13,1,5384,20,13,1]
def h507 : List Nat := [6126,23,11,1,11,11,11,1,11,11,11,1,6122,25,11,1]
def h508 : List Nat := [3576,23,12,1,12,12,12,1,12,12,12,1,3562,25,12,1]
def h509 : List Nat := [9480,9480,5355,100000,13,25,13,13,13,9480,13,13,3312,25,5355,25]
def h510 : List Nat := [21,17,21,17,13,20,13,13,13,17,13,13,3312,20,100001,20]
def h511 : List Nat := [10248,10248,11,11,11,11,11,11,11,11,11,11,2281,25,11,11]
def h512 : List Nat := [21,17,11,11,11,11,11,11,11,11,11,11,4592,20,11,11]
def h513 : List Nat := [11272,11272,12,12,12,12,12,12,12,12,12,12,3305,25,12,12]
def h514 : List Nat := [21,17,12,12,12,12,12,12,12,12,12,12,3560,20,12,12]
def h515 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,14,14,14,14]
def h516 : List Nat := [10,10,10,10,15,15,15,15,15,15,15,15,9736,20,15,15]
def h517 : List Nat := [9480,100002,15,15,15,13,15,13,15,15,15,15,9480,13,15,13]
def h518 : List Nat := [0,0,0,0,13,1,1,1,13,1,1,1,25,1,1,1]
def h519 : List Nat := [21,1,1,1,13,1,1,1,13,1,1,1,9480,1,1,1]
def h520 : List Nat := [23,1,1,1,11,1,1,1,11,1,1,1,25,1,1,1]
def h521 : List Nat := [2281,1,1,1,11,1,1,1,11,1,1,1,13,1,1,1]
def h522 : List Nat := [23,1,1,1,12,1,1,1,12,1,1,1,25,1,1,1]
def h523 : List Nat := [3305,1,1,1,12,1,1,1,12,1,1,1,13,1,1,1]
def h524 : List Nat := [10,1,1,1,13,1,1,1,13,1,1,1,25,1,1,1]
def h525 : List Nat := [21,1,1,1,13,1,1,1,13,1,1,1,2280,1,1,1]
def h526 : List Nat := [21,1,1,1,12,1,1,1,12,1,1,1,3305,1,1,1]
def h527 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,15,13,13]
def h528 : List Nat := [9736,9736,10,10,10,10,10,10,10,10,10,10,3568,24,10,10]
def h529 : List Nat := [100000,13,10,10,10,10,10,10,10,10,10,10,13,13,10,10]
def h530 : List Nat := [13320,13320,100001,100002,14,24,14,14,14,13320,14,14,7152,24,100003,24]
def h531 : List Nat := [5353,13,100004,13,13,13,13,13,5353,13,14,13,13,13,13,13]
def h532 : List Nat := [6126,10,100005,10,10,10,10,10,3568,10,14,10,10,10,10,10]
def h533 : List Nat := [0,0,0,0,13,13,13,13,15,13,15,13,13,13,13,13]
def h534 : List Nat := [9736,10,15,10,10,10,10,10,15,10,15,10,10,10,10,10]
def h535 : List Nat := [13320,100006,15,15,15,14,15,14,15,15,15,15,13320,14,15,14]
def h536 : List Nat := [2281,2281,11,11,11,11,11,11,11,11,11,11,2282,24,11,11]
def h537 : List Nat := [3305,3305,12,12,12,12,12,12,12,12,12,12,3306,24,12,12]
def h538 : List Nat := [5353,5353,5370,100000,14,24,14,14,14,5353,14,14,5354,24,5370,24]
def h539 : List Nat := [13320,100001,15,15,15,14,15,14,15,15,15,15,13320,14,15,14]
def h540 : List Nat := [21,11,17,11,11,11,11,11,6136,11,18,11,11,11,11,11]
def h541 : List Nat := [21,12,17,12,12,12,12,12,3560,12,18,12,12,12,12,12]
def h542 : List Nat := [21,21,17,17,14,14,18,14,7152,100002,18,18,14,14,17,14]
def h543 : List Nat := [10,10,10,10,15,15,15,15,9480,15,18,15,15,15,15,15]
def h544 : List Nat := [21,1,1,1,11,1,1,1,4592,1,1,1,11,1,1,1]
def h545 : List Nat := [21,1,1,1,12,1,1,1,3560,1,1,1,12,1,1,1]
def h546 : List Nat := [21,1,1,1,14,1,1,1,13320,1,1,1,14,1,1,1]
def h547 : List Nat := [10,1,1,1,15,1,1,1,23,1,1,1,15,1,1,1]
def h548 : List Nat := [3562,1,1,1,12,1,1,1,31,1,1,1,12,1,1,1]
def h549 : List Nat := [21,1,1,1,14,1,1,1,6120,1,1,1,14,1,1,1]
def h550 : List Nat := [21,11,17,1,11,11,11,1,4592,11,18,1,11,11,11,1]
def h551 : List Nat := [21,12,17,1,12,12,12,1,3560,12,18,1,12,12,12,1]
def h552 : List Nat := [21,14,17,1,14,14,14,1,5384,14,18,1,14,14,14,1]
def h553 : List Nat := [15,13,14,1,13,13,13,1,14,13,14,1,13,13,13,1]
def h554 : List Nat := [10,10,10,1,13,13,13,1,15,13,15,1,13,13,13,1]
def h555 : List Nat := [15,1,1,1,13,1,1,1,14,1,1,1,13,1,1,1]
def h556 : List Nat := [23,1,1,1,10,1,1,1,10,1,1,1,24,1,1,1]
def h557 : List Nat := [100000,1,1,1,10,1,1,1,10,1,1,1,13,1,1,1]
def h558 : List Nat := [23,1,1,1,11,1,1,1,11,1,1,1,100001,1,1,1]
def h559 : List Nat := [26,1,1,1,11,1,1,1,11,1,1,1,13,1,1,1]
def h560 : List Nat := [27,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h561 : List Nat := [17,1,1,1,10,1,1,1,10,1,1,1,17,1,1,1]
def h562 : List Nat := [21,1,1,1,12,1,1,1,7160,1,1,1,12,1,1,1]
def h563 : List Nat := [15,15,13,1,13,13,13,1,13,13,13,1,14,14,13,1]
def h564 : List Nat := [17,24,10,1,10,10,10,1,10,10,10,1,17,24,10,1]
def h565 : List Nat := [24,24,11,1,11,11,11,1,11,11,11,1,10248,24,11,1]
def h566 : List Nat := [2283,10,11,1,10,10,10,1,11,10,11,1,10,10,10,1]
def h567 : List Nat := [24,24,12,1,12,12,12,1,12,12,12,1,11272,24,12,1]
def h568 : List Nat := [3307,10,12,1,10,10,10,1,12,10,12,1,10,10,10,1]
def h569 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,13320,24,14,1]
def h570 : List Nat := [5368,13,14,1,13,13,13,1,14,13,14,1,13,13,13,1]
def h571 : List Nat := [6126,10,14,1,10,10,10,1,14,10,14,1,10,10,10,1]
def h572 : List Nat := [13,13,13,1,14,14,14,1,13,13,13,1,13,13,13,1]
def h573 : List Nat := [13304,14,15,1,14,14,14,1,13,13,13,1,14,14,14,1]
def h574 : List Nat := [14,14,13,1,13,13,13,1,13,13,13,1,9449,25,13,1]
def h575 : List Nat := [9736,23,10,1,10,10,10,1,10,10,10,1,3568,25,10,1]
def h576 : List Nat := [9736,23,10,1,10,10,10,1,10,10,10,1,3568,24,10,1]
def h577 : List Nat := [100000,13,10,1,10,10,10,1,10,10,10,1,13,13,10,1]
def h578 : List Nat := [13,13,13,1,14,14,14,1,14,14,14,1,13304,24,14,1]
def h579 : List Nat := [100001,13,14,1,13,13,13,1,14,13,14,1,13,13,13,1]
def h580 : List Nat := [100002,10,14,1,10,10,10,1,14,10,14,1,10,10,10,1]
def h581 : List Nat := [9480,9480,100000,100001,13,25,13,13,13,9480,13,13,3312,25,100002,25]
def h582 : List Nat := [9736,9736,10,10,10,10,10,10,10,10,10,10,3568,25,10,10]
def h583 : List Nat := [2286,100003,10,10,10,10,10,10,10,10,10,10,3568,13,10,10]
def h584 : List Nat := [11272,11272,12,12,12,12,12,12,12,12,12,12,3562,25,12,12]
def h585 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,15,15,14,14]
def h586 : List Nat := [5368,100004,14,14,14,13,14,13,14,14,14,14,5368,13,14,13]
def h587 : List Nat := [100005,10,14,10,10,10,10,10,14,10,14,10,10,10,10,10]
def h588 : List Nat := [9480,100006,15,15,15,13,15,13,15,15,15,15,9480,13,15,13]
def h589 : List Nat := [0,0,0,0,14,14,14,14,15,14,15,14,14,14,14,14]
def h590 : List Nat := [10,10,10,1,14,14,14,1,15,14,15,1,14,14,14,1]
def h591 : List Nat := [10,1,1,1,14,1,1,1,15,1,1,1,14,1,1,1]
def h592 : List Nat := [23,1,1,1,10,1,1,1,10,1,1,1,25,1,1,1]
def h593 : List Nat := [30,1,1,1,10,1,1,1,11,1,1,1,10,1,1,1]
def h594 : List Nat := [30,1,1,1,10,1,1,1,12,1,1,1,10,1,1,1]
def h595 : List Nat := [100001,1,1,1,10,1,1,1,14,1,1,1,10,1,1,1]
def h596 : List Nat := [29,1,1,1,11,1,1,1,14,1,1,1,11,1,1,1]
def h597 : List Nat := [0,0,0,0,14,1,1,1,15,1,1,1,14,1,1,1]
def h598 : List Nat := [100000,1,1,1,10,1,1,1,14,1,1,1,10,1,1,1]
def h599 : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,9480,25,13,1]
def h600 : List Nat := [17,25,10,1,10,10,10,1,10,10,10,1,17,25,10,1]
def h601 : List Nat := [2286,13,10,1,10,10,10,1,10,10,10,1,13,13,10,1]
def h602 : List Nat := [25,25,11,1,11,11,11,1,11,11,11,1,10248,25,11,1]
def h603 : List Nat := [6138,10,11,1,10,10,10,1,11,10,11,1,10,10,10,1]
def h604 : List Nat := [25,25,12,1,12,12,12,1,12,12,12,1,11272,25,12,1]
def h605 : List Nat := [15,15,14,1,13,13,13,1,13,13,13,1,13,13,13,1]
def h606 : List Nat := [5353,13,14,1,13,13,13,1,14,13,14,1,13,13,13,1]
def h607 : List Nat := [14,14,14,1,13,13,13,1,13,13,13,1,13,13,13,1]
def h608 : List Nat := [9449,13,15,1,13,13,13,1,14,13,14,1,13,13,13,1]
end Edge122852.CertificateData
open Edge122852.CertificateData
namespace Edge122852.Checker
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

end Edge122852.Checker

namespace Edge122852.Checker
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
end Edge122852.Checker

namespace Edge122852.LowerBounds.Treeg6
open Edge122852.Checker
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
end Edge122852.LowerBounds.Treeg6

namespace Edge122852.LowerBounds.Treeg28
open Edge122852.Checker
open Engine
def M : Word := 65535
def G : Word := 65256
def R : List Word := [43690,52428,61680,65280]
def W : List Witness := [(43690,3,2),(52428,3,1),(61680,5,1),(65280,9,1)]
def cuts : List Bound := [(21845,[17476,20560,21760],4,21568),(13107,[8738,12336,13056],4,12832),(3855,[2570,3084,3840],4,3592),(255,[170,204,240],4,232),(43690,[34952,41120,43520],2,43688),(52428,[34952,49344,52224],2,52424),(61680,[41120,49344,61440],2,61664),(65280,[43520,52224,61440],2,65024),(4369,[4112,4352],1,4096),(17476,[16448,17408],1,17472),(8738,[8224,8704],1,8736),(1285,[1028,1280],1,1024),(20560,[16448,20480],1,20544),(2570,[2056,2560],1,2568),(85,[68,80],1,64),(21760,[17408,20480],1,21504),(170,[136,160],1,168),(771,[514,768],1,512),(12336,[8224,12288],1,12320),(3084,[2056,3072],1,3080),(51,[34,48],1,32),(13056,[8704,12288],1,12800),(204,[136,192],1,200),(15,[10,12],1,8),(3840,[2560,3072],1,3584),(240,[160,192],1,224)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (6,[21845,13107,3855,255],[])
def S1 : RowState := (5,[4369,21845,13107,3855,255],[(4369,21845,13107)])
def S2 : RowState := (4,[257,21845,13107,3855,255],[(257,4369,3855),(4369,21845,13107)])
def S3 : RowState := (3,[254,21845,13107,3855],[(254,257,255),(257,4369,3855),(4369,21845,13107)])
def S4 : RowState := (4,[3598,21845,13107,3855,255],[(3598,4369,3855),(4369,21845,13107)])
def S5 : RowState := (4,[1285,4369,13107,3855,255],[(1285,21845,3855),(4369,21845,13107)])
def S6 : RowState := (3,[771,1285,4369,255],[(771,13107,3855),(1285,21845,3855),(4369,21845,13107)])
def S7 : RowState := (4,[771,4369,21845,3855,255],[(771,13107,3855),(4369,21845,13107)])
def S8 : RowState := (3,[771,1285,4369,255],[(1285,21845,3855),(771,13107,3855),(4369,21845,13107)])
def S9 : RowState := (4,[17,21845,13107,3855,255],[(17,4369,255),(4369,21845,13107)])
def S10 : RowState := (3,[3854,21845,13107,255],[(3854,17,3855),(17,4369,255),(4369,21845,13107)])
def S11 : RowState := (4,[238,21845,13107,3855,255],[(238,4369,255),(4369,21845,13107)])
def S12 : RowState := (4,[85,4369,13107,3855,255],[(85,21845,255),(4369,21845,13107)])
def S13 : RowState := (3,[51,85,4369,3855],[(51,13107,255),(85,21845,255),(4369,21845,13107)])
def S14 : RowState := (4,[51,4369,21845,3855,255],[(51,13107,255),(4369,21845,13107)])
def S15 : RowState := (3,[51,85,4369,3855],[(85,21845,255),(51,13107,255),(4369,21845,13107)])
def S16 : RowState := (5,[1285,21845,13107,3855,255],[(1285,21845,3855)])
def S17 : RowState := (4,[257,21845,13107,3855,255],[(257,1285,13107),(1285,21845,3855)])
def S18 : RowState := (3,[254,21845,13107,3855],[(254,257,255),(257,1285,13107),(1285,21845,3855)])
def S19 : RowState := (4,[12850,21845,13107,3855,255],[(12850,1285,13107),(1285,21845,3855)])
def S20 : RowState := (4,[1285,4369,13107,3855,255],[(4369,21845,13107),(1285,21845,3855)])
def S21 : RowState := (3,[771,1285,4369,255],[(771,13107,3855),(4369,21845,13107),(1285,21845,3855)])
def S22 : RowState := (4,[771,1285,21845,13107,255],[(771,13107,3855),(1285,21845,3855)])
def S23 : RowState := (3,[771,1285,255,4369],[(4369,21845,13107),(771,13107,3855),(1285,21845,3855)])
def S24 : RowState := (4,[5,21845,13107,3855,255],[(5,1285,255),(1285,21845,3855)])
def S25 : RowState := (3,[13106,21845,3855,255],[(13106,5,13107),(5,1285,255),(1285,21845,3855)])
def S26 : RowState := (4,[250,21845,13107,3855,255],[(250,1285,255),(1285,21845,3855)])
def S27 : RowState := (4,[85,1285,13107,3855,255],[(85,21845,255),(1285,21845,3855)])
def S28 : RowState := (3,[15,85,1285,13107],[(15,3855,255),(85,21845,255),(1285,21845,3855)])
def S29 : RowState := (4,[15,1285,21845,13107,255],[(15,3855,255),(1285,21845,3855)])
def S30 : RowState := (3,[15,85,1285,13107],[(85,21845,255),(15,3855,255),(1285,21845,3855)])
def S31 : RowState := (5,[771,21845,13107,3855,255],[(771,13107,3855)])
def S32 : RowState := (4,[257,21845,13107,3855,255],[(257,771,21845),(771,13107,3855)])
def S33 : RowState := (3,[254,21845,13107,3855],[(254,257,255),(257,771,21845),(771,13107,3855)])
def S34 : RowState := (4,[21588,21845,13107,3855,255],[(21588,771,21845),(771,13107,3855)])
def S35 : RowState := (4,[771,4369,21845,3855,255],[(4369,21845,13107),(771,13107,3855)])
def S36 : RowState := (3,[771,1285,4369,255],[(1285,21845,3855),(4369,21845,13107),(771,13107,3855)])
def S37 : RowState := (4,[771,1285,21845,13107,255],[(1285,21845,3855),(771,13107,3855)])
def S38 : RowState := (3,[771,1285,255,4369],[(4369,21845,13107),(1285,21845,3855),(771,13107,3855)])
def S39 : RowState := (4,[3,21845,13107,3855,255],[(3,771,255),(771,13107,3855)])
def S40 : RowState := (3,[13107,3855,255,21844],[(21844,3,21845),(3,771,255),(771,13107,3855)])
def S41 : RowState := (4,[252,21845,13107,3855,255],[(252,771,255),(771,13107,3855)])
def S42 : RowState := (4,[51,771,21845,3855,255],[(51,13107,255),(771,13107,3855)])
def S43 : RowState := (3,[15,51,771,21845],[(15,3855,255),(51,13107,255),(771,13107,3855)])
def S44 : RowState := (4,[15,771,21845,13107,255],[(15,3855,255),(771,13107,3855)])
def S45 : RowState := (3,[15,51,771,21845],[(51,13107,255),(15,3855,255),(771,13107,3855)])
def S46 : RowState := (5,[85,21845,13107,3855,255],[(85,21845,255)])
def S47 : RowState := (4,[17,21845,13107,3855,255],[(17,85,13107),(85,21845,255)])
def S48 : RowState := (3,[3854,21845,13107,255],[(3854,17,3855),(17,85,13107),(85,21845,255)])
def S49 : RowState := (4,[13090,21845,13107,3855,255],[(13090,85,13107),(85,21845,255)])
def S50 : RowState := (4,[85,4369,13107,3855,255],[(4369,21845,13107),(85,21845,255)])
def S51 : RowState := (3,[51,85,4369,3855],[(51,13107,255),(4369,21845,13107),(85,21845,255)])
def S52 : RowState := (4,[5,21845,13107,3855,255],[(5,85,3855),(85,21845,255)])
def S53 : RowState := (3,[13106,21845,3855,255],[(13106,5,13107),(5,85,3855),(85,21845,255)])
def S54 : RowState := (4,[3850,21845,13107,3855,255],[(3850,85,3855),(85,21845,255)])
def S55 : RowState := (4,[85,1285,13107,3855,255],[(1285,21845,3855),(85,21845,255)])
def S56 : RowState := (3,[15,85,1285,13107],[(15,3855,255),(1285,21845,3855),(85,21845,255)])
def S57 : RowState := (4,[51,85,21845,13107,3855],[(51,13107,255),(85,21845,255)])
def S58 : RowState := (3,[51,85,3855,4369],[(4369,21845,13107),(51,13107,255),(85,21845,255)])
def S59 : RowState := (4,[15,85,21845,13107,3855],[(15,3855,255),(85,21845,255)])
def S60 : RowState := (3,[15,85,1285,13107],[(1285,21845,3855),(15,3855,255),(85,21845,255)])
def S61 : RowState := (5,[51,21845,13107,3855,255],[(51,13107,255)])
def S62 : RowState := (4,[17,21845,13107,3855,255],[(17,51,21845),(51,13107,255)])
def S63 : RowState := (3,[3854,21845,13107,255],[(3854,17,3855),(17,51,21845),(51,13107,255)])
def S64 : RowState := (4,[21828,21845,13107,3855,255],[(21828,51,21845),(51,13107,255)])
def S65 : RowState := (4,[51,4369,21845,3855,255],[(4369,21845,13107),(51,13107,255)])
def S66 : RowState := (3,[51,85,4369,3855],[(85,21845,255),(4369,21845,13107),(51,13107,255)])
def S67 : RowState := (4,[3,21845,13107,3855,255],[(3,51,3855),(51,13107,255)])
def S68 : RowState := (3,[13107,3855,255,21844],[(21844,3,21845),(3,51,3855),(51,13107,255)])
def S69 : RowState := (4,[3852,21845,13107,3855,255],[(3852,51,3855),(51,13107,255)])
def S70 : RowState := (4,[51,771,21845,3855,255],[(771,13107,3855),(51,13107,255)])
def S71 : RowState := (3,[15,51,771,21845],[(15,3855,255),(771,13107,3855),(51,13107,255)])
def S72 : RowState := (4,[51,85,21845,13107,3855],[(85,21845,255),(51,13107,255)])
def S73 : RowState := (3,[51,85,3855,4369],[(4369,21845,13107),(85,21845,255),(51,13107,255)])
def S74 : RowState := (4,[15,51,21845,13107,3855],[(15,3855,255),(51,13107,255)])
def S75 : RowState := (3,[15,51,771,21845],[(771,13107,3855),(15,3855,255),(51,13107,255)])
def S76 : RowState := (5,[15,21845,13107,3855,255],[(15,3855,255)])
def S77 : RowState := (4,[5,21845,13107,3855,255],[(5,15,21845),(15,3855,255)])
def S78 : RowState := (3,[13106,21845,3855,255],[(13106,5,13107),(5,15,21845),(15,3855,255)])
def S79 : RowState := (4,[21840,21845,13107,3855,255],[(21840,15,21845),(15,3855,255)])
def S80 : RowState := (4,[3,21845,13107,3855,255],[(3,15,13107),(15,3855,255)])
def S81 : RowState := (3,[13107,3855,255,21844],[(21844,3,21845),(3,15,13107),(15,3855,255)])
def S82 : RowState := (4,[13104,21845,13107,3855,255],[(13104,15,13107),(15,3855,255)])
def S83 : RowState := (4,[15,1285,21845,13107,255],[(1285,21845,3855),(15,3855,255)])
def S84 : RowState := (3,[15,85,1285,13107],[(85,21845,255),(1285,21845,3855),(15,3855,255)])
def S85 : RowState := (4,[15,771,21845,13107,255],[(771,13107,3855),(15,3855,255)])
def S86 : RowState := (3,[15,51,771,21845],[(51,13107,255),(771,13107,3855),(15,3855,255)])
def S87 : RowState := (4,[15,85,21845,13107,3855],[(85,21845,255),(15,3855,255)])
def S88 : RowState := (3,[15,85,1285,13107],[(1285,21845,3855),(85,21845,255),(15,3855,255)])
def S89 : RowState := (4,[15,51,21845,13107,3855],[(51,13107,255),(15,3855,255)])
def S90 : RowState := (3,[15,51,771,21845],[(771,13107,3855),(51,13107,255),(15,3855,255)])
def D90 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed90 (known : KnownBin cuts) : ¬BinViable M G S90 := by
  apply byPair_ok (h:=#[h40,h73,h168,h169,h164,h170]) known masks (dest:=D90)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D89 : Nat → RowState → Bool
  | 0,s => s==S90
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed89 (known : KnownBin cuts) : ¬BinViable M G S89 := by
  apply byPair_ok (h:=#[h40,h212,h213,h41,h189,h214,h189,h43,h215,h44]) known masks (dest:=D89)
  · intro i s h
    unfold D89 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed90 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D88 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed88 (known : KnownBin cuts) : ¬BinViable M G S88 := by
  apply byPair_ok (h:=#[h50,h81,h132,h133,h125,h134]) known masks (dest:=D88)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D87 : Nat → RowState → Bool
  | 0,s => s==S88
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed87 (known : KnownBin cuts) : ¬BinViable M G S87 := by
  apply byPair_ok (h:=#[h50,h54,h189,h193,h194,h38,h189,h56,h57,h195]) known masks (dest:=D87)
  · intro i s h
    unfold D87 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed88 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D86 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed86 (known : KnownBin cuts) : ¬BinViable M G S86 := by
  apply byPair_ok (h:=#[h40,h73,h168,h169,h164,h170]) known masks (dest:=D86)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D85 : Nat → RowState → Bool
  | 0,s => s==S86
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed85 (known : KnownBin cuts) : ¬BinViable M G S85 := by
  apply byPair_ok (h:=#[h73,h169,h171,h74,h105,h172,h105,h78,h173,h79]) known masks (dest:=D85)
  · intro i s h
    unfold D85 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed86 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D84 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed84 (known : KnownBin cuts) : ¬BinViable M G S84 := by
  apply byPair_ok (h:=#[h50,h81,h132,h133,h125,h134]) known masks (dest:=D84)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D83 : Nat → RowState → Bool
  | 0,s => s==S84
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed83 (known : KnownBin cuts) : ¬BinViable M G S83 := by
  apply byPair_ok (h:=#[h81,h85,h105,h133,h135,h69,h105,h87,h88,h89]) known masks (dest:=D83)
  · intro i s h
    unfold D83 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed84 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D82 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed82 (known : KnownBin cuts) : ¬BinViable M G S82 := by
  apply byPair_ok (h:=#[h230,h225,h30,h231,h232,h233,h234,h235,h233,h153]) known masks (dest:=D82)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D81 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed81 (known : KnownBin cuts) : ¬BinViable M G S81 := by
  apply byPair_ok (h:=#[h151,h152,h153,h154,h155,h156]) known masks (dest:=D81)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D80 : Nat → RowState → Bool
  | 0,s => s==S81
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed80 (known : KnownBin cuts) : ¬BinViable M G S80 := by
  apply byPair_ok (h:=#[h150,h112,h30,h60,h31,h151,h19,h66,h152,h153]) known masks (dest:=D80)
  · intro i s h
    unfold D80 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed81 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D79 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed79 (known : KnownBin cuts) : ¬BinViable M G S79 := by
  apply byPair_ok (h:=#[h225,h226,h26,h203,h227,h228,h146,h227,h229,h116]) known masks (dest:=D79)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D78 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed78 (known : KnownBin cuts) : ¬BinViable M G S78 := by
  apply byPair_ok (h:=#[h29,h117,h114,h118,h115,h116]) known masks (dest:=D78)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D77 : Nat → RowState → Bool
  | 0,s => s==S78
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed77 (known : KnownBin cuts) : ¬BinViable M G S77 := by
  apply byPair_ok (h:=#[h112,h113,h26,h61,h114,h31,h20,h115,h66,h116]) known masks (dest:=D77)
  · intro i s h
    unfold D77 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed78 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D76 : Nat → RowState → Bool
  | 0,s => s==S77
  | 1,s => s==S79
  | 2,s => s==S80
  | 3,s => s==S82
  | 4,s => s==S83
  | 5,s => s==S85
  | 6,s => s==S87
  | 7,s => s==S89
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed76 (known : KnownBin cuts) : ¬BinViable M G S76 := by
  apply byPair_ok (h:=#[h216,h217,h218,h219,h220,h221,h222,h201,h223,h224]) known masks (dest:=D76)
  · intro i s h
    unfold D76 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed77 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed79 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed80 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed82 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed83 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed85 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed87 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed89 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D75 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed75 (known : KnownBin cuts) : ¬BinViable M G S75 := by
  apply byPair_ok (h:=#[h40,h73,h168,h169,h164,h170]) known masks (dest:=D75)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D74 : Nat → RowState → Bool
  | 0,s => s==S75
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed74 (known : KnownBin cuts) : ¬BinViable M G S74 := by
  apply byPair_ok (h:=#[h40,h212,h213,h41,h189,h214,h189,h43,h215,h44]) known masks (dest:=D74)
  · intro i s h
    unfold D74 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed75 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D73 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed73 (known : KnownBin cuts) : ¬BinViable M G S73 := by
  apply byPair_ok (h:=#[h49,h83,h75,h81,h82,h192]) known masks (dest:=D73)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D72 : Nat → RowState → Bool
  | 0,s => s==S73
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed72 (known : KnownBin cuts) : ¬BinViable M G S72 := by
  apply byPair_ok (h:=#[h49,h104,h189,h189,h106,h107,h190,h191,h102,h110]) known masks (dest:=D72)
  · intro i s h
    unfold D72 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed73 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D71 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed71 (known : KnownBin cuts) : ¬BinViable M G S71 := by
  apply byPair_ok (h:=#[h40,h73,h168,h169,h164,h170]) known masks (dest:=D71)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D70 : Nat → RowState → Bool
  | 0,s => s==S71
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed70 (known : KnownBin cuts) : ¬BinViable M G S70 := by
  apply byPair_ok (h:=#[h124,h164,h165,h127,h55,h166,h55,h129,h167,h131]) known masks (dest:=D70)
  · intro i s h
    unfold D70 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed71 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D69 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed69 (known : KnownBin cuts) : ¬BinViable M G S69 := by
  apply byPair_ok (h:=#[h206,h207,h208,h145,h31,h209,h160,h210,h152,h211]) known masks (dest:=D69)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D68 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed68 (known : KnownBin cuts) : ¬BinViable M G S68 := by
  apply byPair_ok (h:=#[h151,h152,h153,h154,h155,h156]) known masks (dest:=D68)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D67 : Nat → RowState → Bool
  | 0,s => s==S68
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed67 (known : KnownBin cuts) : ¬BinViable M G S67 := by
  apply byPair_ok (h:=#[h150,h112,h30,h60,h31,h151,h19,h66,h152,h153]) known masks (dest:=D67)
  · intro i s h
    unfold D67 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed68 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D66 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed66 (known : KnownBin cuts) : ¬BinViable M G S66 := by
  apply byPair_ok (h:=#[h49,h81,h82,h83,h75,h84]) known masks (dest:=D66)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D65 : Nat → RowState → Bool
  | 0,s => s==S66
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed65 (known : KnownBin cuts) : ¬BinViable M G S65 := by
  apply byPair_ok (h:=#[h81,h85,h55,h83,h86,h69,h55,h87,h88,h89]) known masks (dest:=D65)
  · intro i s h
    unfold D65 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed66 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D64 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed64 (known : KnownBin cuts) : ¬BinViable M G S64 := by
  apply byPair_ok (h:=#[h145,h203,h147,h204,h26,h110,h148,h147,h65,h205]) known masks (dest:=D64)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D63 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed63 (known : KnownBin cuts) : ¬BinViable M G S63 := by
  apply byPair_ok (h:=#[h29,h30,h62,h67,h64,h65]) known masks (dest:=D63)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D62 : Nat → RowState → Bool
  | 0,s => s==S63
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed62 (known : KnownBin cuts) : ¬BinViable M G S62 := by
  apply byPair_ok (h:=#[h60,h61,h62,h63,h26,h27,h22,h64,h65,h66]) known masks (dest:=D62)
  · intro i s h
    unfold D62 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed63 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D61 : Nat → RowState → Bool
  | 0,s => s==S62
  | 1,s => s==S64
  | 2,s => s==S65
  | 3,s => s==S67
  | 4,s => s==S69
  | 5,s => s==S70
  | 6,s => s==S72
  | 7,s => s==S74
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed61 (known : KnownBin cuts) : ¬BinViable M G S61 := by
  apply byPair_ok (h:=#[h196,h197,h138,h198,h199,h200,h139,h201,h202,h181]) known masks (dest:=D61)
  · intro i s h
    unfold D61 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed62 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed64 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed65 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed67 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed69 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed70 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed72 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed74 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D60 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed60 (known : KnownBin cuts) : ¬BinViable M G S60 := by
  apply byPair_ok (h:=#[h50,h81,h132,h133,h125,h134]) known masks (dest:=D60)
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
  apply byPair_ok (h:=#[h50,h54,h189,h193,h194,h38,h189,h56,h57,h195]) known masks (dest:=D59)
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
  apply byPair_ok (h:=#[h49,h83,h75,h81,h82,h192]) known masks (dest:=D58)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D57 : Nat → RowState → Bool
  | 0,s => s==S58
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed57 (known : KnownBin cuts) : ¬BinViable M G S57 := by
  apply byPair_ok (h:=#[h49,h104,h189,h189,h106,h107,h190,h191,h102,h110]) known masks (dest:=D57)
  · intro i s h
    unfold D57 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed58 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D56 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed56 (known : KnownBin cuts) : ¬BinViable M G S56 := by
  apply byPair_ok (h:=#[h50,h81,h132,h133,h125,h134]) known masks (dest:=D56)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D55 : Nat → RowState → Bool
  | 0,s => s==S56
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed55 (known : KnownBin cuts) : ¬BinViable M G S55 := by
  apply byPair_ok (h:=#[h124,h125,h126,h127,h42,h128,h42,h129,h130,h131]) known masks (dest:=D55)
  · intro i s h
    unfold D55 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed56 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D54 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed54 (known : KnownBin cuts) : ¬BinViable M G S54 := by
  apply byPair_ok (h:=#[h185,h186,h38,h34,h35,h31,h121,h115,h187,h188]) known masks (dest:=D54)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D53 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed53 (known : KnownBin cuts) : ¬BinViable M G S53 := by
  apply byPair_ok (h:=#[h29,h117,h114,h118,h115,h116]) known masks (dest:=D53)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D52 : Nat → RowState → Bool
  | 0,s => s==S53
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed52 (known : KnownBin cuts) : ¬BinViable M G S52 := by
  apply byPair_ok (h:=#[h112,h113,h26,h61,h114,h31,h20,h115,h66,h116]) known masks (dest:=D52)
  · intro i s h
    unfold D52 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed53 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D51 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed51 (known : KnownBin cuts) : ¬BinViable M G S51 := by
  apply byPair_ok (h:=#[h49,h81,h82,h83,h75,h84]) known masks (dest:=D51)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D50 : Nat → RowState → Bool
  | 0,s => s==S51
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed50 (known : KnownBin cuts) : ¬BinViable M G S50 := by
  apply byPair_ok (h:=#[h73,h74,h42,h75,h76,h77,h42,h78,h79,h80]) known masks (dest:=D50)
  · intro i s h
    unfold D50 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed51 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D49 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed49 (known : KnownBin cuts) : ¬BinViable M G S49 := by
  apply byPair_ok (h:=#[h182,h34,h99,h183,h102,h27,h33,h64,h100,h184]) known masks (dest:=D49)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D48 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed48 (known : KnownBin cuts) : ¬BinViable M G S48 := by
  apply byPair_ok (h:=#[h29,h30,h62,h67,h64,h65]) known masks (dest:=D48)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D47 : Nat → RowState → Bool
  | 0,s => s==S48
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed47 (known : KnownBin cuts) : ¬BinViable M G S47 := by
  apply byPair_ok (h:=#[h60,h61,h62,h63,h26,h27,h22,h64,h65,h66]) known masks (dest:=D47)
  · intro i s h
    unfold D47 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed48 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D46 : Nat → RowState → Bool
  | 0,s => s==S47
  | 1,s => s==S49
  | 2,s => s==S50
  | 3,s => s==S52
  | 4,s => s==S54
  | 5,s => s==S55
  | 6,s => s==S57
  | 7,s => s==S59
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed46 (known : KnownBin cuts) : ¬BinViable M G S46 := by
  apply byPair_ok (h:=#[h174,h175,h92,h176,h177,h178,h10,h179,h180,h181]) known masks (dest:=D46)
  · intro i s h
    unfold D46 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed47 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed49 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed50 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed52 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed54 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed55 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed57 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed59 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D45 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed45 (known : KnownBin cuts) : ¬BinViable M G S45 := by
  apply byPair_ok (h:=#[h40,h73,h168,h169,h164,h170]) known masks (dest:=D45)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D44 : Nat → RowState → Bool
  | 0,s => s==S45
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed44 (known : KnownBin cuts) : ¬BinViable M G S44 := by
  apply byPair_ok (h:=#[h73,h169,h171,h74,h105,h172,h105,h78,h173,h79]) known masks (dest:=D44)
  · intro i s h
    unfold D44 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed45 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D43 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed43 (known : KnownBin cuts) : ¬BinViable M G S43 := by
  apply byPair_ok (h:=#[h40,h73,h168,h169,h164,h170]) known masks (dest:=D43)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D42 : Nat → RowState → Bool
  | 0,s => s==S43
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed42 (known : KnownBin cuts) : ¬BinViable M G S42 := by
  apply byPair_ok (h:=#[h124,h164,h165,h127,h55,h166,h55,h129,h167,h131]) known masks (dest:=D42)
  · intro i s h
    unfold D42 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed43 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D41 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed41 (known : KnownBin cuts) : ¬BinViable M G S41 := by
  apply byPair_ok (h:=#[h157,h158,h159,h160,h161,h151,h145,h66,h162,h163]) known masks (dest:=D41)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D40 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed40 (known : KnownBin cuts) : ¬BinViable M G S40 := by
  apply byPair_ok (h:=#[h151,h152,h153,h154,h155,h156]) known masks (dest:=D40)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D39 : Nat → RowState → Bool
  | 0,s => s==S40
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed39 (known : KnownBin cuts) : ¬BinViable M G S39 := by
  apply byPair_ok (h:=#[h150,h112,h30,h60,h31,h151,h19,h66,h152,h153]) known masks (dest:=D39)
  · intro i s h
    unfold D39 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed40 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D38 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed38 (known : KnownBin cuts) : ¬BinViable M G S38 := by
  apply byPair_ok (h:=#[h49,h52,h45,h50,h51,h111]) known masks (dest:=D38)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D37 : Nat → RowState → Bool
  | 0,s => s==S38
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed37 (known : KnownBin cuts) : ¬BinViable M G S37 := by
  apply byPair_ok (h:=#[h49,h104,h105,h105,h106,h107,h108,h109,h102,h110]) known masks (dest:=D37)
  · intro i s h
    unfold D37 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed38 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D36 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed36 (known : KnownBin cuts) : ¬BinViable M G S36 := by
  apply byPair_ok (h:=#[h49,h50,h51,h52,h45,h53]) known masks (dest:=D36)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D35 : Nat → RowState → Bool
  | 0,s => s==S36
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed35 (known : KnownBin cuts) : ¬BinViable M G S35 := by
  apply byPair_ok (h:=#[h50,h54,h55,h55,h56,h57,h52,h58,h38,h59]) known masks (dest:=D35)
  · intro i s h
    unfold D35 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed36 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D34 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed34 (known : KnownBin cuts) : ¬BinViable M G S34 := by
  apply byPair_ok (h:=#[h145,h146,h147,h148,h147,h24,h149,h26,h110,h59]) known masks (dest:=D34)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D33 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed33 (known : KnownBin cuts) : ¬BinViable M G S33 := by
  apply byPair_ok (h:=#[h29,h30,h21,h31,h23,h24]) known masks (dest:=D33)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D32 : Nat → RowState → Bool
  | 0,s => s==S33
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed32 (known : KnownBin cuts) : ¬BinViable M G S32 := by
  apply byPair_ok (h:=#[h19,h20,h21,h22,h23,h24,h25,h26,h27,h28]) known masks (dest:=D32)
  · intro i s h
    unfold D32 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed33 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D31 : Nat → RowState → Bool
  | 0,s => s==S32
  | 1,s => s==S34
  | 2,s => s==S35
  | 3,s => s==S37
  | 4,s => s==S39
  | 5,s => s==S41
  | 6,s => s==S42
  | 7,s => s==S44
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed31 (known : KnownBin cuts) : ¬BinViable M G S31 := by
  apply byPair_ok (h:=#[h136,h137,h138,h139,h140,h141,h142,h143,h144,h97]) known masks (dest:=D31)
  · intro i s h
    unfold D31 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed32 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed34 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed35 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed37 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed39 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed41 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed42 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed44 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D30 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed30 (known : KnownBin cuts) : ¬BinViable M G S30 := by
  apply byPair_ok (h:=#[h50,h81,h132,h133,h125,h134]) known masks (dest:=D30)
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
  apply byPair_ok (h:=#[h81,h85,h105,h133,h135,h69,h105,h87,h88,h89]) known masks (dest:=D29)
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
  apply byPair_ok (h:=#[h50,h81,h132,h133,h125,h134]) known masks (dest:=D28)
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
  apply byPair_ok (h:=#[h124,h125,h126,h127,h42,h128,h42,h129,h130,h131]) known masks (dest:=D27)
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
  apply byPair_ok (h:=#[h119,h120,h69,h121,h114,h122,h34,h71,h66,h123]) known masks (dest:=D26)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D25 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed25 (known : KnownBin cuts) : ¬BinViable M G S25 := by
  apply byPair_ok (h:=#[h29,h117,h114,h118,h115,h116]) known masks (dest:=D25)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D24 : Nat → RowState → Bool
  | 0,s => s==S25
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed24 (known : KnownBin cuts) : ¬BinViable M G S24 := by
  apply byPair_ok (h:=#[h112,h113,h26,h61,h114,h31,h20,h115,h66,h116]) known masks (dest:=D24)
  · intro i s h
    unfold D24 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed25 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D23 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed23 (known : KnownBin cuts) : ¬BinViable M G S23 := by
  apply byPair_ok (h:=#[h49,h52,h45,h50,h51,h111]) known masks (dest:=D23)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D22 : Nat → RowState → Bool
  | 0,s => s==S23
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed22 (known : KnownBin cuts) : ¬BinViable M G S22 := by
  apply byPair_ok (h:=#[h49,h104,h105,h105,h106,h107,h108,h109,h102,h110]) known masks (dest:=D22)
  · intro i s h
    unfold D22 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed23 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D21 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed21 (known : KnownBin cuts) : ¬BinViable M G S21 := by
  apply byPair_ok (h:=#[h49,h50,h51,h52,h45,h53]) known masks (dest:=D21)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D20 : Nat → RowState → Bool
  | 0,s => s==S21
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed20 (known : KnownBin cuts) : ¬BinViable M G S20 := by
  apply byPair_ok (h:=#[h40,h41,h42,h42,h43,h44,h45,h46,h47,h48]) known masks (dest:=D20)
  · intro i s h
    unfold D20 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed21 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D19 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed19 (known : KnownBin cuts) : ¬BinViable M G S19 := by
  apply byPair_ok (h:=#[h98,h34,h99,h33,h23,h100,h101,h102,h27,h103]) known masks (dest:=D19)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D18 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed18 (known : KnownBin cuts) : ¬BinViable M G S18 := by
  apply byPair_ok (h:=#[h29,h30,h21,h31,h23,h24]) known masks (dest:=D18)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D17 : Nat → RowState → Bool
  | 0,s => s==S18
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed17 (known : KnownBin cuts) : ¬BinViable M G S17 := by
  apply byPair_ok (h:=#[h19,h20,h21,h22,h23,h24,h25,h26,h27,h28]) known masks (dest:=D17)
  · intro i s h
    unfold D17 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed18 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D16 : Nat → RowState → Bool
  | 0,s => s==S17
  | 1,s => s==S19
  | 2,s => s==S20
  | 3,s => s==S22
  | 4,s => s==S24
  | 5,s => s==S26
  | 6,s => s==S27
  | 7,s => s==S29
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed16 (known : KnownBin cuts) : ¬BinViable M G S16 := by
  apply byPair_ok (h:=#[h90,h91,h92,h10,h93,h94,h95,h16,h96,h97]) known masks (dest:=D16)
  · intro i s h
    unfold D16 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed17 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed19 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed20 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed22 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed24 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed26 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed27 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed29 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D15 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed15 (known : KnownBin cuts) : ¬BinViable M G S15 := by
  apply byPair_ok (h:=#[h49,h81,h82,h83,h75,h84]) known masks (dest:=D15)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D14 : Nat → RowState → Bool
  | 0,s => s==S15
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed14 (known : KnownBin cuts) : ¬BinViable M G S14 := by
  apply byPair_ok (h:=#[h81,h85,h55,h83,h86,h69,h55,h87,h88,h89]) known masks (dest:=D14)
  · intro i s h
    unfold D14 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed15 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D13 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed13 (known : KnownBin cuts) : ¬BinViable M G S13 := by
  apply byPair_ok (h:=#[h49,h81,h82,h83,h75,h84]) known masks (dest:=D13)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D12 : Nat → RowState → Bool
  | 0,s => s==S13
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed12 (known : KnownBin cuts) : ¬BinViable M G S12 := by
  apply byPair_ok (h:=#[h73,h74,h42,h75,h76,h77,h42,h78,h79,h80]) known masks (dest:=D12)
  · intro i s h
    unfold D12 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed13 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D11 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed11 (known : KnownBin cuts) : ¬BinViable M G S11 := by
  apply byPair_ok (h:=#[h32,h33,h62,h68,h69,h70,h34,h71,h72,h66]) known masks (dest:=D11)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D10 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed10 (known : KnownBin cuts) : ¬BinViable M G S10 := by
  apply byPair_ok (h:=#[h29,h30,h62,h67,h64,h65]) known masks (dest:=D10)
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
  apply byPair_ok (h:=#[h60,h61,h62,h63,h26,h27,h22,h64,h65,h66]) known masks (dest:=D9)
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
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed8 (known : KnownBin cuts) : ¬BinViable M G S8 := by
  apply byPair_ok (h:=#[h49,h50,h51,h52,h45,h53]) known masks (dest:=D8)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D7 : Nat → RowState → Bool
  | 0,s => s==S8
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed7 (known : KnownBin cuts) : ¬BinViable M G S7 := by
  apply byPair_ok (h:=#[h50,h54,h55,h55,h56,h57,h52,h58,h38,h59]) known masks (dest:=D7)
  · intro i s h
    unfold D7 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed8 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D6 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed6 (known : KnownBin cuts) : ¬BinViable M G S6 := by
  apply byPair_ok (h:=#[h49,h50,h51,h52,h45,h53]) known masks (dest:=D6)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D5 : Nat → RowState → Bool
  | 0,s => s==S6
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed5 (known : KnownBin cuts) : ¬BinViable M G S5 := by
  apply byPair_ok (h:=#[h40,h41,h42,h42,h43,h44,h45,h46,h47,h48]) known masks (dest:=D5)
  · intro i s h
    unfold D5 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed6 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D4 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed4 (known : KnownBin cuts) : ¬BinViable M G S4 := by
  apply byPair_ok (h:=#[h32,h33,h21,h34,h35,h36,h37,h38,h39,h28]) known masks (dest:=D4)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D3 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed3 (known : KnownBin cuts) : ¬BinViable M G S3 := by
  apply byPair_ok (h:=#[h29,h30,h21,h31,h23,h24]) known masks (dest:=D3)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D2 : Nat → RowState → Bool
  | 0,s => s==S3
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed2 (known : KnownBin cuts) : ¬BinViable M G S2 := by
  apply byPair_ok (h:=#[h19,h20,h21,h22,h23,h24,h25,h26,h27,h28]) known masks (dest:=D2)
  · intro i s h
    unfold D2 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed3 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D1 : Nat → RowState → Bool
  | 0,s => s==S2
  | 1,s => s==S4
  | 2,s => s==S5
  | 3,s => s==S7
  | 4,s => s==S9
  | 5,s => s==S11
  | 6,s => s==S12
  | 7,s => s==S14
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed1 (known : KnownBin cuts) : ¬BinViable M G S1 := by
  apply byPair_ok (h:=#[h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]) known masks (dest:=D1)
  · intro i s h
    unfold D1 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed2 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed4 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed5 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed7 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed9 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed11 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed12 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed14 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D0 : Nat → RowState → Bool
  | 0,s => s==S1
  | 1,s => s==S16
  | 2,s => s==S31
  | 3,s => s==S46
  | 4,s => s==S61
  | 5,s => s==S76
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h3,h4,h5,h6,h7,h8]) known masks (dest:=D0)
  · intro i s h
    unfold D0 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed1 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed16 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed31 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed46 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed61 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed76 known
    · contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 7 := by
  apply root_lower (wits:=W) (fuel:=6)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge122852.LowerBounds.Treeg28

namespace Edge122852.LowerBounds.Treeg17
open Edge122852.Checker
open Engine
def M : Word := 65535
def G : Word := 64672
def R : List Word := [43690,52428,61680,65280]
def W : List Witness := [(43690,5,4),(52428,10,8),(61680,5,1),(65280,10,2)]
def cuts : List Bound := [(21845,[17476,20560,21760],2,21504),(43690,[34952,41120,43520],2,43168),(13107,[8738,12336,13056],2,12320),(52428,[34952,49344,52224],2,52352),(1285,[1028,1280],1,1024),(21760,[17408,20480],1,21504),(12336,[8224,12288],1,12320)]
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
  apply byPair_ok (h:=#[h236,h236,h237,h236,h237,h238]) known masks (dest:=D0)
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
end Edge122852.LowerBounds.Treeg17

namespace Edge122852.LowerBounds.Treeg69
open Edge122852.Checker
open Engine
def M : Word := v0
def G : Word := v1
def R : List Word := [v2,v3,v4,v5,v6]
def W : List Witness := [(v2,5,4),(v3,10,8),(v4,5,1),(v5,10,2),(v6,17,1)]
def cuts : List Bound := [(v7,[v8,v9,v10,v11],5,v12),(v13,[v14,v15,v16,v17],5,v18),(v19,[v20,v21,v22,v23],5,v24),(v25,[v26,v27,v28,v29],5,v30),(65535,[43690,52428,61680,65280],4,64672)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (6,[v7,v13,v19,v25,65535],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h239,h240,h241,h242,h243,h244,h245,h246,h247,h248]) known masks (dest:=D0)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 7 := by
  apply root_lower (wits:=W) (fuel:=6)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge122852.LowerBounds.Treeg69

namespace Edge122852.LowerBounds.Treeg12
open Edge122852.Checker
open Engine
def M : Word := 65535
def G : Word := 61088
def R : List Word := [43690,52428,61680,65280]
def W : List Witness := [(43690,5,4),(52428,10,8),(61680,5,1),(65280,9,1)]
def cuts : List Bound := [(13107,[8738,12336,13056],2,8736),(52428,[34952,49344,52224],2,52352),(3855,[2570,3084,3840],2,3584),(61680,[41120,49344,61440],2,57504),(8738,[8224,8704],1,8736),(1285,[1028,1280],1,1024)]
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
  apply byPair_ok (h:=#[h32,h249,h236,h250,h236,h237]) known masks (dest:=D0)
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
end Edge122852.LowerBounds.Treeg12

namespace Edge122852.LowerBounds.Treeg64
open Edge122852.Checker
open Engine
def M : Word := v0
def G : Word := v31
def R : List Word := [v2,v3,v4,v5,v6]
def W : List Witness := [(v2,5,4),(v3,10,8),(v4,5,1),(v5,9,1),(v6,17,1)]
def cuts : List Bound := [(v7,[v8,v9,v10,v11],5,v32),(v13,[v14,v15,v16,v17],5,v33),(v19,[v20,v21,v22,v23],5,v34),(v25,[v26,v27,v28,v29],5,v30),(65535,[43690,52428,61680,65280],4,61088)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (6,[v7,v13,v19,v25,65535],[])
def D0 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h251,h240,h252,h253,h243,h254,h245,h246,h247,h248]) known masks (dest:=D0)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 7 := by
  apply root_lower (wits:=W) (fuel:=6)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge122852.LowerBounds.Treeg64

namespace Edge122852.LowerBounds.Treeg49
open Edge122852.Checker
open Engine
def M : Word := v0
def G : Word := v35
def R : List Word := [v2,v3,v4,v5,v6]
def W : List Witness := [(v2,5,4),(v3,10,8),(v4,5,1),(v5,9,1),(v6,17,1)]
def cuts : List Bound := [(v13,[v14,v15,v16,v17],5,v33),(v3,[v36,v37,v38,v39],5,v40),(v19,[v20,v21,v22,v23],5,v41),(v7,[v8,v9,v10,v11],4,v42),(v25,[v26,v27,v28,v29],4,v43),(65535,[43690,52428,61680,65280],4,61088),(v44,[v45,v46,v47],4,v48),(v4,[v49,v37,v50,v51],3,v52),(v14,[v53,v54,v55],2,v56),(v17,[v55,v57,v58],2,v59)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (6,[v7,v13,v19,v25,65535],[])
def S1 : RowState := (5,[21845,v7,v13,v19,v25,65535],[(21845,v7,65535)])
def S2 : RowState := (4,[v60,v7,v13,v25,65535],[(v60,21845,v19),(21845,v7,65535)])
def D2 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed2 (known : KnownBin cuts) : ¬BinViable M G S2 := by
  apply byPair_ok (h:=#[h271,h32,h32,h272,h266,h236,h273,h274,h236,h270]) known masks (dest:=D2)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D1 : Nat → RowState → Bool
  | 0,s => s==S2
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed1 (known : KnownBin cuts) : ¬BinViable M G S1 := by
  apply byPair_ok (h:=#[h145,h32,h32,h263,h264,h236,h265,h266,h236,h267,h189,h268,h236,h269,h270]) known masks (dest:=D1)
  · intro i s h
    unfold D1 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed2 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D0 : Nat → RowState → Bool
  | 0,s => s==S1
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h255,h256,h257,h258,h257,h259,h260,h257,h261,h262]) known masks (dest:=D0)
  · intro i s h
    unfold D0 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed1 known
    · contradiction
  · decide
  · decide
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem lower (known : KnownBin cuts) : BinLower M R G 7 := by
  apply root_lower (wits:=W) (fuel:=6)
  · unfold properWord; decide
  · simp only [R,List.mem_cons,List.not_mem_nil,or_false]
    intro z hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide
  · rfl
  · exact closed0 known
end Edge122852.LowerBounds.Treeg49

namespace Edge122852.LowerBounds.Treeg107
open Edge122852.Checker
open Engine
def M : Word := v61
def G : Word := v62
def R : List Word := [v63,v64,v65,v66,v67,v68]
def W : List Witness := [(v63,5,4),(v64,10,8),(v65,5,1),(v66,9,1),(v67,17,1),(v68,33,1)]
def cuts : List Bound := [(v69,[v70,v71,v72,v73,v74],8,v75),(v76,[v77,v78,v79,v80,v81],8,v82),(v83,[v84,v85,v86,v87,v88],8,v89),(v90,[v91,v92,v93,v94,v95],7,v96),(v97,[v98,v99,v100,v101,v102],7,v103),(v0,[v2,v3,v4,v5,v6],7,v35),(v104,[v105,v106,v107,v108],7,v109),(v64,[v110,v111,v112,v113,v114],6,v115),(v116,[v117,v118,v119,v120],5,v121),(v122,[v123,v124,v125,v126],5,v127),(v128,[v129,v130,v131,v132],5,v133),(v3,[v36,v37,v38,v39],5,v40),(v65,[v134,v111,v135,v136,v137],4,v138),(v68,[v139,v114,v137,v140,v141],4,v142),(v7,[v8,v9,v10,v11],4,v42),(65535,[43690,52428,61680,65280],4,61088),(v70,[v143,v144,v145,v146],3,v147),(v110,[v148,v149,v150,v151],3,v152),(v95,[v153,v154,v155,v156],3,v157),(v73,[v145,v158,v159,v160],3,v161),(v113,[v150,v162,v163,v164],3,v165),(v81,[v166,v167,v168,v169],3,v170),(v102,[v171,v172,v173,v174],3,v175)]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem masks : ∀ b∈cuts, M &&& b.1=b.1 := by
  intro b hb
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
def S0 : RowState := (9,[v90,v69,v76,v83,v97,v0],[])
def S1 : RowState := (8,[v116,v90,v76,v83,v97,v0],[(v116,v90,v69)])
def S2 : RowState := (7,[v176,v90,v76,v83,v97,v0],[(v176,v116,v97),(v116,v90,v69)])
def S3 : RowState := (7,[v177,v90,v76,v83,v97,v0],[(v177,v116,v97),(v116,v90,v69)])
def S4 : RowState := (6,[v7,v177,v76,v83,v97,v0],[(v7,v90,v0),(v177,v116,v97),(v116,v90,v69)])
def S5 : RowState := (7,[v7,v116,v76,v83,v97,v0],[(v7,v90,v0),(v116,v90,v69)])
def S6 : RowState := (6,[21845,v7,v116,v76,v83,v97,v0],[(21845,v7,v97),(v7,v90,v0),(v116,v90,v69)])
def S7 : RowState := (5,[v7,v178,v116,v83,v97,v0],[(v178,21845,v76),(21845,v7,v97),(v7,v90,v0),(v116,v90,v69)])
def S8 : RowState := (6,[v7,v177,v76,v83,v97,v0],[(v177,v116,v97),(v7,v90,v0),(v116,v90,v69)])
def S9 : RowState := (6,[65535,v7,v116,v76,v83,v97],[(65535,v97,v0),(v7,v90,v0),(v116,v90,v69)])
def S10 : RowState := (7,[65535,v116,v90,v76,v83,v97,v0],[(65535,v97,v0),(v116,v90,v69)])
def S11 : RowState := (6,[65535,v7,v116,v76,v83,v97],[(v7,v90,v0),(65535,v97,v0),(v116,v90,v69)])
def S12 : RowState := (8,[v122,v90,v69,v76,v83,v97,v0],[(v122,v90,v97)])
def S13 : RowState := (7,[v176,v90,v76,v83,v97,v0],[(v176,v122,v69),(v122,v90,v97)])
def S14 : RowState := (7,[21845,v90,v69,v76,v83,v97,v0],[(21845,v122,v0),(v122,v90,v97)])
def S15 : RowState := (6,[v178,v90,v69,v83,v97,v0],[(v178,21845,v76),(21845,v122,v0),(v122,v90,v97)])
def S16 : RowState := (6,[21845,v178,v90,v69,v83,v97,v0],[(v178,21845,v76),(21845,v122,v0),(v122,v90,v97)])
def S17 : RowState := (7,[v7,v122,v69,v76,v83,v97,v0],[(v7,v90,v0),(v122,v90,v97)])
def S18 : RowState := (6,[65535,v7,v122,v69,v76,v83],[(65535,v97,v0),(v7,v90,v0),(v122,v90,v97)])
def S19 : RowState := (7,[65535,v122,v90,v69,v76,v83,v0],[(65535,v97,v0),(v122,v90,v97)])
def S20 : RowState := (6,[65535,v7,v122,v69,v76,v83],[(v7,v90,v0),(65535,v97,v0),(v122,v90,v97)])
def S21 : RowState := (8,[v128,v90,v76,v83,v97,v0],[(v128,v69,v97)])
def S22 : RowState := (7,[v176,v90,v76,v83,v97,v0],[(v176,v128,v90),(v128,v69,v97)])
def S23 : RowState := (7,[v179,v90,v76,v83,v97,v0],[(v179,v128,v90),(v128,v69,v97)])
def S24 : RowState := (6,[65535,v179,v90,v76,v83,v0],[(65535,v97,v0),(v179,v128,v90),(v128,v69,v97)])
def S25 : RowState := (7,[v7,v128,v90,v76,v83,v97,v0],[(v7,v90,v0),(v128,v69,v97)])
def S26 : RowState := (6,[65535,v7,v128,v90,v76,v83],[(65535,v97,v0),(v7,v90,v0),(v128,v69,v97)])
def S27 : RowState := (7,[65535,v128,v90,v76,v83,v0],[(65535,v97,v0),(v128,v69,v97)])
def S28 : RowState := (6,[21845,65535,v128,v90,v76,v83,v0],[(21845,65535,v90),(65535,v97,v0),(v128,v69,v97)])
def S29 : RowState := (5,[65535,v128,v178,v90,v83,v0],[(v178,21845,v76),(21845,65535,v90),(65535,v97,v0),(v128,v69,v97)])
def S30 : RowState := (6,[65535,v179,v90,v76,v83,v0],[(v179,v128,v90),(65535,v97,v0),(v128,v69,v97)])
def S31 : RowState := (6,[65535,v7,v128,v90,v76,v83],[(v7,v90,v0),(65535,v97,v0),(v128,v69,v97)])
def S32 : RowState := (8,[v7,v90,v69,v76,v83,v97,v0],[(v7,v90,v0)])
def S33 : RowState := (7,[v7,v76,v83,v97,v0,v116],[(v116,v90,v69),(v7,v90,v0)])
def S34 : RowState := (6,[21845,v7,v76,v83,v97,v0,v116],[(21845,v7,v97),(v116,v90,v69),(v7,v90,v0)])
def S35 : RowState := (5,[v7,v83,v97,v0,v178,v116],[(v178,21845,v76),(21845,v7,v97),(v116,v90,v69),(v7,v90,v0)])
def S36 : RowState := (6,[65535,v7,v76,v83,v97,v116],[(65535,v97,v0),(v116,v90,v69),(v7,v90,v0)])
def S37 : RowState := (6,[v7,v177,v76,v83,v97,v0],[(v177,v97,v116),(v116,v90,v69),(v7,v90,v0)])
def S38 : RowState := (7,[21845,v90,v69,v76,v83,v97,v0],[(21845,v7,v97),(v7,v90,v0)])
def S39 : RowState := (6,[v178,v90,v69,v83,v97,v0],[(v178,21845,v76),(21845,v7,v97),(v7,v90,v0)])
def S40 : RowState := (6,[21845,v178,v90,v69,v83,v97,v0],[(v178,21845,v76),(21845,v7,v97),(v7,v90,v0)])
def S41 : RowState := (7,[21845,v7,v90,v69,v76,v83,v97,v0],[(21845,v7,v97),(v7,v90,v0)])
def S42 : RowState := (6,[21845,v7,v76,v83,v97,v0,v116],[(v116,v90,v69),(21845,v7,v97),(v7,v90,v0)])
def S43 : RowState := (5,[v7,v83,v97,v0,v178,v116],[(v178,21845,v76),(v116,v90,v69),(21845,v7,v97),(v7,v90,v0)])
def S44 : RowState := (6,[v7,v178,v90,v69,v83,v97,v0],[(v178,21845,v76),(21845,v7,v97),(v7,v90,v0)])
def S45 : RowState := (5,[v7,v178,v83,v97,v0,v116],[(v116,v90,v69),(v178,21845,v76),(21845,v7,v97),(v7,v90,v0)])
def S46 : RowState := (7,[v180,v90,v69,v76,v83,v97,v0],[(v180,v7,v97),(v7,v90,v0)])
def S47 : RowState := (7,[v7,v122,v69,v76,v83,v97,v0],[(v122,v90,v97),(v7,v90,v0)])
def S48 : RowState := (6,[65535,v7,v122,v69,v76,v83],[(65535,v97,v0),(v122,v90,v97),(v7,v90,v0)])
def S49 : RowState := (7,[v7,v128,v90,v76,v83,v97,v0],[(v128,v69,v97),(v7,v90,v0)])
def S50 : RowState := (6,[65535,v7,v128,v90,v76,v83],[(65535,v97,v0),(v128,v69,v97),(v7,v90,v0)])
def S51 : RowState := (7,[65535,v7,v90,v69,v76,v83,v97],[(65535,v97,v0),(v7,v90,v0)])
def S52 : RowState := (6,[65535,v7,v76,v83,v97,v116],[(v116,v90,v69),(65535,v97,v0),(v7,v90,v0)])
def S53 : RowState := (6,[65535,v7,v122,v69,v76,v83],[(v122,v90,v97),(65535,v97,v0),(v7,v90,v0)])
def S54 : RowState := (6,[65535,v7,v128,v90,v76,v83],[(v128,v69,v97),(65535,v97,v0),(v7,v90,v0)])
def S55 : RowState := (8,[65535,v90,v69,v76,v83,v97,v0],[(65535,v97,v0)])
def S56 : RowState := (7,[21845,v90,v69,v76,v83,v97,v0],[(21845,65535,v90),(65535,v97,v0)])
def S57 : RowState := (6,[v178,v90,v69,v83,v97,v0],[(v178,21845,v76),(21845,65535,v90),(65535,v97,v0)])
def S58 : RowState := (6,[21845,v178,v90,v69,v83,v97,v0],[(v178,21845,v76),(21845,65535,v90),(65535,v97,v0)])
def S59 : RowState := (7,[21845,65535,v90,v69,v76,v83,v97,v0],[(21845,65535,v90),(65535,v97,v0)])
def S60 : RowState := (6,[65535,v178,v90,v69,v83,v97,v0],[(v178,21845,v76),(21845,65535,v90),(65535,v97,v0)])
def S61 : RowState := (5,[65535,v128,v178,v90,v83,v0],[(v128,v69,v97),(v178,21845,v76),(21845,65535,v90),(65535,v97,v0)])
def S62 : RowState := (6,[21845,65535,v128,v90,v76,v83,v0],[(v128,v69,v97),(21845,65535,v90),(65535,v97,v0)])
def S63 : RowState := (5,[65535,v128,v178,v90,v83,v0],[(v178,21845,v76),(v128,v69,v97),(21845,65535,v90),(65535,v97,v0)])
def S64 : RowState := (7,[v181,v90,v69,v76,v83,v97,v0],[(v181,65535,v90),(65535,v97,v0)])
def S65 : RowState := (7,[65535,v116,v90,v76,v83,v97,v0],[(v116,v90,v69),(65535,v97,v0)])
def S66 : RowState := (6,[65535,v7,v116,v76,v83,v97],[(v7,v90,v0),(v116,v90,v69),(65535,v97,v0)])
def S67 : RowState := (7,[65535,v122,v90,v69,v76,v83,v0],[(v122,v90,v97),(65535,v97,v0)])
def S68 : RowState := (6,[65535,v7,v122,v69,v76,v83],[(v7,v90,v0),(v122,v90,v97),(65535,v97,v0)])
def S69 : RowState := (7,[65535,v128,v90,v76,v83,v0],[(v128,v69,v97),(65535,v97,v0)])
def S70 : RowState := (6,[21845,65535,v128,v90,v76,v83,v0],[(21845,65535,v90),(v128,v69,v97),(65535,v97,v0)])
def S71 : RowState := (5,[65535,v128,v178,v90,v83,v0],[(v178,21845,v76),(21845,65535,v90),(v128,v69,v97),(65535,v97,v0)])
def S72 : RowState := (6,[65535,v179,v90,v76,v83,v0],[(v179,v128,v90),(v128,v69,v97),(65535,v97,v0)])
def S73 : RowState := (6,[65535,v7,v128,v90,v76,v83],[(v7,v90,v0),(v128,v69,v97),(65535,v97,v0)])
def S74 : RowState := (7,[65535,v7,v90,v69,v76,v83,v97],[(v7,v90,v0),(65535,v97,v0)])
def S75 : RowState := (6,[65535,v7,v76,v83,v97,v116],[(v116,v90,v69),(v7,v90,v0),(65535,v97,v0)])
def S76 : RowState := (6,[65535,v7,v122,v69,v76,v83],[(v122,v90,v97),(v7,v90,v0),(65535,v97,v0)])
def S77 : RowState := (6,[65535,v7,v128,v90,v76,v83],[(v128,v69,v97),(v7,v90,v0),(65535,v97,v0)])
def D77 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed77 (known : KnownBin cuts) : ¬BinViable M G S77 := by
  apply byPair_ok (h:=#[h377,h379,h492,h505,h493,h506,h507,h461,h496,h393,h508,h463,h498,h395,h329]) known masks (dest:=D77)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D76 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed76 (known : KnownBin cuts) : ¬BinViable M G S76 := by
  apply byPair_ok (h:=#[h377,h457,h458,h459,h460,h449,h380,h461,h462,h418,h383,h463,h464,h420,h329]) known masks (dest:=D76)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D75 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed75 (known : KnownBin cuts) : ¬BinViable M G S75 := by
  apply byPair_ok (h:=#[h377,h380,h381,h383,h384,h329,h386,h387,h389,h390,h378,h379,h550,h551,h552]) known masks (dest:=D75)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D74 : Nat → RowState → Bool
  | 0,s => s==S75
  | 1,s => s==S76
  | 2,s => s==S77
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed74 (known : KnownBin cuts) : ¬BinViable M G S74 := by
  apply byPair_ok (h:=#[h377,h574,h493,h575,h576,h577,h380,h461,h393,h418,h383,h463,h395,h420,h329,h386,h578,h579,h580,h389,h390]) known masks (dest:=D74)
  · intro i s h
    unfold D74 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed75 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed76 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed77 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D73 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed73 (known : KnownBin cuts) : ¬BinViable M G S73 := by
  apply byPair_ok (h:=#[h377,h379,h492,h505,h493,h506,h507,h461,h496,h393,h508,h463,h498,h395,h329]) known masks (dest:=D73)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D72 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed72 (known : KnownBin cuts) : ¬BinViable M G S72 := by
  apply byPair_ok (h:=#[h483,h484,h485,h486,h487,h393,h488,h489,h395,h329,h398,h490,h491,h336,h337]) known masks (dest:=D72)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D71 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed71 (known : KnownBin cuts) : ¬BinViable M G S71 := by
  apply byPair_ok (h:=#[h352,h231,h370,h524,h525,h436,h522,h526,h371,h523,h34,h365,h376,h445,h367]) known masks (dest:=D71)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D70 : Nat → RowState → Bool
  | 0,s => s==S71
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed70 (known : KnownBin cuts) : ¬BinViable M G S70 := by
  apply byPair_ok (h:=#[h189,h351,h352,h435,h518,h519,h353,h520,h355,h521,h356,h522,h358,h523,h359,h364,h34,h365,h445,h366,h367]) known masks (dest:=D70)
  · intro i s h
    unfold D70 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed71 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D69 : Nat → RowState → Bool
  | 0,s => s==S70
  | 1,s => s==S72
  | 2,s => s==S73
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed69 (known : KnownBin cuts) : ¬BinViable M G S69 := by
  apply byPair_ok (h:=#[h339,h509,h510,h511,h512,h276,h513,h514,h278,h280,h515,h516,h517,h348,h349]) known masks (dest:=D69)
  · intro i s h
    unfold D69 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed70 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed72 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed73 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D68 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed68 (known : KnownBin cuts) : ¬BinViable M G S68 := by
  apply byPair_ok (h:=#[h377,h457,h458,h459,h460,h449,h380,h461,h462,h418,h383,h463,h464,h420,h329]) known masks (dest:=D68)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D67 : Nat → RowState → Bool
  | 0,s => s==S68
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed67 (known : KnownBin cuts) : ¬BinViable M G S67 := by
  apply byPair_ok (h:=#[h457,h465,h466,h467,h449,h416,h392,h462,h393,h418,h394,h464,h395,h420,h329,h398,h468,h400,h426,h336,h337]) known masks (dest:=D67)
  · intro i s h
    unfold D67 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed68 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D66 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed66 (known : KnownBin cuts) : ¬BinViable M G S66 := by
  apply byPair_ok (h:=#[h377,h378,h379,h380,h381,h382,h383,h384,h385,h329,h386,h387,h388,h389,h390]) known masks (dest:=D66)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D65 : Nat → RowState → Bool
  | 0,s => s==S66
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed65 (known : KnownBin cuts) : ¬BinViable M G S65 := by
  apply byPair_ok (h:=#[h378,h391,h10,h392,h382,h393,h394,h385,h395,h329,h386,h396,h397,h389,h390,h398,h399,h400,h336,h337,h401]) known masks (dest:=D65)
  · intro i s h
    unfold D65 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed66 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D64 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed64 (known : KnownBin cuts) : ¬BinViable M G S64 := by
  apply byPair_ok (h:=#[h599,h600,h601,h602,h393,h603,h604,h395,h431,h329,h605,h606,h423,h389,h390,h607,h608,h426,h336,h337,h590]) known masks (dest:=D64)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D63 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed63 (known : KnownBin cuts) : ¬BinViable M G S63 := by
  apply byPair_ok (h:=#[h352,h231,h370,h524,h525,h436,h522,h526,h371,h523,h34,h365,h376,h445,h367]) known masks (dest:=D63)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D62 : Nat → RowState → Bool
  | 0,s => s==S63
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed62 (known : KnownBin cuts) : ¬BinViable M G S62 := by
  apply byPair_ok (h:=#[h189,h351,h352,h435,h518,h519,h353,h520,h355,h521,h356,h522,h358,h523,h359,h364,h34,h365,h445,h366,h367]) known masks (dest:=D62)
  · intro i s h
    unfold D62 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed63 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D61 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed61 (known : KnownBin cuts) : ¬BinViable M G S61 := by
  apply byPair_ok (h:=#[h352,h231,h370,h524,h525,h436,h522,h526,h371,h523,h34,h365,h376,h445,h367]) known masks (dest:=D61)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D60 : Nat → RowState → Bool
  | 0,s => s==S61
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed60 (known : KnownBin cuts) : ¬BinViable M G S60 := by
  apply byPair_ok (h:=#[h231,h524,h436,h592,h561,h439,h522,h371,h523,h594,h145,h374,h555,h598,h444,h34,h376,h445,h446,h367,h597]) known masks (dest:=D60)
  · intro i s h
    unfold D60 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed61 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D59 : Nat → RowState → Bool
  | 0,s => s==S60
  | 1,s => s==S62
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed59 (known : KnownBin cuts) : ¬BinViable M G S59 := by
  apply byPair_ok (h:=#[h189,h435,h518,h438,h592,h439,h353,h520,h521,h593,h356,h522,h523,h594,h359,h61,h145,h555,h595,h596,h444,h364,h34,h445,h446,h366,h367,h597]) known masks (dest:=D59)
  · intro i s h
    unfold D59 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed60 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed62 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D58 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed58 (known : KnownBin cuts) : ¬BinViable M G S58 := by
  apply byPair_ok (h:=#[h434,h435,h436,h437,h438,h439,h356,h371,h440,h441,h61,h374,h555,h443,h444,h364,h376,h445,h446,h367,h591]) known masks (dest:=D58)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D57 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed57 (known : KnownBin cuts) : ¬BinViable M G S57 := by
  apply byPair_ok (h:=#[h428,h429,h416,h430,h395,h431,h432,h553,h423,h390,h433,h425,h426,h337,h590]) known masks (dest:=D57)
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
  apply byPair_ok (h:=#[h414,h415,h416,h417,h393,h418,h419,h395,h420,h329,h421,h553,h423,h389,h390,h424,h425,h426,h336,h337,h590]) known masks (dest:=D56)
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
  | 0,s => s==S56
  | 1,s => s==S59
  | 2,s => s==S64
  | 3,s => s==S65
  | 4,s => s==S67
  | 5,s => s==S69
  | 6,s => s==S74
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed55 (known : KnownBin cuts) : ¬BinViable M G S55 := by
  apply byPair_ok (h:=#[h581,h582,h583,h511,h276,h406,h584,h278,h279,h280,h585,h586,h587,h410,h411,h515,h588,h534,h348,h349,h589]) known masks (dest:=D55)
  · intro i s h
    unfold D55 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed56 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed59 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed64 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed65 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed67 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed69 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed74 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D54 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed54 (known : KnownBin cuts) : ¬BinViable M G S54 := by
  apply byPair_ok (h:=#[h377,h379,h492,h505,h493,h506,h507,h461,h496,h393,h508,h463,h498,h395,h329]) known masks (dest:=D54)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D53 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed53 (known : KnownBin cuts) : ¬BinViable M G S53 := by
  apply byPair_ok (h:=#[h377,h457,h458,h459,h460,h449,h380,h461,h462,h418,h383,h463,h464,h420,h329]) known masks (dest:=D53)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D52 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed52 (known : KnownBin cuts) : ¬BinViable M G S52 := by
  apply byPair_ok (h:=#[h377,h380,h381,h383,h384,h329,h386,h387,h389,h390,h378,h379,h550,h551,h552]) known masks (dest:=D52)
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
  apply byPair_ok (h:=#[h377,h574,h493,h575,h576,h577,h380,h461,h393,h418,h383,h463,h395,h420,h329,h386,h578,h579,h580,h389,h390]) known masks (dest:=D51)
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
  apply byPair_ok (h:=#[h377,h379,h492,h505,h493,h506,h507,h461,h496,h393,h508,h463,h498,h395,h329]) known masks (dest:=D50)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D49 : Nat → RowState → Bool
  | 0,s => s==S50
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed49 (known : KnownBin cuts) : ¬BinViable M G S49 := by
  apply byPair_ok (h:=#[h492,h493,h494,h495,h496,h393,h497,h498,h395,h329,h499,h10,h500,h501,h502,h334,h503,h504,h336,h337,h456]) known masks (dest:=D49)
  · intro i s h
    unfold D49 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed50 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D48 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed48 (known : KnownBin cuts) : ¬BinViable M G S48 := by
  apply byPair_ok (h:=#[h377,h457,h458,h459,h460,h449,h380,h461,h462,h418,h383,h463,h464,h420,h329]) known masks (dest:=D48)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D47 : Nat → RowState → Bool
  | 0,s => s==S48
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed47 (known : KnownBin cuts) : ¬BinViable M G S47 := by
  apply byPair_ok (h:=#[h447,h448,h449,h450,h451,h418,h452,h453,h420,h329,h454,h334,h423,h389,h390,h334,h455,h426,h336,h337,h456]) known masks (dest:=D47)
  · intro i s h
    unfold D47 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed48 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D46 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed46 (known : KnownBin cuts) : ¬BinViable M G S46 := by
  apply byPair_ok (h:=#[h563,h564,h416,h565,h393,h566,h567,h395,h568,h329,h569,h570,h571,h332,h333,h572,h554,h426,h336,h337,h573]) known masks (dest:=D46)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D45 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed45 (known : KnownBin cuts) : ¬BinViable M G S45 := by
  apply byPair_ok (h:=#[h369,h357,h371,h373,h374,h363,h189,h376,h367,h368,h352,h370,h562,h549,h547]) known masks (dest:=D45)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D44 : Nat → RowState → Bool
  | 0,s => s==S45
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed44 (known : KnownBin cuts) : ¬BinViable M G S44 := by
  apply byPair_ok (h:=#[h369,h145,h436,h556,h561,h557,h357,h371,h440,h441,h373,h374,h555,h443,h363,h189,h376,h268,h446,h367,h368]) known masks (dest:=D44)
  · intro i s h
    unfold D44 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed45 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D43 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed43 (known : KnownBin cuts) : ¬BinViable M G S43 := by
  apply byPair_ok (h:=#[h357,h373,h363,h189,h367,h368,h369,h548,h374,h376,h352,h545,h549,h547,h370]) known masks (dest:=D43)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D42 : Nat → RowState → Bool
  | 0,s => s==S43
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed42 (known : KnownBin cuts) : ¬BinViable M G S42 := by
  apply byPair_ok (h:=#[h34,h353,h354,h356,h357,h359,h61,h360,h362,h363,h364,h189,h366,h367,h368,h351,h352,h544,h545,h546,h547]) known masks (dest:=D42)
  · intro i s h
    unfold D42 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed43 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D41 : Nat → RowState → Bool
  | 0,s => s==S42
  | 1,s => s==S44
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed41 (known : KnownBin cuts) : ¬BinViable M G S41 := by
  apply byPair_ok (h:=#[h34,h435,h145,h438,h556,h557,h558,h354,h559,h560,h356,h357,h440,h441,h359,h61,h360,h555,h443,h362,h363,h364,h189,h268,h446,h366,h367,h368]) known masks (dest:=D41)
  · intro i s h
    unfold D41 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed42 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed44 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D40 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed40 (known : KnownBin cuts) : ¬BinViable M G S40 := by
  apply byPair_ok (h:=#[h434,h435,h436,h437,h438,h439,h356,h371,h440,h441,h61,h374,h555,h443,h444,h364,h376,h274,h446,h367,h368]) known masks (dest:=D40)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D39 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed39 (known : KnownBin cuts) : ¬BinViable M G S39 := by
  apply byPair_ok (h:=#[h428,h429,h416,h430,h395,h431,h432,h553,h423,h390,h433,h554,h426,h337,h427]) known masks (dest:=D39)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D38 : Nat → RowState → Bool
  | 0,s => s==S39
  | 1,s => s==S40
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed38 (known : KnownBin cuts) : ¬BinViable M G S38 := by
  apply byPair_ok (h:=#[h414,h415,h416,h417,h393,h418,h419,h395,h420,h329,h421,h553,h423,h389,h390,h424,h554,h426,h336,h337,h427]) known masks (dest:=D38)
  · intro i s h
    unfold D38 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed39 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed40 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D37 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed37 (known : KnownBin cuts) : ¬BinViable M G S37 := by
  apply byPair_ok (h:=#[h324,h325,h326,h327,h328,h329,h330,h331,h332,h333,h334,h335,h336,h337,h338]) known masks (dest:=D37)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D36 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed36 (known : KnownBin cuts) : ¬BinViable M G S36 := by
  apply byPair_ok (h:=#[h377,h380,h381,h383,h384,h329,h386,h387,h389,h390,h378,h379,h550,h551,h552]) known masks (dest:=D36)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D35 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed35 (known : KnownBin cuts) : ¬BinViable M G S35 := by
  apply byPair_ok (h:=#[h357,h373,h363,h189,h367,h368,h369,h548,h374,h376,h352,h545,h549,h547,h370]) known masks (dest:=D35)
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
  apply byPair_ok (h:=#[h34,h353,h354,h356,h357,h359,h61,h360,h362,h363,h364,h189,h366,h367,h368,h351,h352,h544,h545,h546,h547]) known masks (dest:=D34)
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
  | 0,s => s==S34
  | 1,s => s==S36
  | 2,s => s==S37
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed33 (known : KnownBin cuts) : ¬BinViable M G S33 := by
  apply byPair_ok (h:=#[h536,h537,h280,h538,h283,h284,h346,h348,h349,h539,h339,h540,h541,h542,h543]) known masks (dest:=D33)
  · intro i s h
    unfold D33 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed34 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed36 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed37 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D32 : Nat → RowState → Bool
  | 0,s => s==S33
  | 1,s => s==S38
  | 2,s => s==S41
  | 3,s => s==S46
  | 4,s => s==S47
  | 5,s => s==S49
  | 6,s => s==S51
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed32 (known : KnownBin cuts) : ¬BinViable M G S32 := by
  apply byPair_ok (h:=#[h527,h528,h529,h340,h292,h277,h342,h294,h279,h280,h530,h531,h532,h283,h284,h346,h533,h534,h348,h349,h535]) known masks (dest:=D32)
  · intro i s h
    unfold D32 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed33 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed38 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed41 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed46 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed47 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed49 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed51 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D31 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed31 (known : KnownBin cuts) : ¬BinViable M G S31 := by
  apply byPair_ok (h:=#[h377,h379,h492,h505,h493,h506,h507,h461,h496,h393,h508,h463,h498,h395,h329]) known masks (dest:=D31)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D30 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed30 (known : KnownBin cuts) : ¬BinViable M G S30 := by
  apply byPair_ok (h:=#[h483,h484,h485,h486,h487,h393,h488,h489,h395,h329,h398,h490,h491,h336,h337]) known masks (dest:=D30)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D29 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed29 (known : KnownBin cuts) : ¬BinViable M G S29 := by
  apply byPair_ok (h:=#[h352,h231,h370,h524,h525,h436,h522,h526,h371,h523,h34,h365,h376,h445,h367]) known masks (dest:=D29)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D28 : Nat → RowState → Bool
  | 0,s => s==S29
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed28 (known : KnownBin cuts) : ¬BinViable M G S28 := by
  apply byPair_ok (h:=#[h189,h351,h352,h435,h518,h519,h353,h520,h355,h521,h356,h522,h358,h523,h359,h364,h34,h365,h445,h366,h367]) known masks (dest:=D28)
  · intro i s h
    unfold D28 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed29 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D27 : Nat → RowState → Bool
  | 0,s => s==S28
  | 1,s => s==S30
  | 2,s => s==S31
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed27 (known : KnownBin cuts) : ¬BinViable M G S27 := by
  apply byPair_ok (h:=#[h339,h509,h510,h511,h512,h276,h513,h514,h278,h280,h515,h516,h517,h348,h349]) known masks (dest:=D27)
  · intro i s h
    unfold D27 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed28 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed30 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed31 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D26 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed26 (known : KnownBin cuts) : ¬BinViable M G S26 := by
  apply byPair_ok (h:=#[h377,h379,h492,h505,h493,h506,h507,h461,h496,h393,h508,h463,h498,h395,h329]) known masks (dest:=D26)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D25 : Nat → RowState → Bool
  | 0,s => s==S26
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed25 (known : KnownBin cuts) : ¬BinViable M G S25 := by
  apply byPair_ok (h:=#[h492,h493,h494,h495,h496,h393,h497,h498,h395,h329,h499,h10,h500,h501,h502,h334,h503,h504,h336,h337,h456]) known masks (dest:=D25)
  · intro i s h
    unfold D25 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed26 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D24 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed24 (known : KnownBin cuts) : ¬BinViable M G S24 := by
  apply byPair_ok (h:=#[h483,h484,h485,h486,h487,h393,h488,h489,h395,h329,h398,h490,h491,h336,h337]) known masks (dest:=D24)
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
  apply byPair_ok (h:=#[h476,h477,h292,h478,h294,h280,h312,h479,h305,h306,h480,h481,h321,h322,h482]) known masks (dest:=D23)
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
  apply byPair_ok (h:=#[h300,h301,h292,h302,h294,h280,h303,h304,h305,h306,h307,h308,h309,h310,h311]) known masks (dest:=D22)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D21 : Nat → RowState → Bool
  | 0,s => s==S22
  | 1,s => s==S23
  | 2,s => s==S25
  | 3,s => s==S27
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed21 (known : KnownBin cuts) : ¬BinViable M G S21 := by
  apply byPair_ok (h:=#[h469,h470,h276,h471,h278,h280,h290,h472,h305,h306,h473,h474,h287,h288,h475]) known masks (dest:=D21)
  · intro i s h
    unfold D21 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed22 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed23 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed25 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed27 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D20 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed20 (known : KnownBin cuts) : ¬BinViable M G S20 := by
  apply byPair_ok (h:=#[h377,h457,h458,h459,h460,h449,h380,h461,h462,h418,h383,h463,h464,h420,h329]) known masks (dest:=D20)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D19 : Nat → RowState → Bool
  | 0,s => s==S20
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed19 (known : KnownBin cuts) : ¬BinViable M G S19 := by
  apply byPair_ok (h:=#[h457,h465,h466,h467,h449,h416,h392,h462,h393,h418,h394,h464,h395,h420,h329,h398,h468,h400,h426,h336,h337]) known masks (dest:=D19)
  · intro i s h
    unfold D19 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed20 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D18 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed18 (known : KnownBin cuts) : ¬BinViable M G S18 := by
  apply byPair_ok (h:=#[h377,h457,h458,h459,h460,h449,h380,h461,h462,h418,h383,h463,h464,h420,h329]) known masks (dest:=D18)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D17 : Nat → RowState → Bool
  | 0,s => s==S18
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed17 (known : KnownBin cuts) : ¬BinViable M G S17 := by
  apply byPair_ok (h:=#[h447,h448,h449,h450,h451,h418,h452,h453,h420,h329,h454,h334,h423,h389,h390,h334,h455,h426,h336,h337,h456]) known masks (dest:=D17)
  · intro i s h
    unfold D17 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed18 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D16 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed16 (known : KnownBin cuts) : ¬BinViable M G S16 := by
  apply byPair_ok (h:=#[h434,h435,h436,h437,h438,h439,h356,h371,h440,h441,h61,h374,h442,h443,h444,h364,h376,h445,h446,h367,h368]) known masks (dest:=D16)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D15 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed15 (known : KnownBin cuts) : ¬BinViable M G S15 := by
  apply byPair_ok (h:=#[h428,h429,h416,h430,h395,h431,h432,h422,h423,h390,h433,h425,h426,h337,h427]) known masks (dest:=D15)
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
  apply byPair_ok (h:=#[h414,h415,h416,h417,h393,h418,h419,h395,h420,h329,h421,h422,h423,h389,h390,h424,h425,h426,h336,h337,h427]) known masks (dest:=D14)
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
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed13 (known : KnownBin cuts) : ¬BinViable M G S13 := by
  apply byPair_ok (h:=#[h300,h301,h292,h302,h294,h280,h303,h304,h305,h306,h307,h308,h309,h310,h311]) known masks (dest:=D13)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D12 : Nat → RowState → Bool
  | 0,s => s==S13
  | 1,s => s==S14
  | 2,s => s==S17
  | 3,s => s==S19
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed12 (known : KnownBin cuts) : ¬BinViable M G S12 := by
  apply byPair_ok (h:=#[h402,h403,h404,h405,h292,h406,h407,h294,h279,h280,h346,h408,h409,h410,h411,h412,h298,h286,h287,h288,h413]) known masks (dest:=D12)
  · intro i s h
    unfold D12 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed13 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed14 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed17 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed19 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D11 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed11 (known : KnownBin cuts) : ¬BinViable M G S11 := by
  apply byPair_ok (h:=#[h377,h378,h379,h380,h381,h382,h383,h384,h385,h329,h386,h387,h388,h389,h390]) known masks (dest:=D11)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D10 : Nat → RowState → Bool
  | 0,s => s==S11
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed10 (known : KnownBin cuts) : ¬BinViable M G S10 := by
  apply byPair_ok (h:=#[h378,h391,h10,h392,h382,h393,h394,h385,h395,h329,h386,h396,h397,h389,h390,h398,h399,h400,h336,h337,h401]) known masks (dest:=D10)
  · intro i s h
    unfold D10 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed11 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D9 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed9 (known : KnownBin cuts) : ¬BinViable M G S9 := by
  apply byPair_ok (h:=#[h377,h378,h379,h380,h381,h382,h383,h384,h385,h329,h386,h387,h388,h389,h390]) known masks (dest:=D9)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D8 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed8 (known : KnownBin cuts) : ¬BinViable M G S8 := by
  apply byPair_ok (h:=#[h324,h325,h326,h327,h328,h329,h330,h331,h332,h333,h334,h335,h336,h337,h338]) known masks (dest:=D8)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D7 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed7 (known : KnownBin cuts) : ¬BinViable M G S7 := by
  apply byPair_ok (h:=#[h369,h352,h370,h357,h371,h372,h373,h374,h375,h363,h189,h376,h365,h367,h368]) known masks (dest:=D7)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D6 : Nat → RowState → Bool
  | 0,s => s==S7
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed6 (known : KnownBin cuts) : ¬BinViable M G S6 := by
  apply byPair_ok (h:=#[h34,h351,h352,h353,h354,h355,h356,h357,h358,h359,h61,h360,h361,h362,h363,h364,h189,h365,h366,h367,h368]) known masks (dest:=D6)
  · intro i s h
    unfold D6 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed7 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D5 : Nat → RowState → Bool
  | 0,s => s==S6
  | 1,s => s==S8
  | 2,s => s==S9
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed5 (known : KnownBin cuts) : ¬BinViable M G S5 := by
  apply byPair_ok (h:=#[h339,h340,h341,h342,h343,h280,h344,h345,h283,h284,h346,h347,h348,h349,h350]) known masks (dest:=D5)
  · intro i s h
    unfold D5 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed6 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed8 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed9 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D4 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed4 (known : KnownBin cuts) : ¬BinViable M G S4 := by
  apply byPair_ok (h:=#[h324,h325,h326,h327,h328,h329,h330,h331,h332,h333,h334,h335,h336,h337,h338]) known masks (dest:=D4)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D3 : Nat → RowState → Bool
  | 0,s => s==S4
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed3 (known : KnownBin cuts) : ¬BinViable M G S3 := by
  apply byPair_ok (h:=#[h312,h313,h292,h314,h294,h280,h315,h316,h317,h318,h319,h320,h321,h322,h323]) known masks (dest:=D3)
  · intro i s h
    unfold D3 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed4 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D2 : Nat → RowState → Bool
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed2 (known : KnownBin cuts) : ¬BinViable M G S2 := by
  apply byPair_ok (h:=#[h300,h301,h292,h302,h294,h280,h303,h304,h305,h306,h307,h308,h309,h310,h311]) known masks (dest:=D2)
  · intro _ _ h; contradiction
  · decide
  · decide
  · decide +kernel
def D1 : Nat → RowState → Bool
  | 0,s => s==S2
  | 1,s => s==S3
  | 2,s => s==S5
  | 3,s => s==S10
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed1 (known : KnownBin cuts) : ¬BinViable M G S1 := by
  apply byPair_ok (h:=#[h290,h291,h292,h293,h294,h280,h295,h296,h283,h284,h297,h298,h287,h288,h299]) known masks (dest:=D1)
  · intro i s h
    unfold D1 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed2 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed3 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed5 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed10 known
    · contradiction
  · decide
  · decide
  · decide +kernel
def D0 : Nat → RowState → Bool
  | 0,s => s==S1
  | 1,s => s==S12
  | 2,s => s==S21
  | 3,s => s==S32
  | 4,s => s==S55
  | _,_ => false
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem closed0 (known : KnownBin cuts) : ¬BinViable M G S0 := by
  apply byPair_ok (h:=#[h275,h276,h277,h278,h279,h280,h281,h282,h283,h284,h285,h286,h287,h288,h289]) known masks (dest:=D0)
  · intro i s h
    unfold D0 at h
    split at h
    · obtain rfl := beq_iff_eq.mp h
      exact closed1 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed12 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed21 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed32 known
    · obtain rfl := beq_iff_eq.mp h
      exact closed55 known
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
end Edge122852.LowerBounds.Treeg107

namespace Edge122852.LowerBounds.Combined
open Edge122852.Checker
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
  apply Edge122852.LowerBounds.Treeg6.lower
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
  simp only [Edge122852.LowerBounds.Treeg6.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound3 : BinLower 255 [170,204,240] 254 2 := by
  apply essentialLowerBin (witnesses:=[(170,1,0),(204,2,0),(240,4,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound4 : BinLower 65535 [43690,52428,61680,65280] 65256 7 := by
  apply Edge122852.LowerBounds.Treeg28.lower
  have b0 : BinLower 21845 [17476,20560,21760] 21568 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound2)
    decide +kernel
  have b1 : BinLower 13107 [8738,12336,13056] 12832 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  have b2 : BinLower 3855 [2570,3084,3840] 3592 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(15,0)],[(3840,4)])]) (origin:=restrictionBound2)
    decide +kernel
  have b3 : BinLower 255 [170,204,240] 232 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(255,0)],[])]) (origin:=restrictionBound2)
    decide +kernel
  have b4 : BinLower 43690 [34952,41120,43520] 43688 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound3)
    decide +kernel
  have b5 : BinLower 52428 [34952,49344,52224] 52424 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound3)
    decide +kernel
  have b6 : BinLower 61680 [41120,49344,61440] 61664 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(61440,8),(240,4)])]) (origin:=restrictionBound3)
    decide +kernel
  have b7 : BinLower 65280 [43520,52224,61440] 65024 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(65280,8)])]) (origin:=restrictionBound3)
    decide +kernel
  have b8 : BinLower 4369 [4112,4352] 4096 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(4096,9),(256,6),(16,3)])]) (origin:=restrictionBound0)
    decide +kernel
  have b9 : BinLower 17476 [16448,17408] 17472 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(16384,11),(1024,8),(64,5),(4,2)])]) (origin:=restrictionBound1)
    decide +kernel
  have b10 : BinLower 8738 [8224,8704] 8736 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound1)
    decide +kernel
  have b11 : BinLower 1285 [1028,1280] 1024 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(1024,7),(256,6),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  have b12 : BinLower 20560 [16448,20480] 20544 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(16384,11),(4096,10),(64,5),(16,4)])]) (origin:=restrictionBound1)
    decide +kernel
  have b13 : BinLower 2570 [2056,2560] 2568 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(2048,8),(512,7),(8,2),(2,1)])]) (origin:=restrictionBound1)
    decide +kernel
  have b14 : BinLower 85 [68,80] 64 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(64,3),(16,2),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  have b15 : BinLower 21760 [17408,20480] 21504 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(16384,11),(4096,10),(1024,9),(256,8)])]) (origin:=restrictionBound1)
    decide +kernel
  have b16 : BinLower 170 [136,160] 168 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound1)
    decide +kernel
  have b17 : BinLower 771 [514,768] 512 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(768,6)])]) (origin:=restrictionBound0)
    decide +kernel
  have b18 : BinLower 12336 [8224,12288] 12320 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(12288,10),(48,4)])]) (origin:=restrictionBound1)
    decide +kernel
  have b19 : BinLower 3084 [2056,3072] 3080 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(3072,8),(12,2)])]) (origin:=restrictionBound1)
    decide +kernel
  have b20 : BinLower 51 [34,48] 32 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(48,2)])]) (origin:=restrictionBound0)
    decide +kernel
  have b21 : BinLower 13056 [8704,12288] 12800 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(12288,10),(768,8)])]) (origin:=restrictionBound1)
    decide +kernel
  have b22 : BinLower 204 [136,192] 200 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(192,4),(12,2)])]) (origin:=restrictionBound1)
    decide +kernel
  have b23 : BinLower 15 [10,12] 8 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(15,0)],[])]) (origin:=restrictionBound0)
    decide +kernel
  have b24 : BinLower 3840 [2560,3072] 3584 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(3840,8)])]) (origin:=restrictionBound1)
    decide +kernel
  have b25 : BinLower 240 [160,192] 224 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(240,4)])]) (origin:=restrictionBound1)
    decide +kernel
  intro b hb
  simp only [Edge122852.LowerBounds.Treeg28.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound5 : BinLower v0 [v2,v3,v4,v5,v6] v182 8 := by
  have b0 : BinLower v13 [v14,v15,v16,v17] v183 7 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v184,14),(v185,12),(v186,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound4)
    decide +kernel
  apply root_lower (wits:=[(v2,3,2),(v3,3,1),(v4,5,1),(v5,9,1),(v6,17,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v13,[v14,v15,v16,v17],7,v183)) b0 (by decide) v
    have yes : dagBoundClosesBin v182 (7,[v7,v13,v19,v25,65535],[]) (v13,[v14,v15,v16,v17],7,v183)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound6 : BinLower v0 [v2,v3,v4,v5,v6] v187 8 := by
  have b0 : BinLower v13 [v14,v15,v16,v17] v183 7 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v184,14),(v185,12),(v186,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound4)
    decide +kernel
  apply root_lower (wits:=[(v2,5,4),(v3,6,4),(v4,5,1),(v5,9,1),(v6,17,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v13,[v14,v15,v16,v17],7,v183)) b0 (by decide) v
    have yes : dagBoundClosesBin v187 (7,[v7,v13,v19,v25,65535],[]) (v13,[v14,v15,v16,v17],7,v183)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound7 : BinLower v0 [v2,v3,v4,v5,v6] v188 8 := by
  have b0 : BinLower v13 [v14,v15,v16,v17] v183 7 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v184,14),(v185,12),(v186,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound4)
    decide +kernel
  apply root_lower (wits:=[(v2,5,4),(v3,18,16),(v4,5,1),(v5,9,1),(v6,17,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v13,[v14,v15,v16,v17],7,v183)) b0 (by decide) v
    have yes : dagBoundClosesBin v188 (7,[v7,v13,v19,v25,65535],[]) (v13,[v14,v15,v16,v17],7,v183)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound8 : BinLower 65535 [43690,52428,61680,65280] 65248 5 := by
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
theorem restrictionBound9 : BinLower 65535 [43690,52428,61680,65280] 65224 5 := by
  have b0 : BinLower 21845 [17476,20560,21760] 21568 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,3,2),(52428,3,1),(61680,6,2),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(21845,[17476,20560,21760],4,21568)) b0 (by decide) v
    have yes : dagBoundClosesBin 65224 (4,[21845,13107,3855,255],[]) (21845,[17476,20560,21760],4,21568)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound10 : BinLower 65535 [43690,52428,61680,65280] 65216 5 := by
  have b0 : BinLower 21845 [17476,20560,21760] 21568 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,9,8),(52428,6,4),(61680,6,2),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(21845,[17476,20560,21760],4,21568)) b0 (by decide) v
    have yes : dagBoundClosesBin 65216 (4,[21845,13107,3855,255],[]) (21845,[17476,20560,21760],4,21568)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound11 : BinLower 65535 [43690,52428,61680,65280] 65184 5 := by
  have b0 : BinLower 13107 [8738,12336,13056] 12832 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,5,4),(52428,10,8),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(13107,[8738,12336,13056],4,12832)) b0 (by decide) v
    have yes : dagBoundClosesBin 65184 (4,[21845,13107,3855,255],[]) (13107,[8738,12336,13056],4,12832)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound12 : BinLower 255 [170,204,240] 224 2 := by
  apply essentialLowerBin (witnesses:=[(170,5,4),(204,6,4),(240,5,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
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
theorem restrictionBound14 : BinLower 255 [170,204,240] 200 2 := by
  apply essentialLowerBin (witnesses:=[(170,3,2),(204,3,1),(240,6,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound15 : BinLower 255 [170,204,240] 248 2 := by
  apply essentialLowerBin (witnesses:=[(170,3,2),(204,3,1),(240,4,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound16 : BinLower 65535 [43690,52428,61680,65280] 64672 4 := by
  apply Edge122852.LowerBounds.Treeg17.lower
  have b0 : BinLower 21845 [17476,20560,21760] 21504 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound12)
    decide +kernel
  have b1 : BinLower 43690 [34952,41120,43520] 43168 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(32768,8),(8192,7),(2048,6),(512,5),(128,4),(32,3),(8,2),(2,1)])]) (origin:=restrictionBound13)
    decide +kernel
  have b2 : BinLower 13107 [8738,12336,13056] 12320 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound14)
    decide +kernel
  have b3 : BinLower 52428 [34952,49344,52224] 52352 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound15)
    decide +kernel
  have b10 : BinLower 1285 [1028,1280] 1024 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(1024,7),(256,6),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  have b12 : BinLower 21760 [17408,20480] 21504 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(16384,11),(4096,10),(1024,9),(256,8)])]) (origin:=restrictionBound1)
    decide +kernel
  have b14 : BinLower 12336 [8224,12288] 12320 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(12288,10),(48,4)])]) (origin:=restrictionBound1)
    decide +kernel
  intro b hb
  simp only [Edge122852.LowerBounds.Treeg17.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b10
  · exact b12
  · exact b14
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound17 : BinLower v0 [v2,v3,v4,v5,v6] v1 7 := by
  apply Edge122852.LowerBounds.Treeg69.lower
  have b0 : BinLower v7 [v8,v9,v10,v11] v12 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v189,15),(v190,14),(v191,13),(v192,12),(v193,11),(v194,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound8)
    decide +kernel
  have b1 : BinLower v13 [v14,v15,v16,v17] v18 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v184,14),(v185,12),(v186,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound9)
    decide +kernel
  have b2 : BinLower v19 [v20,v21,v22,v23] v24 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v195,12),(983040,8),(3840,4)])]) (origin:=restrictionBound10)
    decide +kernel
  have b3 : BinLower v25 [v26,v27,v28,v29] v30 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(255,0)],[(v29,8)])]) (origin:=restrictionBound11)
    decide +kernel
  have b4 : BinLower 65535 [43690,52428,61680,65280] 64672 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(65535,0)],[])]) (origin:=restrictionBound16)
    decide +kernel
  intro b hb
  simp only [Edge122852.LowerBounds.Treeg69.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound18 : BinLower 65535 [43690,52428,61680,65280] 65192 5 := by
  have b0 : BinLower 13107 [8738,12336,13056] 12832 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,3,2),(52428,3,1),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(13107,[8738,12336,13056],4,12832)) b0 (by decide) v
    have yes : dagBoundClosesBin 65192 (4,[21845,13107,3855,255],[]) (13107,[8738,12336,13056],4,12832)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound19 : BinLower 255 [170,204,240] 168 2 := by
  apply essentialLowerBin (witnesses:=[(170,3,2),(204,3,1),(240,5,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound20 : BinLower 255 [170,204,240] 234 2 := by
  apply essentialLowerBin (witnesses:=[(170,1,0),(204,6,4),(240,6,2)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound21 : BinLower 65535 [43690,52428,61680,65280] 61088 4 := by
  apply Edge122852.LowerBounds.Treeg12.lower
  have b0 : BinLower 13107 [8738,12336,13056] 8736 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound19)
    decide +kernel
  have b1 : BinLower 52428 [34952,49344,52224] 52352 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound15)
    decide +kernel
  have b2 : BinLower 3855 [2570,3084,3840] 3584 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(15,0)],[(3840,4)])]) (origin:=restrictionBound12)
    decide +kernel
  have b3 : BinLower 61680 [41120,49344,61440] 57504 2 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(61440,8),(240,4)])]) (origin:=restrictionBound20)
    decide +kernel
  have b8 : BinLower 8738 [8224,8704] 8736 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([],[(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound1)
    decide +kernel
  have b10 : BinLower 1285 [1028,1280] 1024 1 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(1,0)],[(1024,7),(256,6),(4,1)])]) (origin:=restrictionBound0)
    decide +kernel
  intro b hb
  simp only [Edge122852.LowerBounds.Treeg12.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b8
  · exact b10
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound22 : BinLower v0 [v2,v3,v4,v5,v6] v31 7 := by
  apply Edge122852.LowerBounds.Treeg64.lower
  have b0 : BinLower v7 [v8,v9,v10,v11] v32 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v189,15),(v190,14),(v191,13),(v192,12),(v193,11),(v194,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound11)
    decide +kernel
  have b1 : BinLower v13 [v14,v15,v16,v17] v33 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v184,14),(v185,12),(v186,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound18)
    decide +kernel
  have b2 : BinLower v19 [v20,v21,v22,v23] v34 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v195,12),(983040,8),(3840,4)])]) (origin:=restrictionBound8)
    decide +kernel
  have b3 : BinLower v25 [v26,v27,v28,v29] v30 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(255,0)],[(v29,8)])]) (origin:=restrictionBound11)
    decide +kernel
  have b4 : BinLower 65535 [43690,52428,61680,65280] 61088 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(65535,0)],[])]) (origin:=restrictionBound21)
    decide +kernel
  intro b hb
  simp only [Edge122852.LowerBounds.Treeg64.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound23 : BinLower 65535 [43690,52428,61680,65280] 65272 5 := by
  have b0 : BinLower 3855 [2570,3084,3840] 3592 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(15,0)],[(3840,4)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,3,2),(52428,3,1),(61680,4,0),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(3855,[2570,3084,3840],4,3592)) b0 (by decide) v
    have yes : dagBoundClosesBin 65272 (4,[21845,13107,3855,255],[]) (3855,[2570,3084,3840],4,3592)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound24 : BinLower 65535 [43690,52428,61680,65280] 64224 5 := by
  have b0 : BinLower 13107 [8738,12336,13056] 12832 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(3,0)],[(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,5,4),(52428,6,4),(61680,5,1),(65280,9,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(13107,[8738,12336,13056],4,12832)) b0 (by decide) v
    have yes : dagBoundClosesBin 64224 (4,[21845,13107,3855,255],[]) (13107,[8738,12336,13056],4,12832)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound25 : BinLower 65535 [43690,52428,61680,65280] 65514 3 := by
  apply essentialLowerBin (witnesses:=[(43690,1,0),(52428,6,4),(61680,6,2),(65280,8,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound26 : BinLower v0 [v2,v3,v4,v5,v6] v35 7 := by
  apply Edge122852.LowerBounds.Treeg49.lower
  have b0 : BinLower v13 [v14,v15,v16,v17] v33 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v184,14),(v185,12),(v186,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound18)
    decide +kernel
  have b1 : BinLower v3 [v36,v37,v38,v39] v40 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v196,16),(v197,14),(v198,12),(786432,10),(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound23)
    decide +kernel
  have b2 : BinLower v19 [v20,v21,v22,v23] v41 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v195,12),(983040,8),(3840,4)])]) (origin:=restrictionBound24)
    decide +kernel
  have b3 : BinLower v7 [v8,v9,v10,v11] v42 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(1,0)],[(v189,15),(v190,14),(v191,13),(v192,12),(v193,11),(v194,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound16)
    decide +kernel
  have b4 : BinLower v25 [v26,v27,v28,v29] v43 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v186,14),(196608,12),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  have b5 : BinLower 65535 [43690,52428,61680,65280] 61088 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(65535,0)],[])]) (origin:=restrictionBound21)
    decide +kernel
  have b7 : BinLower v44 [v45,v46,v47] v48 4 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(3,0)],[(v186,14),(196608,12),(48,2)])]) (origin:=restrictionBound2)
    decide +kernel
  have b9 : BinLower v4 [v49,v37,v50,v51] v52 3 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v199,16),(v200,12),(61440,8),(240,4)])]) (origin:=restrictionBound25)
    decide +kernel
  have b15 : BinLower v14 [v53,v54,v55] v56 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v201,22),(v202,19),(v203,16),(131072,13),(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound3)
    decide +kernel
  have b22 : BinLower v17 [v55,v57,v58] v59 2 := by
    apply dagShiftLowerBin (width:=32) (move:=[([],[(v184,22),(v185,20),(v186,18),(196608,16)])]) (origin:=restrictionBound3)
    decide +kernel
  intro b hb
  simp only [Edge122852.LowerBounds.Treeg49.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b7
  · exact b9
  · exact b15
  · exact b22
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound27 : BinLower 65535 [43690,52428,61680,65280] 65512 5 := by
  have b0 : BinLower 255 [170,204,240] 232 4 := by
    apply dagShiftLowerBin (width:=16) (move:=[([(255,0)],[])]) (origin:=restrictionBound2)
    decide +kernel
  apply root_lower (wits:=[(43690,3,2),(52428,3,1),(61680,5,1),(65280,8,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(255,[170,204,240],4,232)) b0 (by decide) v
    have yes : dagBoundClosesBin 65512 (4,[21845,13107,3855,255],[]) (255,[170,204,240],4,232)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound28 : BinLower v0 [v2,v3,v4,v5,v6] v204 6 := by
  have b0 : BinLower v19 [v20,v21,v22,v23] v205 5 := by
    apply dagShiftLowerBin (width:=32) (move:=[([(15,0)],[(v195,12),(983040,8),(3840,4)])]) (origin:=restrictionBound27)
    decide +kernel
  apply root_lower (wits:=[(v2,3,2),(v3,3,1),(v4,4,0),(v5,9,1),(v6,16,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v19,[v20,v21,v22,v23],5,v205)) b0 (by decide) v
    have yes : dagBoundClosesBin v204 (5,[v7,v13,v19,v25,65535],[]) (v19,[v20,v21,v22,v23],5,v205)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound29 : BinLower v0 [v2,v3,v4,v5,v6] v206 4 := by
  apply essentialLowerBin (witnesses:=[(v2,1,0),(v3,6,4),(v4,6,2),(v5,8,0),(v6,16,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound30 : BinLower v0 [v2,v3,v4,v5,v6] v207 4 := by
  apply essentialLowerBin (witnesses:=[(v2,1,0),(v3,2,0),(v4,4,0),(v5,8,0),(v6,16,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound31 : BinLower 65535 [43690,52428,61680,65280] 65534 3 := by
  apply essentialLowerBin (witnesses:=[(43690,1,0),(52428,2,0),(61680,4,0),(65280,8,0)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide +kernel
  · decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound32 : BinLower v61 [v63,v64,v65,v66,v67,v68] v62 10 := by
  apply Edge122852.LowerBounds.Treeg107.lower
  have b0 : BinLower v69 [v70,v71,v72,v73,v74] v75 8 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(3,0)],[(v208,30),(v209,28),(v210,26),(v211,24),(v212,22),(v213,20),(v214,18),(v215,16),(v184,14),(v185,12),(v186,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound5)
    decide +kernel
  have b1 : BinLower v76 [v77,v78,v79,v80,v81] v82 8 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(15,0)],[(v216,28),(v217,24),(v218,20),(v219,16),(v195,12),(983040,8),(3840,4)])]) (origin:=restrictionBound6)
    decide +kernel
  have b2 : BinLower v83 [v84,v85,v86,v87,v88] v89 8 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(255,0)],[(v220,24),(v221,16),(v29,8)])]) (origin:=restrictionBound7)
    decide +kernel
  have b3 : BinLower v90 [v91,v92,v93,v94,v95] v96 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(1,0)],[(v222,31),(v223,30),(v224,29),(v225,28),(v226,27),(v227,26),(v228,25),(v229,24),(v230,23),(v231,22),(v232,21),(v233,20),(v234,19),(v235,18),(v236,17),(v237,16),(v189,15),(v190,14),(v191,13),(v192,12),(v193,11),(v194,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound17)
    decide +kernel
  have b4 : BinLower v97 [v98,v99,v100,v101,v102] v103 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(65535,0)],[(v102,16)])]) (origin:=restrictionBound22)
    decide +kernel
  have b5 : BinLower v0 [v2,v3,v4,v5,v6] v35 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(v0,0)],[])]) (origin:=restrictionBound26)
    decide +kernel
  have b6 : BinLower v104 [v105,v106,v107,v108] v109 7 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(3,0)],[(v209,42),(v211,36),(v213,30),(v215,24),(v185,18),(196608,12),(768,6)])]) (origin:=restrictionBound4)
    decide +kernel
  have b8 : BinLower v64 [v110,v111,v112,v113,v114] v115 6 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v238,32),(v239,30),(v240,28),(v241,26),(v242,24),(v243,22),(v244,20),(v245,18),(v196,16),(v197,14),(v198,12),(786432,10),(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound28)
    decide +kernel
  have b9 : BinLower v116 [v117,v118,v119,v120] v121 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(1,0)],[(v223,45),(v225,42),(v227,39),(v229,36),(v231,33),(v233,30),(v235,27),(v237,24),(v190,21),(v192,18),(v194,15),(65536,12),(4096,9),(256,6),(16,3)])]) (origin:=restrictionBound8)
    decide +kernel
  have b12 : BinLower v122 [v123,v124,v125,v126] v127 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(1,0)],[(v230,31),(v231,30),(v232,29),(v233,28),(v234,27),(v235,26),(v236,25),(v237,24),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound11)
    decide +kernel
  have b14 : BinLower v128 [v129,v130,v131,v132] v133 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(3,0)],[(v212,30),(v213,28),(v214,26),(v215,24),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound18)
    decide +kernel
  have b16 : BinLower v3 [v36,v37,v38,v39] v40 5 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v196,16),(v197,14),(v198,12),(786432,10),(49152,8),(3072,6),(192,4),(12,2)])]) (origin:=restrictionBound23)
    decide +kernel
  have b21 : BinLower v65 [v134,v111,v135,v136,v137] v138 4 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v246,32),(v247,28),(v248,24),(v249,20),(v199,16),(v200,12),(61440,8),(240,4)])]) (origin:=restrictionBound29)
    decide +kernel
  have b22 : BinLower v68 [v139,v114,v137,v140,v141] v142 4 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v68,32)])]) (origin:=restrictionBound30)
    decide +kernel
  have b23 : BinLower v7 [v8,v9,v10,v11] v42 4 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(1,0)],[(v189,15),(v190,14),(v191,13),(v192,12),(v193,11),(v194,10),(262144,9),(65536,8),(16384,7),(4096,6),(1024,5),(256,4),(64,3),(16,2),(4,1)])]) (origin:=restrictionBound16)
    decide +kernel
  have b25 : BinLower 65535 [43690,52428,61680,65280] 61088 4 := by
    apply dagShiftLowerBin (width:=64) (move:=[([(65535,0)],[])]) (origin:=restrictionBound21)
    decide +kernel
  have b30 : BinLower v70 [v143,v144,v145,v146] v147 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v250,46),(v251,43),(v252,40),(v253,37),(v254,34),(v255,31),(v256,28),(v257,25),(v201,22),(v202,19),(v203,16),(131072,13),(8192,10),(512,7),(32,4),(2,1)])]) (origin:=restrictionBound31)
    decide +kernel
  have b31 : BinLower v110 [v148,v149,v150,v151] v152 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v258,48),(v259,45),(v260,42),(v261,39),(v262,36),(v263,33),(v264,30),(v265,27),(v266,24),(v267,21),(v268,18),(524288,15),(32768,12),(2048,9),(128,6),(8,3)])]) (origin:=restrictionBound31)
    decide +kernel
  have b33 : BinLower v95 [v153,v154,v155,v156] v157 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v222,47),(v223,46),(v224,45),(v225,44),(v226,43),(v227,42),(v228,41),(v229,40),(v230,39),(v231,38),(v232,37),(v233,36),(v234,35),(v235,34),(v236,33),(v237,32)])]) (origin:=restrictionBound31)
    decide +kernel
  have b36 : BinLower v73 [v145,v158,v159,v160] v161 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v208,46),(v209,44),(v210,42),(v211,40),(v184,22),(v185,20),(v186,18),(196608,16)])]) (origin:=restrictionBound31)
    decide +kernel
  have b38 : BinLower v113 [v150,v162,v163,v164] v165 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v238,48),(v239,46),(v240,44),(v241,42),(v196,24),(v197,22),(v198,20),(786432,18)])]) (origin:=restrictionBound31)
    decide +kernel
  have b43 : BinLower v81 [v166,v167,v168,v169] v170 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v216,44),(v217,40),(v218,36),(v219,32)])]) (origin:=restrictionBound31)
    decide +kernel
  have b46 : BinLower v102 [v171,v172,v173,v174] v175 3 := by
    apply dagShiftLowerBin (width:=64) (move:=[([],[(v102,32)])]) (origin:=restrictionBound31)
    decide +kernel
  intro b hb
  simp only [Edge122852.LowerBounds.Treeg107.cuts,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b8
  · exact b9
  · exact b12
  · exact b14
  · exact b16
  · exact b21
  · exact b22
  · exact b23
  · exact b25
  · exact b30
  · exact b31
  · exact b33
  · exact b36
  · exact b38
  · exact b43
  · exact b46
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound33 : BinLower v269 [v270,v271,v272,v273,v274,v275,v276] v277 11 := by
  have b0 : BinLower v278 [v279,v280,v281,v282,v283,v284] v285 10 := by
    apply dagShiftLowerBin (width:=128) (move:=[([(65535,0)],[(v286,48),(v287,32),(v102,16)])]) (origin:=restrictionBound32)
    decide +kernel
  apply root_lower (wits:=[(v270,5,4),(v271,10,8),(v272,5,1),(v273,9,1),(v274,17,1),(v275,33,1),(v276,65,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(v278,[v279,v280,v281,v282,v283,v284],10,v285)) b0 (by decide) v
    have yes : dagBoundClosesBin v277 (10,[v288,v289,v290,v291,v278,v292,v61],[]) (v278,[v279,v280,v281,v282,v283,v284],10,v285)=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem restrictionBound34 : BinLower ((v293*v294+v295)*v294+v296) [((v297*v294+v298)*v294+v299),((v300*v294+v301)*v294+v302),((v303*v294+v304)*v294+v305),((v306*v294+v307)*v294+v308),((v309*v294+v310)*v294+v311),((v312*v294+v313)*v294+v314),((v315*v294+v316)*v294+v317),((v318*v294+v319)*v294+v320)] ((v321*v294+v322)*v294+v323) 12 := by
  have b0 : BinLower ((v324*v294+v325)*v294+v326) [((v327*v294+v328)*v294+v329),((v330*v294+v331)*v294+v332),((v333*v294+v334)*v294+v335),((v336*v294+v337)*v294+v338),((v339*v294+v340)*v294+v341),((v342*v294+v343)*v294+v344),((v345*v294+v346)*v294+v347)] ((v348*v294+v349)*v294+v350) 11 := by
    apply dagShiftLowerBin (width:=256) (move:=[([(3,0)],[(((v351*v294+v352)*v294+v353),126),(((v354*v294+v355)*v294+v356),124),(((v357*v294+v358)*v294+v359),122),(((v360*v294+v361)*v294+v362),120),(((v363*v294+v364)*v294+v365),118),(((v366*v294+v367)*v294+v368),116),(((v369*v294+v370)*v294+v371),114),(((v372*v294+v373)*v294+v374),112),(((v375*v294+v376)*v294+v377),110),(((v378*v294+v379)*v294+v380),108),(((v381*v294+v382)*v294+v383),106),((v384*v294+v385),104),((v386*v294+v387),102),((v388*v294+v389),100),((v390*v294+v391),98),((v392*v294+v393),96),((v394*v294+v395),94),((v396*v294+v397),92),((v398*v294+v399),90),((v400*v294+v401),88),((v402*v294+v403),86),((v404*v294+v405),84),((v406*v294+v407),82),((v408*v294+v409),80),(v410,78),(v411,76),(v412,74),(v413,72),(v414,70),(v415,68),(v416,66),(v417,64),(v418,62),(v419,60),(v420,58),(v421,56),(v422,54),(v423,52),(v424,50),(v425,48),(v426,46),(v427,44),(v428,42),(v429,40),(v430,38),(v431,36),(v432,34),(v433,32),(v208,30),(v209,28),(v210,26),(v211,24),(v212,22),(v213,20),(v214,18),(v215,16),(v184,14),(v185,12),(v186,10),(196608,8),(12288,6),(768,4),(48,2)])]) (origin:=restrictionBound33)
    decide +kernel
  apply root_lower (wits:=[(((v297*v294+v298)*v294+v299),9,8),(((v300*v294+v301)*v294+v302),18,16),(((v303*v294+v304)*v294+v305),20,16),(((v306*v294+v307)*v294+v308),9,1),(((v309*v294+v310)*v294+v311),17,1),(((v312*v294+v313)*v294+v314),33,1),(((v315*v294+v316)*v294+v317),65,1),(((v318*v294+v319)*v294+v320),129,1)])
  · unfold properWord; decide
  · intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv; rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Masked <;> decide
  · decide
  · decide +kernel
  · rfl
  · intro v
    have no := boundClosesBinSound (bound:=(((v324*v294+v325)*v294+v326),[((v327*v294+v328)*v294+v329),((v330*v294+v331)*v294+v332),((v333*v294+v334)*v294+v335),((v336*v294+v337)*v294+v338),((v339*v294+v340)*v294+v341),((v342*v294+v343)*v294+v344),((v345*v294+v346)*v294+v347)],11,((v348*v294+v349)*v294+v350))) b0 (by decide) v
    have yes : dagBoundClosesBin ((v321*v294+v322)*v294+v323) (11,[((v434*v294+v435)*v294+v436),((v324*v294+v325)*v294+v326),((v437*v294+v438)*v294+v439),((v440*v294+v441)*v294+v442),((v443*v294+v444)*v294+v445),((v446*v294+v447)*v294+v448),(v449*v294+v450),v269],[]) (((v324*v294+v325)*v294+v326),[((v327*v294+v328)*v294+v329),((v330*v294+v331)*v294+v332),((v333*v294+v334)*v294+v335),((v336*v294+v337)*v294+v338),((v339*v294+v340)*v294+v341),((v342*v294+v343)*v294+v344),((v345*v294+v346)*v294+v347)],11,((v348*v294+v349)*v294+v350))=true := by decide +kernel
    exact Bool.noConfusion (yes.symm.trans no)
end Edge122852.LowerBounds.Combined

namespace Edge122852
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Engine
def F (x : Fin 8 → Bool) := decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)
def witness : Circuit := ⟨[⟨.or, [1,0]⟩,⟨.or, [4,3]⟩,⟨.or, [6,5]⟩,⟨.or, [4,7]⟩,⟨.or, [10,0]⟩,⟨.or, [10,4]⟩,⟨.or, [12,2]⟩,⟨.or, [12,7]⟩,⟨.and, [13,8]⟩,⟨.and, [14,11]⟩,⟨.and, [15,9]⟩,⟨.or, [17,16]⟩,⟨.or, [19,18]⟩],20⟩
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

def bank : List (BitVec 256) := [BitVec.ofNat 256 ((v297*v294+v298)*v294+v299),BitVec.ofNat 256 ((v300*v294+v301)*v294+v302),BitVec.ofNat 256 ((v303*v294+v304)*v294+v305),BitVec.ofNat 256 ((v306*v294+v307)*v294+v308),BitVec.ofNat 256 ((v309*v294+v310)*v294+v311),BitVec.ofNat 256 ((v312*v294+v313)*v294+v314),BitVec.ofNat 256 ((v315*v294+v316)*v294+v317),BitVec.ofNat 256 ((v318*v294+v319)*v294+v320)]
def goal : BitVec 256 := BitVec.ofNat 256 ((v321*v294+v322)*v294+v323)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem rawOK : hcsCheckPow (fun r => (bank.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 8 => r.testBit j.val) 8 0 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem targetOK : hcsCheckPow (fun r => goal.getLsbD r == F (fun j : Fin 8 => r.testBit j.val)) 8 0 = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem eval_witness : ∀ x : Fin 8 → Bool, witness.eval (List.ofFn x) = F x := by
  exact hcsWitnessEval bank goal witness F (by simp [FanInTwo,witness]) rawOK targetOK (by decide +kernel)
end Edge122852

namespace Edge122852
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
theorem lower : BinLower (fullMask 256) (bank.map BitVec.toNat) goal.toNat 12 := Edge122852.LowerBounds.Combined.restrictionBound34
end Edge122852

end PEqualNP.Outside.L_meta_122852_aux

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
theorem PEqualNP.Outside.L_meta_122852 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o legal _ ev
  have lb := PEqualNP.Outside.L_meta_122852_aux.Edge122852.binaryCostBound (n:=8) PEqualNP.Outside.L_meta_122852_aux.Edge122852.bank PEqualNP.Outside.L_meta_122852_aux.Edge122852.goal 12 PEqualNP.Outside.L_meta_122852_aux.Edge122852.F
    PEqualNP.Outside.L_meta_122852_aux.Edge122852.rawOK PEqualNP.Outside.L_meta_122852_aux.Edge122852.targetOK PEqualNP.Outside.L_meta_122852_aux.Edge122852.lower gs o legal ev
  by_cases big : 13 ≤ gs.length
  · exact ⟨PEqualNP.Outside.L_meta_122852_aux.Edge122852.witness.gates, PEqualNP.Outside.L_meta_122852_aux.Edge122852.witness.output, PEqualNP.Outside.L_meta_122852_aux.Edge122852.mono, big, PEqualNP.Outside.L_meta_122852_aux.Edge122852.eval_witness⟩
  · refine ⟨gs,o,?_,le_rfl,ev⟩
    intro g hg
    obtain ⟨hop,hlen⟩ := legal g hg
    refine ⟨?_,hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have loss := PEqualNP.Outside.L_meta_122852_aux.Engine.countNonNot_le_sub (show ∃ v ∈ gs, v.op = .not from ⟨g,hg,h⟩)
      omega
