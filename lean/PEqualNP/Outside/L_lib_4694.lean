import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4694_aux

def row (n : Nat) (i : Fin 6) : Bool := n.testBit i.val

def encode (p : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0

def admissible (p : Fin 6 → Bool) : Prop :=
  encode p ∈ ({1, 2, 7, 11, 18, 24, 27, 30, 33, 36, 39, 45, 52, 56, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1

theorem sum_point {R : Finset (Fin 6 → Bool)} {a : Fin 6 → Bool} (ha : a ∈ R)
    (f : (Fin 6 → Bool) → ZMod 3) :
    (∑ p ∈ R, (if p = a then (1 : ZMod 3) else 0) * f p) = f a := by
  classical
  simp [ite_mul, ha]

theorem inHull {R : Finset (Fin 6 → Bool)} (h18 : row 18 ∈ R) (h2 : row 2 ∈ R) (h1 : row 1 ∈ R) :
    ∃ c : (Fin 6 → Bool) → ZMod 3, (∑ p ∈ R, c p) = 1 ∧
      ∀ i : Fin 6, (∑ p ∈ R, c p * (if p i then 1 else 0)) =
        (if row 17 i then 1 else 0) := by
  classical
  let d (a p : Fin 6 → Bool) : ZMod 3 := if p = a then 1 else 0
  let c (p : Fin 6 → Bool) := d (row 1) p - d (row 2) p + d (row 18) p
  have calcSum (f : (Fin 6 → Bool) → ZMod 3) :
      (∑ p ∈ R, c p * f p) = f (row 1) - f (row 2) + f (row 18) := by
    simp only [c,d,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      sum_point h1 f,sum_point h2 f,sum_point h18 f]
  refine ⟨c,?_,?_⟩
  · simpa using calcSum (fun _ => 1)
  · intro i
    rw [calcSum (fun p => if p i then 1 else 0)]
    fin_cases i <;> decide +kernel

end PEqualNP.Outside.L_lib_4694_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_4694 :
  ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 7, 11, 18, 24, 27, 30, 33, 36, 39, 45, 52, 56, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
  intro equality
  have equiv := Finset.ext_iff.mp equality (PEqualNP.Outside.L_lib_4694_aux.row 17)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at equiv
  have excluded : ¬ PEqualNP.Outside.L_lib_4694_aux.admissible (PEqualNP.Outside.L_lib_4694_aux.row 17) := by
    unfold PEqualNP.Outside.L_lib_4694_aux.admissible PEqualNP.Outside.L_lib_4694_aux.encode PEqualNP.Outside.L_lib_4694_aux.row
    decide +kernel
  apply excluded
  unfold PEqualNP.Outside.L_lib_4694_aux.admissible
  simp only [eq_self]
  apply equiv.mpr
  apply PEqualNP.Outside.L_lib_4694_aux.inHull <;> apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_univ _,?_⟩ <;> decide +kernel
