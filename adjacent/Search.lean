import Std
/- Project initiated by Thomas Bezabeh. ChatGPT adapted the row method from
   ../Main.lean to Conjecture 17 and developed this search and proof. -/
namespace Adjacent
abbrev Word := List Nat

def legal : Word → Bool
  | a::b::_ => a != b
  | _ => true

def clean : Word → Bool
  | [] => true
  | b::w => legal (b::w) && clean w

-- Each cell holds a letter and a score. Its predecessor drops the last letter.
inductive Row where
  | nil
  | cell (prev : Row) (last : Nat) (score : Nat)

def val : Row → Nat
  | .nil => 0
  | .cell _ _ v => v

def grow (a : Nat) : Row → Row
  | .nil => .cell .nil a 1
  | .cell r b v =>
    let t := grow a r
    .cell t b (if a == b then val r + 2 else max (val t) v)


def scan (k m : Nat) (target : Word) : Nat → Nat → Word → Row → Bool
  | d, used, w, r =>
    if val r ≥ m+2 then true
    else if (k-1)*val r+1 < w.length then false
    else if w.length = (k-1)*m+1 ∧ val r ≤ m ∧ w.reverse ≠ target then false
    else match d with
    | 0 => true
    | t+1 => (List.range (min k (used+1))).all fun x =>
        !legal (x::w) || scan k m target t (max used (x+1)) (x::w) (grow x r)

def test (k m : Nat) (target : Word) : Bool := scan k m target ((k-1)*(m+2)+1) 0 [] .nil
def four : Word := [0,1,0,1,0,1,0,1,0,1,0,1,2,1,2,1,2,1,2,1,2,1,2,3,2,3,2,3,2,3,2,3,2,3]
def five : Word := [0,1,0,1,0,1,0,1,2,1,2,1,2,1,2,3,2,3,2,3,2,3,4,3,4,3,4,3,4]
def allOK := test 5 7 five && test 4 11 four

def Has (w : Word) (k : Nat) : Prop :=
  ∃ p : Word, p.Sublist w ∧ p.reverse = p ∧ p.length = k

inductive Valid : Word → Row → Prop where
  | nil : Valid [] .nil
  | cell {w r b v} : Valid w r → Has (w ++ [b]) v →
      Valid (w ++ [b]) (.cell r b v)

theorem score {w r} (h : Valid w r) : Has w (val r) := by
  cases h with
  | nil => exact ⟨[], .refl _, rfl, rfl⟩
  | cell _ h => exact h

theorem growValid (a : Nat) {w r} (h : Valid w r) : Valid (a::w) (grow a r) := by
  induction h with
  | nil => exact .cell .nil ⟨[a], .refl _, rfl, rfl⟩
  | @cell w r b v h hv ih =>
    rw [grow]
    refine Valid.cell ih ?_
    dsimp
    by_cases e : a = b
    · subst b
      obtain ⟨p,hp,pal,len⟩ := score h
      refine ⟨a::(p ++ [a]), (hp.append_right [a]).cons₂ a, ?_, ?_⟩
      · simp [pal]
      · simp [len]
    · simp [e]
      by_cases le : val (grow a r) ≤ v
      · rw [Nat.max_eq_right le]
        obtain ⟨p,hp,pal,len⟩ := hv
        exact ⟨p,hp.cons a,pal,len⟩
      · rw [Nat.max_eq_left (by omega)]
        obtain ⟨p,hp,pal,len⟩ := score ih
        exact ⟨p,hp.trans (List.sublist_append_left _ _),pal,len⟩



end Adjacent
