import Std
/- Thomas Bezabeh • AI-assisted follow-up to Müllner and Ryzhikov, Conjecture 15.
   Read words in either direction. The search grows them by prepending letters.
   Only the letters at the front can form a new forbidden triple. -/
namespace Shortest
abbrev Word := List Bool

def witness : Word :=
  "001001001001001011001011011011011011".toList.map (· == '1')

def exception (w : Word) : Bool := w == witness || w == witness.map (!·)

def legal : Word → Bool
  | a::b::c::_ => !(a == b && b == c)
  | _ => true

def clean : Word → Bool
  | [] => true
  | b::w => legal (b::w) && clean w

-- Each cell holds a letter and a score. Its predecessor drops the last letter.
inductive Row where
  | nil
  | cell (prev : Row) (last : Bool) (score : Nat)

def val : Row → Nat
  | .nil => 0
  | .cell _ _ v => v

def grow (a : Bool) : Row → Row
  | .nil => .cell .nil a 1
  | .cell r b v =>
    let t := grow a r
    .cell t b (if a == b then val r + 2 else max (val t) v)

def scan : Nat → Word → Row → Bool
  | d, w, r =>
    if val r ≥ 26 then true
    else if 4 * val r + 6 < 3 * w.length then exception w
    else match d with
    | 0 => true
    | k+1 =>
      (!legal (false::w) || scan k (false::w) (grow false r)) &&
      (!legal (true::w) || scan k (true::w) (grow true r))

def checkAll := scan 36 [] .nil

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

theorem growValid (a : Bool) {w r} (h : Valid w r) : Valid (a::w) (grow a r) := by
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

def Good (w : Word) : Prop :=
  exception w = true ∨ ∃ k, Has w k ∧ 3*w.length ≤ 4*k+6

theorem exceptLength {w} (he : exception w = true) : w.length = 36 := by
  simp [exception] at he
  rcases he with rfl | rfl <;> decide

theorem sound (d : Nat) (w : Word) (r : Row) (valid : Valid w r)
    (ok : scan d w r = true) (u : Word) (fit : u.length ≤ d)
    (lim : (u.reverse ++ w).length ≤ 36) (allow : clean (u.reverse ++ w) = true) :
    Good (u.reverse ++ w) := by
  induction d generalizing w r u
  all_goals
    rw [scan] at ok
    split at ok
    · rename_i high
      obtain ⟨p,hp,pal,len⟩ := score valid
      exact .inr ⟨val r, ⟨p,hp.trans (List.sublist_append_right _ _),pal,len⟩,by omega⟩
    split at ok
    · have h := exceptLength ok
      simp at lim
      have z : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst u; exact .inl ok
    rename_i ge
    cases u
    · exact .inr ⟨val r, score valid, by simpa using Nat.le_of_not_gt ge⟩
    simp only [List.length_cons] at fit
    try omega
  rename_i k ih low b u
  simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at lim allow ⊢
  have tailClean : ∀ (p q : Word), clean (p ++ q) = true → clean q = true := by
    intro p q
    induction p with
    | nil => simp
    | cons a p ih =>
      simp only [List.cons_append, clean, Bool.and_eq_true]
      exact fun H => ih H.2
  have hb := tailClean u.reverse (b::w) allow
  rw [clean,Bool.and_eq_true] at hb
  apply ih (b::w) (grow b r) (growValid b valid) _ u (by omega) lim allow
  rw [Bool.and_eq_true] at ok
  cases b
  · simpa [hb.1] using ok.1
  · simpa [hb.1] using ok.2

theorem classification (checked : checkAll = true) (w : Word)
    (len : w.length ≤ 36) (hw : clean w = true) : Good w := by
  simpa using sound 36 [] .nil .nil checked w.reverse (by simpa) (by simpa) (by simpa)

#print axioms classification

end Shortest

def main : IO Unit := do
  if Shortest.checkAll then IO.println "PASS"
  else throw (IO.userError "unexpected exception")
