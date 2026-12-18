import Std
/- Project initiated by Thomas Bezabeh. ChatGPT generated the argument
   and formalization for the family in §4.2 of Tyler B. Hughes's paper. -/
namespace Family
abbrev Word := List Bool

-- A periodic stream is followed from phase i up to (but excluding) phase j.
structure Cycle (α : Type) where
  read : α → Bool
  next : α → α

inductive Run {α : Type} (c : Cycle α) : α → Word → α → Prop
  | nil (i) : Run c i [] i
  | step {i w j} : Run c (c.next i) w j → Run c i (c.read i :: w) j

variable {α β : Type} {c : Cycle α} {d : Cycle β}

theorem Run.join {i j k x y} (a : Run c i x j) (b : Run c j y k) :
    Run c i (x ++ y) k := by
  induction a with
  | nil => exact b
  | step _ ih => exact .step (ih b)

theorem Run.split {i k x y} (a : Run c i (x ++ y) k) :
    ∃ j, Run c i x j ∧ Run c j y k := by
  induction x generalizing i with
  | nil => exact ⟨i,.nil _,a⟩
  | cons b x ih =>
    rw [List.cons_append] at a
    cases a with
    | step h =>
      obtain ⟨j,l,r⟩ := ih h
      exact ⟨j,.step l,r⟩

def Rules (c : Cycle α) (d : Cycle β) (a b : Nat) (P : α → β → Nat) :=
  ∀ i j, P (c.next i) j ≤ P i j + a ∧ P i (d.next j) ≤ P i j + b ∧
    (c.read i = d.read j → 12 + P (c.next i) (d.next j) ≤ P i j + a + b)

theorem align {a b P} (rules : Rules c d a b P) {i j s t x y p}
    (hx : Run c i x s) (hy : Run d j y t) (ux : List.Sublist p x) (uy : List.Sublist p y) :
    12*p.length + P s t ≤ a*x.length + b*y.length + P i j := by
  induction hx generalizing j y p with
  | nil i =>
    have e := List.sublist_nil.mp ux
    subst p
    clear uy ux
    induction hy with
    | nil => simp
    | @step j y t h ih =>
      have := (rules i j).2.1
      simp only [List.length_cons, Nat.mul_succ] at *
      omega
  | @step i x s h ih =>
    induction hy generalizing p with
    | nil j =>
      have H := ih (.nil j) (List.nil_sublist _) (List.nil_sublist _)
      have := (rules i j).1
      have := List.sublist_nil.mp uy
      subst p
      simp only [List.length_cons, Nat.mul_succ]
      omega
    | @step j y t g inner =>
      obtain ⟨l,r,matchCost⟩ := rules i j
      simp only [List.length_cons, Nat.mul_succ]
      rcases List.sublist_cons_iff.mp ux with h1|⟨q,ep,hq⟩
      · have H := ih (.step g : Run d j _ _) h1 uy
        simp only [List.length_cons, Nat.mul_succ] at H
        omega
      rcases List.sublist_cons_iff.mp uy with h2|⟨q',ep',hq'⟩
      · have H := inner ih ux h2
        simp only [List.length_cons, Nat.mul_succ] at H
        omega
      subst p
      obtain ⟨eq,rfl⟩ := List.cons.inj ep'
      have H := ih g hq hq'
      have := matchCost eq
      rw [List.length_cons, Nat.mul_succ]
      omega

def X : Cycle (Fin 3) := ⟨fun i => i == 2, fun i => i+1⟩
def Y : Cycle (Fin 3) := ⟨fun i => i != 2, fun i => i+1⟩
def Z : Cycle (Fin 6) := ⟨fun i => i == 0 || i == 3 || i == 4, fun i => i+1⟩

-- Rows are phases of 001. Columns are phases of 110 or 100110.
def G₁ (i j : Fin 3) : Nat :=
  [[12,9,12],[9,12,15],[12,15,9]][i.val]![j.val]!
def G₂ (i j : Fin 3) : Nat :=
  [[12,10,14],[10,14,18],[14,18,10]][i.val]![j.val]!
def F₁ (i : Fin 3) (j : Fin 6) : Nat :=
  [[12,10,8,0,4,8],[6,4,8,6,10,14],[12,4,2,6,10,8]][i.val]![j.val]!
def F₂ (i : Fin 3) (j : Fin 6) : Nat :=
  [[12,12,12,6,6,12],[10,10,10,4,10,16],[14,8,8,8,14,8]][i.val]![j.val]!

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem g1 : Rules X Y 6 3 G₁ := by unfold Rules; decide
theorem g2 : Rules X Y 4 4 G₂ := by unfold Rules; decide
theorem f1 : Rules X Z 6 4 F₁ := by unfold Rules; decide
theorem f2 : Rules X Z 4 6 F₂ := by unfold Rules; decide


-- The two outer streams start on different letters. Either initial skip
-- saves at least six units beyond the telescoping alignment inequality.
theorem outside {a b G} {F : Fin 3 → Nat} (rules : Rules X Y a b G)
    (bridge : ∀ i, F i ≤ G i 0) (left : G 1 0 ≤ a+6) (right : G 0 1 ≤ b+6)
    {x y i p} (hx : Run X 0 x i) (hy : Run Y 0 y 0) (hne : 0 < y.length)
    (px : List.Sublist p x) (py : List.Sublist p y) :
    12*p.length + F i ≤ a*x.length + b*y.length + 6 := by
  apply Nat.le_trans (Nat.add_le_add_left (bridge i) _)
  cases hy with
  | nil => simp at hne
  | @step _ y _ ry =>
    rcases List.sublist_cons_iff.mp py with h|⟨q,e,hq⟩
    · have H := align rules hx ry px h
      change G 0 (Y.next 0) ≤ b+6 at right
      rw [List.length_cons, Nat.mul_succ]; omega
    cases hx with
    | nil => simp [e] at px
    | @step _ x i rx =>
      rcases List.sublist_cons_iff.mp px with h|⟨q',e',_⟩
      · have H := align rules rx (.step ry : Run Y 0 _ 0) h py
        change G (X.next 0) 0 ≤ a+6 at left
        rw [List.length_cons, Nat.mul_succ]; omega
      · have bad := (List.cons.inj (e.symm.trans e')).1
        exact False.elim ((by decide : Y.read 0 ≠ X.read 0) bad)

-- A suffix whose ends differ must lose a letter to become a palindrome.
theorem terminal {P : α → Nat} {e : α} {last : Bool}
    (ends : ∀ i, c.next i = e → c.read i = last)
    (price : ∀ i, 6 ≤ P i ∧ (i = e ∨ c.read i = last → 12 ≤ P i))
    {i w p} (r : Run c i w e) (h : List.Sublist p w) (pal : p.reverse = p) :
    6*p.length + 12 ≤ 6*w.length + P i := by
  obtain ⟨floor,top⟩ := price i
  have le := h.length_le
  by_cases eq : p.length = w.length
  · have ew := h.eq_of_length eq
    subst p
    have H : i = e ∨ c.read i = last := by
      cases r with
      | nil => exact .inl rfl
      | @step i w e r =>
        right
        have rev := List.reverse_eq_cons_iff.mp pal
        obtain ⟨j,_,hj⟩ := Run.split (rev ▸ (Run.step r : Run c i (c.read i :: w) e) :
          Run c i (w.reverse ++ [c.read i]) e)
        have tail : ∀ (k : α) (a : Bool), Run c k [a] e → a = last := by
          intro k a hh
          cases hh with
          | step hn =>
            apply ends
            cases hn
            rfl
        exact tail j _ hj
    have := top H
    omega
  · omega

-- Cut the host between the two pieces of the chosen subsequence.
theorem cut {x y w : Word} (h : (x++y).Sublist w) :
    ∃ u v, w = u++v ∧ x.Sublist u ∧ y.Sublist v := by
  induction w generalizing x with
  | nil =>
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨[],[],rfl,.refl _,.refl _⟩
  | cons a w ih =>
    cases x with
    | nil => exact ⟨[],a::w,rfl,.refl _,h⟩
    | cons b x =>
      rw [List.cons_append] at h
      rcases List.sublist_cons_iff.mp h with old|⟨q,e,hq⟩
      · obtain ⟨u,v,rfl,hu,hv⟩ := ih (x:=b::x) old
        exact ⟨a::u,v,rfl,hu.cons _,hv⟩
      · obtain ⟨rfl,rfl⟩ := List.cons.inj e
        obtain ⟨u,v,rfl,hu,hv⟩ := ih hq
        exact ⟨b::u,v,rfl,hu.cons₂ _,hv⟩

theorem peel {x z y : Word} (pal : (x++z++y).reverse = x++z++y)
    (le : y.length ≤ x.length) :
    ∃ u, x = y.reverse ++ u ∧ (u++z).reverse = u++z := by
  let t := x.take y.length
  let u := x.drop y.length
  have len : t.length = y.reverse.length := by simp [t, Nat.min_eq_left le]
  have e : x = t++u := (List.take_append_drop _ _).symm
  have eq : t = y.reverse := by
    conv at pal => rhs; rw [e]
    rw [List.reverse_append, List.append_assoc t, List.append_assoc t] at pal
    exact List.append_inj_left pal.symm len
  rw [eq] at e
  refine ⟨u,e,?_⟩
  rw [e, List.append_assoc y.reverse u z, List.reverse_append, List.reverse_append,
      List.reverse_reverse, ← List.append_assoc] at pal
  exact List.append_cancel_left (List.append_cancel_right pal)



theorem oriented {m : Nat} {x z y a b r : Word}
    (hx : Run X 0 x 0) (hy : Run Y 0 y.reverse 0) (hz : Run Z 0 z.reverse 0)
    (lx : x.length = 12*m+3) (ly : y.length = 12*m+3) (lz : z.length = 6*m)
    (ha : a.Sublist x) (hb : b.Sublist y) (hr : r.Sublist z)
    (pal : (a++r++b).reverse = a++r++b) (le : b.length ≤ a.length) :
    (a++r++b).length ≤ 22*m+3 := by
  obtain ⟨u,rfl,mid⟩ := peel pal le
  obtain ⟨x₁,x₂,rfl,h1,h2⟩ := cut ha
  obtain ⟨i,p1,p2⟩ := hx.split
  have pos : 0 < y.reverse.length := by simp [ly]
  simp only [List.length_append,List.length_reverse] at lx ⊢
  by_cases side : r.length ≤ u.length
  · have H := outside (F:=fun i => F₁ i 0) g1 (by decide) (by decide) (by decide)
      p1 hy pos h1 hb.reverse
    obtain ⟨s,rfl,hs⟩ := peel (x:=u) (z:=[]) (y:=r) (by simpa using mid) side
    obtain ⟨v,w,rfl,hv,hw⟩ := cut h2
    obtain ⟨j,pv,pw⟩ := p2.split
    have B := align f1 pv hz hv hr.reverse
    rw [List.append_nil] at hs
    have T := terminal (P:=fun i => F₁ i 0) (last:=true) (c:=X) (e:=0)
      (by decide) (by decide) pw hw hs
    simp only [List.length_reverse,List.length_append] at lx H B T ⊢
    omega
  · have H := outside (F:=fun i => F₂ i 0) g2 (by decide) (by decide) (by decide)
      p1 hy pos h1 hb.reverse
    have revpal : (r.reverse ++ [] ++ u.reverse).reverse = r.reverse ++ [] ++ u.reverse := by
      simpa only [List.append_nil,List.reverse_append,List.reverse_reverse] using mid.symm
    obtain ⟨s,e,hs⟩ := peel revpal (by simp; omega)
    rw [List.reverse_reverse] at e
    have sub := hr.reverse
    rw [e] at sub
    obtain ⟨v,w,eq,hv,hw⟩ := cut sub
    rw [eq] at hz
    obtain ⟨j,pv,pw⟩ := hz.split
    have B := align f2 p2 pv h2 hv
    rw [List.append_nil] at hs
    have T := terminal (P:=fun j => F₂ 0 j) (last:=false) (c:=Z) (e:=0)
      (by decide) (by decide) pw hw hs
    have ez := congrArg List.length eq
    have er := congrArg List.length e
    simp only [List.length_reverse,List.length_append] at ez er H T
    omega


-- Assemble the block words. The working orientation is the complement
-- of the one printed by Hughes.
def rep (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ rep w n

def A : Word := [false,false,true]
def B : Word := [false,true,true]
def C : Word := B ++ A
def D : Word := [true,false,false,true,false]
def left (m : Nat) := rep A (4*m+1)
def right (m : Nat) := rep B (4*m+1)
def word (m : Nat) := left m ++ rep C m ++ right m
def rc (w : Word) := w.reverse.map (!·)

theorem repAdd (w : Word) (n k : Nat) :
    rep w (n+k) = rep w n ++ rep w k := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [Nat.succ_add,rep,rep,ih,List.append_assoc]

theorem repLast (w : Word) (n : Nat) : rep w (n+1) = rep w n ++ w := by
  rw [repAdd w n 1]; simp [rep]

theorem repLen (w : Word) (n : Nat) : (rep w n).length = n*w.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem repReverse (w : Word) (n : Nat) : (rep w n).reverse = rep w.reverse n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,List.reverse_append,ih,repLast]

theorem repMap (w : Word) (n : Nat) :
    (rep w n).map (!·) = rep (w.map (!·)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,List.map_append,ih,rep]

theorem repRun {i w} (r : Run c i w i) (n : Nat) : Run c i (rep w n) i := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact r.join ih

theorem upperOriented (m : Nat) {a b r : Word}
    (ha : a.Sublist (left m)) (hb : b.Sublist (right m)) (hr : r.Sublist (rep C m))
    (pal : (a++r++b).reverse = a++r++b) (le : b.length ≤ a.length) :
    (a++r++b).length ≤ 22*m+3 := by
  have xa : Run X 0 A 0 := .step (.step (.step (.nil _)))
  have yb : Run Y 0 B.reverse 0 := .step (.step (.step (.nil _)))
  have zc : Run Z 0 C.reverse 0 :=
    .step (.step (.step (.step (.step (.step (.nil _))))))
  apply oriented (m:=m) (repRun xa _) _ _ _ _ _ ha hb hr pal le
  · unfold right; rw [repReverse]; exact repRun yb _
  · rw [repReverse]; exact repRun zc _
  · rw [repLen, show A.length = 3 by decide]; omega
  · unfold right; rw [repLen, show B.length = 3 by decide]; omega
  · rw [repLen, show C.length = 6 by decide]; omega

theorem upper (m : Nat) (p : Word) (sub : p.Sublist (word m)) (pal : p.reverse = p) :
    p.length ≤ 22*m+3 := by
  unfold word at sub
  obtain ⟨u,b,rfl,hu,hb⟩ := List.sublist_append_iff.mp sub
  obtain ⟨a,r,rfl,ha,hr⟩ := List.sublist_append_iff.mp hu
  by_cases le : b.length ≤ a.length
  · exact upperOriented m ha hb hr pal le
  have hb' : (rc b).Sublist (left m) := by
    have H := hb.reverse.map (!·)
    unfold right at H
    rw [repReverse,repMap] at H
    exact H
  have ha' : (rc a).Sublist (right m) := by
    have H := ha.reverse.map (!·)
    unfold left at H
    rw [repReverse,repMap] at H
    exact H
  have hr' : (rc r).Sublist (rep C m) := by
    have H := hr.reverse.map (!·)
    rw [repReverse,repMap] at H
    exact H
  have E : rc b ++ rc r ++ rc a = (a++r++b).map (!·) := by
    have H := congrArg (List.map (!·)) pal
    simpa only [rc,List.reverse_append,List.map_append,List.append_assoc] using H
  have hp : (rc b ++ rc r ++ rc a).reverse = rc b ++ rc r ++ rc a := by
    rw [E,← List.map_reverse,pal]
  have H := upperOriented m hb' ha' hr' hp (by simp [rc]; omega)
  rwa [E,List.length_map] at H


-- A palindrome of matching length.
theorem rotate (u v : Word) (n : Nat) :
    rep (u++v) n ++ u = u ++ rep (v++u) n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep,List.append_assoc,ih,rep]
    simp only [List.append_assoc]

theorem twice (w : Word) (n : Nat) : rep w (2*n) = rep (w++w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,repAdd,ih,repLast (w++w) n]
    simp [rep]

theorem repSub {v w : Word} (h : v.Sublist w) (n : Nat) :
    (rep v n).Sublist (rep w n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact h.append ih

def arm (m : Nat) : Word := rep A (2*m) ++ [false]
def core (m : Nat) : Word := rep D m ++ [true]
def exampleWord (m : Nat) : Word :=
  (arm m ++ core m) ++ (rep D m).reverse ++ (arm m).reverse

theorem onLeft (m : Nat) : (arm m ++ core m).Sublist (left m) := by
  unfold left arm core
  rw [show 4*m+1 = 2*m+(2*m+1) by omega,repAdd,rep,List.append_assoc]
  apply List.Sublist.append_left
  have E : A ++ rep A (2*m) =
      [false,false] ++ (rep [true,false,false,true,false,false] m ++ [true]) := by
    rw [twice]
    have H := rotate [true] [false,false,true,false,false] m
    change [false,false] ++ ([true] ++ rep [false,false,true,false,false,true] m) = _
    exact congrArg (fun z => [false,false] ++ z) H.symm
  rw [E]
  have h : D.Sublist [true,false,false,true,false,false] := by decide
  exact (List.Sublist.cons false (.refl [false])).append ((repSub h m).append_right _)

theorem onRight (m : Nat) : (arm m).reverse.Sublist (right m) := by
  unfold right arm
  rw [show 4*m+1 = 2*(2*m)+1 by omega,rep,twice B,List.reverse_append,repReverse]
  have E : B ++ rep (B++B) (2*m) =
      [false] ++ (rep [true,true,false,true,true,false] (2*m) ++ [true,true]) := by
    have H := rotate [true,true] [false,true,true,false] (2*m)
    change [false] ++ ([true,true] ++ rep [false,true,true,false,true,true] (2*m)) = _
    exact congrArg (fun z => [false] ++ z) H.symm
  rw [E]
  have h : A.reverse.Sublist [true,true,false,true,true,false] := by decide
  exact List.Sublist.append_left ((repSub h _).trans (List.sublist_append_left _ _)) _

theorem lower (m : Nat) : (exampleWord m).Sublist (word m) ∧
    (exampleWord m).reverse = exampleWord m ∧ (exampleWord m).length = 22*m+3 := by
  have h : D.reverse.Sublist C := by decide
  have h' : (rep D m).reverse.Sublist (rep C m) := by rw [repReverse]; exact repSub h m
  refine ⟨((onLeft m).append h').append (onRight m),?_,?_⟩
  · simp [exampleWord,core,List.append_assoc]
  · simp only [exampleWord,arm,core,List.length_append,List.length_reverse,repLen,
      show A.length = 3 by decide,show D.length = 5 by decide,List.length_cons,List.length_nil]
    omega


def clean : Word → Bool
  | a::b::c::t => (!(a == b && b == c)) && clean (b::c::t)
  | _ => true

-- Every block starts in 0 and ends in 1. No triple can straddle a boundary.
inductive Blocks : Word → Prop where
  | nil : Blocks []
  | addA {w} : Blocks w → Blocks (A++w)
  | addB {w} : Blocks w → Blocks (B++w)

theorem cleanBlocks {w} (h : Blocks w) : clean w = true := by
  induction h with
  | nil => rfl
  | addA a ih =>
    cases a with
    | nil => rfl
    | addA => exact ih
    | addB => exact ih
  | addB a ih =>
    cases a with
    | nil => rfl
    | addA => exact ih
    | addB => exact ih

theorem more {v w : Word} (r : ∀ {l}, Blocks l → Blocks (v++l)) (n : Nat) (h : Blocks w) :
    Blocks (rep v n ++ w) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [rep,List.append_assoc]; exact r ih

theorem admissible (m : Nat) : clean (word m) = true ∧ (word m).length = 30*m+6 := by
  constructor
  · apply cleanBlocks
    unfold word left right
    rw [List.append_assoc]
    have h : Blocks (rep B (4*m+1) ++ []) := more (v:=B) Blocks.addB _ .nil
    rw [List.append_nil] at h
    apply more (v:=A) Blocks.addA
    apply more (v:=C) _ _ h
    intro l hl
    unfold C
    rw [List.append_assoc]
    exact .addB (.addA hl)
  · simp only [word,left,right,List.length_append,repLen,
      show A.length = 3 by decide,show B.length = 3 by decide,show C.length = 6 by decide]
    omega

theorem family (m : Nat) (hm : 1 ≤ m) :
    clean (word m) = true ∧ (word m).length = 30*m+6 ∧
    (∃ p : Word, p.Sublist (word m) ∧ p.reverse = p ∧ p.length = 22*m+3) ∧
    ∀ q : Word, q.Sublist (word m) → q.reverse = q →
      q.length ≤ 22*m+3 ∧ 4*q.length < 3*((word m).length-2) := by
  obtain ⟨cl,len⟩ := admissible m
  refine ⟨cl,len,⟨exampleWord m,lower m⟩,?_⟩
  intro q h p
  have H := upper m q h p
  exact ⟨H,by omega⟩

#print axioms upper
#print axioms lower
#print axioms admissible
#print axioms family


-- Transfer to the exact orientation of the paper, with true standing for 1.
def printed (m : Nat) : Word :=
  rep [true,true,false] (4*m+1) ++ rep [true,false,false,true,true,false] m ++
  rep [true,false,false] (4*m+1)

theorem cleanFlip (w : Word) : clean (w.map (!·)) = clean w := by
  induction w using clean.induct with
  | case1 a b c t ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,clean,clean]
    rw [List.map_cons,List.map_cons] at ih
    rw [ih]
    cases a <;> cases b <;> cases c <;> rfl
  | case2 w h =>
    match w with
    | [] | [_] | [_,_] => rfl
    | _::_::_::_ => exact False.elim (h _ _ _ _ rfl)

theorem hughes (m : Nat) (hm : 1 ≤ m) :
    clean (printed m) = true ∧ (printed m).length = 30*m+6 ∧
    (∃ p : Word, p.Sublist (printed m) ∧ p.reverse = p ∧ p.length = 22*m+3) ∧
    ∀ q : Word, q.Sublist (printed m) → q.reverse = q →
      q.length ≤ 22*m+3 ∧ 4*q.length < 3*((printed m).length-2) := by
  have E : printed m = (word m).map (!·) := by
    simp only [word,left,right,List.map_append,repMap]
    rfl
  obtain ⟨cl,len,⟨p,hp,pal,plen⟩,bound⟩ := family m hm
  rw [E, cleanFlip, List.length_map]
  refine ⟨cl,len,⟨p.map (!·),hp.map _,by rw [← List.map_reverse,pal],
    by rw [List.length_map,plen]⟩,?_⟩
  intro q h eq
  have h' := h.map (!·)
  have cancel (w : Word) : (w.map (!·)).map (!·) = w := by
    induction w <;> simp_all only [List.map_nil,List.map_cons,Bool.not_not]
  rw [cancel] at h'
  have H := bound _ h' (by rw [← List.map_reverse,eq])
  rwa [List.length_map] at H

#print axioms hughes
end Family
