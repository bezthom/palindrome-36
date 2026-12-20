import Search
namespace Adjacent

def within (w : Word) (k : Nat) := ∀ x ∈ w, x < k
def Good (k m : Nat) (target w : Word) :=
  ∃ n, Has w n ∧ w.length ≤ (k-1)*n+1 ∧
    (w.length = (k-1)*m+1 → n ≤ m → ∃ g : Nat → Nat, target.map g = w.reverse ∧ ∀ i j, g i = g j → i = j)

def swap (a b i : Nat) := if i = a then b else if i = b then a else i
theorem undo (a b i : Nat) : swap a b (swap a b i) = i := by
  unfold swap; (repeat' split) <;> omega
theorem restore (a b : Nat) (w : Word) : (w.map (swap a b)).map (swap a b) = w := by
  induction w <;> simp_all [undo]
theorem safe (a b : Nat) (w : Word) (h : clean w = true) :
    clean (w.map (swap a b)) = true := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [clean,Bool.and_eq_true] at h
    rw [List.map_cons,clean,Bool.and_eq_true]
    refine ⟨?_,ih h.2⟩
    cases w with
    | nil => rfl
    | cons j w =>
      have ne : i ≠ j := by simpa [legal] using h.1
      have e : swap a b i ≠ swap a b j := by
        intro he
        apply ne
        simpa [undo] using congrArg (swap a b) he
      simp [legal,e]

theorem back {k m a b target w} (h : Good k m target (w.map (swap a b))) :
    Good k m target w := by
  obtain ⟨n,⟨p,hp,pal,len⟩,le,unique⟩ := h
  simp only [List.length_map] at le unique
  have H := hp.map (swap a b)
  rw [restore] at H
  refine ⟨n,⟨_,H,by rw [← List.map_reverse,pal],by rw [List.length_map,len]⟩,le,?_⟩
  intro he hn
  obtain ⟨g,e,inj⟩ := unique he hn
  refine ⟨swap a b ∘ g,by rw [← List.map_map,e,← List.map_reverse,restore],?_⟩
  intro i j eq
  apply inj
  simpa [Function.comp_def,undo] using congrArg (swap a b) eq

theorem suffix (u w : Word) (h : clean (u++w) = true) : clean w = true := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    rw [List.cons_append,clean,Bool.and_eq_true] at h
    exact ih h.2

theorem sound (k m : Nat) (target : Word) (d used : Nat) (w : Word) (r : Row)
    (valid : Valid w r) (old : within w used)
    (ok : scan k m target d used w r = true) (u : Word) (fit : u.length ≤ d)
    (bd : within u k) (lim : (u.reverse++w).length ≤ (k-1)*(m+2)+1)
    (allow : clean (u.reverse++w) = true) : Good k m target (u.reverse++w) := by
  induction d generalizing used w r u
  all_goals
    rw [scan] at ok
    split at ok
    · rename_i high
      obtain ⟨p,hp,pal,len⟩ := score valid
      have L := Nat.mul_le_mul_left (k-1) high
      exact ⟨val r,⟨p,hp.trans (List.sublist_append_right _ _),pal,len⟩,by omega,by intros;omega⟩
    split at ok
    · contradiction
    rename_i enough
    split at ok
    · contradiction
    rename_i he
    cases u
    ·
      simp only [List.reverse_nil,List.nil_append]
      refine ⟨val r,score valid,by omega,?_⟩
      intro h1 h2
      have H : w.reverse = target := Classical.byContradiction (fun e => he ⟨h1,h2,e⟩)
      exact ⟨id, by simp [H],by simp⟩
    simp only [List.length_cons] at fit
    try omega
  rename_i d ih low b u
  have bk : b < k := bd b (by simp)
  let x := min b used
  let g := swap b x
  have bx : g b = x := by simp [g,swap]
  have fx : w.map g = w := by
    refine (List.map_congr_left (f:=g) (g:=id) (l:=w) ?_).trans (by simp)
    · intro i hi
      have := old i hi
      unfold g x swap
      (repeat' split) <;> simp <;> omega
  have Eq : ((b::u).reverse++w).map g = (u.map g).reverse++(x::w) := by
    simp [List.map_reverse,fx,bx]
  apply back (a:=b) (b:=x)
  have allow' := safe b x _ allow
  have lim' : (((b::u).reverse++w).map g).length ≤ (k-1)*(m+2)+1 := by simpa using lim
  change clean (((b::u).reverse++w).map g) = true at allow'
  change Good k m target (((b::u).reverse++w).map g)
  rw [Eq] at allow' lim' ⊢
  have legal' := suffix _ _ allow'
  rw [clean,Bool.and_eq_true] at legal'
  apply ih (max used (x+1)) (x::w) (grow x r) (growValid x valid) _ _ (u.map g)
    (by rw [List.length_map];omega) _ lim' allow'
  · intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · omega
    · have := old j h; omega
  · have hh := List.all_eq_true.mp ok x (List.mem_range.mpr (by unfold x;omega))
    simpa [legal'.1] using hh
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have := bd i (List.mem_cons_of_mem _ hi)
    unfold g swap x
    (repeat' split) <;> omega

theorem classification {k m target} (checked : test k m target = true)
    (w : Word) (len : w.length ≤ (k-1)*(m+2)+1)
    (bd : within w k) (hw : clean w = true) : Good k m target w := by
  have B : within w.reverse k := by simpa [within] using bd
  simpa using sound k m target _ 0 [] .nil .nil (by simp [within]) checked w.reverse
    (by simpa) B (by simpa) (by simpa)

#print axioms classification
end Adjacent

