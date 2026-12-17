module
public import WeakUnits.Peaks

@[expose] public section

/-! # The local word property with executable moves -/
namespace WeakUnits.Rewriting.Marked
open Orders
variable {P : Rules} {Z : Three P} {E : Type}

inductive Toward (R : E → E → Prop) : Script Z E → Script Z E → Prop
  | first {a b c d : Action Z} {i j : E} (l : Script Z E) (h : Swap a b c d) (r : R i j) :
      Toward R ((i,a)::(j,b)::l) ((j,c)::(i,d)::l)
  | later (x : E × Action Z) {l k : Script Z E} :
      Toward R l k → Toward R (x::l) (x::k)

variable {s t r : Script Z E} {R : E → E → Prop} {i j a b : E} {v : List E}

theorem Toward.move (h : Toward R s t) : Move s t := by
  induction h with
  | first _ g _ => exact .first _ _ _ g
  | later _ _ ih => exact .later _ ih

theorem Toward.flip (h : Toward R s t) : ∃ i j, Flip i j (labels s) (labels t) ∧ R i j := by
  induction h with
  | first _ _ r => exact ⟨_,_,.first _,r⟩
  | later _ _ ih =>
    obtain ⟨i,j,f,k⟩ := ih
    exact ⟨i,j,.later _ f,k⟩

theorem Move.orient (h : Move s t) (nd : (labels s).Nodup)
    (total : ∀ i ∈ labels s, ∀ j ∈ labels s, i ≠ j → R i j ∨ R j i) :
    Toward R s t ∨ Toward R t s := by
  induction h with
  | first i j t g =>
    rcases total i List.mem_cons_self j (List.mem_cons_of_mem _ List.mem_cons_self)
      ((List.pairwise_cons.mp nd).1 j List.mem_cons_self) with r|r
    · exact .inl (.first t g r)
    · exact .inr (.first t g.reverse r)
  | later x _ ih =>
    rcases ih (List.nodup_cons.mp nd).2 (fun _ k _ m => total _
      (List.mem_cons_of_mem _ k) _ (List.mem_cons_of_mem _ m)) with r|r
    · exact .inl (.later x r)
    · exact .inr (.later x r)

theorem Toward.fork (tr : ∀ x y z, R x y → R y z → R x z)
    (h : Toward R s t) (nd : (labels s).Nodup)
    (g : Flip i j (labels s) v) (inv : R i j) : Peak R s t v := by
  induction h generalizing v with
  | @first a b c d u z q f p =>
    have m : (labels ((z,c)::(u,d)::q)).Nodup :=
      (Move.first u z q f).perm.nodup nd
    simp only [labels_cons] at g
    cases g with
    | first => exact .same rfl
    | later _ k =>
      cases q with
      | nil => cases k; rename_i h; cases h
      | cons x q =>
        obtain ⟨r,e⟩ := x
        rw [labels_cons] at k
        cases k with
        | first => exact Peak.first f p inv tr m
        | later _ k =>
          refine .square inv (.later z (.later u k)) ?_
          intro w y l
          obtain ⟨w,rfl,t,mb⟩ := y.pop m l
          obtain ⟨w,rfl,t',b'⟩ := mb.pop (List.nodup_cons.mp m).2 t
          exact ⟨(u,a)::(z,b)::w,congrArg (fun q => u::z::q) t',
            .later _ (.later _ b'),.first _ _ _ f⟩
  | @later x l k f ih =>
    have m := (Move.later x f.move).perm.nodup nd
    obtain ⟨r,e⟩ := x
    cases f with
    | first _ p q =>
      simp only [labels_cons] at g
      cases g with
      | first => exact Peak.second p q inv tr m
      | later _ g => exact (ih (List.nodup_cons.mp nd).2 g).later _ m
    | later y u =>
      obtain ⟨w,b⟩ := y
      simp only [labels_cons] at g
      cases g with
      | later _ g => exact (ih (List.nodup_cons.mp nd).2 g).later _ m
      | first =>
        refine .square inv (.first _) ?_
        intro w' v' g
        obtain ⟨a,d,rfl,k⟩ := v'.front m g
        exact ⟨_,rfl,.first _ _ _ k,.later _ (.later _ u.move)⟩

end WeakUnits.Rewriting.Marked
