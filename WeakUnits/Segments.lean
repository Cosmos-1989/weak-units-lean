module
public import WeakUnits.RestrictSquare

@[expose] public section

/-! # Drawing a specified factor of a concrete composite history -/
namespace WeakUnits.Rewriting
open Orders Line Color
variable {P : Rules} {A D : Board P} {J : Type}

/-- The positions of the factor are fixed, even when histories have
multiple identical steps. -/
def Segment (n : Nat) (p q : Path P) : Prop :=
  ∃ l u v r, q.steps = l ++ frame u v p.steps ++ r ∧ l.length = n ∧
    Run q.src l (u ++ p.src ++ v)

def SublistAt (n : Nat) (p q : List J) : Prop := ∃ l r, q = l ++ p ++ r ∧ l.length = n

theorem SublistAt.unique {n : Nat} {p q l : List J}
    (h : SublistAt n p l) (k : SublistAt n q l) (e : p.length = q.length) : p = q := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,u,f⟩ := k
  rw [List.append_assoc,List.append_assoc] at u
  exact List.append_inj_left (List.append_inj_right u f.symm) e

theorem SublistAt.map {I : Type} {n : Nat} {p q : List J}
    (h : SublistAt n p q) (f : J → I) : SublistAt n (p.map f) (q.map f) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨a.map f,b.map f,by rw [List.map_append,List.map_append],by simp⟩

theorem Board.draw (p : Path P) : ∃ D : Board P, D.path = p := by
  obtain ⟨C,e,k⟩ := coordinates_boundary p.runs
  exact ⟨⟨_,C.tile,C.input,C.output,List.finRange _,p.steps,List.nodup_finRange _,
    List.mem_finRange,C.plotted⟩,Path.ext e k rfl⟩

variable {n : Nat} {p q : Path P}

theorem Segment.draw (h : Segment n p q) :
    ∃ (A D : Board P) (B : Subboard A D), A.path = p ∧ D.path = q ∧
      SublistAt n (A.order.map B.inc) D.order := by
  obtain ⟨D,rfl⟩ := Board.draw q
  obtain ⟨l,u,v,r,e,rfl,a⟩ := h
  have t := D.plot
  change D.steps = _ at e
  rw [e] at t
  obtain ⟨z,b,c,m,t,_⟩ := t.split_steps
  obtain ⟨x,s,j,g,k,o⟩ := t.split_steps
  have f := k.run.dst_eq a
  obtain ⟨w,V,rfl,ex,rfl⟩ := cut f
  obtain ⟨U,X,rfl,rfl,y⟩ := cut ex
  obtain ⟨Y,_,t⟩ := o.peel (w := p.dst) (by rw [y]; exact p.runs)
  rw [g] at m
  obtain ⟨A,B,i,d,w,lq⟩ := segment_board m t
  have dy : read Y = p.dst := t.plot.run.dst_eq (by rw [y]; exact p.runs)
  have ea : A.path = p := Path.ext ((congrArg read i).trans y) ((congrArg read d).trans dy) w
  exact ⟨A,D,B,ea,rfl,s,c,by rw [lq,m],k.length⟩

theorem Board.Marks.tags_eq {c : A.Event → J} {a : Cell (colored P J).rules}
    (h : A.Marks a c) {r : Path (colored P J).rules} (k : a = Cell.ofPath r)
    (e : (erase P J).path r = A.path) : A.order.map c = tags r.steps := by
  rw [k] at h
  obtain ⟨_,l,g,d⟩ := Board.marks_mk.mp h
  obtain ⟨t,w⟩ := plot_iff.mp d
  have a : (erase P J).word r.steps = A.steps := congrArg Path.steps e
  rw [a] at t
  obtain rfl := A.plot.rigid t (slices g)
  exact w

theorem Subboard.tags {c : A.Event → J} {d : D.Event → J} (B : Subboard A D)
    (m : SublistAt n (A.order.map B.inc) D.order)
    (e : SublistAt n (A.order.map c) (D.order.map d)) :
    ∀ i, d (B.inc i) = c i := by
  have h := m.map d
  rw [List.map_map] at h
  have k := h.unique e (by simp)
  exact fun i => List.map_inj_left.mp k i (A.finite i)

@[simp] theorem Color.tags_frame (l : History (colored P J).rules) (u v : Word P) :
    tags (frame u v l) = tags l := by
  simp [frame,tags,Step.pad,Function.comp_def]

@[simp] theorem Color.tags_append (l k : History (colored P J).rules) :
    tags (l ++ k) = tags l ++ tags k := List.map_append

@[simp] theorem Color.tags_length (l : History (colored P J).rules) :
    (tags l).length = l.length := List.length_map _

end WeakUnits.Rewriting
