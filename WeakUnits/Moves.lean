module
public import WeakUnits.Braid
public import WeakUnits.Factorizations

@[expose] public section

/-!
# Adjacent moves on named actions

The labels move with their occurrences through a square. An enabled
move is determined by its source history and its output list of names
provided the names are distinct.
-/
namespace WeakUnits.Rewriting.Marked
open Orders Histories
variable {P : Rules} {Z : Three P} {E : Type}

abbrev Script (Z : Three P) (E : Type) := List (E × Action Z)

def labels (l : Script Z E) : List E := l.map Prod.fst
def plain (l : Script Z E) : List (Action Z) := l.map Prod.snd

inductive Move : Script Z E → Script Z E → Prop
  | first {a b c d : Action Z} (i j : E) (l : Script Z E) (h : Swap a b c d) :
      Move ((i,a)::(j,b)::l) ((j,c)::(i,d)::l)
  | later (x : E × Action Z) {l k : Script Z E} : Move l k → Move (x::l) (x::k)

variable {l k m : Script Z E} {i j : E} {a b : Action Z}

@[simp] theorem labels_cons (x : E × Action Z) (l : Script Z E) :
    labels (x::l) = x.1 :: labels l := rfl

@[simp] theorem plain_cons (x : E × Action Z) (l : Script Z E) :
    plain (x::l) = x.2 :: plain l := rfl

@[simp] theorem labels_append (l k : Script Z E) :
    labels (l ++ k) = labels l ++ labels k := List.map_append

@[simp] theorem plain_append (l k : Script Z E) :
    plain (l ++ k) = plain l ++ plain k := List.map_append

theorem expose {p q : List E} (h : labels l = p ++ i :: j :: q) :
    ∃ u v a b, l = u ++ (i,a)::(j,b)::v ∧ labels u = p ∧ labels v = q := by
  induction p generalizing l with
  | nil =>
    cases l with
    | nil => contradiction
    | cons x l =>
      cases l with
      | nil => cases h
      | cons y l =>
        obtain ⟨rfl,t⟩ := List.cons.inj h
        obtain ⟨rfl,rfl⟩ := List.cons.inj t
        exact ⟨[],l,x.2,y.2,rfl,rfl,rfl⟩
  | cons z p ih =>
    cases l with
    | nil => contradiction
    | cons x l =>
      obtain ⟨rfl,t⟩ := List.cons.inj h
      obtain ⟨u,v,a,b,rfl,rfl,rfl⟩ := ih t
      exact ⟨x::u,v,a,b,rfl,rfl,rfl⟩

namespace Move

theorem reverse (h : Move l k) : Move k l := by
  induction h with
  | first i j t g => exact .first _ _ _ g.reverse
  | later _ _ ih => exact .later _ ih

theorem flip (h : Move l k) : ∃ i j, Flip i j (labels l) (labels k) := by
  induction h with
  | first i j t g => exact ⟨i,j,.first _⟩
  | later x _ ih =>
    obtain ⟨i,j,v⟩ := ih
    exact ⟨i,j,.later x.1 v⟩

theorem perm (h : Move l k) : (labels l).Perm (labels k) :=
  let ⟨_,_,f⟩ := h.flip
  f.perm

theorem after (p : Script Z E) (h : Move l k) : Move (p ++ l) (p ++ k) := by
  induction p with
  | nil => exact h
  | cons x _ ih => exact .later x ih

theorem suffix (h : Move l k) (p : Script Z E) : Move (l ++ p) (k ++ p) := by
  induction h with
  | first _ _ _ g => exact .first _ _ _ g
  | later x _ ih => exact .later x ih

theorem pop {x : E × Action Z} {t : List E} (h : Move (x::l) k)
    (nd : (labels (x::l)).Nodup) (e : labels k = x.1 :: t) :
    ∃ u, k = x::u ∧ labels u = t ∧ Move l u := by
  cases h with
  | first i j v g =>
    exact False.elim ((List.nodup_cons.mp nd).1
      ((List.cons.inj e).1 ▸ List.mem_cons_self))
  | later _ q => exact ⟨_,rfl,(List.cons.inj e).2,q⟩

theorem front (h : Move ((i,a)::(j,b)::l) k)
    (nd : (labels ((i,a)::(j,b)::l)).Nodup)
    (e : labels k = j::i::labels l) :
    ∃ c d, k = (j,c)::(i,d)::l ∧ Swap a b c d := by
  cases h with
  | first _ _ _ q => exact ⟨_,_,rfl,q⟩
  | later _ _ =>
    have ne : i ≠ j := (List.pairwise_cons.mp nd).1 j List.mem_cons_self
    exact False.elim (ne (List.cons.inj e).1)

theorem at_pair {p : Script Z E} (h : Move (p ++ (i,a)::(j,b)::l) k)
    (nd : (labels (p ++ (i,a)::(j,b)::l)).Nodup)
    (e : labels k = labels p ++ j::i::labels l) :
    ∃ c d, k = p ++ (j,c)::(i,d)::l ∧ Swap a b c d := by
  induction p generalizing k with
  | nil => exact h.front nd e
  | cons x p ih =>
    obtain ⟨u,rfl,g,f⟩ := h.pop nd e
    obtain ⟨c,d,rfl,w⟩ := ih f (List.nodup_cons.mp nd).2 g
    exact ⟨c,d,rfl,w⟩

theorem unique (nd : (labels l).Nodup) (h : Move l k) (g : Move l m)
    (e : labels k = labels m) : k = m := by
  induction h generalizing m with
  | first _ _ _ t =>
    obtain ⟨_,_,rfl,v⟩ := g.front nd e.symm
    obtain ⟨rfl,rfl⟩ := t.unique v
    rfl
  | later x _ ih =>
    obtain ⟨u,rfl,s,f⟩ := g.pop nd e.symm
    exact congrArg (List.cons x) (ih (List.nodup_cons.mp nd).2 f s.symm)

end Move
end WeakUnits.Rewriting.Marked
