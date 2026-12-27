module
public import WeakUnits.SimplicialJoin

@[expose] public section

/-! # Reading the two simplices on opposite sides of a cut -/
namespace WeakUnits.Join.Nerves
open CutMaps CutMaps.Nerve
variable {I J : Thin} {m n : Nat}

def side (I J : Thin) : Map (sum I J) interval where
  app := Sum.elim (fun _ => false) (fun _ => true)
  mono := by
    intro x y h
    cases x <;> cases y <;> first | exact id | exact False.elim h | exact fun _ => rfl

def takeLeft (x : (sum I J).Obj) (h : (side I J).app x = false) : I.Obj :=
  match x with
  | .inl a => a
  | .inr _ => False.elim (Bool.noConfusion h)

def takeRight (x : (sum I J).Obj) (h : (side I J).app x = true) : J.Obj :=
  match x with
  | .inl _ => False.elim (Bool.noConfusion h)
  | .inr b => b

theorem left_eq (x : (sum I J).Obj) (h : (side I J).app x = false) :
    Sum.inl (takeLeft x h) = x := by cases x <;> first | rfl | cases h

theorem right_eq (x : (sum I J).Obj) (h : (side I J).app x = true) :
    Sum.inr (takeRight x h) = x := by cases x <;> first | rfl | cases h

def first (s : Simplex (sum I J) n) : Map (segment (thenMap s (side I J)) false) I where
  app i := takeLeft (s.app i.val) i.property
  mono := by
    intro i j h
    have e := s.mono (x := i.val) (y := j.val) h
    rw [← left_eq _ i.property,← left_eq (s.app j.val) j.property] at e
    exact e

def last (s : Simplex (sum I J) n) : Map (segment (thenMap s (side I J)) true) J where
  app i := takeRight (s.app i.val) i.property
  mono := by
    intro i j h
    have e := s.mono (x := i.val) (y := j.val) h
    rw [← right_eq _ i.property,← right_eq (s.app j.val) j.property] at e
    exact e

def split : Pasting.Map (simp (sum I J)) (join (simp I) (simp J)) :=
  ⟨fun s => ⟨thenMap s (side I J),map (first s),map (last s)⟩,fun _ _ => rfl⟩

end WeakUnits.Join.Nerves
