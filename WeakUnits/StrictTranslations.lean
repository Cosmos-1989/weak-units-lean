module
public import WeakUnits.TowerMultiplication
public import WeakUnits.CellTranslations

@[expose] public section

/-! # The strict maps from actual products have exactly the two translation tests -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

variable {U : Tower w S n} {V : Tower w T n}
    {p : FaceMap R S} {q : FaceMap R T} {k : FaceMap R S}
    {f : FaceMap T S} {i : Fin w}

def left (u : Strict f V U) (o : Operation i (q.seq f) p k) :
    Strict k (product q p V U).obj U :=
  o.multiply ((product q p V U).fst.seq u) (product q p V U).snd

def right (u : Strict f V U) (o : Operation i p (q.seq f) k) :
    Strict k (product p q U V).obj U :=
  o.multiply (product p q U V).fst ((product p q U V).snd.seq u)

theorem left_test (u : Strict f V U) (o : Operation i (q.seq f) p k) :
    (left u o).cellDK ↔
    ∀ a, leftDK u (b := q.map a) (a := p.map a) (o.along a) := by
  induction u generalizing D with
  | last m => exact Iff.rfl
  | @step C B d n T S f h L A V U m t ih =>
    let r := first q p L A
    let s := second q p L A
    have g := ih (p := s.next) (q := r.next) (o.next (r.seq m) s)
    constructor
    · intro e a
      constructor
      · intro z
        obtain ⟨⟨y,x⟩,v⟩ := e.1 a z
        exact ⟨y,x,v⟩
      intro y y' x x'
      exact g.mp e.2 ⟨a,(y,x),(y',x')⟩
    intro e
    constructor
    · intro a z
      obtain ⟨y,x,v⟩ := (e a).1 z
      exact ⟨(y,x),v⟩
    refine g.mpr ?_
    rintro ⟨a,⟨y,x⟩,⟨y',x'⟩⟩
    exact (e a).2 y y' x x'

theorem right_test (u : Strict f V U) (o : Operation i p (q.seq f) k) :
    (right u o).cellDK ↔
    ∀ a, rightDK u (b := q.map a) (a := p.map a) (o.along a) := by
  induction u generalizing D with
  | last m => exact Iff.rfl
  | @step C B d n T S f h L A V U m t ih =>
    let r := first p q A L
    let s := second p q A L
    have g := ih (p := r.next) (q := s.next) (o.next r (s.seq m))
    constructor
    · intro e a
      constructor
      · intro z
        obtain ⟨⟨x,y⟩,v⟩ := e.1 a z
        exact ⟨x,y,v⟩
      intro x x' y y'
      exact g.mp e.2 ⟨a,(x,y),(x',y')⟩
    intro e
    constructor
    · intro a z
      obtain ⟨x,y,v⟩ := (e a).1 z
      exact ⟨(x,y),v⟩
    refine g.mpr ?_
    rintro ⟨a,⟨x,y⟩,⟨x',y'⟩⟩
    exact (e a).2 x x' y y'

end
end WeakUnits.Cells.Native.Tower.Tensor
