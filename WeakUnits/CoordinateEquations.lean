module
public import WeakUnits.CoordinateExtension
public import WeakUnits.NervePushout

@[expose] public section

/-! # Computing the actions on renamed sections and commuting maps -/

namespace WeakUnits.Theta.Literal
open Site
noncomputable section
variable {C D : Cat} {X Y Z : SetPre C} {B : SetPre D}

variable {A : Type} {a b : Entry A}

def send (e : a = b) : a.carrier → b.carrier := cast (congrArg Entry.carrier e)

theorem send_read (e : a = b) (t : a.carrier) :
    b.read (send e t) = a.read t := by cases e; rfl

theorem send_write (e : a = b) (t : A) :
    send e (a.write t) = b.write t := by cases e; rfl

variable (p : Table X) (q : Table Y) (r : Table Z)

def move (f : NatMap X Y) : NatMap (rename p) (rename q) :=
  (read p).to.seq (f.seq (read q).inv)

theorem move_comp (f : NatMap X Y) (g : NatMap Y Z) :
    (move p q f).seq (move q r g) = move p r (f.seq g) := by
  apply NatMap.ext
  intro x t
  exact congrArg (fun b => (r x).write (g.app b)) ((q x).restore _)

theorem act_at {x y : C.Obj} {i : Entry (X.obj x)} {j : Entry (X.obj y)}
    (e : p x = i) (h : p y = j) (u : C.hom x y) (t : j.carrier) :
    send e ((rename p).res u (send h.symm t)) = i.write (X.res u (j.read t)) := by
  change send e ((p x).write (X.res u ((p y).read _))) = _
  rw [send_write,send_read h.symm]

theorem map_at {x : C.Obj} {i : Entry (X.obj x)} {j : Entry (Y.obj x)}
    (e : p x = i) (h : q x = j) (f : NatMap X Y) (t : i.carrier) :
    send h ((move p q f).app (send e.symm t)) = j.write (f.app (i.read t)) := by
  change send h ((q x).write (f.app ((p x).read _))) = _
  rw [send_write,send_read e.symm]

end
end WeakUnits.Theta.Literal
