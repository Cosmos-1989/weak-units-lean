module
public import WeakUnits.ReadPortHistory

@[expose] public section

/-! # Recovering linear extensions from the labelled wiring alone -/
namespace WeakUnits.Rewriting
open Line Orders
namespace Connections
variable {P : Rules} (D : Board P)
    {q r : List D.Event} {l m : History P}
/-- A reading of a port diagram uses each occurrence once and runs
between the displayed words, with fixed box labels and wiring. -/
structure Reading (q : List D.Event) (l : History P) : Prop where
  perm : D.order.Perm q
  run : Run D.path.src l D.path.dst
  rules : l.map Step.rule = q.map (fun i => (D.tile i).rule)
  wires : Same D.path.src.length D.order D.steps q l

def Linear (q : List D.Event) : Prop :=
  D.order.Perm q ∧ Orders.Extends (Relation.TransGen (Feeds D.order D.steps)) q

theorem linear_iff : Linear D q ↔ Route (overlap D.tile) D.order q := by
  rw [schedule_iff _ D.nodup D.finite,flow_eq D.plot]
  exact Iff.rfl

variable {D}

theorem Reading.linear (h : Reading D q l) : Linear D q :=
  ⟨h.perm,by rw [h.wires.feeds]; exact extends_order (h.perm.nodup D.nodup) l⟩

theorem Reading.unique (h : Reading D q l) (k : Reading D q m) : l = m := by
  have length : q.length = l.length := by
    simpa only [List.length_map] using (congrArg List.length h.rules.symm)
  exact (h.wires.symm.trans k.wires).recover (h.perm.nodup D.nodup)
    (h.rules.trans k.rules.symm) length h.run k.run

theorem Linear.realize (h : Linear D q) :
    ∃ l, Reading D q l ∧ Plot D.tile D.input q l D.output ∧ Exchange D.steps l := by
  obtain ⟨k,t,v,w⟩ := Connections.realize D.plot ((linear_iff D).mp h)
  exact ⟨k,⟨h.1,t.run,labels t,w⟩,t,v⟩

theorem Reading.plotted (h : Reading D q l) :
    Plot D.tile D.input q l D.output ∧ Exchange D.steps l := by
  obtain ⟨m,k,t⟩ := h.linear.realize
  exact (h.unique k).symm ▸ t

theorem Reading.schedule (h : Reading D q l) (k : Reading D r l) : q = r :=
  h.plotted.1.rigid k.plotted.1
    ((slices ((linear_iff D).mp h.linear)).symm.trans (slices ((linear_iff D).mp k.linear)))

theorem read_iff (D : Board P) (l : History P) :
    Exchange D.steps l ↔ ∃ q, Reading D q l := by
  constructor
  · intro e
    obtain ⟨q,t,v⟩ := D.plot.move e
    exact ⟨q,v.perm,t.run,labels t,labelled D.plot t (slices v)⟩
  rintro ⟨q,h⟩
  exact h.plotted.2

end Connections
end WeakUnits.Rewriting
