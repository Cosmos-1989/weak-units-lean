module
public import Geometry.OccurrenceExchange
public import WeakUnits.TypedSubstitutions

@[expose] public section

/-! # The occurrence order for subdivision is reachability along numbered ports -/

namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}

abbrev drawing (a : Cell P) := (Board.exists_state a).choose

theorem drawn (a : Cell P) : (drawing a).state = a := (Board.exists_state a).choose_spec

theorem transport (D : Board P) (a : Cell P) (e : D.state = a) :
    let h := Eq.mp (congrArg (fun z => Words.Events (model2 P) z D.Event) e) D.events
    h.rel = Relation.TransGen (Feeds D.order D.steps) ∧
    ∀ q l, h.run q l ↔ Reading D q l := by
  subst a
  refine ⟨flow_eq D.plot,fun q l => ?_⟩
  change Orders.Route (overlap D.tile) D.order q ∧ Plot D.tile D.input q l D.output ↔ _
  constructor
  · rintro ⟨u,t⟩
    obtain ⟨m,h,g,_⟩ := ((linear_iff D).mpr u).realize
    exact (g.det t).1 ▸ h
  exact fun h => ⟨(linear_iff D).mp h.linear,h.plotted.1⟩

theorem feeds (a : Cell P) : (planeBook P).R a =
    Relation.TransGen (Feeds (drawing a).order (drawing a).steps) :=
  (transport (drawing a) a (drawn a)).1

theorem less {a : Cell P} (i j : Events (planeBook P) a) :
    i < j ↔ Relation.TransGen (Feeds (drawing a).order (drawing a).steps) i.name j.name := by
  change (planeBook P).R a i.name j.name ↔ _
  rw [feeds]

theorem recorded (a : Cell P) (q : List ((planeBook P).E a)) (l : History P) :
    ((planeBook P).D a).run q l ↔ Reading (drawing a) q l :=
  (transport (drawing a) a (drawn a)).2 q l

end
end WeakUnits.Geometry.Occurrence.Plane
