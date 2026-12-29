module
public import Geometry.PortOccurrenceLabels
public import Geometry.OccurrenceIdeals

@[expose] public section

/-! # Cuts reconstructed as vertical compositions of arrows over the same two objects -/

namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}

variable (p : C.Two x y)

structure Factor where
  first : C.Two x y
  last : C.Two x y
  meet : C.output first = C.input last
  product : C.vertical₂ first last meet = p

def forget (u : Factor p) : (planeBook P).Pair p.val where
  left := u.first.val
  right := u.last.val
  seq := ⟨congrArg Incidence.Arrow.word u.meet,congrArg Subtype.val u.product⟩

def recover (u : (planeBook P).Pair p.val) : Factor p := by
  obtain ⟨h,t⟩ := (show u.left.dst = u.right.src ∧ u.left.seq u.right = p.val from u.seq)
  have w : C.graph.Walk x u.left.src y := by
    rw [← Cell.src_seq h,t]
    exact p.property
  have m := (u.left.walk C.low x y).mp w
  refine ⟨⟨_,w⟩,⟨u.right,h ▸ m⟩,Incidence.Arrow.ext rfl rfl h,Subtype.ext t⟩

def pairs : Factor p ≃ (planeBook P).Pair p.val where
  toFun := forget p
  invFun := recover p
  left_inv u := by cases u; rfl
  right_inv _ := rfl

def closed : Factor p ≃ LowerSet (Events (planeBook P) p.val) :=
  (pairs p).trans (cut _ _)

theorem at_cut (u : Factor p) (e : Index p) :
    Events.mk e ∈ closed p u ↔ (forget p u).mark e = true := Iff.rfl

theorem boundary (u : Factor p) :
    C.input u.first = C.input p ∧ C.output u.last = C.output p := by
  obtain ⟨h,t⟩ := (show u.first.val.dst = u.last.val.src ∧
    u.first.val.seq u.last.val = p.val from (forget p u).seq)
  exact ⟨Incidence.Arrow.ext rfl rfl ((Cell.src_seq h).symm.trans (congrArg Cell.src t)),
    Incidence.Arrow.ext rfl rfl ((Cell.dst_seq h).symm.trans (congrArg Cell.dst t))⟩

end
end WeakUnits.Geometry.Occurrence.Plane
