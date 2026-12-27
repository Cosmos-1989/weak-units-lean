module
public import WeakUnits.LabelledGraph
public import WeakUnits.StrictComputadTower
public import WeakUnits.VerticalValue

@[expose] public section

/-! # The two-globes of the free category of discrete three-arrows -/

namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary Incidence Cube Axis Construction

variable {P : Rules} {Z : Three P} (C : Computad Z)
noncomputable section

/-- Keep the entire original graph. The new two-generators are indexed by
the three-generators and have their exterior one-dimensional boundaries. -/
def barPlane : Computad (emptyThree Z.enlarged) :=
  ⟨C.graph,C.low.enlarged C.high,fun v => nomatch v⟩

/-- The actual discrete arrows with both endpoints retained, including
the identity of the empty walk at each object. -/
structure AntichainCell (C : Computad Z) where
  start : C.graph.Obj
  stop : C.graph.Obj
  top : Cell3 Z
  walk : C.graph.Walk start top.src.src stop
  discrete : top.Discrete

variable {C}

theorem AntichainCell.ext {a b : C.AntichainCell}
    (i : a.start = b.start) (e : a.top = b.top) : a = b := by
  obtain ⟨x,y,u,h,d⟩ := a
  obtain ⟨z,w,v,k,f⟩ := b
  change x = z at i
  change u = v at e
  subst z v
  cases h.dst_eq k
  rfl

def decodeBar (p : C.barPlane.Globe₂) : C.AntichainCell :=
  ⟨p.src,p.dst,(raiseArrow p.principal.val).val,
    by rw [raise_src,Fill.src_act]; exact p.principal.property,
    (raiseArrow p.principal.val).property⟩

def encodeBar (a : C.AntichainCell) : C.barPlane.Globe₂ :=
  classify₂ (C := C.barPlane) (i := a.start) (j := a.stop)
    ⟨flatten ⟨a.top,a.discrete⟩,by rw [flat_src]; exact a.walk⟩

theorem encodeBar_spec (a : C.AntichainCell) :
    (encodeBar a).principal.val = flatten ⟨a.top,a.discrete⟩ ∧
      (encodeBar a).src = a.start ∧ (encodeBar a).dst = a.stop := classify₂_spec _

theorem decode_encode (a : C.AntichainCell) : decodeBar (encodeBar a) = a := by
  apply AntichainCell.ext (encodeBar_spec a).2.1
  change (raiseArrow (encodeBar a).principal.val).val = a.top
  rw [(encodeBar_spec a).1,raise_flatten]

theorem encode_decode (p : C.barPlane.Globe₂) : encodeBar (decodeBar p) = p := by
  refine Based.same (Stack.Label.globe_ext ?_) 0 (Nat.zero_le _) (encodeBar_spec _).2.1
  change (encodeBar (decodeBar p)).principal.val = p.principal.val
  rw [(encodeBar_spec _).1]
  exact flatten_raise p.principal.val

end
end WeakUnits.Rewriting.Computad
