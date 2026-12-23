module
public import WeakUnits.IteratedTruncation
public import WeakUnits.TwoEndedLift

@[expose] public section

/-! # Lifts of a fixed edge with prescribed final vertex -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

namespace Moving
open Arc (fibre atEnd)
open PathObject
open Track
variable (p : Map X Y) (w : Y.obj 1)

abbrev side (i : Fin 2) := (fibre p (atEnd w i)).toSimp
abbrev lines := (fibre (paths p) (walk w)).toSimp
abbrev endpoint (i : Fin 2) : Map (lines p w) (side p w i) := evaluationOver p (walk w) i

variable (b : (side p w 1).obj 0)
abbrev fixed := (fibre (endpoint p w 1) b).toSimp
abbrev start : Map (fixed p w b) (side p w 0) :=
  (fibre (endpoint p w 1) b).incl.thenMap (endpoint p w 0)

theorem fixed_acyclic (t : KanFibration p) : Acyclic (fixed p w b) :=
  acyclic_fibre (moves t (walk w) 1) b

def constantAt (U : Sub K) (z : X.obj 0) : PartialMap U X :=
  ⟨fun _ _ => X.constant z _,fun u _ _ => (X.constant_natural z u).symm⟩

def forget : Map (fixed p w b) (path X) :=
  (fibre (endpoint p w 1) b).incl.thenMap (fibre (paths p) (walk w)).incl

def cutBack {V : Sub K} (q : PartialMap V (path X))
    (f : q.post (paths p) = constantAt V (walk w))
    (e : q.post (ev X 1) = constantAt V b.val) : PartialMap V (fixed p w b) where
  val z h := ⟨⟨q.val z h,val_eq f z h⟩,Subtype.ext (val_eq e z h)⟩
  natural u z h := Subtype.ext (Subtype.ext (q.natural u z h))

theorem start_kan (t : KanFibration p) : KanFibration (start p w b) := by
  intro K U V j h c d a
  let r := c.post (forget p w b)
  let s := d.post (fibre p (atEnd w 0)).incl
  let y := constantAt V (walk w)
  have l : along (trace r) 0 = s.restr j :=
    PartialMap.ext fun z g => congrArg Subtype.val (val_eq a z g)
  have u : along (trace r) 1 = (constantAt V b.val).restr j :=
    PartialMap.ext fun z g => congrArg Subtype.val (c.val z g).property
  have o : r.post (paths p) = y.restr j :=
    PartialMap.ext fun z g => (c.val z g).val.property
  have i : s.post p = along (trace y) 0 :=
    PartialMap.ext fun z g => (d.val z g).property.trans (Arc.pull_end w 0 _)
  have v : (constantAt V b.val).post p = along (trace y) 1 := by
    apply PartialMap.ext
    intro n z e
    exact (Over.const_eq (g := p) (b.property.trans (Y.constant_zero _)) n).trans
      (Arc.pull_end w 1 n)
  obtain ⟨q,x,m,f,k⟩ := lift_both t j h (trace r) s (constantAt V b.val) (trace y)
    l u (congrArg trace o) i v
  have z := trace_pack q
  have e : (pack q).post (paths p) = y :=
    trace_inj ((congrArg (fun a => PartialMap.post a p) z).trans k)
  have g : (pack q).post (ev X 1) = constantAt V b.val :=
    (congrArg (fun a => along a 1) z).trans f
  have a₁ : (pack q).post (ev X 0) = s := (congrArg (fun a => along a 0) z).trans m
  have a₂ : (pack q).restr j = r :=
    trace_inj ((congrArg (fun a => a.restr (mono j)) z).trans x)
  exact ⟨cutBack p w b (pack q) e g,
    PartialMap.ext fun z h => Subtype.ext (Subtype.ext (val_eq a₂ z h)),
    PartialMap.ext fun z h => Subtype.ext (val_eq a₁ z h)⟩

end Moving
end WeakUnits.Pasting.Fillers
