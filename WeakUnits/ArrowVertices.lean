module
public import WeakUnits.MovingArrows

@[expose] public section

/-! # Vertices, paths and translations of the entire prescribed hom family -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

abbrev space (X : Pre (wreath C)) (a b : (ob X).obj 0) := (hom X a b).obj C.pt

theorem vertex_src (u : Vertex X a b) : (dom X).app u.val = a :=
  u.property.1.trans ((ob X).constant_zero a)

theorem vertex_dst (u : Vertex X a b) : (cod X).app u.val = b :=
  u.property.2.trans ((ob X).constant_zero b)

theorem rel_of_equal {u v : Vertex X a b} (e : (space X a b).cls u = (space X a b).cls v) :
    Same A u.val v.val := by
  have p : Components.Path (space X a b).edges u v := Quotient.exact e
  refine p.map Subtype.val ?_
  rintro _ _ ⟨t,rfl,rfl⟩
  let l : Vertex X a b := atEnd (X := space X a b) t 0
  exact ⟨t.val,rfl,rfl,(edgeBase A).app l.val,Boundary.Pair.ext
    (t.property.1.trans (congrArg (fun z => (ob X).constant z 1) (vertex_src l).symm))
    (t.property.2.trans (congrArg (fun z => (ob X).constant z 1) (vertex_dst l).symm))⟩

theorem edge_of_rel (k : KanFibration (edgeBase A)) {u v : Vertex X a b}
    (e : Same A u.val v.val) : ∃ w : (space X a b).obj 1, atEnd w 0 = u ∧ atEnd w 1 = v := by
  obtain ⟨t,l,r,p⟩ := e.compress k
  have q := still_ends p 0
  refine ⟨⟨t,?_,?_⟩,Subtype.ext l,Subtype.ext r⟩
  · exact q.1.trans (congrArg (fun z => (ob X).constant z 1)
      ((congrArg (dom X).app l).trans (vertex_src u)))
  exact q.2.trans (congrArg (fun z => (ob X).constant z 1)
    ((congrArg (cod X).app l).trans (vertex_dst u)))

theorem rel_iff (k : KanFibration (edgeBase A)) {u v : Vertex X a b} :
    Same A u.val v.val ↔ (space X a b).cls u = (space X a b).cls v := by
  refine ⟨?_,rel_of_equal⟩
  intro e
  obtain ⟨w,rfl,rfl⟩ := edge_of_rel k e
  exact Pasting.Arc.same w

abbrev leftBase (u : Vertex X a a) (b) := base (left u b) (keep (hom X a b))
abbrev leftOutput (u : Vertex X a a) (b) := output (left u b) (keep (hom X a b))
abbrev rightBase (a) (u : Vertex X b b) := base (keep (hom X a b)) (right a u)
abbrev rightOutput (a) (u : Vertex X b b) := output (keep (hom X a b)) (right a u)

theorem translations (g : A.Good S.wreathSystem) {e : Vertex X a a}
    (k : Same A e.val (unit a).val) (b : (ob X).obj 0) :
    IsIdentity (leftBase e b) (leftOutput e b) ∧ IsIdentity (rightBase b e) (rightOutput b e) := by
  obtain ⟨w,l,r⟩ := edge_of_rel (g.endpoints _) k
  exact ⟨translate_left g l r b,translate_right g l r b⟩
end Action
end
end Outer

end Positive
end WeakUnits.Theta
