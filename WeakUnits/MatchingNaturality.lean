module
public import WeakUnits.MatchingLower

@[expose] public section

/-! # Strict naturality of the gluing construction over diagrams -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Matching
open Pasting.Arc (atEnd Joins Covers Separates)
variable {a b c : (siteCat n).Obj}

variable {D E F : Data n}

structure Change (D E : Data n) where
  target : Transform D.Y E.Y
  base : NatMap D.R E.R
  side : ∀ j, NatMap (D.A j) (E.A j)
  leg : ∀ {a} j (r : D.R.obj a), (side j).app ((D.leg j).app r) = (E.leg j).app (base.app r)
  mark : ∀ {a} j (x : (D.A j).obj a),
    (target.val a).app ((D.mark j).app x) = (E.mark j).app ((side j).app x)
  motion : ∀ {a} (r : D.R.obj a), (target.val a).app (D.path.app r) = E.path.app (base.app r)

namespace Change

def id (D : Data n) : Change D D where
  target := Transform.id D.Y
  base := ⟨fun x => x,fun _ _ => rfl⟩
  side _ := ⟨fun x => x,fun _ _ => rfl⟩
  leg _ _ := rfl
  mark _ _ := rfl
  motion _ := rfl

def seq (u : Change D E) (v : Change E F) : Change D F where
  target := u.target.thenMap v.target
  base := u.base.seq v.base
  side j := (u.side j).seq (v.side j)
  leg j r := (congrArg (v.side j).app (u.leg j r)).trans (v.leg _ _)
  mark j x := (congrArg (v.target.val _).app (u.mark j x)).trans (v.mark _ _)
  motion r := (congrArg (v.target.val _).app (u.motion r)).trans (v.motion _)

variable (u : Change D E)

def send (p : Pair D c) : Pair E c where
  rim := p.rim.post u.base
  cells j := (u.side j).app (p.cells j)
  faces := by
    intro j
    apply Label.ext
    intro a f k
    exact ((u.side j).natural f _).symm.trans ((congrArg (u.side j).app
      (Label.at_eq (p.faces j) f k)).trans (u.leg _ _))
  link := by
    have h := p.link.map (p := boundary D c) (q := boundary E c) (u.target.val c) (((bound n).map u.target).val c)
      (Pasting.Map.ext fun x => Label.ext fun f _ => (u.target.natural f x).symm)
    have eq : (((bound n).map u.target).val c).app (p.rim.post D.path) =
        (p.rim.post u.base).post E.path := Label.ext fun _ _ => u.motion _
    unfold marked at *
    rw [eq,u.mark,u.mark] at h
    exact h

def transform : NatMap (middle D) (middle E) :=
  ⟨u.send,fun f p => Pair.ext rfl fun j => (u.side j).natural f (p.cells j)⟩

theorem projects (j) : u.transform.seq (projection E j) =
    (projection D j).seq (u.side j) := rfl

theorem restricts : (lowerPair D).seq u.transform = u.base.seq (lowerPair E) :=
  NatMap.ext fun r => Pair.ext (Label.ext fun f _ => u.base.natural f r) fun j => u.leg j r

theorem unit (p : Pair D c) : (id D).send p = p := Pair.ext (Label.ext fun _ _ => rfl) fun _ => rfl

theorem comp (v : Change E F) :
    (u.seq v).transform = u.transform.seq v.transform := rfl

end Change
end Matching

end
end WeakUnits.Theta.Positive.PureSite
