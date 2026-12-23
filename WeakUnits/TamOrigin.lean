module
public import WeakUnits.TamAxisComponents

@[expose] public section

/-! # Comparison of the two choices of zero multi-index -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

def baseMap (n : Nat) : (grid n).hom (grid n).pt (idx (zero n)) :=
  (origin n).symm ▸ (grid n).unit (grid n).pt

def object (S : Pre (grid (n+1))) (x : (view S).pt (zero (n+1)) 0) :
    (S.obj (0,(grid n).pt)).obj 0 := ((lane S 0).act (baseMap n)).app x

def fromObject (S : Pre (grid (n+1))) (x : (S.obj (0,(grid n).pt)).obj 0) :
    (view S).pt (zero (n+1)) 0 := ((lane S 0).act ((grid n).last _)).app x

theorem object_from (S : Pre (grid (n+1))) (x : (S.obj (0,(grid n).pt)).obj 0) :
    object S (fromObject S x) = x :=
  ((lane S 0).comp _ _ x).trans
    ((congrArg (fun u => ((lane S 0).act u).app x)
      (((grid n).unique _).trans ((grid n).unique ((grid n).unit _)).symm)).trans
        ((lane S 0).ident x))

theorem from_object (S : Pre (grid (n+1))) (x : (view S).pt (zero (n+1)) 0) :
    fromObject S (object S x) = x :=
  ((lane S 0).comp _ _ x).trans
    ((congrArg (fun u => ((lane S 0).act u).app x) (terminal _ ((grid n).unit _))).trans
      ((lane S 0).ident x))

def names (S : Pre (grid (n+1))) (z : Tuple (view S) m) : Pts S m :=
  fun i => object S (z i)

theorem names_onto (z : Pts (C := grid n) S m) : ∃ a, names S a = z :=
  ⟨fun i => fromObject S (z i),funext fun i => object_from S (z i)⟩

theorem object_natural (f : Transform S T) (x : (view S).pt (zero (n+1)) 0) :
    object T ((readMap f).app x) = (f.val (0,(grid n).pt)).app (object S x) :=
  ((laneMap f 0).natural _ x).symm

end
end WeakUnits.Tamsamani.Coordinates
