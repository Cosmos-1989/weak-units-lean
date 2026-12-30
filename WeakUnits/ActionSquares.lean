module
public import WeakUnits.ConstantFamilies

@[expose] public section

/-! # Restriction of a multiplicative square to either translation -/
namespace WeakUnits.Theta.Positive.RealizedProduct
open Pasting (Arrow HEquiv Homotopic)
open Pasting.Translation (hold evaluate flip cancel)
open Pasting.Coordinates (joint)
open Rect.Direct (component)
noncomputable section
variable {C : Cat} {X Y Z W : Pre C} {p : Transform W X} {q : Transform W Y}

variable {X' Y' Z' : Pre C}
    {m : Transform (X.prod Y) Z} {m' : Transform (X'.prod Y') Z'}
    {a : Transform X X'} {b : Transform Y Y'} {c : Transform Z Z'}

def together (a : Transform X X') (b : Transform Y Y') : Transform (X.prod Y) (X'.prod Y') :=
  ((X.fst Y).thenMap a).pair ((X.snd Y).thenMap b)

variable (h : Same (m.thenMap c) ((together a b).thenMap m'))
include h

theorem restrict_left {x : (X.obj C.pt).obj 0} {x' : (X'.obj C.pt).obj 0}
    (d : (a.val C.pt).app x = x') :
    Same ((((fixed Y x).pair (Transform.id _)).thenMap m).thenMap c)
      (b.thenMap (((fixed Y' x').pair (Transform.id _)).thenMap m')) := by
  subst x'
  have s := h.pre ((fixed Y x).pair (Transform.id _))
  change Same _ ((((fixed Y x).thenMap a).pair b).thenMap m') at s
  rw [fixed_post] at s
  exact s

theorem restrict_right {y : (Y.obj C.pt).obj 0} {y' : (Y'.obj C.pt).obj 0}
    (d : (b.val C.pt).app y = y') :
    Same ((((Transform.id _).pair (fixed X y)).thenMap m).thenMap c)
      (a.thenMap (((Transform.id _).pair (fixed X' y')).thenMap m')) := by
  subst y'
  have s := h.pre ((Transform.id _).pair (fixed X y))
  change Same _ ((a.pair ((fixed X y).thenMap b)).thenMap m') at s
  rw [fixed_post] at s
  exact s

end
end WeakUnits.Theta.Positive.RealizedProduct
