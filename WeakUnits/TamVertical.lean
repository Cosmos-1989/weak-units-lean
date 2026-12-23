module
public import WeakUnits.TamCoordinates
public import WeakUnits.TamRecComparison

@[expose] public section

/-! # Spatial simplices and actual natural transformations on rectangular diagrams -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

def axis (X : Space.{0} n) (p : Shape n) : Simp where
  obj k := X.pt p k
  act f := X.res (Op.ident p) (simplex f)
  ident := X.ident
  comp f g x := (X.comp _ _ _ _ x).trans (by rw [Op.id_comp]; rfl)

def hor (X : Space.{0} n) (a : Op p q) : Map (axis X q) (axis X p) where
  app x := X.res a (Delta.ident _) x
  natural f x := by
    change X.res _ _ (X.res _ _ x) = X.res _ _ (X.res _ _ x)
    erw [X.comp,X.comp,Op.id_comp,Op.comp_id]
    rfl

def onAxis (f : Hom X Y) (p : Shape n) : Map (axis X p) (axis Y p) :=
  ⟨f.app,fun _ x => f.nat _ _ x⟩

def view (U : Pre (grid n)) : Space.{0} n where
  pt p k := (U.obj (idx p)).obj k
  res a d x := (U.obj _).act (ordinal d) ((U.act (op a)).app x)
  ident x := by rw [op_ident,U.ident]; exact (U.obj _).ident x
  comp a b d e x := by
    rw [(U.act _).natural,U.comp,(U.obj _).comp,op_comp]
    rfl

def readMap (p : Transform U V) : Hom (view U) (view V) where
  app x := (p.val _).app x
  nat a d x := ((p.val _).natural (ordinal d) _).trans
    (congrArg ((V.obj _).act _) (p.natural (op a) x))

def verticalIso (U : Pre (grid n)) (p : Shape n) :
    SimpIso (axis (view U) p) (U.obj (idx p)) where
  to := ⟨fun x => x,fun d x => by
    change (U.obj _).act _ ((U.act (op (Op.ident p))).app x) = _
    erw [op_ident,U.ident]
    rfl⟩
  inv := ⟨fun x => x,fun d x => by
    change _ = (U.obj _).act _ ((U.act (op (Op.ident p))).app x)
    erw [op_ident,U.ident]
    rfl⟩
  left _ := rfl
  right _ := rfl

theorem view_hor (U : Pre (grid n)) (a : Op p q) (x : (view U).pt q k) :
    (view U).res a (Delta.ident k) x = (U.act (op a)).app x :=
  (U.obj _).ident _

end
end WeakUnits.Tamsamani.Coordinates
