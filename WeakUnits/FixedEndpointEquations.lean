module
public import WeakUnits.FixedEndpointFamilies

@[expose] public section

/-! # The two parameter presentations are inverse and respect all restrictions -/

namespace WeakUnits.Theta.Indexed.Parameters
open Pasting
open Pasting.Arc (border)
open Pasting.Cylinder (const)
open Pasting.Fillers
variable {X Y K L : Simp} {m n : Nat}

variable {e : Fin 2 → X.obj 0}

theorem enclose_flatten (q : Map K (fixed e)) :
    enclose (flatten q) (fixed_at q) = q := by
  apply Map.ext
  intro n t
  apply Subtype.ext
  apply Map.ext
  intro m z
  exact congrArg (fun c : (fixed e).obj m =>
    c.val.app (m := m) (z.1,Arrow.ident m)) (q.natural z.2 t)

theorem flatten_enclose (p : Map (times (simplex 1) K) X) (h : Ends e p) :
    flatten (enclose p h) = p :=
  Map.ext fun z => congrArg (fun t => p.app (z.1,t)) (K.ident z.2)

def vary (f : Map K L) : Map (times (simplex 1) K) (times (simplex 1) L) where
  app z := (z.1,f.app z.2)
  natural u z := congrArg (fun t => (u.comp z.1,t)) (f.natural u z.2)

theorem flatten_vary (q : Map L (fixed e)) (f : Map K L) :
    flatten (f.thenMap q) = (vary f).thenMap (flatten q) := rfl

def pushPath (p : Map X Y) (e : Fin 2 → X.obj 0) :
    Map (fixed e) (fixed (fun j => p.app (e j))) :=
  FixedMaps.push (endpoints p e)

theorem flatten_push (q : Map K (fixed e)) (p : Map X Y) :
    flatten (q.thenMap (pushPath p e)) = (flatten q).thenMap p := rfl

theorem trivial_push {p : Map X Y} (s : Site.PathRestriction.Solves p e) :
    TrivialFibration (pushPath p e) := s.1

end WeakUnits.Theta.Indexed.Parameters
