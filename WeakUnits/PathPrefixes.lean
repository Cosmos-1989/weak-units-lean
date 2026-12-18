module
public import WeakUnits.MappingPathLifts

@[expose] public section

/-! # Contracting a mapping path by initial segments, stationary on constant paths -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace MappingPath
open PathObject Track
variable {f : Map X Y} {g : Map A B} {r : Map C D}

open Cylinder (meet zero_meet meet_zero meet_one)

def shorten (s : (obj f).obj n) (t : Arrow n 1) : (obj f).obj n where
  source := s.source
  line :=
    { app := fun v => s.line.app (meet v.1 (v.2.comp t),v.2)
      natural := fun u v => s.line.natural u (meet v.1 (v.2.comp t),v.2) }
  eq := s.eq.trans (congrArg (fun a => s.line.app (m := n) (a,Arrow.ident n)) (zero_meet _).symm)

theorem shorten_start (s : (obj f).obj n) :
    shorten (f := f) s (const 0 n) = (sectionMap f).app s.source := by
  refine Datum.ext rfl (Map.ext ?_)
  intro m t
  exact (congrArg (fun a => s.line.app (m := m) (a,t.2)) (meet_zero t.1)).trans
    ((s.line.natural t.2 (const 0 n,Arrow.ident n)).trans (congrArg (Y.act t.2) s.eq.symm))

theorem shorten_end (s : (obj f).obj n) : shorten (f := f) s (const 1 n) = s :=
  Datum.ext rfl (Map.ext fun {m} t =>
    congrArg (fun a => s.line.app (m := m) (a,t.2)) (meet_one t.1))

theorem shorten_fixed (x : X.obj n) (t : Arrow n 1) :
    shorten (f := f) ((sectionMap f).app x) t = (sectionMap f).app x := rfl

theorem shorten_natural (s : (obj f).obj n) (t : Arrow n 1) (u : Arrow m n) :
    (obj f).act u (shorten (f := f) s t) =
      shorten (f := f) ((obj f).act u s) (u.comp t) := rfl


end MappingPath
end WeakUnits.Pasting
