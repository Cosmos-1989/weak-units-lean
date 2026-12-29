module
public import WeakUnits.FamiliesAlongPaths

@[expose] public section

/-! # The contraction of a trivial fibration as a path-valued map relative to its section -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
open PathObject MappingPath
namespace Orbit
variable {p : Map X B} (c : Contraction p)

def curve : Map X (path X) where
  app x :=
    { app := fun a => c.run (X.act a.2 x) a.1
      natural := fun u a =>
        (congrArg (fun b => c.run b (u.comp a.1)) (X.comp u a.2 x).symm).trans
          (c.natural u _ _) }
  natural u x := Map.ext fun a =>
    congrArg (fun b => c.run b a.1) (X.comp a.2 u x)

theorem start (x : X.obj n) :
    (ev X 0).app ((curve c).app x) = c.sectionMap.app (p.app x) :=
  (congrArg (fun z => c.run z (const 0 n)) (X.ident x)).trans (c.start x)

theorem finish (x : X.obj n) : (ev X 1).app ((curve c).app x) = x :=
  (congrArg (fun z => c.run z (const 1 n)) (X.ident x)).trans (c.finish x)

theorem fixed (x : B.obj n) :
    (curve c).app (c.sectionMap.app x) = (steady X).app (c.sectionMap.app x) :=
  Map.ext fun a => (congrArg (fun z => c.run z a.1) (c.sectionMap.natural a.2 x).symm).trans
    ((c.fixed _ _).trans (c.sectionMap.natural _ x))

theorem over (x : X.obj n) :
    (paths p).app ((curve c).app x) = (steady B).app (p.app x) :=
  Map.ext fun a => (c.over _ _).trans (p.natural a.2 x)

end Orbit
end
end WeakUnits.Pasting.Horn.Classifier
