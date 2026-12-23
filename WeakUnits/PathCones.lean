module
public import WeakUnits.ConstantPathFibres

@[expose] public section

/-! # Paths out of a constant cone are coherent cones of paths -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {a b c : J.Obj} {n k m : Nat}

namespace Diagram.Base
open Pasting.Fillers
variable {X Y Z : Simp} {P : Diagram J}

open PathObject Cylinder
variable {x : Z.obj 0}

abbrev diagrams (J : Category.{0,0}) (Z : Simp) := (fixedBase J Z).limit

def read (p : String J m) (u : Arrow m n) (t : (diagrams J Z).obj n) : Z.obj m :=
  t.val p u

def atString (t : (head ((uniform J Z).app x)).obj n) (p : String J m)
    (u : Arrow m n) : (head x).obj m where
  source := ()
  line :=
    { app := fun w => read (p.res w.2) (Arrow.ident _) (t.line.app (w.1,w.2.comp u))
      natural := by
        intro i j v w
        exact (congrArg (read ((p.res w.2).res v) (Arrow.ident _))
          (t.line.natural v (w.1,w.2.comp u))).trans
          ((t.line.app (w.1,w.2.comp u)).natural v (p.res w.2) (Arrow.ident _)).symm }
  eq := by
    have h := congrArg (read p u) t.eq
    exact h.trans (congrArg (read p (Arrow.ident m))
      (t.line.natural u (const 0 n,Arrow.ident n)).symm)

def readPath (J : Category.{0,0}) (x : Z.obj 0) :
    Map (head ((uniform J Z).app x)) (diagrams J (head x)) where
  app t := ⟨atString t,fun _ _ _ => rfl⟩
  natural _ _ := rfl

def sweep (t : (diagrams J (head x)).obj n) (v : Arrow m 1)
    (u : Arrow m n) : (diagrams J Z).obj m where
  val p w := (t.val p (w.comp u)).line.app (w.comp v,Arrow.ident _)
  natural := by
    intro i j f p w
    exact ((t.val p (w.comp u)).line.natural f (w.comp v,Arrow.ident _)).symm.trans
      (congrArg (fun z : (head x).obj i => z.line.app (m := i) (f.comp (w.comp v),Arrow.ident _))
        (t.natural f p (w.comp u)))

def writePath (J : Category.{0,0}) (x : Z.obj 0) :
    Map (diagrams J (head x)) (head ((uniform J Z).app x)) where
  app t :=
    { source := ()
      line := ⟨fun w => sweep t w.1 w.2,fun _ _ => rfl⟩
      eq := Cone.ext fun p u => (t.val p u).eq }
  natural _ _ := rfl

def pathsIso (J : Category.{0,0}) (x : Z.obj 0) :
    SimpIso (head ((uniform J Z).app x)) (diagrams J (head x)) where
  to := readPath J x
  inv := writePath J x
  left t := MappingPath.Datum.ext rfl (Map.ext fun w => Cone.ext fun p u =>
    congrArg (read p (Arrow.ident _)) (t.line.natural u w))
  right t := Cone.ext fun p u => MappingPath.Datum.ext rfl (Map.ext fun {i} w =>
    congrArg (fun z : (head x).obj i => z.line.app (m := i) (w.1,Arrow.ident _))
      (t.natural w.2 p u).symm)

def coneObstruction (J : Category.{0,0}) (x : Z.obj 0) :
    SimpIso (obstruction (uniform J Z) ((uniform J Z).app x)) (tracks J x).limit.space where
  to :=
    { app := fun t => ⟨t.snd,(readPath J x).app t.fst,fun p u =>
        (congrArg (read p (Arrow.ident _)) (t.fst.line.natural u (const 1 _,Arrow.ident _))).trans
          (congrArg (read p u) t.meet)⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun t => ⟨(writePath J x).app t.cone,t.value,Cone.ext fun p u => t.constant p u⟩
      natural := fun _ _ => rfl }
  left t := Fork.Pair.ext ((pathsIso J x).left t.fst) rfl
  right t := Section.ext rfl ((pathsIso J x).right t.cone)
end Diagram.Base
end WeakUnits.Bar
