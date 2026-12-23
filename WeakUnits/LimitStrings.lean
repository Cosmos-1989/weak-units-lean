module
public import WeakUnits.StringFibrancy
public import WeakUnits.LimitPullback

@[expose] public section

/-! # Taking strings of arrows commutes with the coherent limit -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

namespace Strings
variable (s t : NatMap P Q) (a : Nat)

def graphAt (x : J.Obj) : StringDiagram a :=
  ⟨Q.obj x,fun _ => P.obj x,fun _ => s.val x,fun _ => t.val x⟩

def along {x y : J.Obj} (f : J.Hom x y) :
    (graphAt s t a y).Hom (graphAt s t a x) where
  base := Q.res f
  arrow _ := P.res f
  left _ := s.natural f
  right _ := t.natural f

def rows : Diagram J where
  obj x := (graphAt s t a x).strings
  res f := (along s t a f).map
  unit _ := StringDiagram.Entry.ext (fun _ => Q.unit _) (fun _ => P.unit _)
  comp f g _ := StringDiagram.Entry.ext (fun _ => Q.comp f g _) (fun _ => P.comp f g _)

def graph : StringDiagram a :=
  ⟨Q.limit,fun _ => P.limit,fun _ => s.onLimit,fun _ => t.onLimit⟩

def unpack {n} (x : ((rows s t a).limit.obj n)) : (graph s t a).Entry n where
  vertex i :=
    { val p u := (x.val p u).vertex i
      natural u p v := congrArg (fun y => StringDiagram.Entry.vertex y i) (x.natural u p v) }
  column i :=
    { val p u := (x.val p u).column i
      natural u p v := congrArg (fun y => StringDiagram.Entry.column y i) (x.natural u p v) }
  left i := Cone.ext fun p v => (x.val p v).left i
  right i := Cone.ext fun p v => (x.val p v).right i

def pack {n} (x : (graph s t a).Entry n) : (rows s t a).limit.obj n where
  val p u :=
    { vertex i := (x.vertex i).val p u
      column i := (x.column i).val p u
      left i := congrArg (fun q => Cone.val q p u) (x.left i)
      right i := congrArg (fun q => Cone.val q p u) (x.right i) }
  natural u p v := StringDiagram.Entry.ext (fun i => (x.vertex i).natural u p v)
    (fun i => (x.column i).natural u p v)

def iso : SimpIso (rows s t a).limit (graph s t a).strings where
  to := ⟨unpack s t a,fun _ _ => rfl⟩
  inv := ⟨pack s t a,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

end Strings

end Diagram
end WeakUnits.Bar
