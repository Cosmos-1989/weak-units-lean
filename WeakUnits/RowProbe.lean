module
public import WeakUnits.CartesianExtension
public import WeakUnits.InnerIndex

@[expose] public section

/-! # Representable probes at a fixed outer degree and their vertices -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}


namespace Rect
noncomputable section
open Boundary (Good under suspended closed)
open Pasting (StringDiagram KanObject HEquiv SimpIso)
open Outer (CompleteSegal)

namespace Tuple
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Pasting (discrete)
open Cartesian (prod)
variable {Y Z : Pre (delta C)} {A B L : Pre C} {a b d : Nat}

def level (C : Cat) (a : Nat) : Pre (delta C) where
  obj x := discrete (Arrow x.1 a)
  act f := ⟨fun t => f.1.comp t,fun _ _ => rfl⟩
  ident _ := rfl
  comp _ _ _ := rfl

def vertices (C : Cat) (a : Nat) : Pre (delta C) where
  obj _ := discrete (Fin (a+1))
  act _ := Pasting.identity _
  ident _ := rfl
  comp _ _ _ := rfl

def nodes (C : Cat) (a : Nat) : Transform (vertices C a) (level C a) where
  val x := ⟨fun j => (Arrow.drop x.1).comp (Arrow.pick j),fun _ _ => rfl⟩
  natural _ _ := rfl

theorem nodes_mono (C : Cat) (a : Nat) : SmallObject.Mono (nodes C a) :=
  fun _ _ _ _ e => Fin.ext (congrArg Arrow.first e)

def lift (A : Pre C) : Pre (delta C) where
  obj x := A.obj x.2
  act f := A.act f.2
  ident := A.ident
  comp f g := A.comp f.2 g.2

def liftMap (f : Transform A B) : Transform (lift A) (lift B) :=
  ⟨fun x => f.val x.2,fun u => f.natural u.2⟩

def expand (p : Transform A (lane Y a)) : Transform (prod (level C a) (lift A)) Y where
  val x :=
    { app := fun t => ((move Y t.1).val x.2).app ((p.val x.2).app t.2)
      natural := fun u t => (congrArg ((move Y t.1).val x.2).app
        ((p.val x.2).natural u t.2)).trans (((move Y t.1).val x.2).natural u _) }
  natural := by
    rintro ⟨i,x⟩ ⟨j,y⟩ n ⟨f,g⟩ ⟨u,z⟩
    refine (congrArg ((move Y (f.comp u)).val x).app (p.natural g z)).trans ?_
    refine (Y.comp (x := (i,x)) (y := (a,x)) (z := (a,y))
      (f.comp u,C.unit x) (Arrow.ident a,g) _).trans ?_
    refine Eq.trans ?_ (Y.comp (x := (i,x)) (y := (j,y)) (z := (a,y))
      (f,g) (u,C.unit y) _).symm
    exact congrArg (fun q => (Y.act (x := (i,x)) (y := (a,y)) q).app ((p.val y).app z))
      (Prod.ext rfl ((C.left g).trans (C.right g).symm))

def reduce (p : Transform (prod (level C a) (lift A)) Y) : Transform A (lane Y a) where
  val x := ⟨fun z => (p.val (a,x)).app (Arrow.ident a,z),
    fun u z => (p.val (a,x)).natural u (Arrow.ident a,z)⟩
  natural := by
    intro x y n f z
    exact p.natural (x := (a,x)) (y := (a,y)) (Arrow.ident a,f) (Arrow.ident a,z)

end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
