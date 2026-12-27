module
public import WeakUnits.PositiveHomLifting
public import WeakUnits.DiagramCylinder

@[expose] public section

/-! # Weak equivalences on the positive site preserve prescribed hom fibres -/
namespace WeakUnits.Theta.Positive.GlobeTest
open Site Strings Collapse.Wreath
open Pasting (Simp Map Arrow PartialMap Sub KanFibration KanObject HEquiv)
open Pasting.Families (pi)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q : Space W}
    {x y z : C.Obj} {n m : Nat} {K : Simp} {U V : Sub K}

variable {E F : Space W.step} {R : Shape C}


variable {a b : Obj E}

variable {c d : Obj F} (g : Mor E F)

def send (a : Obj E) : Obj F := (g.val (pt C)).app a

variable (l : send g a = c) (r : send g b = d)

def double : Map (pi fun _ : Bool => E.obj (pt C)) (pi fun _ : Bool => F.obj (pt C)) :=
  Pasting.Families.map (fun _ => g.val (pt C))

include l r in
theorem names : (double g).app (pair (E := E) a b) = pair (E := F) c d :=
  funext fun i => by cases i; exact l; exact r

theorem square (x : C.Obj) {n} (s : (E.obj (susp x)).obj n) :
    (endpoints F x).app ((g.val _).app s) = (double g).app ((endpoints E x).app s) :=
  funext fun i => (g.natural _ (mem _ _ i) s).symm

def transfer (l : send g a = c) (r : send g b = d) : Mor (space E a b) (space F c d) where
  val x := ((iso E a b x).to.thenMap
      (Pasting.Over.map (endpoints E x) (endpoints F x) (f := g.val (susp x))
        (g := double g) (square g x) (names g l r))).thenMap (iso F c d x).inv
  natural f h t := Subtype.ext (g.natural (up f) (up_mem h) t.val)

theorem transfer_weak (k : Good E) (m : Good F) (e : g.Weak) : (transfer g l r).Weak := by
  have j : HEquiv (double g) := Pasting.Families.equiv
    (f := fun _ : Bool => g.val (pt C)) (fun _ => e _) (fun _ => k.kan _) (fun _ => m.kan _)
  intro x
  exact ((HEquiv.of_iso (iso E a b x)).comp
    (Pasting.Over.equiv (endpoints E x) (endpoints F x) (f := g.val (susp x))
      (g := double g) (square g x) (names g l r)
      (endpoints_kan k.tests _) (endpoints_kan m.tests _)
      (Pasting.Families.kan fun _ => k.kan _) (Pasting.Families.kan fun _ => m.kan _)
      (e _) j)).comp (.of_iso (iso F c d x).symm)

end
end WeakUnits.Theta.Positive.GlobeTest
