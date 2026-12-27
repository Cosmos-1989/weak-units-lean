module
public import WeakUnits.PositiveEndpoints
public import WeakUnits.ArrowFamilies

@[expose] public section

/-! # The strict fibre with prescribed outer endpoints on the positive site -/
namespace WeakUnits.Theta.Positive.GlobeTest
open Site Strings Collapse.Wreath
open Pasting (Simp Map Arrow PartialMap Sub KanFibration KanObject HEquiv)
open Pasting.Families (pi)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q : Space W}
    {x y z : C.Obj} {n m : Nat} {K : Simp} {U V : Sub K}

variable {E F : Space W.step} {R : Shape C}

abbrev Obj (E : Space W.step) := (E.obj (pt C)).obj 0
variable {a b : Obj E}

def slice (E : Space W.step) (a b : Obj E) (x : C.Obj) : Sub (E.obj (susp x)) where
  has t := ((endpoints E x).app t false = (E.obj (pt C)).constant a _ ∧
    (endpoints E x).app t true = (E.obj (pt C)).constant b _)
  stable u t h :=
    ⟨(congrFun ((endpoints E x).natural u t) false).trans
      ((congrArg ((E.obj (pt C)).act u) h.1).trans ((E.obj _).constant_natural a _)),
     (congrFun ((endpoints E x).natural u t) true).trans
      ((congrArg ((E.obj (pt C)).act u) h.2).trans ((E.obj _).constant_natural b _))⟩

def space (E : Space W.step) (a b : Obj E) : Space W where
  obj x := (slice E a b x).toSimp
  act f h :=
    { app t := ⟨(E.act (up f) (up_mem h)).app t.val,
        (congrFun (endpoints_natural E f h _) false).trans t.property.1,
        (congrFun (endpoints_natural E f h _) true).trans t.property.2⟩
      natural u t := Subtype.ext ((E.act _ (up_mem h)).natural u t.val) }
  ident t := Subtype.ext ((Probes.action_eq E _ _ (up_unit _) t.val).trans (E.ident t.val))
  comp f g h k t := Subtype.ext ((E.comp _ _ (up_mem h) (up_mem k) t.val).trans
    (Probes.action_eq E _ _ (up_mul f g) t.val))

theorem restriction (X : Pre (wreath C)) (a b : (Outer.ob X).obj 0) :
    space (restrict W.step X) a b = restrict W (Outer.Action.hom X a b) := rfl

abbrev pair (a b : Obj E) (i : Bool) : Obj E := if i then b else a

theorem point {v : (E.obj (susp x)).obj n} (k : (slice E a b x).has v) (i : Bool) :
    (endpoints E x).app v i = (E.obj (pt C)).constant (pair (E := E) a b i) n := by
  cases i
  · exact k.1
  exact k.2

def iso (E : Space W.step) (a b : Obj E) (x : C.Obj) :
    Pasting.SimpIso ((space E a b).obj x)
      (Pasting.Arc.fibre (endpoints E x) (pair (E := E) a b)).toSimp where
  to := ⟨fun v => ⟨v.val,funext (point v.property)⟩,fun _ _ => rfl⟩
  inv := ⟨fun v => ⟨v.val,congrFun v.property false,congrFun v.property true⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

end
end WeakUnits.Theta.Positive.GlobeTest
