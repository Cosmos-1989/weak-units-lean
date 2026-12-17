module
public import WeakUnits.PositiveMaps
public import WeakUnits.SimplicialLevels
public import WeakUnits.MappingSpace

@[expose] public section

/-! # Spaces on a wide subcategory and discrete subdiagrams -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

open Pasting (Simp Map PartialMap TrivialFibration)
variable {W : Wide C} {K : SetPre C} {T : Pre C}

structure Space (W : Wide C) where
  obj : C.Obj → Simp
  act : ∀ {x y} (f : C.hom x y), W.has f → Map (obj y) (obj x)
  ident : ∀ {x n} (t : (obj x).obj n), (act (C.unit x) (W.unit x)).app t = t
  comp : ∀ {x y z n} (f : C.hom x y) (g : C.hom y z) (u : W.has f) (v : W.has g)
    (t : (obj z).obj n), (act f u).app ((act g v).app t) = (act (C.mul f g) (W.comp u v)).app t

structure Mor (P Q : Space W) where
  val : ∀ x, Map (P.obj x) (Q.obj x)
  natural : ∀ {x y n} (f : C.hom x y) (h : W.has f) (t : (P.obj y).obj n),
    (val x).app ((P.act f h).app t) = (Q.act f h).app ((val y).app t)

variable {P Q R : Space W}

theorem Mor.ext {a b : Mor P Q} (h : ∀ x n (t : (P.obj x).obj n),
    (a.val x).app t = (b.val x).app t) : a = b := by
  have eq (x : C.Obj) : a.val x = b.val x := by
    have e := funext fun n => funext (h x n)
    change @(a.val x).app = @(b.val x).app at e
    generalize a.val x = u at e ⊢
    generalize b.val x = v at e ⊢
    cases u
    cases v
    dsimp at e
    subst_vars
    rfl
  cases a
  cases b
  dsimp at eq
  cases funext eq
  rfl

def Mor.seq (a : Mor P Q) (b : Mor Q R) : Mor P R where
  val x := (a.val x).thenMap (b.val x)
  natural f h t := by simp only [Pasting.Map.thenMap,a.natural,b.natural]

def restrict (W : Wide C) (T : Pre C) : Space W where
  obj := T.obj
  act f _ := T.act f
  ident := T.ident
  comp f g _ _ := T.comp f g

def arrow (W : Wide C) {T' : Pre C} (a : Transform T T') :
    Mor (restrict W T) (restrict W T') where
  val := a.val
  natural f _ t := a.natural f t

structure Selection (W : Wide C) (K : SetPre C) where
  has : ∀ {x}, K.obj x → Prop
  res : ∀ {x y} (f : C.hom x y), W.has f → ∀ (t : K.obj y), has t → has (K.res f t)

namespace Selection
variable (A : Selection W K)

def Grid (x : C.Obj) := { t : K.obj x // A.has t }

def along (f : C.hom x y) (u : W.has f) (t : A.Grid y) : A.Grid x :=
  ⟨K.res f t.val,A.res f u _ t.property⟩

def discrete : Space W where
  obj x := Pasting.discrete (A.Grid x)
  act f u := ⟨A.along f u, fun _ _ => rfl⟩
  ident t := Subtype.ext (K.ident t.val)
  comp f g _ _ t := Subtype.ext (K.comp f g t.val)

def inclusion : Mor A.discrete (restrict W K.const) where
  val _ := ⟨fun t => t.val,fun _ _ => rfl⟩
  natural _ _ _ := rfl

end Selection
end Positive
end WeakUnits.Theta
