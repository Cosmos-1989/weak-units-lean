module
public import WeakUnits.ComponentSystems
public import WeakUnits.ConeComponents
public import WeakUnits.EntireDiagrams

@[expose] public section

/-! # Marked diagrams over the full slice of a wide inclusion -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

def embed (W : Wide C) : Index W (Wide.all C) :=
  ⟨⟨id,fun f => f,fun _ => rfl,fun _ _ => rfl⟩,fun _ => trivial⟩

abbrev Entry (W : Wide C) (x : C.Obj) := Slice (embed W) x
abbrev over (W : Wide C) (x : C.Obj) := Slice.cat (embed W) x

variable {a b : Entry W x}

def cell (W : Wide C) (B : Collapses C) (i : B.kind) (t : C.hom (B.lower i) x) :
    Entry W x := ⟨B.upper i,C.mul (B.arrow i) t,trivial⟩

def piece (B : Collapses C) (T : Pre C) (a : Entry W x) : Sub (T.obj a.src) where
  has v := ∀ i (t : C.hom (B.lower i) x) (f : (cell W B i t).To a),
    (T.act (B.arrow i)).saturation.has ((T.act f.leg).app v)
  stable := by
    intro m n u v h i t f
    rw [(T.act f.leg).natural]
    exact (T.act (B.arrow i)).saturation.stable u (h i t f)

theorem closed (B : Collapses C) (T : Pre C) (a : Entry W x) :
    Pasting.ComponentsOf.Closed (piece B T a) := by
  intro n m u v e h i t f
  obtain ⟨c,l⟩ := h i t f
  exact ⟨c,l.trans (((T.act f.leg).quotient_natural u).trans
    ((congrArg (T.act f.leg).components e).trans ((T.act f.leg).quotient_natural v).symm))⟩

theorem along (B : Collapses C) (T : Pre C) (f : a.To b) :
    Pasting.ComponentsOf.Preserves (T.act f.leg) (piece B T b) (piece B T a) := by
  intro n v h i t g
  rw [T.comp]
  exact h i t (g.mul f)

def parts (W : Wide C) (B : Collapses C) (T : Pre C) (x : C.Obj) : Bar.Diagram (over W x) where
  obj a := (piece B T a).toSimp
  res f := Pasting.ComponentsOf.cut _ (along B T f)
  unit v := Subtype.ext (T.ident v.val)
  comp f g v := Subtype.ext (T.comp f.leg g.leg v.val)

def values (W : Wide C) (T : Pre C) (x : C.Obj) := Ran.value (embed W) (restrict W T) x

def forget (W : Wide C) (B : Collapses C) (T : Pre C) (x : C.Obj) :
    Bar.Diagram.NatMap (parts W B T x) (values W T x) :=
  ⟨fun a => (piece B T a).incl,fun _ _ => rfl⟩

theorem piece_unit (B : Collapses C) (a : Entry W x) (v : (T.obj x).obj n) :
    (piece B T a).has ((T.act a.arrow).app v) := by
  intro i t f
  have h : C.mul f.leg a.arrow = C.mul (B.arrow i) t := f.comm
  erw [T.comp,h,← T.comp]
  exact Pasting.Map.sat _ _

end
end Unital

end Positive
end WeakUnits.Theta
