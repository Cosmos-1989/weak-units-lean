module
public import WeakUnits.TupleColumns
public import WeakUnits.PositiveAdjustment
public import WeakUnits.OccupiedSummands

@[expose] public section

/-! # The rectangular nerve of the walking isomorphism joins connected objects -/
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


open Prolong (lattice)
open Prolong.Full (rows)
open Prolong.Fixed (vertices_kan)
open Pasting.Families (pi)

variable {z : Points Y a} {u : Points Z a}

open Prolong (graph read Segal v_e)
open Unital.Extension.Pin (unitStep)
open Pasting (PartialMap KanFibration val_eq)
open Assembly (fullProd gather project)

open Unital.Ordinal renaming atVertex → push
open Assembly.Sums (constantAt)

def walk (C : Cat) : Pre (delta C) where
  obj x := discrete (Fin (x.1+1) → Fin 2)
  act f := ⟨fun u => u ∘ push f.1,fun _ _ => rfl⟩
  ident _ := rfl
  comp _ _ _ := rfl

def ends (C : Cat) : Transform (vertices C 1) (walk C) where
  val _ := ⟨fun i _ => i,fun _ _ => rfl⟩
  natural _ _ := rfl

theorem ends_mono (C : Cat) : SmallObject.Mono (ends C) :=
  fun _ _ {_ _} e => congrFun e 0

def locate (Y : Pre (delta C)) :
    Map (pi (fun _ : Fin 2 => Y.obj (delta C).pt)) ((vertices C 1).maps Y) where
  app v :=
    { val x := ⟨fun t => (Y.act ((delta C).last x)).app ((Y.obj _).act t.2 (v t.1)),
        fun u t => (congrArg (Y.act _).app ((Y.obj _).comp u t.2 _).symm).trans
          ((Y.act _).natural _ _)⟩
      natural := fun f _ => ((Y.comp f ((delta C).last _) _).trans
        (congrArg (fun g => (Y.act g).app _) ((delta C).unique _))).symm }
  natural u _ := Transform.ext fun _ _ t => congrArg (Y.act _).app ((Y.obj _).comp t.2 u _)

theorem locate_apply (v : Points Y 1) (i : Fin 2) :
    ((Transform.forget ((locate Y).app v)).val (delta C).pt).app (m := 0) i = v i := by
  have e : (delta C).last (delta C).pt = (delta C).unit _ :=
    ((delta C).unique _).symm
  exact (congrArg (fun g => (Y.act g).app ((Y.obj _).act (Arrow.drop 0) (v i))) e).trans
    ((Y.ident _).trans ((Y.obj _).constant_zero (v i)))

theorem connected (k : InjectiveFibrant Y) (v : Points Y 1)
    (e : ∀ i, (Y.obj (delta C).pt).cls (v 0) = (Y.obj (delta C).pt).cls (v i)) :
    ∃ f : Transform (walk C) Y, ∀ i, (f.val (delta C).pt).app (m := 0) (fun _ => i) = v i := by
  let p := constantAt (walk C) (T := Y) (v 0)
  have start : ((ends C).into Y).app p.plain = (locate Y).app (fun _ => v 0) :=
    Transform.ext fun _ _ t => congrArg (Y.act _).app
      (congrArg (fun g => (Y.obj _).act g (v 0)) (Arrow.ext fun i h =>
        (Nat.eq_zero_of_le_zero (t.2.bound i h)).symm))
  have l := congrArg (locate Y).components
    (Pasting.Families.equal (E := fun _ : Fin 2 => Y.obj (delta C).pt)
      (fun _ => object_kan k _) (x := fun _ => v 0) (y := v) e)
  obtain ⟨g,h⟩ := Adjustment.move (Entire.kan (ends_mono C) k) (x := p.plain)
    (y := (locate Y).app v) ((congrArg _ start).trans l)
  exact ⟨Transform.forget g,fun i =>
    (congrArg (fun t : ((vertices C 1).maps Y).obj 0 => ((Transform.forget t).val (delta C).pt).app (m := 0) i) h).trans
      (locate_apply v i)⟩
end Tuple
end
end Rect

end Positive
end WeakUnits.Theta
