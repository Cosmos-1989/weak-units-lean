module
public import WeakUnits.UnitMarking

@[expose] public section

/-! # The homotopy right extension representing marked coherent maps -/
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

open Ran (derived writeMap adjunction forward backward)
variable {r : (mapsFrom W X T).obj n}

abbrev read (r : (mapsFrom W X T).obj n) :=
  writeMap (F := embed W) (P := whole X) (T := restrict W T) r

theorem read_at (r : (mapsFrom W X T).obj n) (a : Entry W x) (v : (X.obj x).obj m)
    (u : Arrow m n) :
    ((values W T x).eval a).app (((read r).val x).app (m := m) (v,u)) =
      (diagonal r a.src).app (m := m) ((X.act a.arrow).app v,u) :=
  congrArg (fun z => (diagonal r a.src).app (m := m) ((X.act a.arrow).app z,u))
    ((X.obj x).ident v)

theorem read_iff (B : Collapses C) (r : (mapsFrom W X T).obj n) :
    ((markedSystem W B T).valid (whole X)).has (read r) ↔
      ((marks W B X).coherent T).has r := by
  rw [image_iff]
  constructor
  · intro h i m v u
    have e := h (B.lower i) (n := m) (v,u) i (C.unit _)
    have d := read_at r (cell W B i (C.unit _)) v u
    refine (congrArg (T.act (B.arrow i)).saturation.has (d.trans ?_)).mp e
    exact congrArg (fun f => (diagonal r (B.upper i)).app (m := m) ((X.act f).app v,u))
      (C.right (B.arrow i))
  intro h x m t i z
  refine (congrArg (T.act (B.arrow i)).saturation.has
    ((read_at r (cell W B i z) t.1 t.2).trans ?_)).mpr (h i ((X.act z).app t.1) t.2)
  exact congrArg (fun s => (diagonal r (B.upper i)).app (m := m) (s,t.2))
    (X.comp (B.arrow i) z t.1).symm

def adjoint (W : Wide C) (B : Collapses C) (X T : Pre C) :
    Pasting.SimpIso ((whole X).maps (right W B T)) ((marks W B X).coherent T).toSimp :=
  let e := adjunction (embed W) (whole X) (restrict W T)
  ((markedSystem W B T).mapping (whole X)).seq
    { to := ⟨fun f => ⟨e.to.app f.val,(read_iff _ _).mp
        (by change ((markedSystem W B T).valid _).has (e.inv.app (e.to.app f.val))
            rw [e.left]; exact f.property)⟩,fun a f => Subtype.ext (e.to.natural a f.val)⟩
      inv := ⟨fun r => ⟨e.inv.app r.val,(read_iff _ _).mpr r.property⟩,
        fun a r => Subtype.ext (e.inv.natural a r.val)⟩
      left f := Subtype.ext (e.left _)
      right r := Subtype.ext (e.right _) }

end
end Unital

end Positive
end WeakUnits.Theta
