module
public import WeakUnits.OrderCoefficients

@[expose] public section

/-! # Maps out of the punctured replacement are precisely homotopy coherent cones -/
namespace WeakUnits.Theta.Presentation
open Site CutMaps CutMaps.Nerve Descent
open Pasting (Simp Arrow)
noncomputable section
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S) {m n k : Nat} {x y z : C.Obj}
open Bar
open Theta.Attachment (cut)
open Pasting (TrivialFibration SimpIso)
variable (B : Part X) {i j : I.Obj} {T : Pre C}

open Support.Boundary (paired)


def read (a : ((D.sliced H B).maps T).obj n) :
    Bar.Cone (D.coeff H B T) (Pasting.simplex n) where
  val p u := (paired (D.onString H B p) u).thenMap a
  natural u p t :=
    congrArg (fun b => (paired b (u.comp t)).thenMap a) (D.string_res H B p u)

def coneValue (b : Bar.Cone (D.coeff H B T) (Pasting.simplex n))
    (p : D.Slice B x m) (u : Arrow m n) : (T.obj x).obj m :=
  ((b.val (asString p.val.path) u).val x).app (⟨p.val.leg,p.property⟩,Arrow.ident m)

theorem act_value (b : Bar.Cone (D.coeff H B T) (Pasting.simplex n))
    (p : D.Slice B x m) (u : Arrow m n) (v : Arrow k m) :
    D.coneValue H B b (((D.sliced H B).obj x).act v p) (v.comp u) =
      (T.obj x).act v (D.coneValue H B b p u) := by
  have e := congrArg (fun a : Transform
      ((D.pieces B (asString p.val.path).first).const.tensor (Pasting.simplex k)) T =>
      (a.val x).app (⟨p.val.leg,p.property⟩,Arrow.ident k)) (b.natural v (asString p.val.path) u)
  exact e.symm.trans (((b.val (asString p.val.path) u).val x).natural v (⟨p.val.leg,p.property⟩,Arrow.ident m))

def write (b : Bar.Cone (D.coeff H B T) (Pasting.simplex n)) :
    Transform ((D.sliced H B).tensor (Pasting.simplex n)) T where
  val x := ⟨fun v => D.coneValue H B b v.1 v.2,fun u v => D.act_value H B b v.1 v.2 u⟩
  natural := by
    intro x y m f t
    exact (b.val (asString t.1.val.path) t.2).natural f (⟨t.1.val.leg,t.1.property⟩,Arrow.ident m)

theorem write_read (a : ((D.sliced H B).maps T).obj n) : D.write H B (D.read H B a) = a := by
  apply Transform.ext
  intro x m v
  exact congrArg (fun p => (a.val x).app (p,v.2)) (((D.sliced H B).obj x).ident v.1)

theorem read_write (b : Bar.Cone (D.coeff H B T) (Pasting.simplex n)) : D.read H B (D.write H B b) = b := by
  apply Bar.Cone.ext
  intro m p u
  apply Transform.ext
  intro x k v
  have e := congrArg (fun a : Transform ((D.pieces B p.first).const.tensor (Pasting.simplex k)) T =>
    (a.val x).app (v.1,Arrow.ident k)) (b.natural v.2 p u)
  exact e.symm

def comparison (T : Pre C) :
    SimpIso ((D.sliced H B).maps T) (D.coeff H B T).limit where
  to := ⟨D.read H B,fun _ _ => rfl⟩
  inv := ⟨D.write H B,fun _ _ => rfl⟩
  left := D.write_read H B
  right := D.read_write H B

end
end WeakUnits.Theta.Presentation
