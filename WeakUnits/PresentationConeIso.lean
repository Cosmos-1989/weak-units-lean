module
public import WeakUnits.StringCoefficients

@[expose] public section

/-! # Maps out of the simplicial replacement are coherent cones with the same simplex parameters -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Replacements
variable (B : Part P)
open Support.Boundary (paired)
noncomputable section

def read (a : ((boundaryBar B D).maps T).obj n) :
    Bar.Cone (coeff B D T) (Pasting.simplex n) where
  val p u := (paired (chart B p) u).thenMap a
  natural u p t :=
    congrArg (fun b => (paired b (u.comp t)).thenMap a) (chart_res B p u)

def value (b : Bar.Cone (coeff B D T) (Pasting.simplex n))
    (p : OuterFrame B D x m) (u : Arrow m n) : (T.obj x).obj m :=
  ((b.val p.val.path u).val x).app (⟨p.val.leg,p.property⟩,Arrow.ident m)

theorem act_value (b : Bar.Cone (coeff B D T) (Pasting.simplex n))
    (p : OuterFrame B D x m) (u : Arrow m n) (v : Arrow k m) :
    value B b (((boundaryBar B D).obj x).act v p) (v.comp u) =
      (T.obj x).act v (value B b p u) := by
  have e := congrArg (fun a : Transform
      ((pieces B p.val.path.first).const.tensor (Pasting.simplex k)) T =>
      (a.val x).app (⟨p.val.leg,p.property⟩,Arrow.ident k)) (b.natural v p.val.path u)
  exact e.symm.trans (((b.val p.val.path u).val x).natural v (⟨p.val.leg,p.property⟩,Arrow.ident m))

def write (b : Bar.Cone (coeff B D T) (Pasting.simplex n)) :
    Transform ((boundaryBar B D).tensor (Pasting.simplex n)) T where
  val x := ⟨fun v => value B b v.1 v.2,fun u v => act_value B b v.1 v.2 u⟩
  natural := by
    intro x y m f t
    exact (b.val t.1.val.path t.2).natural f (⟨t.1.val.leg,t.1.property⟩,Arrow.ident m)

theorem write_read (a : ((boundaryBar B D).maps T).obj n) : write B (read B a) = a := by
  apply Transform.ext
  intro x m v
  exact congrArg (fun p => (a.val x).app (p,v.2)) (((boundaryBar B D).obj x).ident v.1)

theorem read_write (b : Bar.Cone (coeff B D T) (Pasting.simplex n)) : read B (write B b) = b := by
  apply Bar.Cone.ext
  intro m p u
  apply Transform.ext
  intro x k v
  have e := congrArg (fun a : Transform ((pieces B p.first).const.tensor (Pasting.simplex k)) T =>
    (a.val x).app (v.1,Arrow.ident k)) (b.natural v.2 p u)
  exact e.symm

def comparison (D : Part P) (T : Pre C) :
    SimpIso ((boundaryBar B D).maps T) (coeff B D T).limit where
  to := ⟨read B,fun _ _ => rfl⟩
  inv := ⟨write B,fun _ _ => rfl⟩
  left := write_read B
  right := read_write B

end
end Replacements

end WeakUnits.Theta.Attachment
