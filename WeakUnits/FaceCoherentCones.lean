module
public import WeakUnits.FaceCoefficientDiagram

@[expose] public section

/-! # Maps from the simplicial replacement as coherent cones -/
namespace WeakUnits.Theta.Support
open Site Ordinary Bar
open Pasting (Simp Map Arrow)
noncomputable section
namespace Boundary
variable {C : Cat} {S : Support C} {x y z : C.Obj}

variable (D : Cover S z) {n m : Nat} {T : Pre C}

def paired {P Q : Pre C} (b : Transform (P.tensor (Pasting.simplex m)) Q)
    (u : Arrow m n) : Transform (P.tensor (Pasting.simplex m)) (Q.tensor (Pasting.simplex n)) where
  val x := ⟨fun v => ((b.val x).app v,v.2.comp u),
    fun w v => Prod.ext ((b.val x).natural w v) rfl⟩
  natural f v := Prod.ext (b.natural f v) rfl

def read (a : ((hocolim D).maps T).obj n) :
    Bar.Cone (coeff D T) (Pasting.simplex n) where
  val r u := (paired (chart D r) u).thenMap a
  natural u r t :=
    congrArg (fun b => (paired b (u.comp t)).thenMap a)
      (chart_res D r u)

def value (b : Bar.Cone (coeff D T) (Pasting.simplex n))
    (p : Bar.String (elements D x) m) (u : Arrow m n) : (T.obj x).obj m :=
  ((b.val (p.post (diagram D x).forget) u).val x).app (p.first.2,Arrow.ident m)

theorem act_value (b : Bar.Cone (coeff D T) (Pasting.simplex n))
    (p : Bar.String (elements D x) m) (u : Arrow m n) {k : Nat} (v : Arrow k m) :
    value D b (p.res v) (v.comp u) = (T.obj x).act v (value D b p u) := by
  let r := p.post (diagram D x).forget
  have e := congrArg (fun a : Transform ((sections D r.first).const.tensor (Pasting.simplex k)) T =>
    (a.val x).app (p.first.2,Arrow.ident k)) (b.natural v r u)
  exact (congrArg (fun w => ((b.val (r.res v) (v.comp u)).val x).app (w,Arrow.ident k))
    (p.front v).property.symm).trans
      (e.symm.trans (((b.val r u).val x).natural v (p.first.2,Arrow.ident m)))

def write (b : Bar.Cone (coeff D T) (Pasting.simplex n)) :
    Transform ((hocolim D).tensor (Pasting.simplex n)) T where
  val x := ⟨fun v => value D b v.1 v.2,fun u v => act_value D b v.1 v.2 u⟩
  natural := by
    intro x y m f t
    exact (b.val (t.1.post (diagram D y).forget) t.2).natural f (t.1.first.2,Arrow.ident m)

theorem write_read (a : ((hocolim D).maps T).obj n) : write D (read D a) = a := by
  apply Transform.ext
  intro x m t
  exact congrArg (fun p => (a.val x).app (p,t.2)) (decomposition D t.1)

theorem read_write (b : Bar.Cone (coeff D T) (Pasting.simplex n)) : read D (write D b) = b := by
  apply Bar.Cone.ext
  intro m r u
  apply Transform.ext
  intro x k v
  have e := congrArg (fun a : Transform ((sections D r.first).const.tensor (Pasting.simplex k)) T =>
    (a.val x).app (v.1,Arrow.ident k)) (b.natural v.2 r u)
  exact e.symm

def comparison (T : Pre C) : Pasting.SimpIso ((hocolim D).maps T) (coeff D T).limit where
  to := ⟨read D,fun _ _ => rfl⟩
  inv := ⟨write D,fun _ _ => rfl⟩
  left := write_read D
  right := read_write D

end Boundary
end
end WeakUnits.Theta.Support
