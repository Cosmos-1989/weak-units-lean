module
public import WeakUnits.KanMappingSpaces
public import WeakUnits.IndexedSpaces
public import WeakUnits.LimitLifting

@[expose] public section

/-! # The enriched Yoneda lemma for sums of positive representables -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Probes
open Pasting (SimpIso)
open Pasting.Families (pi)
variable {I : Type} {D : I → C.Obj}

abbrev Entry (W : Wide C) (D : I → C.Obj) (x : C.Obj) :=
  Σ i, {f : C.hom x (D i) // W.has f}

def family (W : Wide C) (D : I → C.Obj) : Space W where
  obj x := Pasting.discrete (Entry W D x)
  act f h := ⟨fun t => ⟨t.1,C.mul f t.2.val,W.comp h t.2.property⟩,fun _ _ => rfl⟩
  ident t := Sigma.ext rfl (heq_of_eq (Subtype.ext (C.left t.2.val)))
  comp f g _ _ t := Sigma.ext rfl (heq_of_eq (Subtype.ext (C.assoc f g t.2.val).symm))

def idAt (W : Wide C) (D : I → C.Obj) (i : I) : Entry W D (D i) := ⟨i,_,W.unit _⟩

def read (D : I → C.Obj) (P : Space W) : Map ((family W D).maps P) (pi (fun i => P.obj (D i))) where
  app r i := (r.val (D i)).app (idAt W D i,Arrow.ident _)
  natural u r := funext fun i => (r.val (D i)).natural u (idAt W D i,Arrow.ident _)

def write (D : I → C.Obj) (P : Space W) : Map (pi (fun i => P.obj (D i))) ((family W D).maps P) where
  app t :=
    { val := fun _ =>
        ⟨fun s => (P.act s.1.2.val s.1.2.property).app ((P.obj _).act s.2 (t s.1.1)),
          fun u s => (congrArg (P.act s.1.2.val s.1.2.property).app
            ((P.obj _).comp u s.2 (t s.1.1)).symm).trans
              ((P.act s.1.2.val s.1.2.property).natural u _)⟩
      natural := fun f h s => (P.comp f s.1.2.val h s.1.2.property _).symm }
  natural u t := Mor.ext fun _ _ s => congrArg (P.act _ s.1.2.property).app
    ((P.obj _).comp s.2 u (t s.1.1))

def yoneda (D : I → C.Obj) (P : Space W) :
    SimpIso ((family W D).maps P) (pi (fun i => P.obj (D i))) where
  to := read D P
  inv := write D P
  left := by
    intro n r
    apply Mor.ext
    rintro y m ⟨⟨i,f,h⟩,u⟩
    exact (congrArg (P.act f h).app ((r.val (D i)).natural u (idAt W D i,Arrow.ident _)).symm).trans
      ((r.natural f h (idAt W D i,u)).symm.trans
        (congrArg (fun g : Entry W D y => (r.val y).app (m := m) (g,u))
          (Sigma.ext rfl (heq_of_eq (Subtype.ext (C.right f))))))
  right t := funext fun i => (P.ident _).trans ((P.obj _).ident (t i))

def single (x : C.Obj) (P : Space W) :
    SimpIso ((family W (fun _ : Unit => x)).maps P) (P.obj x) :=
  (yoneda _ P).seq
    ⟨Pasting.Families.atCoord _ (),⟨fun t _ => t,fun _ _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩

theorem object_kan (k : Fibrant P) (x) : KanObject (P.obj x) :=
  KanFibration.domain (TrivialFibration.kan (single x P).symm.trivial) (k.mapping_kan _)

end Probes
end Positive
end WeakUnits.Theta
