module
public import WeakUnits.HomotopyClasses

@[expose] public section

/-! # Restricting a homotopy equivalence to a detected union of connected components -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace ComponentsOf
variable {S : Sub X} {T : Sub Y} {f g : Map X Y}

def Closed (S : Sub X) := ∀ {n m} {p : X.obj n} {q : X.obj m},
    X.quotient.app p = X.quotient.app q → S.has p → S.has q

def Preserves (f : Map X Y) (S : Sub X) (T : Sub Y) :=
  ∀ {n} {p : X.obj n}, S.has p → T.has (f.app p)

def cut (f : Map X Y) (h : Preserves f S T) : Map S.toSimp T.toSimp :=
  ⟨fun t => ⟨_,h t.property⟩,fun u t => Subtype.ext (f.natural u t.val)⟩

def restrict (H : Homotopy f g) (k : Closed T)
    (a : Preserves f S T) (b : Preserves g S T) : Homotopy (cut _ a) (cut _ b) where
  run x u := ⟨H.run x.val u,by
    let p : PartialMap (Track.line (full X)) Y :=
      ⟨fun z _ => H.run z.1 z.2,fun v z _ => H.natural v z.1 z.2⟩
    exact k ((congrArg Y.quotient.app (H.start x.val)).symm.trans
      (Track.at_start p x.val trivial u).symm) (a x.property)⟩
  natural u x t := Subtype.ext (H.natural u x.val t)
  start x := Subtype.ext (H.start x.val)
  finish x := Subtype.ext (H.finish x.val)

theorem homotopic (H : Homotopic f g) (k : Closed T)
    (a : Preserves f S T) (b : Preserves g S T) : Homotopic (cut _ a) (cut _ b) := by
  induction H with
  | step h => exact .step (restrict h k a b)
  | symm _ ih => exact .symm (ih b a)
  | trans h _ ih jh =>
    have q := fun {n} {p : X.obj n} (w : S.has p) => k (h.same p) (a w)
    exact .trans (ih a q) (jh q b)

theorem equiv (e : HEquiv f) (s : Closed S) (t : Closed T)
    (h : ∀ {n} (x : X.obj n), T.has (f.app x) ↔ S.has x) :
    HEquiv (cut f (S := S) (T := T) (fun u => (h _).mpr u)) := by
  obtain ⟨b,l,r⟩ := e
  have a : Preserves b T S := fun {n} {p} u => (h _).mp (t (r.same p).symm u)
  exact ⟨cut b a,homotopic l s (fun u => a ((h _).mpr u)) (fun u => u),
    homotopic r t (fun u => (h _).mpr (a u)) (fun u => u)⟩

end ComponentsOf
end WeakUnits.Pasting
