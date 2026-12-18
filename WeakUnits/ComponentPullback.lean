module
public import WeakUnits.EndImage

@[expose] public section

/-! # Pullback of a union of components along a homotopy equivalence -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace ComponentsOf
variable {S : Sub X} {T : Sub Y} {R : Sub B} {f : Map X Y}

def pull (f : Map X Y) (T : Sub Y) : Sub X where
  has x := T.has (f.app x)
  stable u _ h := (congrArg T.has (f.natural u _)).mpr (T.stable u h)

theorem Closed.pullback (t : Closed T) (f : Map X Y) : Closed (pull f T) := by
  intro n m x y e h
  exact t ((f.quotient_natural x).trans ((congrArg f.components e).trans
    (f.quotient_natural y).symm)) h

def along (f : Map X Y) (T : Sub Y) : Map (pull f T).toSimp T.toSimp :=
  cut f (fun h => h)

theorem pull_equiv (t : Closed T) (h : HEquiv f) : HEquiv (along f T) :=
  equiv h (t.pullback f) t (fun _ => Iff.rfl)

def target (f : Map X Y) (h : ∀ {n} (x : X.obj n), T.has (f.app x)) :
    Map X T.toSimp := ⟨fun x => ⟨_,h x⟩,fun u x => Subtype.ext (f.natural u x)⟩

def nested {S T : Sub X} (h : Below S T) : SimpIso (pull T.incl S).toSimp S.toSimp where
  to := along T.incl S
  inv := ⟨fun x => ⟨⟨x.val,h _ x.property⟩,x.property⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

theorem cut_down {D : Sub Y} (t : Closed T) (s : Closed S)
    (h : Below T D) (p : Map X D.toSimp) (e : HEquiv p)
    (k : ∀ {n} (x : X.obj n), T.has (p.app x).val ↔ S.has x) :
    HEquiv (cut (p.thenMap D.incl) (S := S) (T := T) (fun g => (k _).mpr g)) :=
  (equiv e s (t.pullback D.incl) k).comp (.of_iso (nested h))


end ComponentsOf
end WeakUnits.Pasting
