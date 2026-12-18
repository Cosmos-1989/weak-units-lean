module
public import WeakUnits.SiteExtension

@[expose] public section

/-! # Density passes to an isomorphic diagram and to intrinsic presheaves on a full subsite -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Mor
variable {a : Mor P Q} {b : Mor Q P}

theorem app_eq {a b : Mor P Q} (e : a = b) (x : C.Obj) (t : (P.obj x).obj n) :
    (a.val x).app t = (b.val x).app t := by cases e; rfl

theorem weak_of_inverse (e : a.seq b = P.id) (f : b.seq a = Q.id) : a.Weak :=
  fun x => HEquiv.of_iso ⟨a.val x,b.val x,app_eq e x,app_eq f x⟩

theorem density_of_inverse (F : Index V W) (e : a.seq b = P.id) (f : b.seq a = Q.id)
    (d : Mor.Weak (Ran.unit F Q)) : Mor.Weak (Ran.unit F P) := by
  have t : Mor.Weak (Ran.map F (a.pull F)) :=
    weak_of_inverse (b := Ran.map F (b.pull F))
      (Mor.ext fun _ _ u => Bar.Cone.ext fun _ _ => app_eq e _ _)
      (Mor.ext fun _ _ u => Bar.Cone.ext fun _ _ => app_eq f _ _)
  intro x
  refine HEquiv.cancel_right (t x) ?_
  change HEquiv (((Ran.unit F P).seq (Ran.map F (a.pull F))).val x)
  rw [Ran.unit_natural]
  exact (weak_of_inverse e f x).comp (d x)

end Mor

namespace Subsite

theorem intrinsic (S : Subsite W) (F : Index V W) (h : ∀ t, S.mem (F.obj t)) (Y : Space S.arrows)
    (d : ∀ x, S.mem x → HEquiv ((Ran.unit F (extend Y)).val x)) :
    Mor.Weak (Ran.unit (S.narrow F h) Y) :=
  Mor.density_of_inverse _ (section_left Y) (section_right Y) (S.restrict_dense F h d)

end Subsite

end Positive
end WeakUnits.Theta
