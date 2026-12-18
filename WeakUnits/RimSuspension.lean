module
public import WeakUnits.DenseEndpoints

@[expose] public section

/-! # The fibre over a globular boundary is the next lower fibre in its hom object -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Disk
open Action (hom atPair pairFor pair_iff)
open Pasting (Truncated SimpIso)
variable {I : Type} {α : I → (ob X).obj 0} {S : Support C} {a b : (ob X).obj 0}

variable {z w : C.Obj} {d : Height S} {l : Height S.wreathSystem}
    (r : Rim d z w) (q : Rim l (susp z) (susp w))
    (e : ∀ i, q.face i = up (r.face i))
    (u : ((hom X a b).obj w).obj 0)

abbrev outside := q.fibre X (q.wallOf (X := X) u.val)
abbrev inside := r.fibre (hom X a b) (r.wallOf (X := hom X a b) u)
include e

theorem suspend_face (t : (outside q u).obj m) (j : Bool) :
    (X.act (up (r.face j))).app t.val = (X.obj (susp z)).constant
      ((r.wallOf (X := hom X a b) u).side j).val m := by
  have v : (X.act (q.face j)).app t.val = (X.obj (susp z)).constant
      ((X.act (q.face j)).app u.val) m := t.property j
  rw [e] at v
  exact v

theorem fits (t : (outside q u).obj m) : (atPair X a b w).has t.val := by
  have v := suspend_face r q e u t false
  have g := (((hom X a b).obj z).constant
    ((r.wallOf (X := hom X a b) u).side false) m).property
  constructor
  · exact (src_res (K := X.level m) (r.face false) t.val).symm.trans
      ((congrArg (Action.srcMap X z).app v).trans g.1)
  exact (dst_res (K := X.level m) (r.face false) t.val).symm.trans
    ((congrArg (Action.dstMap X z).app v).trans g.2)

def lower : SimpIso (outside q u) (inside r u) where
  to :=
    { app := fun t => ⟨⟨t.val,fits r q e u t⟩,fun j => Subtype.ext (suspend_face r q e u t j)⟩
      natural := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  inv :=
    { app := fun t => ⟨t.val.val,fun j => by
        change (X.act (q.face j)).app t.val.val = (X.obj (susp z)).constant
          ((X.act (q.face j)).app u.val) _
        rw [e]
        exact congrArg Subtype.val (t.property j)⟩
      natural := fun _ _ => Subtype.ext rfl }
  left _ := rfl
  right _ := rfl

end Disk
end
end Outer

end Positive
end WeakUnits.Theta
