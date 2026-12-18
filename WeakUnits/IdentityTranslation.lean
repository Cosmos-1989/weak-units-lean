module
public import WeakUnits.IdentityPanels

@[expose] public section

/-! # Both translations by the actual identity admit natural simultaneous sections -/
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

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

def keep (P : Pre C) : Transform P P := ⟨fun _ => Pasting.identity _,fun _ _ => rfl⟩

abbrev Vertex (X : Pre (wreath C)) (a b : (ob X).obj 0) := ((hom X a b).obj C.pt).obj 0
abbrev left (u : Vertex X a a) (b) := byVertex u (hom X a b)
abbrev right (a) (u : Vertex X b b) := byVertex u (hom X a b)

variable (a b : (ob X).obj 0)

def repeatSource : Transform (hom X a b)
    (composites (left (unit a) b) (keep (hom X a b))) where
  val x :=
    { app := fun t =>
        ⟨t,(X.act (twice 0 x)).app t.val,
          (twice_first 0 _).trans
            ((entry_idle (K := X.level _) t.val (allId x 1) 0 (Nat.zero_le _)).trans
              ((congrArg (idle (X.level _) x) t.property.1).trans (unit_value _ t).symm)),
          (twice_second 0 _).trans (part_single (K := X.level _) _)⟩
      natural := fun w _ => Witness.ext rfl ((X.act (twice 0 x)).natural w _) }
  natural w t := Witness.ext rfl ((X.comp _ _ _).trans
    ((congrArg (fun f => (X.act f).app t.val) (twice_natural 0 w)).trans (X.comp _ _ _).symm))

def repeatTarget : Transform (hom X a b)
    (composites (keep (hom X a b)) (right a (unit b))) where
  val x :=
    { app := fun t =>
        ⟨t,(X.act (twice 1 x)).app t.val,
          (twice_first 1 _).trans (part_single (K := X.level _) _),
          (twice_second 1 _).trans
            ((entry_idle (K := X.level _) t.val (allId x 1) 1 (Nat.le_refl _)).trans
              ((congrArg (idle (X.level _) x) t.property.2).trans (unit_value _ t).symm))⟩
      natural := fun w _ => Witness.ext rfl ((X.act (twice 1 x)).natural w _) }
  natural w t := Witness.ext rfl ((X.comp _ _ _).trans
    ((congrArg (fun f => (X.act f).app t.val) (twice_natural 1 w)).trans (X.comp _ _ _).symm))

theorem repeatSource_id :
    (repeatSource a b).thenMap (output _ _) = keep (hom X a b) :=
  Transform.ext fun _ _ t => Subtype.ext (twice_out 0 t.val)

theorem repeatTarget_id :
    (repeatTarget a b).thenMap (output _ _) = keep (hom X a b) :=
  Transform.ext fun _ _ t => Subtype.ext (twice_out 1 t.val)
end Action
end
end Outer

end Positive
end WeakUnits.Theta
