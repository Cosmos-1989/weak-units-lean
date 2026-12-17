module
public import WeakUnits.SliceFunctor

@[expose] public section

/-! # A string over a shape is a parameter string with a last arrow to that shape -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

variable {L : Space V} {s t u : D.Obj} {l : Nat}

abbrev Strand (V : Wide D) (n : Nat) := Bar.String (Rect.params V) n

def baseString (p : Bar.String (Slice.cat F x) n) : Strand V n := p.post (Slice.domain F x)

def toTarget (p : Strand V n) (F : Index V W) (f : C.hom (F.obj p.last) x) (h : W.has f) :
    Bar.String (Slice.cat F x) n where
  obj i hi := ⟨p.obj i hi, C.mul (F.map (p.hom i n hi (Nat.le_refl _)).val) f,
    W.comp (F.keep (p.hom _ _ _ _).property) h⟩
  hom i j b c := ⟨(p.hom i j b c).val,(p.hom _ _ _ _).property,by
    change C.mul _ (C.mul _ _) = _
    erw [← C.assoc,← F.comp]
    exact congrArg (fun d => C.mul (F.map d) f) (congrArg Subtype.val (p.comp i j n b c _))⟩
  unit i h := Slice.To.ext (congrArg Subtype.val (p.unit i h))
  comp i j k a b c := Slice.To.ext (congrArg Subtype.val (p.comp i j k a b c))

def principal (p : Strand V n) (F : Index V W) : Bar.String (Slice.cat F (F.obj p.last)) n :=
  toTarget p F (C.unit _) (W.unit _)

theorem principal_last (p : Strand V n) (F : Index V W) :
    (principal p F).last.arrow = C.unit (F.obj p.last) := by
  change C.mul (F.map (p.hom n n _ _).val) (C.unit _) = _
  erw [C.right,p.unit]
  exact F.ident _

theorem toTarget_eq (p : Bar.String (Slice.cat F x) n) :
    toTarget (baseString p) F p.last.arrow p.last.pos = p := by
  have w (i h) : (toTarget (baseString p) F p.last.arrow p.last.pos).obj i h = p.obj i h :=
    Slice.equal (p.hom i n h (Nat.le_refl n)).comm
  exact Bar.String.ext w (fun _ _ _ _ => Slice.across (w _ _) (w _ _) HEq.rfl)

theorem recover (p : Bar.String (Slice.cat F x) n) :
    (principal (baseString p) F).post (Slice.post F p.last.arrow p.last.pos) = p := by
  refine Eq.trans ?_ (toTarget_eq p)
  have w (i h) : ((principal (baseString p) F).post (Slice.post F p.last.arrow p.last.pos)).obj i h =
      (toTarget (baseString p) F p.last.arrow p.last.pos).obj i h :=
    Slice.equal (congrArg (fun g => C.mul g p.last.arrow) (C.right _))
  exact Bar.String.ext w (fun _ _ _ _ => Slice.across (w _ _) (w _ _) HEq.rfl)

theorem principal_res (p : Strand V n) (F : Index V W) (v : Arrow m n) :
    (principal p F).res v =
      (principal (p.res v) F).post
        (Slice.post F (F.map (p.rear v).val) (F.keep (p.rear v).property)) := by
  have w (i h) : ((principal p F).res v).obj i h =
      ((principal (p.res v) F).post
        (Slice.post F (F.map (p.rear v).val) (F.keep (p.rear v).property))).obj i h := by
    apply Slice.equal
    change C.mul (F.map _) (C.unit _) = C.mul (C.mul (F.map _) (C.unit _)) (F.map _)
    erw [C.right,C.right,← F.comp]
    exact congrArg F.map (congrArg Subtype.val
      (p.comp (v.atV i h) v.last n (v.mono _ _ _ _ h) v.last_le (Nat.le_refl _)).symm)
  exact Bar.String.ext w (fun _ _ _ _ => Slice.across (w _ _) (w _ _) HEq.rfl)

end Ran
end Positive
end WeakUnits.Theta
