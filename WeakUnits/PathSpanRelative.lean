module
public import WeakUnits.PathSpanDiagrams

@[expose] public section

/-! # The joining functor and both natural weak equivalences -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site Pasting
open Ordinary (Change RelFun Relative Zigzag)
open Rect.Direct (category)
noncomputable section
universe i j
variable {C : Cat} {M : Pre C → Prop} (P : Theory M)
    {I : Ordinary.Relative.{i,j}} {A B E : Ordinary.RelFun I (category M)}
    (l : Ordinary.Change A E) (r : Ordinary.Change B E)
theorem legs (x : I.Obj) :
    (category M).weak (a := joint P l r x) (b := A.obj x) (left (l.val x) (r.val x)) ∧
    (category M).weak (a := joint P l r x) (b := B.obj x) (right (l.val x) (r.val x)) := by
  have h := both (l.val x) (r.val x) (P.fibrant (A.obj x).property) (P.fibrant (E.obj x).property)
    ((weak_iff P _).mp (l.weak x)) ((weak_iff P _).mp (r.weak x))
  exact ⟨(weak_iff P (A := joint P l r x) (B := A.obj x) _).mpr h.1,
    (weak_iff P (A := joint P l r x) (B := B.obj x) _).mpr h.2⟩

theorem respects {x y} (u : I.Hom x y) (w : I.weak u) :
    (category M).weak (action P l r u) := by
  have a := (weak_iff P _).mp (legs P l r x).2
  have b := (weak_iff P _).mp (legs P l r y).2
  have d := (weak_iff P _).mp (B.weak u w)
  exact (weak_iff P _).mpr fun t => HEquiv.cancel_right (b t) ((a t).comp (d t))

def joined : RelFun I (category M) where
  obj := joint P l r
  map := action P l r
  one := one P l r
  mul := mul P l r
  weak := respects P l r

def projectLeft : Change (joined P l r) A where
  val x := left (l.val x) (r.val x)
  weak x := (legs P l r x).1
  natural _ := rfl

def projectRight : Change (joined P l r) B where
  val x := right (l.val x) (r.val x)
  weak x := (legs P l r x).2
  natural _ := rfl

end
end WeakUnits.Theta.Positive.CommonSpan
