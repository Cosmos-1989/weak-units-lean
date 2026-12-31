module
public import WeakUnits.RecursiveCompleteness

@[expose] public section

/-! # The walking isomorphism and recursion on ordinary hom presheaves -/
namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}
/-- The nerve of the groupoid with one arrow between each two objects. -/
def isoNerve : SetPre (theta 1) where
  obj t := Fin (t.len+1) → Fin 2
  res f c i := c ⟨f.outer.atV i.val (Nat.le_of_lt_succ i.isLt),
    Nat.lt_succ_of_le (f.outer.bound i.val (Nat.le_of_lt_succ i.isLt))⟩
  ident _ := rfl
  comp _ _ _ := rfl

def start : Part isoNerve where
  has c := ∀ i, c i = Fin.castSucc (Fin.last 0)
  stable _ _ h := fun _ => h _

def horizontalSpace (X : Pre (wreath C)) : Pre (theta 1) where
  obj t := X.obj (horizontal C t.len)
  act f := X.act (x := horizontal C _) (y := horizontal C _)
    ⟨f.outer,fun _ _ _ => C.unit C.pt⟩
  ident {x _} t := by
    refine Eq.trans ?_ (X.ident (x := horizontal C x.len) t)
    exact congrArg (fun f => (X.act (x := horizontal C x.len) (y := horizontal C x.len) f).app t) (horizontal_ext rfl)
  comp {x y z _} f g t := by
    refine Eq.trans (X.comp _ _ t) ?_
    exact congrArg (fun h => (X.act (x := horizontal C x.len) (y := horizontal C z.len) h).app t)
      (horizontal_ext rfl)

def WalkingTest (X : Pre (wreath C)) :=
  Exact (horizontalSpace X) start (full isoNerve)

def RezkHoms : (n : Nat) → Pre (theta n) → Prop :=
  Nat.rec (motive := fun n => Pre (theta n) → Prop)
    (fun _ => True)
    (fun n test T => WalkingTest (C := theta n) T ∧
      ∀ a b : Objects (C := theta n) T, test (hom T a b))

end
end WeakUnits.Theta.Direct
