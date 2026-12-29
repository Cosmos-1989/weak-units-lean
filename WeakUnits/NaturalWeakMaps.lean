module
public import WeakUnits.AlgebraDKLocalization

@[expose] public section

/-! # Composition of chosen objectwise weak natural transformations -/
namespace WeakUnits.Ordinary.Change
noncomputable section

variable {C D E : Relative.{1,0}} {F G H : RelFun C D}

def before (s : Change F G) (A : RelFun E C) : Change (A.follow F) (A.follow G) where
  val x := s.val (A.obj x)
  weak x := s.weak (A.obj x)
  natural f := s.natural (A.map f)

def after (s : Change F G) (A : RelFun D E) : Change (F.follow A) (G.follow A) where
  val x := A.map (s.val x)
  weak x := A.weak _ (s.weak x)
  natural f := (A.mul _ _).symm.trans ((congrArg A.map (s.natural f)).trans (A.mul _ _))

def seq (s : Change F G) (t : Change G H) (k : Rezk.WeakLaws D) : Change F H where
  val x := D.mul (s.val x) (t.val x)
  weak x := k.compose (s.weak x) (t.weak x)
  natural {x y} f := by
    change D.mul (F.map f) (D.mul (s.val y) (t.val y)) =
      D.mul (D.mul (s.val x) (t.val x)) (H.map f)
    rw [← D.assoc,s.natural,D.assoc,t.natural,D.assoc]

theorem detection (s : Change F G) {P : Theta.Direct.Grid.Enlargement D}
    {a b} (f : C.Hom a b) :
    P.test (F.map f) ↔ P.test (G.map f) :=
  P.along (.step s) f

end
end WeakUnits.Ordinary.Change
