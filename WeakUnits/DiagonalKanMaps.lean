module
public import WeakUnits.DiagonalVerticalTest
public import WeakUnits.VerticalLifting

@[expose] public section

/-! # The diagonal adjunction takes Kan fibrations to injective fibrations on the right -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

theorem take_injective : Function.Injective (take (X := X) (K := K)) :=
  fun {f g} e => (give_take f).symm.trans ((congrArg give e).trans (give_take g))

theorem take_post (p : Map K L) (f : Transform X (box K)) :
    take (f.thenMap (boxMap p)) = (take f).thenMap p := rfl

theorem box_injective {p : Map K L} (h : KanFibration p) : Injective (boxMap p) := by
  intro X Y i m w a b e
  obtain ⟨g,l,r⟩ := KanFibration.lift_monic (i := diagMap i) h
    (fun n => m n n) (diagonal_vertical i m w) (take a) (take b) (congrArg take e)
  refine ⟨give g,take_injective ?_,take_injective ?_⟩
  · rw [take_pre,take_give,l]
  rw [take_post,take_give,r]

def base (S : Simp) : Pre delta where
  obj m := Pasting.discrete (S.obj m)
  act u := ⟨S.act u,fun _ _ => rfl⟩
  ident x := S.ident x
  comp u v x := S.comp u v x

def baseMap (a : Map S K) : Transform (base S) (base K) where
  val _ := ⟨a.app,fun _ _ => rfl⟩
  natural u x := a.natural u x

def name (S : Simp) : Transform (base S) (box S) where
  val _m :=
    { app := fun x => {app := fun y => S.act y.1 x, natural := fun u y => (S.comp u y.1 x).symm}
      natural := fun _ _ => rfl }
  natural u x := Map.ext fun y => S.comp y.1 u x

theorem name_natural (f : Map S K) :
    (name S).thenMap (boxMap f) = (baseMap f).thenMap (name K) :=
  Transform.ext fun _ _ x => Map.ext fun y => f.natural y.1 x

end Total
end
end WeakUnits.Theta.Bisimplex
