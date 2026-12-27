module
public import WeakUnits.EnrichedExtensions
public import WeakUnits.InnerIndex

@[expose] public section

/-! # The simplicial row view preserves injective fibrancy -/

namespace WeakUnits.Theta.Positive.Rect
open Site Indexed
open Pasting (Map Simp Arrow TrivialFibration)
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp)
noncomputable section
variable {C : Cat} {X Y Z : Pre (delta C)} {a b m n : Nat}
namespace Rows

abbrev ordinal : Ordinary.Category.{0,0} where
  Obj := Nat
  Hom := Arrow
  one := Arrow.ident
  mul := Arrow.comp
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

variable {R S T : Target ordinal C}

def view (X : Pre (delta C)) : Target ordinal C where
  obj := lane X
  res := move X
  one := fun {a x _} t => X.ident (x := (a,x)) t
  mul := fun {a _ c x _} u v t => congrArg
    (fun q : Transform (lane X c) (lane X a) => (q.val x).app t) (move_comp X u v)

def indexed (f : Transform X Y) : Change (view X) (view Y) where
  val := laneMap f
  natural := fun {a b x _} u s => f.natural (x := (a,x)) (y := (b,x)) (u,C.unit _) s

def bundle (T : Target ordinal C) : Pre (delta C) where
  obj x := (T.obj x.1).obj x.2
  act {x y} f := ((T.obj y.1).act f.2).thenMap ((T.res f.1).val x.2)
  ident t := (T.one _).trans ((T.obj _).ident t)
  comp {x _ z _} f g t :=
    (congrArg ((T.res f.1).val x.2).app
      ((T.res g.1).natural f.2 (((T.obj z.1).act g.2).app t)).symm).trans
        ((T.mul f.1 g.1 _).trans (congrArg ((T.res (f.1.comp g.1)).val x.2).app
          ((T.obj z.1).comp f.2 g.2 t)))

def transform (u : Change S T) : Transform (bundle S) (bundle T) where
  val x := (u.val x.1).val x.2
  natural {x y _} f t := (u.natural f.1 _).trans
    (congrArg ((T.res f.1).val x.2).app ((u.val y.1).natural f.2 t))

theorem decompose (X : Pre (delta C)) {x y : (delta C).Obj}
    (f : (delta C).hom x y) (t : (X.obj y).obj n) :
    ((bundle (view X)).act f).app t = (X.act f).app t :=
  (X.comp (x := x) (y := (y.1,x.2)) (z := y) (f.1,C.unit x.2) (Arrow.ident _,f.2) t).trans
    (congrArg (fun v => (X.act (x := x) (y := y) v).app t) (Prod.ext rfl (C.left f.2)))

def joined (u : Change T (view Z)) : Transform (bundle T) Z where
  val x := (u.val x.1).val x.2
  natural f t := ((transform u).natural f t).trans (decompose Z f _)

def restrict (f : Transform (bundle T) Z) : Change T (view Z) where
  val a :=
    { val := fun x => f.val (a,x)
      natural := fun {x y _} g t => (congrArg (f.val (a,x)).app (T.one _).symm).trans
        (f.natural (x := (a,x)) (y := (a,y)) (Arrow.ident a,g) t) }
  natural := fun {a b x _} i t =>
    (congrArg (fun z => (f.val (a,x)).app (((T.res i).val x).app z))
      ((T.obj b).ident t).symm).trans (f.natural (x := (a,x)) (y := (b,x)) (i,C.unit x) t)

theorem injective (k : InjectiveFibrant Z) : Injective (view Z) := by
  intro R S i m w f
  obtain ⟨g,l⟩ := k (transform i) (fun x => m x.1 x.2) (fun x => w x.1 x.2) (joined f)
  exact ⟨restrict g,fun a x _ t => congrArg
    (fun d : Transform (bundle R) Z => (d.val (a,x)).app t) l⟩

def join (u : Change (view X) (view Z)) : Transform X Z where
  val x := (u.val x.1).val x.2
  natural {x _ _} f t := (congrArg ((u.val x.1).val x.2).app (decompose X f t).symm).trans
    ((joined u).natural f t)

end Rows
end
end WeakUnits.Theta.Positive.Rect
