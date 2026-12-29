module
public import WeakUnits.ConstantFibre
public import WeakUnits.DiagonalKan
public import WeakUnits.LayeredExtension
public import WeakUnits.SmallVerticalEquivalence

@[expose] public section

/-! # The right adjoint of the diagonal on bisimplicial sets -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

def box (K : Simp) : Pre delta where
  obj m := functions (simplex m) K
  act f := Functions.pre (simplexMap f) K
  ident _ := rfl
  comp _ _ _ := rfl

def boxMap (p : Map K L) : Transform (box K) (box L) where
  val m := Functions.post (simplex m) p
  natural _ _ := rfl

def take (f : Transform X (box K)) : Map (diag X) K where
  app x := ((f.val _).app x).app (Arrow.ident _,Arrow.ident _)
  natural := by
    intro i j u x
    have e := read_map f u u x
    exact (congrArg (fun t : ((box K).obj i).obj i => t.app (Arrow.ident i,Arrow.ident i)) e).trans
      (((f.val j).app x).natural u (Arrow.ident j,Arrow.ident j))

def give (f : Map (diag X) K) : Transform X (box K) where
  val _i :=
    { app := fun x =>
        { app := fun q => f.app (read X q.1 q.2 x)
          natural := fun u q => (congrArg f.app (read_comp X u u q.1 q.2 x).symm).trans
            (f.natural u (read X q.1 q.2 x)) }
      natural := fun u x => Map.ext fun t =>
        congrArg f.app ((congrArg ((X.obj _).act t.2)
          ((X.act t.1).natural u x)).trans ((X.obj _).comp t.2 u _)) }
  natural u x := Map.ext fun q =>
    congrArg f.app (congrArg ((X.obj _).act q.2) (X.comp q.1 u x))

theorem take_give (f : Map (diag X) K) : take (give f) = f :=
  Map.ext fun x => congrArg f.app (read_id x)

theorem give_take (f : Transform X (box K)) : give (take f) = f :=
  Transform.ext fun _ _ x => Map.ext fun {m} q =>
    congrArg (fun t : ((box K).obj m).obj m => t.app (Arrow.ident m,Arrow.ident m))
      (read_map f q.1 q.2 x)

theorem take_pre (i : Transform X Y) (f : Transform Y (box K)) :
    take (i.thenMap f) = (diagMap i).thenMap (take f) := rfl

end Total
end
end WeakUnits.Theta.Bisimplex
