module
public import WeakUnits.PresheafOfSimplexLabels

@[expose] public section

/-! # A single contravariant functor on simplex labels for each indexed family -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}
variable {P : Condition} {M N R : IndexedFamily B P}

abbrev label (M : IndexedFamily B P) := B.obj M.parameter

def run (M : IndexedFamily B P) (a : C.hom i j) (u : Arrow m n) :
    Map ((M.rows.obj j).obj n) ((M.rows.obj i).obj m) :=
  ((M.rows.obj j).act u).thenMap ((M.rows.res a).val m)

theorem recorded (M : IndexedFamily B P) (a : C.hom i j) (u : Arrow m n)
    {l} (x : ((M.rows.obj j).obj n).obj l) :
    ((M.proj i).val m).app ((run M a u).app x) =
      pull (label M) a u (((M.proj j).val n).app x) :=
  (SmallObject.apply_eq (M.over a) (((M.rows.obj j).act u).app x)).trans
    (congrArg ((label M).act a).app ((M.proj j).natural u x))

theorem run_mul (M : IndexedFamily B P) {d l} (a : C.hom i j) (b : C.hom j k)
    (u : Arrow l m) (v : Arrow m n) (x : ((M.rows.obj k).obj n).obj d) :
    (run M a u).app ((run M b v).app x) =
      (run M (C.mul a b) (u.comp v)).app x :=
  (congrArg ((M.rows.res a).val l).app ((M.rows.res b).natural u _).symm).trans
    ((M.rows.mul a b _).trans
      (congrArg ((M.rows.res (C.mul a b)).val l).app ((M.rows.obj k).comp u v x)))

def unpack (M : IndexedFamily B P) : Values (label M) where
  obj x := stalk (M.proj x.site) x.val
  res f :=
    { app := fun z => ⟨(run M f.site f.op).app z.val,(recorded M _ _ _).trans
        ((congrArg (pull (label M) f.site f.op) z.property).trans f.over)⟩
      natural := fun u z => Subtype.ext ((run M _ _).natural u z.val) }
  unit _ := Subtype.ext ((M.rows.one _).trans ((M.rows.obj _).ident _))
  comp f g x := Subtype.ext (run_mul M f.site g.site f.op g.op x.val)

theorem unpack_good (M : IndexedFamily B LocallyConstant) : Good (unpack M) where
  kan x := (columns_iff (M.proj x.site)).mp (M.good x.site).1 _ x.val
  localize {i m n} x u := by
    have h : (unpack M).res (a := ⟨i,m,((label M).obj i).act u x⟩)
        (b := ⟨i,n,x⟩) ⟨C.unit i,u,(label M).ident _⟩ =
          restrict (M.proj i) u (x := x) rfl :=
      Map.ext fun t => Subtype.ext (M.rows.one _)
    rw [h]
    exact (M.good i).2 u x

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
