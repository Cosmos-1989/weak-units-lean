module
public import WeakUnits.LabelledValues

@[expose] public section

/-! # Natural transformations of labelled values over any change of parameter -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}
variable {P : Condition} {M N R : IndexedFamily B P}

structure Natural (d : Transform X Y) (D : Values X) (E : Values Y) where
  val : ∀ x, Map (D.obj x) (E.obj ((change d).obj x))
  natural : ∀ {x y l} (f : Edge x y) (t : (D.obj y).obj l),
    (val x).app ((D.res f).app t) =
      (E.res ((change d).map f)).app ((val y).app t)

theorem Natural.ext {d : Transform X Y} {D : Values X} {E : Values Y}
    {f g : Natural d D E} (h : ∀ x, f.val x = g.val x) : f = g := by
  cases f
  cases g
  cases funext h
  rfl

def natural (f : M.Hom N) : Natural (B.map f.base) (unpack M) (unpack N) where
  val x := f.on x.site x.val
  natural {x y _} a t :=
    Subtype.ext ((SmallObject.apply_eq (f.natural a.site)
      (((M.rows.obj y.site).act a.op).app t.val)).trans
      (congrArg ((N.rows.res a.site).val x.dim).app ((f.val y.site).natural a.op t.val)))

theorem natural_test (f : M.Hom N) : IndexedFamily.Weak f ↔
    J.weak f.base ∧ ∀ x, HEquiv ((natural f).val x) :=
  ⟨fun h => ⟨h.1,fun x => h.2 x.site x.dim x.val⟩,
    fun h => ⟨h.1,fun i n x => h.2 ⟨i,n,x⟩⟩⟩

variable {b : J.Hom M.parameter N.parameter}
  (f : Natural (B.map b) (unpack M) (unpack N))

def act {l} (t : ((M.rows.obj i).obj m).obj l) :=
  ((f.val ⟨i,m,((M.proj i).val m).app t⟩).app ⟨t,rfl⟩).val

theorem act_eq {l} {x : ((label M).obj i).obj m}
    (t : ((M.rows.obj i).obj m).obj l) (h : ((M.proj i).val m).app t = x) :
    act f t = ((f.val ⟨i,m,x⟩).app ⟨t,h⟩).val := by
  subst x
  rfl

theorem act_op {l} (a : C.hom i j) (u : Arrow m n)
    (t : ((M.rows.obj j).obj n).obj l) :
    act f ((run M a u).app t) = (run N a u).app (act f t) := by
  let x := ((M.proj j).val n).app t
  let v : Edge (X := label M) ⟨i,m,pull _ a u x⟩ ⟨j,n,x⟩ := ⟨a,u,rfl⟩
  exact (act_eq f _ (recorded M a u t)).trans
    (congrArg Subtype.val (f.natural v ⟨t,rfl⟩))

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
