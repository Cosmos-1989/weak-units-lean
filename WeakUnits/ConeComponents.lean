module
public import WeakUnits.ConeHomotopy
public import WeakUnits.HomotopyClasses

@[expose] public section

/-! # Components of evaluations of coherent cones -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

variable {x y : J.Obj}

def eval (P : Diagram J) (x : J.Obj) : Map P.limit (P.obj x) where
  app b := b.val (String.const x _) (Arrow.ident _)
  natural u b := ((b.natural u (String.const x _) (Arrow.ident _)).trans (P.unit _)).symm

def constant (J : Category.{0,0}) (x : J.Obj) : Fun J J where
  obj _ := x
  map _ := J.one x
  one _ := rfl
  mul _ _ := (J.left _).symm

def uniform (f : J.Hom x y) : Change (constant J x) (constant J y) :=
  ⟨fun _ => f,fun _ => (J.left f).trans (J.right f).symm⟩

def transfer (P : Diagram J) (f : J.Hom x y) :
    Homotopy (P.eval x) ((P.eval y).thenMap (P.res f)) :=
  ((uniform f).homotopy P).post ((P.reindex (constant J x)).eval x)

theorem start_equal (p : String J n) : p.res (Arrow.pick (0 : Fin (n+1))) =
    String.const p.first 0 :=
  String.ext (fun _ _ => rfl) (fun _ _ _ _ => heq_of_eq (p.unit 0 _))

theorem start_val (b : Cone P (simplex n)) (p : String J m) (u : Arrow m n) :
    (P.obj p.first).act (Arrow.pick 0) (b.val p u) =
      (P.obj p.first).act ((Arrow.pick 0).comp u) ((P.eval p.first).app b) := by
  have a := b.natural (Arrow.pick 0) p u
  have h : p.front (Arrow.pick 0) = J.one p.first := p.unit 0 _
  rw [a]
  change (P.res (p.front (Arrow.pick 0))).app _ = _
  erw [h,P.unit]
  refine Eq.trans ?_ ((P.eval p.first).natural ((Arrow.pick 0).comp u) b)
  exact eq_of_heq (show HEq (b.val _ _) (b.val _ _) from by
    let v := (Arrow.pick 0).comp u
    exact (congrArg (fun q => (Sigma.mk q (b.val q v) :
      Σ q : String J 0, (P.obj q.first).obj 0)) (start_equal p) |> Sigma.mk.inj).2)

theorem entry_component (b : Cone P (simplex n)) (p : String J m) (u : Arrow m n) :
    (P.obj p.first).quotient.app (b.val p u) =
      (P.obj p.first).quotient.app ((P.eval p.first).app b) := by
  let K := P.obj p.first
  exact (K.quotient.natural (Arrow.pick 0) (b.val p u)).symm.trans
    ((congrArg K.quotient.app (start_val b p u)).trans (K.quotient.natural _ _))

end Diagram
end WeakUnits.Bar
