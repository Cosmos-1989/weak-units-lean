module
public import WeakUnits.BasedFamilyMaps
public import WeakUnits.InnerGlobularity
public import WeakUnits.TupleComparison

@[expose] public section

/-! # Splitting the vertices of a presheaf including all outer degeneracies -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)

namespace Split

abbrev centre (X : Pre (delta C)) := X.obj (0,C.pt)

theorem along_vertex (u : Arrow m n) (a : C.hom x y) (i : Fin (m+1))
    (t : (X.obj (n,y)).obj k) :
    (Tuple.coords X m x).app ((X.act (x := (m,x)) (y := (n,y)) (u,a)).app t) i =
      ((lane X 0).act a).app ((Tuple.coords X n y).app t (atV u i)) := by
  refine (X.comp (x := (0,x)) (y := (m,x)) (z := (n,y))
    (Arrow.pick i,C.unit x) (u,a) t).trans ?_
  refine Eq.trans ?_ (X.comp (x := (0,x)) (y := (0,y)) (z := (n,y))
    (Arrow.ident 0,a) (Arrow.pick (atV u i),C.unit y) t).symm
  exact congrArg (fun b => (X.act (x := (0,x)) (y := (n,y)) b).app t)
    (Prod.ext rfl ((C.left a).trans (C.right a).symm))

def restrict (X : Pre (delta C)) (u : Arrow m n) (a : C.hom x y) :
    Map (Fixed.row (rows X) n y) (Fixed.row (rows X) m x) where
  app t := ⟨(X.act (x := (m,x)) (y := (n,y)) (u,a)).app t.fst,
    fun i => t.snd (atV u i),funext fun i =>
      (along_vertex (X := X) u a i t.fst).trans
        ((congrArg ((lane X 0).act a).app (congrFun t.meet _)).trans
          (Fixed.constant_compat (R := rows X) a _))⟩
  natural v t := Pasting.Fork.Pair.ext
    ((X.act (x := (m,x)) (y := (n,y)) (u,a)).natural v t.fst) rfl

def obj (X : Pre (delta C)) : Pre (delta C) where
  obj i := Fixed.row (rows X) i.1 i.2
  act a := restrict X a.1 a.2
  ident {i _} t := Pasting.Fork.Pair.ext (X.ident (x := i) t.fst) rfl
  comp a b t := Pasting.Fork.Pair.ext (X.comp a b t.fst) rfl

def forget (X : Pre (delta C)) : Transform (obj X) X where
  val _ := Pasting.Fork.first _ _
  natural _ _ := rfl

def project (X : Pre (delta C)) : Transform (obj X) (strings C (centre X)) where
  val _ := Pasting.Fork.last _ _
  natural _ _ := rfl

theorem projection_kan (h : InjectiveFibrant X) (i : (delta C).Obj) :
    KanFibration ((project X).val i) :=
  Pasting.MappingPath.right_kan (Tuple.coordinates_kan h i.1 i.2)

def family (h : InjectiveFibrant X) : Bundle C where
  parameter := ⟨centre X,Site.object_kan h (0,C.pt)⟩
  space := obj X
  proj := project X
  kan := projection_kan h

theorem based (h : InjectiveFibrant X) : Based (family h) := by
  intro x
  apply HEquiv.cancel_right (HEquiv.of_iso (single (centre X)))
  exact HEquiv.of_iso ((Fixed.objects (rows X)).iso x)

theorem pointwise (h : InjectiveFibrant X) (g : Fixed.Globular (rows X)) :
    Theory.Pointwise (forget X) :=
  Fixed.forget_weak ((Prolong.Full.forms C).restrict_fibrant h) g

end Split

end
end WeakUnits.Theta.Positive.Rect.Algebra
