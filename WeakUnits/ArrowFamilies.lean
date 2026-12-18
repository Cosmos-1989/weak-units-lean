module
public import WeakUnits.TwinProduct

@[expose] public section

/-! # The complete diagram of arrows with prescribed source and target -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

def srcMap (X : Pre (wreath C)) (x : C.Obj) := X.act (Strings.source x)
def dstMap (X : Pre (wreath C)) (x : C.Obj) := X.act (Strings.target x)

def atPair (X : Pre (wreath C)) (a b : (ob X).obj 0) (x : C.Obj) :
    Pasting.Sub (X.obj (susp x)) where
  has t := (srcMap X x).app t = (ob X).constant a _ ∧ (dstMap X x).app t = (ob X).constant b _
  stable u t h :=
    ⟨((srcMap X x).natural u t).trans
      ((congrArg ((ob X).act u) h.1).trans ((ob X).constant_natural a _)),
     ((dstMap X x).natural u t).trans
      ((congrArg ((ob X).act u) h.2).trans ((ob X).constant_natural b _))⟩

def onHom (f : C.hom x y) :
    Map (atPair X a b y).toSimp (atPair X a b x).toSimp where
  app t := ⟨(X.act (up f)).app t.val,
    (src_res (K := X.level _) f _).trans t.property.1,
    (dst_res (K := X.level _) f _).trans t.property.2⟩
  natural u _ := Subtype.ext ((X.act (up f)).natural u _)

def hom (X : Pre (wreath C)) (a b : (ob X).obj 0) : Pre C where
  obj x := (atPair X a b x).toSimp
  act := onHom
  ident t := Subtype.ext ((under X).ident t.val)
  comp f g t := Subtype.ext ((under X).comp f g t.val)

def forget (a b : (ob X).obj 0) : Transform (hom X a b) (under X) :=
  ⟨fun _ => ⟨Subtype.val,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def byVertex (u : (hom X a b |>.obj C.pt).obj 0) (P : Pre C) : Transform P (hom X a b) where
  val x :=
    { app := fun _ => ((hom X a b).obj x).constant (((hom X a b).act (C.last x)).app u) _
      natural := fun f _ => (((hom X a b).obj x).constant_natural _ f).symm }
  natural := by
    intro x y n f t
    let T := hom X a b
    refine Eq.trans ?_ ((T.act f).natural (Arrow.drop n) _).symm
    exact congrArg (fun z => (T.obj x).constant z n)
      (((T.comp f _ u).trans (congrArg (fun g => (T.act g).app u) (C.unique _))).symm)
end Action
end
end Outer

end Positive
end WeakUnits.Theta
