module
public import WeakUnits.MarkedTranslations

@[expose] public section

/-! # Fibres of the two short edges on the fully marked subspace -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

open Blocks (pos place project padded origin entry grow)
variable {x y : Vtx S.len → Nat}

open Blocks (forgetFirst)
open Blocks.Shear (initial first last long)
open Pasting.Coordinates (joint)
variable {A} (k : Fibrant P) (c : Loops A)

namespace Pin
open Pasting (PartialMap SimpIso)
open Boundary (column_mem atColumn)
variable {a b d : (P.obj (pt C)).obj 0}

open Pasting.Over.Fields (Record)
variable {z : Points P S} {w : Points P D}

open Blocks.Shear (double)
variable {p q l : Nat}

open Pasting.ComponentsOf (pull)
variable (a : Obj P)

variable (r : C.Obj) (b d : Obj P)
open Pasting.Arc (fibre)

variable (f : ord.Hom (1 : Nat) (2 : Nat)) (v : ((fixed c a).obj (1 : Nat)).obj 0)

def originEdge := ((markedOne c a).to.app v).val

def testFibre := fibre (fixedFaces a f) (originEdge c a v)

def cutFibre := pull (testFibre c a f v).incl (keepTwo A a)

def chamber := fibre ((fixed c a).res f) v

def chamberIso : SimpIso (chamber c a f v).toSimp (cutFibre c a f v).toSimp where
  to :=
    { app t := ⟨⟨((markedTwo c a).to.app t.val).val,by
        refine (rawFace c a f t.val).symm.trans ?_
        exact (congrArg (fun y => ((markedOne c a).to.app y).val) t.property).trans
          (congrArg Subtype.val ((markedOne c a).to.natural _ v))⟩,
        ((markedTwo c a).to.app t.val).property⟩
      natural _ _ := rfl }
  inv :=
    { app {n} t := ⟨(markedTwo c a).inv.app ⟨t.val.val,t.property⟩,Subtype.ext
        (Subtype.ext (congrArg (fun y : (Room P C.pt a a).obj n => y.val) t.val.property))⟩
      natural _ _ := rfl }
  left _ := rfl
  right _ := rfl

theorem saturated :
    Closed (cutFibre c a f v) :=
  Closed.pullback (Closed.pullback (all_closed A 2) _) _

theorem given (t : (testFibre c a f v).toSimp.obj n) : side A t.val.val f :=
  (congrArg (A.sub ()).has (congrArg Subtype.val t.property)).mpr
    ((A.sub ()).stable (Arrow.drop n) ((markedOne c a).to.app v).property)

theorem cut_result (e :
    HEquiv ((testFibre c a f v).incl.thenMap (fixedFaces a (long 1))))
    (h : ∀ {n} (t : (testFibre c a f v).toSimp.obj n),
      side A t.val.val (long 1) → (allMarked A 2).has t.val.val) :
    HEquiv ((chamber c a f v).incl.thenMap ((fixed c a).res (long 1))) := by
  have w := Pasting.ComponentsOf.equiv e (saturated c a f v)
    (T := loops A a) (Closed.pullback (A.closed ()) _)
    (fun t => ⟨h t,fun x => x _ (long 1).property⟩)
  exact HEquiv.cancel_right (HEquiv.of_iso (markedOne c a)) ((HEquiv.of_iso (chamberIso c a f v)).comp w)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
