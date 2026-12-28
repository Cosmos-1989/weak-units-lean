module
public import WeakUnits.TranslationTest
public import WeakUnits.SelectorTranslations

@[expose] public section

variable {width : Nat}

/-! # The intrinsic test against a fixed marked point resolution -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d width} {T : Signature C d width}
    {f : FaceMap S T} {a : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < width} {T : Pre (theta (n+1))} {e : A.Ends}
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)
variable {U : FamilyOf (n := n+1) (extend h N)} {k : ProductCompatible (down U)}

open Theta.Positive.Selector
variable {P : Space (site n)} {M : Marking (globes n) P}
    {j : (P.obj (theta n).pt).obj 0} {p : Cells.Hom (atoms N) x x}

def Picks (U : FamilyOf (n := n+1) (extend h N)) (p : Cells.Hom (atoms N) x x)
    (j : (P.obj (theta n).pt).obj 0) (f : Marking.Hom M (down U (bd x x))) : Prop :=
  (f.map.val (theta n).pt).app j = p

def GoodPoint (U : FamilyOf (n := n+1) (extend h N)) (x : A.X a)
    (M : Marking (globes n) P) : Prop :=
  Point M ∧ (∀ y : A.X a, Compatible M (down U (bd x y))) ∧
    ∀ y : A.X a, Compatible (down U (bd y x)) M

def StrictTest (w : Closed h (down U) a) (p : Cells.Hom (atoms N) x x)
    (f : Marking.Hom M (down U (bd x x))) : Prop :=
  ClassOf (down U) _ (mul h p p) p ∧
    (∀ y : A.X a, Pointwise (send (leftAction (table h w) x y f))) ∧
    ∀ y : A.X a, Pointwise (send (rightAction (table h w) y x f))

variable {f : Marking.Hom M (down U (bd x x))}

theorem Picks.selected (e : Picks U p j f) :
    Selects (A := down U) (q := pairAt A a) (x := x) f
      (((insert M).val (theta n).pt).app j) (entry (down U) p) := by
  have r := congrArg (fun c => (Mor.val c (theta n).pt).app (m := 0) j) (Realization.natural f)
  exact congrArg ((realize (down U (bd x x))).obj (theta n).pt).cls
    (r.trans (congrArg (entry (down U) (a := bd x x)) e))

variable (w : Closed h (down U) a) (b : ProductCompatible (down U))
  (c : GoodPoint U x M)
include b c

theorem intrinsic (e : Picks U p j f) : WeakAt (U := U) w p ↔ StrictTest (U := U) w p f := by
  have l (y : A.X a) (t) := left_test (x := x) (y := y) (table h w) b f
    e.selected c.1 (c.2.1 y) t
  have r (y : A.X a) (t) := right_test (x := x) (y := y) (table h w) b f
    e.selected c.1 (c.2.2 y) t
  exact ⟨fun v => ⟨v.idem,fun y t => (l y t).mp (v.left y t),
      fun y t => (r y t).mp (v.right y t)⟩,
    fun v => ⟨v.1,fun y t => (l y t).mpr (v.2.1 y t),
      fun y t => (r y t).mpr (v.2.2 y t)⟩⟩

theorem intrinsic_quantifiers
    (a : ∃ f : Marking.Hom M (down U (bd x x)), Picks U p j f) :
    (WeakAt (U := U) w p ↔ ∃ f : Marking.Hom M (down U (bd x x)),
      Picks U p j f ∧ StrictTest (U := U) w p f) ∧
    (WeakAt (U := U) w p ↔ ∀ f : Marking.Hom M (down U (bd x x)),
      Picks U p j f → StrictTest (U := U) w p f) := by
  obtain ⟨g,hg⟩ := a
  exact ⟨⟨fun z => ⟨g,hg,(intrinsic w b c hg).mp z⟩,fun ⟨_,e,t⟩ => (intrinsic w b c e).mpr t⟩,
    ⟨fun z _ e => (intrinsic w b c e).mp z,fun l => (intrinsic w b c hg).mpr (l g hg)⟩⟩

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
