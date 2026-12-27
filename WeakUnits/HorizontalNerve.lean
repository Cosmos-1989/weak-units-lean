module
public import WeakUnits.DiagonalBase

@[expose] public section

/-! # The ordinary nerve, its marked arrows and the diagonal of the classifying diagram -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Axis
open CutMaps.Nerve (ordinal)
open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}} {Z : Space.{1} 1} {K : Space.{1} 0}

/-- The nerve of a large category, taken discrete in the space direction. -/
structure Chain (C : Relative.{1,0}) (m : Nat) where
  point : Fin (m+1) → C.Obj
  arrow : ∀ {i j}, i ≤ j → C.Hom (point i) (point j)
  unit : ∀ i, arrow (Fin.le_refl i) = C.one (point i)
  law : ∀ {i j k} (h : i ≤ j) (l : j ≤ k), C.mul (arrow h) (arrow l) = arrow (Fin.le_trans h l)

def Chain.pull (x : Chain C m) (e : Delta k m) : Chain C k :=
  ⟨fun i => x.point (e.app i),fun h => x.arrow (e.mono _ _ h),fun _ => x.unit _,
    fun _ _ => x.law _ _⟩

def ordinary (C : Relative.{1,0}) : Space.{1} 1 where
  pt p _ := Chain C p.1
  res i _ x := x.pull i.1
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def onOrdinary (F : RelFun C D) : Hom (ordinary C) (ordinary D) where
  app x := {
    point i := F.obj (x.point i)
    arrow h := F.map (x.arrow h)
    unit i := (congrArg F.map (x.unit i)).trans (F.one _)
    law h l := (F.mul _ _).symm.trans (congrArg F.map (x.law h l)) }
  nat _ _ _ := rfl

def Ids (C : Relative.{1,0}) := ∀ x, C.weak (C.one x)
def marked (x : Chain C 1) := C.weak (x.arrow (show (0 : Fin 2) ≤ 1 by decide))

def column (h : Ids C) (x : Chain C m) (k : Nat) : Grid C (ordinal k) (ordinal m) :=
  ⟨⟨fun _ i => x.point i,fun _ t => x.arrow t,fun _ => x.unit,fun _ _ => x.law⟩,
    fun _ i => (congrArg C.weak (x.unit i)).mpr (h _)⟩

def includeNerve (h : Ids C) : Hom (ordinary C) (nerve C) :=
  ⟨fun x => column h x _,fun _ _ _ => rfl⟩

def diagram (B : Space.{1} 1) : Space.{1} 2 where
  pt p _ := B.pt p.2 p.1
  res i _ x := B.res i.2 i.1 x
  ident _ := B.ident _
  comp i j _ _ _ := B.comp i.2 j.2 i.1 j.1 _

abbrev diag (C : Relative.{1,0}) := face hor (diagram (nerve C))

def sectionMap (h : Ids C) : Hom (ordinary C) (diag C) :=
  ⟨fun x => column h x _,fun _ _ _ => rfl⟩

def read (x : Grid C (ordinal n) (ordinal n)) : Chain C n :=
  ⟨fun i => x.val.atPos i i,fun h => x.val.act h h,fun _ => x.val.unit _ _,
    fun h k => x.val.law h k h k⟩

def diagonal (C : Relative.{1,0}) : Hom (diag C) (ordinary C) :=
  ⟨fun x => read x,fun _ _ _ => rfl⟩

theorem retraction (h : Ids C) : (sectionMap h).comp (diagonal C) = Hom.id _ := rfl

theorem natural (F : RelFun C D) (h : Ids C) (k : Ids D) :
    (includeNerve h).comp (nerveMap F) = (onOrdinary F).comp (includeNerve k) := rfl

theorem mono_include (h : Ids C) : Mono (includeNerve h) := by
  intro p k x y e
  let extract (v : Grid C (ordinal k) (ordinal p.1)) : Chain C p.1 :=
    ⟨v.val.atPos (0 : Fin (k+1)),fun l => v.val.act (Fin.le_refl (0 : Fin (k+1))) l,
      v.val.unit (0 : Fin (k+1)),fun _ _ => v.val.law _ _ _ _⟩
  exact congrArg extract e

end MG

end
end WeakUnits.Rezk.Kan
