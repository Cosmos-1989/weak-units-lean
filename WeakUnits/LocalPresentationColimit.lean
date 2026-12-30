module
public import WeakUnits.ExcisionSolutions

@[expose] public section

/-! # The ordinary colimit of representables over all new presentations -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace LocalPair
variable {Q : SetPre C}

structure Leg (B : Part P) (x : C.Obj) where
  atShape : Fresh B
  leg : C.hom x atShape.src

inductive Move : Leg B x → Leg B x → Prop where
  | post {i j : (index B).Obj} (u : (index B).Hom i j) (p : C.hom x i.src) :
      Move ⟨i,p⟩ ⟨j,C.mul p u.val⟩

abbrev Cells (B : Part P) (x : C.Obj) := Quot (Move (B := B) (x := x))

def inject (i : Fresh B) (p : C.hom x i.src) : Cells B x := Quot.mk _ ⟨i,p⟩

theorem relation {i j : (index B).Obj} (u : (index B).Hom i j) (p : C.hom x i.src) :
    inject i p = inject j (C.mul p u.val) := Quot.sound (.post u p)

def pull (f : C.hom x y) : Cells B y → Cells B x :=
  Quot.lift (fun r : Leg B y => inject r.atShape (C.mul f r.leg)) (by
    rintro _ _ ⟨u,p⟩
    exact (relation u (C.mul f p)).trans (congrArg (inject _) (C.assoc _ _ _)))

def total (B : Part P) : SetPre C where
  obj := Cells B
  res := pull
  ident t := Quot.inductionOn t fun r => congrArg (inject r.atShape) (C.left _)
  comp f g t := Quot.inductionOn t fun r => congrArg (inject r.atShape) (C.assoc f g r.leg).symm

def label : Cells B x → P.obj x :=
  Quot.lift (fun r => P.res r.leg r.atShape.label) (by
    rintro _ _ ⟨u,p⟩
    exact (congrArg (P.res p) u.property.symm).trans (P.comp _ _ _))

def evaluate (B : Part P) : Site.NatMap (total B) P where
  app := label
  natural f t := Quot.inductionOn t fun r => (P.comp f r.leg _).symm

def over (B D : Part P) : Part (total B) where
  has t := D.has (label t)
  stable f t h := (congrArg D.has ((evaluate B).natural f t)).mpr (D.stable f h)

abbrev rim (B : Part P) := over B B

def comparison (B : Part P) : PairMap (rim B) B :=
  ⟨evaluate B,fun _ h => h⟩

end LocalPair

end WeakUnits.Theta.Attachment
