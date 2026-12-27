module
public import WeakUnits.GeneratorDiagram

@[expose] public section

/-! # The next free layer with strict transition and projection maps -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
open Bundle (Total move)
variable {D : J.Obj → Four.{0}} {R : Target J (siteCat 4)} {B : Sides R}
    {F : StrictAction D} {P : Span B F} {L : CellLevel n} {T : Target J (siteCat (n+1))}
namespace LowerPath
variable (h : LowerPath L P T)

abbrev added (a : J.Obj) := free (L.sig (D a)) (h.Generator a)

abbrev includeAll (s : h.Triple a) : Total (h.added a) :=
  ⟨s.1,includeGen _ s.2⟩

def across (f : J.Hom a b) : Step (L.base (F.res f)) (h.added b) (h.added a) :=
  Bundle.extend _ (fun _ s => includeGen _ (s.send f))

def projectAt (j : Fin 2) (a : J.Obj) :
    Step (L.base ((P.leg j).val a)) (h.added a) (L.layer (B.obj j a)) :=
  Bundle.extend _ (fun _ s => s.cell j)

theorem across_on (f : J.Hom a b) (s : h.Triple b) :
    move (h.across f) (h.includeAll s) = h.includeAll (h.send f s) := rfl

theorem project_on (j : Fin 2) (s : h.Triple a) :
    move (h.projectAt j a) (h.includeAll s) = s.2.entry j := rfl

theorem identity (a) : (h.across (J.one a)).pack = (Step.ident (h.added a)).pack := by
  refine Bundle.generate (F.id_wall L a) ?_
  intro w s
  exact congrArg h.includeAll (h.send_id ⟨w,s⟩)

theorem composition (f : J.Hom a b) (g : J.Hom b c) :
    (h.across (J.mul f g)).pack = ((h.across g).seq (h.across f)).pack := by
  refine Bundle.generate (F.mul_wall L f g) ?_
  intro w s
  exact congrArg h.includeAll (h.send_seq f g ⟨w,s⟩)

theorem lower_square (f : J.Hom a b) (j : Fin 2) :
    (L.base (F.res f)).seq (L.base ((P.leg j).val a)) =
      (L.base ((P.leg j).val b)).seq (L.base ((B.side j).res f)) :=
  (L.compose _ _).symm.trans ((congrArg L.base ((P.leg j).natural f)).trans (L.compose _ _))

theorem square (f : J.Hom a b) (j : Fin 2) :
    ((h.across f).seq (h.projectAt j a)).pack =
      ((h.projectAt j b).seq (L.map ((B.side j).res f))).pack := by
  refine Bundle.generate (lower_square (P := P) (L := L) f j) ?_
  intro _ s
  exact s.send_entry f j

end LowerPath

end
end WeakUnits.Theta.Indexed
