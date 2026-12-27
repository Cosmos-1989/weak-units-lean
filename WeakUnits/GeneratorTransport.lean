module
public import WeakUnits.PairedGenerators

@[expose] public section

/-! # Transporting paired cells along every arrow of a diagram -/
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

theorem read_natural (f : J.Hom a b) (j : Fin 2) (s : Total (L.layer (B.obj j b))) :
    ((T.res f).val _).app (h.read b j s) = h.read a j (move (L.map ((B.side j).res f)) s) :=
  ((h.label j).natural f (L.disk s)).symm.trans
    (congrArg ((h.label j).val a).app (L.onDisk _ s))

theorem trace_natural (f : J.Hom a b) (w : L.wall (D b)) (i) :
    ((T.res f).val _).app (h.trace w i) = h.trace ((L.base (F.res f)).map w) i :=
  (h.path.natural f (L.side w i)).symm.trans
    (congrArg (h.path.val a).app (L.onSide _ w i))

theorem walls (P : Span B F) (L : CellLevel n) (f : J.Hom a b) (w : L.wall (D b)) (j : Fin 2) :
    (L.base ((B.side j).res f)).map (wall P L w j) = wall P L ((L.base (F.res f)).map w) j := by
  have e := L.compose ((P.leg j).val b) ((B.side j).res f)
  have k := L.compose (F.res f) ((P.leg j).val a)
  exact congrArg (fun z => FaceMap.map z w)
    (e.symm.trans ((congrArg L.base ((P.leg j).natural f).symm).trans k))

namespace Generator
variable {h} {w : L.wall (D b)} (f : J.Hom a b) (s : Generator h b w)

def pushed (j : Fin 2) : Actual P L ((L.base (F.res f)).map w) j :=
  show (L.layer (B.obj j a)).X (wall P L ((L.base (F.res f)).map w) j) from
    (walls P L f w j) ▸ (L.map ((B.side j).res f)).val _ (s.cell j)

theorem pushed_entry (j : Fin 2) : (⟨_,s.pushed f j⟩ : Total (L.layer (B.obj j a))) =
    move (L.map ((B.side j).res f)) (s.entry j) := by
  let y := move (L.map ((B.side j).res f)) (s.entry j)
  suffices ∀ z (e : y.1 = z), (⟨z,e ▸ y.2⟩ : Total (L.layer (B.obj j a))) = y from
    this _ (walls P L f w j)
  rintro _ rfl
  rfl

def send : Generator h a ((L.base (F.res f)).map w) where
  cell := s.pushed f
  edge := ((T.res f).val _).app s.edge
  ends j := (Pasting.Arc.natural _ _ _).symm.trans
    ((congrArg ((T.res f).val _).app (s.ends j)).trans
      ((h.read_natural f j (s.entry j)).trans (congrArg (h.read a j) (s.pushed_entry f j).symm)))
  sides i := ((T.res f).natural (L.rim.sides.face i) s.edge).symm.trans
    ((congrArg ((T.res f).val _).app (s.sides i)).trans (h.trace_natural f w i))

theorem send_entry (j) : (s.send f).entry j = move (L.map ((B.side j).res f)) (s.entry j) :=
  s.pushed_entry f j

end Generator

end LowerPath

end
end WeakUnits.Theta.Indexed
