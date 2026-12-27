module
public import WeakUnits.GeneratorTransport

@[expose] public section

/-! # Identity and composition for the diagram of all triples -/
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

namespace StrictAction
variable (F : StrictAction D) (L : CellLevel n)

theorem id_wall (a : J.Obj) : L.base (F.res (J.one a)) = FaceMap.ident _ :=
  (congrArg L.base (F.one _)).trans (L.unit _)

theorem mul_wall (f : J.Hom a b) (g : J.Hom b c) :
    L.base (F.res (J.mul f g)) = (L.base (F.res g)).seq (L.base (F.res f)) :=
  (congrArg L.base (F.mul f g)).trans (L.compose _ _)

theorem id_move (s : Total (L.layer (D a))) : move (L.map (F.res (J.one a))) s = s := by
  rw [F.one]
  exact L.id_cell _

theorem mul_move (f : J.Hom a b) (g : J.Hom b c) (s : Total (L.layer (D c))) :
    move (L.map (F.res (J.mul f g))) s =
    move (L.map (F.res f)) (move (L.map (F.res g)) s) := by
  rw [F.mul]
  exact L.seq_cell _ _ _

end StrictAction
namespace LowerPath
variable (h : LowerPath L P T)

abbrev Triple (a : J.Obj) := Sigma (h.Generator a)

def send (f : J.Hom a b) (s : h.Triple b) : h.Triple a := ⟨_,s.2.send f⟩

theorem triple_ext {s t : h.Triple a} (p : s.1 = t.1) (u : ∀ j, s.2.entry j = t.2.entry j)
    (v : s.2.edge = t.2.edge) : s = t := by
  rcases s with ⟨x,r⟩
  rcases t with ⟨y,w⟩
  change x = y at p
  subst y
  exact congrArg (Sigma.mk x) (Generator.ext u v)

theorem send_id (s : h.Triple a) : h.send (J.one a) s = s := by
  refine h.triple_ext (congrArg (fun p => FaceMap.map p s.1) (F.id_wall L a)) ?_ (T.one _)
  intro j
  exact (s.2.send_entry _ j).trans ((B.side j).id_move L _)

theorem send_seq (f : J.Hom a b) (g : J.Hom b c) (s : h.Triple c) :
    h.send (J.mul f g) s = h.send f (h.send g s) := by
  refine h.triple_ext (congrArg (fun p => FaceMap.map p s.1) (F.mul_wall L f g)) ?_
    (T.mul f g _).symm
  intro j
  exact (s.2.send_entry _ j).trans (((B.side j).mul_move L f g _).trans
    ((congrArg (move (L.map ((B.side j).res f))) (s.2.send_entry g j).symm).trans
      ((h.send g s).2.send_entry f j).symm))

end LowerPath

end
end WeakUnits.Theta.Indexed
