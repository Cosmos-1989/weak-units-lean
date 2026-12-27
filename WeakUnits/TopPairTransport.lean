module
public import WeakUnits.TopPairProducts

@[expose] public section

/-! # Reindexing top pairs in the two projected fibres -/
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
open CellLevel
namespace TopPairs
variable (P : Span B F)

variable (f : J.Hom a b) (j : Fin 2)

def reindex : Step (F.res f).three.next (fibre P b j) (fibre P a j) :=
  (Step.evaluate (p := ((P.leg j).val b).three.next) (q := ((P.leg j).val a).three.next)
    ((B.side j).res f).four (LowerPath.lower_square (P := P) (L := at₄) f j).symm).choose

theorem reindex_entry (w : (D b).three.Ends) (x : (fibre P b j).X w) :
    (⟨_,(reindex P f j).val w x⟩ : Total (B.obj j a).four) =
      move ((B.side j).res f).four ⟨_,x⟩ := by
  have e := (Step.evaluate (p := ((P.leg j).val b).three.next) (q := ((P.leg j).val a).three.next)
    ((B.side j).res f).four (LowerPath.lower_square (P := P) (L := at₄) f j).symm).choose_spec
  exact congrArg (fun z => move z.2 ⟨w,x⟩) e

def transfer : Step (F.res f).three.next (all P b) (all P a) where
  val w x j := (reindex P f j).val w (x j)
  mult p x y := funext fun j => (reindex P f j).mult p (x j) (y j)

variable {P} (h : LowerPath at₄ P R) {w : (D a).three.Ends}
variable (K : ∀ a, SegalFibrant (system 4) (R.obj a))

theorem send (w : (D b).three.Ends) (x : (all P b).X w) (q : linked h x) :
    linked h ((transfer P f).val w x) := by
  obtain ⟨s,rfl⟩ := q
  refine ⟨s.send f,funext fun j => ?_⟩
  exact eq_of_heq (Sigma.mk.inj ((s.send_entry f j).trans
    (reindex_entry P f j w (s.cell j)).symm)).2

def across (f : J.Hom a b) :
    Step (F.res f).three.next (layer h K b) (layer h K a) where
  val w x := ⟨_,send f h w _ x.property⟩
  mult p x y := Subtype.ext ((transfer P f).mult p x.val y.val)

theorem square (t : Total (layer h K b)) :
    move (project h K j a) (move (across h K f) t) =
      move ((B.side j).res f).four (move (project h K j b) t) :=
  reindex_entry P f j _ (t.2.val j)

theorem square_map :
    ((across h K f).seq (project h K j a)).pack =
      ((project h K j b).seq ((B.side j).res f).four).pack :=
  Bundle.packed (LowerPath.lower_square (P := P) (L := at₄) f j) (square f j h K)

end TopPairs

end
end WeakUnits.Theta.Indexed
