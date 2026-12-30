module
public import WeakUnits.SeamlessStringIso

@[expose] public section

/-! # A strict substitution square for all connected source and target words -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)
open Picture
variable {p : Alphabet.Word (two G)}
def substitute (f : Subst G K) (x : Tile G) :=
  stringMap (x := x) (u := replace f) (fun {_ _} h => compatible f h)

theorem decoded (h : Seamless (readDisk p)) (a : Presentation p) :
    ofDivision ((Slide.source (p := p) h).obj a) = Picture.read a :=
  (all_columns h (Picture.read a)).choose_spec

theorem read_change (f : Subst G K) (a : Presentation p) :
    Picture.read ((Term.change f.nerve p).obj a) = f.picture (Picture.read a) :=
  (congrArg Picture.read ((congrArg (Term.change f.nerve p).obj
    (Subst.Lifts.actual_read a).symm).trans (f.actual (Picture.read a)).symm)).trans
      (Subst.Lifts.read_actual _)

/-- The functor on the right substitutes in *every* consecutive interval. -/
theorem natural_strings (h : Seamless (readDisk p)) (k : Seamless (readDisk (f.word p))) :
    Bar.seq (Term.change f.nerve p) (onStrings k) =
      Bar.seq (onStrings (p := p) h) (substitute f (readDisk p)) := by
  apply into_thin (by intro a b c d; cases c; cases d; rfl)
  intro a
  change line ((Slide.source (p := f.word p) k).obj ((Term.change f.nerve p).obj a)) =
    replace f (line ((Slide.source (p := p) h).obj a))
  refine Eq.trans ?_ (line_replace f ((Slide.source (p := p) h).obj a))
  refine congrArg line (ofDivision_injective (p := f.word p) ?_)
  exact (decoded (p := f.word p) k _).trans ((read_change f a).trans
    ((congrArg f.picture (decoded h a).symm).trans
      (Slide.column_eq (p := p) (f := f) _)))

end
end WeakUnits.Cells.Plane.Tiling
