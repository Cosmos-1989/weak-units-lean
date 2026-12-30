module
public import WeakUnits.StringDivisionIso
public import WeakUnits.HorizontalLemma

@[expose] public section

/-! # The nerve of actual presentations of a connected word is the interval-string nerve -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Presentation presentations)
open Picture
variable {p : Alphabet.Word (two G)}
def onStrings (h : Seamless (readDisk p)) :=
  Bar.seq (Slide.source (p := p) h) (readStrings _)

def onPresentations (p : Alphabet.Word (two G)) :=
  Bar.seq (readDivisions _) (Slide.target p)

theorem strings_left (h : Seamless (readDisk p)) :
    Bar.seq (onStrings (p := p) h) (onPresentations p) = Bar.ident (presentations p) := by
  have v : Bar.seq (readStrings (readDisk p)) (readDivisions _) = Bar.ident _ :=
    into_thin (by intro a b c d; cases c; cases d; rfl) (fun a => as_line a)
  change Bar.seq (Bar.seq (Slide.source (p := p) h) (Bar.seq (readStrings _) (readDivisions _)))
    (Slide.target p) = _
  rw [v]
  change Bar.seq (Bar.seq (ofActual p) (Bar.seq (compress h) (expand p))) (toActual p) = _
  rw [compress_expand]
  exact read_actual_inv p

theorem strings_right (h : Seamless (readDisk p)) :
    Bar.seq (onPresentations p) (onStrings (p := p) h) = Bar.ident _ := by
  have v : Bar.seq (Slide.target p) (Slide.source (p := p) h) = Bar.ident _ := by
    change Bar.seq (Bar.seq (expand p) (Bar.seq (toActual p) (ofActual p))) (compress h) = _
    rw [actual_read_inv h]
    exact expand_compress h
  change Bar.seq (Bar.seq (readDivisions _) (Bar.seq (Slide.target p) (Slide.source h))) (readStrings _) = _
  rw [v]
  exact into_thin (by intro a b c d; cases c; cases d; rfl) (fun a => roundtrip a)

def presentationIso (h : Seamless (readDisk p)) :
    Pasting.SimpIso (Bar.nerve (presentations p)) (Bar.nerve (stringCategory (readDisk p))) :=
  Pasting.Integral.isoOfInverse _ _ (strings_left h) (strings_right h)

end
end WeakUnits.Cells.Plane.Tiling
