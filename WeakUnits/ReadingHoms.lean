module
public import WeakUnits.RecoverCensus

@[expose] public section

/-! # Desuspending fixed-boundary classification down to objects in an iterated hom -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}

open Strings Collapse.Wreath
open Outer (ob)
open Outer.Action (hom)
variable {X : Pre (theta n)} {T : Pre (theta (n+1))} {a b : (ob (C := theta n) T).obj 0}
    {r : Disks.Pair n} {E : Prop}

/-- A family of parallel faces together with the assertion obtained
from classification at the indicated disk. -/
structure Reads (s : Prop) (X : Pre (theta n)) (r : Disks.Pair n)
    (e : Bool → (X.obj r.low).obj 0) (v : I → (X.obj r.high).obj 0) (E : Prop) : Prop where
  parallel : Parallel X (z := r.low) e
  over : ∀ i, (pair r.faces X).app (v i) = (e false,e true)
  conclude : onPair s r.faces X e v → E

theorem read_bottom (s : Prop) (v : I → ((hom T a b).obj (theta n).pt).obj 0) :
    Reads s T (Disks.start n) (fun i => if i then b else a) (fun i => (v i).val)
      (Lists (K := (hom T a b).obj (theta n).pt) s v) where
  parallel := .point _
  over i := Prod.ext ((v i).property.1.trans ((ob T).constant_zero _))
    ((v i).property.2.trans ((ob T).constant_zero _))
  conclude c := Lists.pull (HEquiv.of_iso (bottom T a b))
    (fun _ => Subtype.ext rfl) c.lists

theorem Reads.up {e : Bool → ((hom T a b).obj r.low).obj 0}
    {v : I → ((hom T a b).obj r.high).obj 0} (d : Reads s (hom T a b) r e v E) :
    Reads s T (Disks.step r) (fun i => (e i).val) (fun i => (v i).val) E where
  parallel := d.parallel.suspend
  over i := Prod.ext (congrArg Subtype.val (congrArg Prod.fst (d.over i)))
    (congrArg Subtype.val (congrArg Prod.snd (d.over i)))
  conclude c := d.conclude (c.send (HEquiv.of_iso (suspended r e).symm) (fun _ => rfl))

open Fold (small large sides)

theorem Reads.pure {e : Bool → (X.obj r.low).obj 0} {v : I → (X.obj r.high).obj 0}
    (d : Reads s X r e v E) {Z : Pre (siteCat n)} (u : Presents X Z) (k : InjectiveFibrant X)
    (c : onPair s (sides r) Z (fun i => (u.compare.val (small r)).app (e i))
      (fun j => (u.compare.val (large r)).app (v j))) : E :=
  d.conclude (reflect_pure r u k d.parallel d.over c)

end Classified

end
end WeakUnits.Theta.Indexed
