module
public import WeakUnits.EnrichmentRecognition
public import WeakUnits.FibreCompositionSpan

@[expose] public section

/-! # The strictly associative enrichment of any recursive boundary -/
namespace WeakUnits.Cells.Native.Enrichment.Extraction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (Test test_iff)
open Labels.Arrays (table liftEntry)
open Shift (includeAt restrictAt view compare comparison)
open Shift.Homs (H multiply compose)
noncomputable section
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {V : Tower w A.next n} {h : d < w}
    (r : (Tower.step h A V).Recursive) (b : d+1+n ≤ w) {a : B} {x y z : A.X a}
    {t : (theta n).Obj}
def structureAt (a : B) : Operation (fun x y : A.X a => H r b x y) where
  mul := multiply r b
  assoc := Shift.Homs.associate r b

abbrev array (a : B) := table h (r.admits.closed a)

def encode (p : At (H r b x y) t) : (V.system.atShape t).X (bd x y) :=
  ((includeAt r.tail b (bd x y)).map.val t).app (m := 0) p

def decode (p : (V.system.atShape t).X (bd x y)) : At (H r b x y) t :=
  ((restrictAt r.tail b (bd x y)).map.val t).app (m := 0) p

theorem decode_encode (p : At (H r b x y) t) :
    decode r b (encode r b p) = p :=
  (Shift.fibreIso V b (bd x y)).left t .unit p

theorem encode_decode (p : (V.system.atShape t).X (bd x y)) :
    encode r b (decode r b p) = p :=
  (Shift.fibreIso V b (bd x y)).right t .unit p

theorem encode_app {M : Model n} (p : Arrow M (H r b x y)) (u : At M t) :
    encode r b (app p u) = ((view p).map.val t).app (m := 0) u := rfl

end
end WeakUnits.Cells.Native.Enrichment.Extraction
