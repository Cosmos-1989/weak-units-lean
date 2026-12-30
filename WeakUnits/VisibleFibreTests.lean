module
public import WeakUnits.GlobularRecognition
public import WeakUnits.ThetaTopTests
public import WeakUnits.PresheafIntervals

@[expose] public section

/-! # Single-column tests and identity components for strict positive labellings in every finite dimension -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
variable {V : Tower w A.next n} {X : B → Pre (theta (n+1))}

def first (q : Family (.step h A V) X) (a : B) (x : A.X a) :=
  ((q a).val (theta (n+1)).pt).app (m := 0) (String.point V.system x)

def rooms (q : Family (.step h A V) X) (b : A.Ends) :=
  Theta.Direct.hom (C := theta n) (X b.wall) (first q _ b.src) (first q _ b.tgt)

def Inside (q : Family (.step h A V) X) (r : Family V (rooms q)) :=
  ∀ (b : A.Ends) (x : (theta n).Obj) (m : Nat) (t : (V.system.atShape x).X b),
    (((r b).val x).app (m := m) t).val =
      ((q b.wall).val (susp x)).app (m := m) (String.bead (N := V.system) t)

/-- At positive height test objects and descend into every prescribed hom.
At height zero require bijectivity, including when the original tower is a set. -/
def Tests : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    (U : Tower w S n) → {Y : B → Pre (theta n)} → Family U Y → Prop
  | _,_,_,_,.last A,Y,q =>
    ∀ a, let l := fun t : A.X a => ((q a).val ()).app (m := 0) t
         (∀ y, ∃ x, ConnectedBy ((Y a).obj ()) (l x) y) ∧
         (∀ x y, ConnectedBy ((Y a).obj ()) (l x) (l y) → x = y)
  | _,_,n+1,_,.step _ _ V,Y,q =>
    (∀ a y, ∃ x, ConnectedBy ((Y a).obj (theta (n+1)).pt) (first q a x) y) ∧
    ∃ r : Family V (rooms q), Inside q r ∧ Tests V r

def relation (q : Family U Y) : Parallel (U.system.atShape (theta n).pt) :=
  fun a x y => ConnectedBy ((Y a).obj (theta n).pt)
    (((q a).val _).app (m := 0) x) (((q a).val _).app (m := 0) y)

def Identity (q : Family (.step h A V) X) (r : Family V (rooms q))
    {a} (x : A.X a) (v : (V.system.atShape (theta n).pt).X (bd x x)) :=
  ∃ u : ((rooms q (bd x x)).obj (theta n).pt).obj 0,
    u.val = ((X a).act ((theta (n+1)).last (susp (theta n).pt))).app (first q a x) ∧
    ConnectedBy _ (((r (bd x x)).val (theta n).pt).app (m := 0) v) u

def Units : {B : Type} → {d n : Nat} → {S : Signature B d w} →
    (U : Tower w S n) → {Y : B → Pre (theta n)} → Family U Y → Prop
  | _,_,_,_,.last _,_,_ => True
  | _,d,n+1,_,.step h A V,_,q =>
    ∃ r : Family V (rooms q), Inside q r ∧ Units V r ∧
      let L := V.system.atShape (theta n).pt
      HasUnits L ⟨d,h⟩ rfl (relation r) ∧ CompatibleUnits L ⟨d,h⟩ rfl (relation r) ∧
      ∀ a (x : A.X a) (v : L.X (bd x x)), Acts L ⟨d,h⟩ rfl (relation r) v ↔ Identity q r x v

theorem inside_iff (q : Family (.step h A V) X) (r : Family V (rooms q)) :
    Inside q r ↔ r = Labels.Joint.individual q :=
  ⟨fun e => funext fun b => Mor.ext fun x m t => Subtype.ext (e b x m t),
    fun e => by subst r; exact fun _ _ _ _ => rfl⟩

end
end WeakUnits.Cells.Native.Recognition.Visible
