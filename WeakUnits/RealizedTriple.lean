module
public import WeakUnits.CommonSourceAssociativity

@[expose] public section

/-! # The third Segal map on the actual ordered triple of hom objects -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Realization (realize send)
open Labels.Arrays (pairAt table Closed strict_value)
open Disks (globes)
open RealizedProduct (Same)
variable (r : U.Recursive) {P : Space (site n)} {M : Marking (globes n) P}

open Rect.Prolong.Tables (Names flags matched_equiv position)

def names (i j k l : A.X a) : Names (A.X a) 3 :=
  fun z => if z.val = 0 then i else if z.val = 1 then j else if z.val = 2 then k else l

def three (E : Fin 3 → Pasting.Simp) :
    Pasting.SimpIso (Pasting.Families.pi E) (Theta.times (Theta.times (E 0) (E 1)) (E 2)) where
  to := ⟨fun x => ((x 0,x 1),x 2),fun _ _ => rfl⟩
  inv := ⟨fun x i => by
    match i with
    | ⟨0,_⟩ => exact x.1.1
    | ⟨1,_⟩ => exact x.1.2
    | ⟨2,_⟩ => exact x.2,
    fun _ _ => funext fun i => by
      match i with
      | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl⟩
  left _ := funext fun i => by
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  right _ := rfl

variable (U) (i j k l : A.X a)

abbrev threeMarks := flags U.marks (pairAt A a) (names i j k l)

def leg (s : Fin 3) := position U.marks (pairAt A a) (names i j k l) s

abbrev triple := ((H U i j).prod (H U j k)).prod (H U k l)

def assemble : Transform (realize (threeMarks U i j k l)) (triple U i j k l) :=
  ((send (leg U i j k l 0)).pair (send (leg U i j k l 1))).pair (send (leg U i j k l 2))

theorem triple_equivalence (r : U.Recursive) (t : (theta n).Obj) :
    HEquiv ((assemble U i j k l).val t) :=
  (matched_equiv U.marks (pairAt A a) r.products (names i j k l) t).comp
    (.of_iso (three (fun s => (realize (U.marks
      (Rect.Prolong.Tables.entry (pairAt A a) (names i j k l) s))).obj t)))

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
