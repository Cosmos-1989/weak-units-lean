module
public import WeakUnits.RowModelFaces

@[expose] public section

/-! # Rectangular strings are exactly the tagged products, naturally in both indices -/
namespace WeakUnits.Cells.Native.ModelFor.Rows
open Theta Theta.Site Theta.Positive
open Rect (block uniform)
open Rect.Prolong.Tables (entry flags MarkedTable Names Face sub)
open Row (ord horizontal)
open Labels.Arrays (pairAt names pack Content table factor reduce_inner admissible)
open Disks (globes)
noncomputable section
variable {B : Type} {n d w l m : Nat} {S : Signature B d w} {L : Layer S}
    {V : Tower w L.next n} {j : d < w} (r : (Tower.step j L V).Recursive)
    (b : d+1+n ≤ w) (a : B) {s t : (theta n).Obj}
abbrev lower (r : (Tower.step j L V).Recursive) (b : d+1+n ≤ w) (z : L.Ends) :
    ModelFor (V.marks z) := fibre r.tail b z

abbrev level (r : (Tower.step j L V).Recursive) (b : d+1+n ≤ w) (a : B) (m : Nat) :=
  row (pairAt L a) (lower r b) m

abbrev faces (r : (Tower.step j L V).Recursive) (a : B) :
    MarkedTable V.marks (pairAt L a) := table j (r.admits.closed a)

abbrev strings (V : Tower w L.next n) (a : B) (m : Nat) (t : (theta n).Obj) :=
  String V.system a (block m t)

abbrev dataAt (V : Tower w L.next n) (a : B) (m : Nat) (t : (theta n).Obj) :=
  Σ z : Names (L.X a) m, Content V.system z t

def coordinates (u : strings V a m t) : dataAt V a m t := ⟨names u,u.cell⟩
def stringOf (u : dataAt V a m t) : strings V a m t := pack u.1 u.2

theorem coordinates_string (u : dataAt V a m t) : coordinates a (stringOf a u) = u := rfl

theorem string_coordinates (u : strings V a m t) : stringOf a (coordinates a u) = u := rfl

theorem operator (u : Face l m) (g : (theta n).hom s t) (p : (site n).has g)
    (x : strings V a m t) :
    ((Assembly.sum (fun z : Names (L.X a) l => Labels.Arrays.RowAt V.system z)).act g p).app
      (m := 0) (((restrict (faces r a) u).map.val t).app (coordinates a x)) =
    coordinates a (x.along j (uniform u.val g) (admissible u p)) :=
  congrArg (Sigma.mk (sub (names x) u)) (factor j u (names x) g p (N := V.system) x.cell)

end
end WeakUnits.Cells.Native.ModelFor.Rows
