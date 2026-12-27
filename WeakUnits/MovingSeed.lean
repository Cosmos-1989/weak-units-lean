module
public import WeakUnits.MovingLabels
public import WeakUnits.NativeBead

@[expose] public section

/-! # Generating a map of larger shapes from one homomorphism of layers -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open PureSite Thicken
variable {J L : Cat} {W : Wide J} {Z : Wide L} {F G : Theta.Fun J L} {f : FaceMap S T}
    {A' : Layer T} {X Y : Shape J} {x y : J.Obj}

namespace Moving
variable {K : System T Z}

def seed (E : Theta.Fun (theta 0) L)
    (v : Step f A (K.atShape (E.obj (theta 0).pt))) :
    Moving E f (constant A (site 0)) K where
  atShape _ := v
  natural := by
    intro x y a g _ t z
    cases x
    cases y
    cases g
    have eq := E.ident (theta 0).pt
    exact (show v.val a z = (K.pull _ t).val _ (v.val a z) from by
      revert t
      erw [eq]
      exact fun _ => (K.unit _).symm)

def pin (h : d < 4) (K : System A.next (site 0)) :
    Moving (Reduction.top 0).i (FaceMap.ident S) (constant A (site 0)) (grow h K) :=
  seed _ ⟨fun _ => String.point K,fun _ _ _ => String.ext (fun _ _ => rfl) fun j => Fin.elim0 j⟩

open Native.String
variable {N : System A.next W} {M : System A'.next Z}
    {p : Step f A A'} (q : Moving F p.next N M)

theorem bead_eq {b : A.Ends} (v : (N.atShape x).X b) :
    q.row (bead (N := N) (x := x) v) =
      bead (N := M) (x := F.obj x) ((q.atShape x).val b v) := by
  refine String.ext ?_ ?_
  · intro k hk
    cases k <;> rfl
  · intro j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

end Moving

end Native
end
end WeakUnits.Cells
