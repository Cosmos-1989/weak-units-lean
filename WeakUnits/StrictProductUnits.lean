module
public import WeakUnits.ComposingCellMaps
public import WeakUnits.ProductProjections
public import WeakUnits.MultiplicationUnits

@[expose] public section

variable {width : Nat}

/-! # Products with a walking point carry the required units and both strict actions preserve them -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n : Nat}
    {S : Signature B d width} {T : Signature C d width} {R : Signature D d width}

open J (Filled Cellular)
variable {U : Tower width S n} {V : Tower width T n} {p : FaceMap R S} {q : FaceMap R T}

variable {f : FaceMap T S} {k : FaceMap R S} {i : Fin width} {u : Strict f V U}

theorem left_preserves {o : Operation i (q.seq f) p k} (c : o.closed U) (v : Filled V)
    (e : u.preservesCells) : (left u o).preservesCells :=
  Operation.preserves c (Strict.preserves_seq (v.preserves _) e)
    (snd_cover U v p q).preserves

theorem left_product [J.UpToFour width] (p : FaceMap R S) (q : FaceMap R T) (r : Cellular U) (s : Filled V) :
    Cellular (product q p V U).obj :=
  (J.cellular_iff _).mpr ((snd_cover U s p q).recursive ((J.cellular_iff _).mp r))

theorem right_preserves {o : Operation i p (q.seq f) k} (c : o.closed U) (v : Filled V)
    (e : u.preservesCells) : (right u o).preservesCells :=
  Operation.preserves c (fst_cover U v p q).preserves
    (Strict.preserves_seq (v.preserves _) e)

theorem right_product [J.UpToFour width] (p : FaceMap R S) (q : FaceMap R T) (r : Cellular U) (s : Filled V) :
    Cellular (product p q U V).obj :=
  (J.cellular_iff _).mpr ((fst_cover U s p q).recursive ((J.cellular_iff _).mp r))

end
end WeakUnits.Cells.Native.Tower.Tensor
