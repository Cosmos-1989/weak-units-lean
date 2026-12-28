module
public import WeakUnits.CellularTower
public import WeakUnits.FiniteTowerCategory

@[expose] public section

/-! # The relative category specified by cell tests alone -/

namespace WeakUnits.Cells.Native.CellModel
open Tower (Strict)
open Tower.Strict (Marked)
open Ordinary (Relative RelFun)
noncomputable section
variable {n : Nat}

abbrev Model (n : Nat) := {U : Globular n // J.Cellular U}

variable [J.UpToFour n]

theorem recursive (X : Model n) : X.val.Recursive := (J.cellular_iff X.val).mp X.property

structure Arrow (X Y : Model n) where
  code : Strict.Code (FaceMap.ident (initial n)) X.val Y.val
  preserves : (Strict.decode code).preservesCells

namespace Arrow
variable {X Y Z : Model n} {u : Strict (FaceMap.ident (initial n)) X.val Y.val}

def read (p : Arrow X Y) := Strict.decode p.code

theorem marked (p : Arrow X Y) : Marked p.read :=
  (Strict.marked_cells (recursive X) (recursive Y) p.read).mpr p.preserves

def pack (e : Marked u) : Arrow X Y :=
  ⟨u.encode,by
    rw [Strict.decode_encode]
    exact (Strict.marked_cells (recursive X) (recursive Y) u).mp e⟩

theorem read_pack (e : Marked u) : (pack (X := X) (Y := Y) e).read = u :=
  Strict.decode_encode u

omit [J.UpToFour n] in
theorem ext {p q : Arrow X Y} (h : p.read = q.read) : p = q := by
  have e := congrArg Strict.encode h
  unfold read at e
  rw [Strict.encode_decode,Strict.encode_decode] at e
  cases p; cases q
  congr

def id (X : Model n) : Arrow X X := pack (Marked.id X.val)
def seq (p : Arrow X Y) (q : Arrow Y Z) : Arrow X Z :=
  pack (u := p.read.seq q.read) (Marked.comp p.marked q.marked)

theorem read_id (X : Model n) : (id X).read = Strict.ident X.val :=
  read_pack (Marked.id X.val)

theorem read_seq (p : Arrow X Y) (q : Arrow Y Z) : (p.seq q).read = p.read.seq q.read :=
  read_pack (Marked.comp p.marked q.marked)

end Arrow

def source (n : Nat) [J.UpToFour n] : Relative.{1,0} where
  Obj := Model n
  Hom := Arrow
  one := Arrow.id
  mul := Arrow.seq
  left p := by apply Arrow.ext; rw [Arrow.read_seq,Arrow.read_id]; exact Strict.left p.read
  right p := by apply Arrow.ext; rw [Arrow.read_seq,Arrow.read_id]; exact Strict.right p.read
  assoc p q r := by
    apply Arrow.ext
    rw [Arrow.read_seq,Arrow.read_seq,Arrow.read_seq,Arrow.read_seq]
    exact Strict.assoc p.read q.read r.read
  weak p := p.read.cellDK

end
end WeakUnits.Cells.Native.CellModel
