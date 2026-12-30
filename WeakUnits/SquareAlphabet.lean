module
public import WeakUnits.BranchCounting

@[expose] public section

/-! # The four objects, twelve generating edges and nine boxes of the square example -/

namespace WeakUnits.Cells.Plane.SquareExample
open Native Band
noncomputable section

abbrev Point := Fin 4

/-- Use the same witness for the four vertices and all four-valued edge indices. -/
theorem four_positive : NeZero 4 := ⟨by decide⟩

attribute [local instance] four_positive
abbrev ends (i j : Point) := bd (A := objects Point) (a := .unit) i j

/-- Indices of a and b are shifted down by one. -/
inductive Edge : (objects Point).Ends → Type
  | a (i : Fin 4) : Edge (ends 0 1)
  | b (j : Bool) : Edge (ends 1 2)
  | c (k : Fin 4) : Edge (ends 2 3)
  | alpha : Edge (ends 0 2)
  | delta : Edge (ends 1 3)

abbrev paths := PathCode.paths Edge
abbrev Path (i j : Point) := paths.X (ends i j)

variable {i j k : Point}

def cat (p : Path i j) (q : Path j k) : Path i k :=
  paths.op (high (A := objects Point) (a := .unit) (by decide) i j k) p q

def a (s : Fin 4) : Path 0 1 := includeGen _ (Edge.a s)
def b (s : Bool) : Path 1 2 := includeGen _ (Edge.b s)
def c (s : Fin 4) : Path 2 3 := includeGen _ (Edge.c s)
def alpha : Path 0 2 := includeGen _ Edge.alpha
def delta : Path 1 3 := includeGen _ Edge.delta

abbrev frame (p q : Path i j) := bd (A := paths) (a := ends i j) p q

inductive Box : paths.Ends → Type
  | A : Box (frame alpha (cat (a 0) (b false)))
  | J : Box (frame (b false) (b true))
  | D : Box (frame (cat (b true) (c 3)) delta)
  | C (s : Fin 3) : Box (frame (a s.castSucc) (a s.succ))
  | B (s : Fin 3) : Box (frame (c s.castSucc) (c s.succ))

abbrev cells := free paths.next Box
abbrev Disk (p q : Path i j) := cells.X (frame p q)
abbrev Word := Tile Box

variable {p q r : Path i j} {u v : Path j k}

def piece (x : Disk p q) : Word := ⟨_,x⟩

def gen (g : Box (frame p q)) : Disk p q := includeGen _ g

def stack (x : Disk p q) (y : Disk q r) : Disk p r :=
  cells.op (high (A := paths) (by decide) p q r) x y

def tensor (x : Disk p q) (y : Disk u v) : Disk (cat p u) (cat q v) :=
  cells.op (low (A := paths)
    (high (A := objects Point) (a := .unit) (by decide) i j k) p q u v) x y

theorem across (x : Disk p q) (y : Disk u v) :
    H (piece x) (piece y) (piece (tensor x y)) :=
  .join (low (A := paths)
    (high (A := objects Point) (a := .unit) (by decide) i j k) p q u v) x y

theorem down (x : Disk p q) (y : Disk q r) :
    Vt (piece x) (piece y) (piece (stack x y)) :=
  .join (high (A := paths) (by decide) p q r) x y

end
end WeakUnits.Cells.Plane.SquareExample
