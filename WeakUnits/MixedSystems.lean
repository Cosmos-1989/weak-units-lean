module
public import WeakUnits.RecursiveUnitPath

@[expose] public section

variable {width : Nat}

/-! # Assembling positive nerves with different underlying signatures -/
namespace WeakUnits.Cells.Native.Labels
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
open Disks (globes)
open Realization (insert realize Pointwise)
open Rect.Prolong.Tables (ProductCompatible)
open Arrays (LayerTest)
noncomputable section
namespace Mixed
variable {I : Type} {d n : Nat} {h : d < width}

structure Piece {d : Nat} (h : d < width) (n : Nat) where
  B : Type
  S : Signature B d width
  A : Layer S
  K : System A.next (site n)
  a : B
  F : FamilyOf (n := n+1) (extend h K)
  k : ProductCompatible (down F)
  test : LayerTest F k

def plain (I : Type) (d width : Nat) : Signature I d width where
  P _ _ _ _ := False
  below h := False.elim h
  unique h := False.elim h
  triple h := False.elim h
  rect _ h := False.elim h

variable (r : I → Piece h n)

def objects : Layer (plain I d width) where
  X i := (r i).A.X (r i).a
  op h := False.elim h
  laws := ⟨fun h => False.elim h,fun _ h => False.elim h⟩

def wall (b : (objects r).Ends) : (r b.wall).A.Ends :=
  bd (A := (r b.wall).A) (a := (r b.wall).a) b.src b.tgt

abbrev carrier (t : (theta n).Obj) (b : (objects r).Ends) :=
  ((r b.wall).K.atShape t).X (wall r b)

theorem faces {i : Fin width} {a b c : (objects r).Ends}
    (p : (objects r).next.P i a b c) :
    b.wall = a.wall ∧ c.wall = a.wall ∧ HEq b.src a.tgt ∧ HEq c.src a.src ∧ HEq c.tgt b.tgt := by
  cases p with
  | low e => exact False.elim e
  | top => exact ⟨rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

def opAt (t : (theta n).Obj) (i : I) (x y z : (objects r).X i) :
    carrier r t (bd x y) → carrier r t (bd y z) → carrier r t (bd x z) :=
  ((r i).K.atShape t).op (high (A := (r i).A) (a := (r i).a) h x y z)

def operation (t : (theta n).Obj) {i : Fin width} {a b c : (objects r).Ends}
    (p : (objects r).next.P i a b c) : carrier r t a → carrier r t b → carrier r t c := by
  obtain ⟨l,m,u,v,w⟩ := faces r p
  rcases a with ⟨a,x,y⟩
  rcases b with ⟨b,z,s⟩
  rcases c with ⟨c,t',r'⟩
  dsimp only at l m u v w
  subst b c
  cases u
  cases v
  cases w
  exact opAt r t a _ _ _

theorem levelDir {i : Fin width} {a b c : (objects r).Ends}
    (p : (objects r).next.P i a b c) : i.val = d := by
  cases p with
  | low e => exact False.elim e
  | top hi => exact hi

def column (t : (theta n).Obj) : Layer (objects r).next where
  X := carrier r t
  op := operation r t
  laws := by
    constructor
    · intro i a b c e f g p q l s x y z
      obtain rfl : i = ⟨d,h⟩ := Fin.ext (levelDir r p)
      cases p with
      | low e => exact False.elim e
      | @top _ i u v w =>
        cases l with
        | low e => exact False.elim e
        | top _ _ _ u' =>
          cases q with
          | low e => exact False.elim e
          | top =>
            exact ((r i).K.atShape t).laws.1 (high (A := (r i).A) (a := (r i).a) h u v w) (high (A := (r i).A) (a := (r i).a) h u w u')
              (high (A := (r i).A) (a := (r i).a) h v w u') (high (A := (r i).A) (a := (r i).a) h u v u') x y z
    intro i j a b c e f g k l m ij p q s
    exact (Fin.ne_of_lt ij (Fin.ext ((levelDir r s).trans (levelDir r p).symm))).elim

def collect : System (objects r).next (site n) where
  atShape := column r
  pull g p :=
    { val := fun b v => ((r b.wall).K.pull g p).val (wall r b) v
      mult := by
        intro i a b c q x y
        cases q with
        | low e => exact False.elim e
        | @top hi l u v w =>
          obtain rfl : i = ⟨d,h⟩ := Fin.ext hi
          exact ((r l).K.pull g p).mult (high (A := (r l).A) (a := (r l).a) h u v w) x y }
  unit := fun {x a} v => (r a.wall).K.unit v
  comp := fun {x y z a} g f p q v => (r a.wall).K.comp g f p q v

end Mixed
end
end WeakUnits.Cells.Native.Labels
