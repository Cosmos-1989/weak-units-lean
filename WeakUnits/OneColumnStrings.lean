module
public import WeakUnits.ColumnDichotomy

@[expose] public section

/-! # Vertical strings with their exact interval labels -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}

structure StringOf (x : Tile G) where
  len : Nat
  long : 1 < len
  rows : Blocks Vt len
  total : rows.all (Nat.lt_trans Nat.zero_lt_one long) = x

def ColumnRefines (a b : StringOf x) : Prop :=
  ∃ f : Select a.len b.len, ∀ i : Fin a.len,
    a.rows.single i = b.rows.get (f.strict.step i) (f.map.bound _ i.isLt)

def asTable (a : StringOf x) : Table x where
  layout := ⟨1,Nat.zero_lt_one,fun _ => a.len,fun _ => Nat.lt_trans Nat.zero_lt_one a.long⟩
  proper := Or.inr ⟨0,a.long⟩
  columns := ⟨fun _ _ => x, fun h k l =>
    False.elim ((Nat.not_lt_of_ge l) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
      (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) k))⟩
  rows _ := a.rows
  whole := rfl
  column _ := a.total.symm

def line (a : Division x) : StringOf x :=
  ⟨a.shape.outer.len,a.size,verticalBlocks a.shape a.labels,a.value⟩

theorem line_onto (a : StringOf x) : ∃ b : Division x, line b = a := by
  rcases a with ⟨k,h,s,v⟩
  let P := (Profile.disk 0).copies k (by omega)
  obtain ⟨r,w⟩ := lift_rows P s
  have e : result P r = x := (congrArg (fun b => Blocks.all b P.positive) w).trans v
  refine ⟨⟨P,h,r,e⟩,?_⟩
  subst s
  rfl

theorem line_injective : Function.Injective (line (x := x)) := by
  rintro ⟨P,h,s,v⟩ ⟨Q,k,t,w⟩ f
  obtain rfl : P = Q := Division.same_shape (congrArg StringOf.len f)
  have g : verticalBlocks P s = verticalBlocks P t := eq_of_heq (StringOf.mk.inj f).2
  obtain rfl := read_rows g
  rfl

theorem line_refines (a b : Division x) :
    ColumnRefines (line a) (line b) ↔ Division.le a b := by
  constructor
  · rintro ⟨f,e⟩
    exact Band.Refines.from_blocks f.map f.strict f.ends
      (fun i => (vertical_at a.labels i).symm.trans (e i))
  rintro ⟨f⟩
  exact ⟨⟨f.arrow,f.positive,f.active⟩,fun i => f.blocks (Nat.lt_succ_self _) i.isLt⟩

end
end WeakUnits.Cells.Plane.Tiling
