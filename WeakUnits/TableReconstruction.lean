module
public import WeakUnits.TableReadings

@[expose] public section

/-! # Assembling columns of unequal heights at literal common endpoints -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

theorem rebuild (t : Table x) :
    ∃ (s : Label G (shape t.layout)) (v : product s = x),
      record ((proper_iff (shape t.layout)).mp t.proper) s v = t := by
  let X := shape t.layout
  let b (i : Fin X.outer.len) := lift_rows (X.slot i) (t.rows i)
  let A : Band.Family (vertical G) X.outer := fun i => (b i).choose
  have d (i : Fin X.outer.len) : result (X.slot i) (A i) = t.columns.single i :=
    (congrArg (fun a => Blocks.all a (X.slot i).positive) (b i).choose_spec).trans
      (t.column i).symm
  obtain ⟨s,e⟩ := Band.build X.positive A (by
    intro i p
    obtain ⟨u,f⟩ := t.columns.adjacent i p
    erw [← d ⟨i,Nat.lt_of_succ_lt p⟩,← d ⟨i+1,p⟩] at f
    exact f.horizontal.1.line.2.1)
  have r : (fun i => verticalBlocks (X.slot i) (row s i)) = t.rows := by
    funext i
    rw [e i]
    exact (b i).choose_spec
  have c : horizontalBlocks X s = t.columns := by
    apply Blocks.ext
    intro i
    exact (horizontal_at s i).trans ((congrArg (result (X.slot i)) (e i)).trans (d i))
  have v : product s = x := (congrArg (fun a => Blocks.all a X.positive) c).trans t.whole
  refine ⟨s,v,?_⟩
  have same {p q : Table x} (h : p.layout = q.layout)
      (u : HEq p.columns q.columns) (w : HEq p.rows q.rows) : p = q := by
    cases p; cases q
    cases h; cases u; cases w; rfl
  exact same rfl (heq_of_eq c) (heq_of_eq r)

variable {p : Alphabet.Word (FreeSource.two G)}

def read (a : Picture p) : Table (readDisk p) := record a.large a.label a.value

theorem read_injective : Function.Injective (read (p := p)) := by
  rintro ⟨X,k,s,v⟩ ⟨Y,l,t,w⟩ e
  have f : sizeOfShape X = sizeOfShape Y := congrArg Table.layout e
  obtain rfl : X = Y := (shape_record X).symm.trans ((congrArg shape f).trans (shape_record Y))
  have r : (fun i => verticalBlocks (X.slot i) (row s i)) =
      (fun i => verticalBlocks (X.slot i) (row t i)) := by
    exact eq_of_heq (Table.mk.inj e).2.2
  have b : s = t := Band.ext (N := vertical G) X.positive (fun i => read_rows (congrFun r i))
  subst t
  rfl

theorem read_onto (t : Table (readDisk p)) : ∃ a : Picture p, read a = t := by
  obtain ⟨s,v,e⟩ := rebuild t
  exact ⟨⟨_,(proper_iff (shape t.layout)).mp t.proper,s,v⟩,e⟩

end
end WeakUnits.Cells.Plane.Tiling
