module
public import WeakUnits.ExactCellEquivalence
public import WeakUnits.CellularTower

@[expose] public section

/-! # Unit tests and parallel classes using only strict cell data -/
namespace WeakUnits.Cells.Native.J
open Tower (Strict)
open Tower.Coord
noncomputable section
variable {width : Nat} {B C : Type} {d n : Nat} {S : Signature B d width} {T : Signature C d width}
    {f : FaceMap S T} {X : Tower width S n} {Y : Tower width T n}

/-- The recursive DK test enforces preservation of units and
is equivalent to a bijection on classes in every parallel family. -/
theorem intrinsic_dk [UpToFour width] (r : Cellular X) (s : Cellular Y) (p : Strict f X Y) :
    (p.cellDK → p.preservesCells) ∧ (p.cellDK ↔ p.exactCells) := by
  have R := (cellular_iff _).mp r
  have L := (cellular_iff _).mp s
  refine ⟨fun v => (Strict.marked_cells R L p).mp ?_,Strict.exact_of_dk R L,Strict.dk_of_exact⟩
  exact Strict.marked_of_dk R L ((Strict.dk_cells L p).mpr v)

/-- Inner DK equivalence suffices for both directions at a pair
of corresponding cells, independently of the two selectors. -/
theorem transfer_selector [UpToFour width] {A : Layer S} {A' : Layer T}
    {U : Tower width A.next n} {V : Tower width A'.next n} {h : d < width}
    (r : Cellular (Tower.step h A U)) (s : Cellular (Tower.step h A' V))
    {F : Step f A A'} (p : Strict F.next U V) (v : p.cellDK)
    {a : B} {x : A.X a} {e : d+1+n ≤ width} (u : Cells.Hom U.layer x x)
    (b : Choice e U u) (c : Choice e V ((head p).val (bd x x) u)) :
    passes h b ↔ passes (x := F.val a x) h c := by
  have R := (cellular_iff _).mp r
  have L := (cellular_iff _).mp s
  let D := Tower.Tensor.exists_binary R a
  let E := Tower.Tensor.exists_binary L (f.map a)
  obtain ⟨m,w⟩ := (Strict.cells_iff_realized R.tail L.tail).mp v
  have t := Tower.Tensor.Coherent.transport_unit D m E R L x (w _) u
  exact (test_choice (R.admits.closed a) R.tail b).symm.trans
    (((Tower.Tensor.unit_test R.tail (R.admits.closed a) D u).symm.trans t).trans
      ((Tower.Tensor.unit_test L.tail (L.admits.closed _) E _).trans
        (test_choice (L.admits.closed _) L.tail c)))

end
end WeakUnits.Cells.Native.J
