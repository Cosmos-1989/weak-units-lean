module
public import WeakUnits.WalkingModel
public import WeakUnits.ComposingCellMaps

@[expose] public section

/-! # The fibres of evaluation are exactly the strict selectors in cells -/

namespace WeakUnits.Cells.Native.J
open Tower (Strict)
open Tower.Coord
noncomputable section
variable {m n : Nat}

variable {H K : Globular.Model m}

def atPoint (t : Globular.Arrow (walking m) H) : Obj H :=
  (head t.read).val () (sole m).choose

theorem unique_value (t : Globular.Arrow (walking m) H) (u : Obj (walking m)) :
    (head t.read).val () u = atPoint t :=
  congrArg ((head t.read).val ()) ((sole m).choose_spec u).symm

theorem natural_value (t : Globular.Arrow (walking m) H) (p : Globular.Arrow H K) :
    atPoint (t.seq p) = (head p.read).val () (atPoint t) := by
  unfold atPoint
  rw [Globular.Arrow.read_seq]
  erw [Strict.head_seq]
  rfl

abbrev Total (H : Globular.Model m) := Σ x : Obj H, Choice (fits m) H.val x

def split (t : Globular.Arrow (walking m) H) : Total H :=
  ⟨atPoint t,t.read,
    (Strict.marked_cells (walking m).property H.property t.read).mp t.marked,unique_value t⟩

def merge (s : Total H) : Globular.Arrow (walking m) H :=
  Globular.Arrow.pack (u := s.2.map)
    ((Strict.marked_cells (walking m).property H.property _).mpr s.2.preserves)

theorem read_merge (s : Total H) : (merge s).read = s.2.map :=
  Globular.Arrow.read_pack _

theorem merge_split (t : Globular.Arrow (walking m) H) :
    merge (split t) = t := Globular.Arrow.ext (read_merge (split t))

theorem total_ext {s t : Total H} (h : s.2.map = t.2.map) : s = t := by
  obtain ⟨x,f,k,u⟩ := s
  obtain ⟨y,g,l,v⟩ := t
  change f = g at h
  subst g
  have e := (u (sole m).choose).symm.trans (v (sole m).choose)
  subst y
  rfl

theorem split_merge (s : Total H) : split (merge s) = s :=
  total_ext (read_merge s)

theorem all_arrows (H : Globular.Model m) :
    Function.Injective (@split m H) ∧ Function.Surjective (@split m H) :=
  ⟨fun s t h => (merge_split s).symm.trans ((congrArg merge h).trans (merge_split t)),
    fun s => ⟨merge s,split_merge s⟩⟩

end
end WeakUnits.Cells.Native.J
