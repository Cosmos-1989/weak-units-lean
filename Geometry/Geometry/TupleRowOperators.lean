module
public import Geometry.TupleIndexCategory

@[expose] public section

/-! # Functoriality in all outer operators and in maps of input diagrams -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Theta.Positive.Unital.Ordinal (atVertex)
variable {I : Theta.Cat}
namespace Index
variable {x y z : Index I} {U V : Full (delta I)} {l m n : ℕ}

abbrev transport (p : U ⟶ V) (m : ℕ) : row U m ⟶ row V m :=
  transform (laneMap (readMap p) m)

abbrev restrict (U : Full (delta I)) (a : Pasting.Arrow l m) : row U m ⟶ row U l :=
  transform (move (read U) a)

theorem restrict_id (U : Full (delta I)) (l : ℕ) :
    restrict U (Pasting.Arrow.ident l) = 𝟙 (row U l) :=
  congrArg transform (move_id (read U) l)

theorem restrict_comp (U : Full (delta I)) (a : Pasting.Arrow l m) (b : Pasting.Arrow m n) :
    restrict U b ≫ restrict U a = restrict U (a.comp b) :=
  congrArg transform (move_comp (read U) a b)

theorem commute (p : U ⟶ V) (a : Pasting.Arrow l m) :
    restrict U a ≫ transport p l = transport p m ≫ restrict V a :=
  congrArg transform (move_natural (readMap p) a)

def onRow (f : x ⟶ y) : row x.base x.len ⟶ row y.base y.len :=
  restrict x.base (opMap f) ≫ transport (underlying f) y.len

theorem onRow_comp (f : x ⟶ y) (g : y ⟶ z) : onRow (f ≫ g) = onRow f ≫ onRow g := by
  unfold onRow
  rw [Category.assoc,← Category.assoc (transport _ _) _ _,← commute,
    Category.assoc (restrict x.base (opMap g)),← Category.assoc (restrict x.base (opMap f)) (restrict x.base (opMap g)),
    restrict_comp]
  rfl

def rows (I : Theta.Cat) : Index I ⥤ Full I where
  obj x := row x.base x.len
  map := onRow
  map_id x := by
    change restrict x.base (Pasting.Arrow.ident _) ≫ 𝟙 _ = _
    rw [restrict_id,Category.comp_id]
  map_comp := onRow_comp

theorem onRow_node (f : x ⟶ y) (j : Fin (y.len+1)) :
    onRow f ≫ node y.base y.len j =
      node x.base x.len (atVertex (opMap f) j) ≫ transport (underlying f) 0 := by
  change (_ ≫ transport (underlying f) y.len) ≫ restrict _ (Pasting.Arrow.pick j) = _
  rw [Category.assoc,← commute,← Category.assoc,restrict_comp]
  rfl

end Index
end
end WeakUnits.Geometry.Sites.InnerTuples
