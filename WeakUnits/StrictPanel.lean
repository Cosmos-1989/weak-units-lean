module
public import WeakUnits.FullColumnNerve

@[expose] public section

/-! # Reading a string as vertices and strict maps on the successive hom objects -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
variable (P : Tests V n) {A B C : Enriched V}

variable {R : Shape (theta n)}

/-- Slots are smaller theta shapes. Each column is an actual morphism
in the preceding category, with its endpoints determined by the vertices. -/
structure Path (P : Tests V n) (A : Enriched V) (R : Shape (theta n)) where
  vertex : ∀ i, i ≤ R.len → A.Obj
  edge : ∀ i, V.Hom (P.shape (R.slot i))
    (A.hom (vertex i.val (Nat.le_of_lt i.isLt)) (vertex (i.val+1) i.isLt))

def panel (p : P.Path A R) : (P.columns A).Panel R where
  obj := p.vertex
  col i := P.col A (p.edge i)
  src _ := rfl
  dst _ := rfl

def path (s : (P.columns A).Panel R) : P.Path A R where
  vertex := s.obj
  edge i := (s.col i).get (s.src i) (s.dst i)

theorem panel_path (s : (P.columns A).Panel R) : P.panel (P.path s) = s :=
  Interval.Enriched.Panel.ext (fun _ _ => rfl) fun i => Arrow.pack _ (s.src i) (s.dst i)

theorem path_panel (s : P.Path A R) : P.path (P.panel s) = s := rfl

def applyPath (F : Functor A B) (p : P.Path A R) : P.Path B R where
  vertex i h := F.obj (p.vertex i h)
  edge i := F.map (p.edge i)

theorem panel_apply (F : Functor A B) (p : P.Path A R) :
    P.panel (P.applyPath F p) = (P.send F).nerve.app (P.panel p) := rfl

theorem path_apply (F : Functor A B) (p : (P.columns A).Panel R) :
    P.path ((P.send F).panel p) = P.applyPath F (P.path p) := by
  have e := P.panel_apply F (P.path p)
  change P.panel _ = (P.send F).panel _ at e
  rw [panel_path] at e
  rw [← e, path_panel]

end Tests
end
end WeakUnits.StrictTower
