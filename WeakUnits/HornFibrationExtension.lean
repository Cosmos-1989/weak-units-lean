module
public import WeakUnits.ExtendAlongHomotopy

@[expose] public section

/-! # Extension of an arbitrary horn fibration over the missing simplex -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}

open PathObject Motion
variable {i : Nat}

def apex (l : 0 < n) (k : i ≤ n) : Map (simplex n) (horn n i).toSimp :=
  ⟨fun t => ⟨_,land t k l⟩,fun _ _ => rfl⟩

def contract (k : i ≤ n) : Map (horn n i).toSimp (path (horn n i).toSimp) where
  app x :=
    { app := fun z => ⟨_,(stays z.1 ((horn _ _).stable z.2 x.property) k).1⟩
      natural := fun _ _ => rfl }
  natural _ _ := rfl

def expand (k : i ≤ n) : Map (horn n i).toSimp (path (horn n i).toSimp) where
  app x :=
    { app := fun z => ⟨_,(stays z.1 ((horn _ _).stable z.2 x.property) k).2⟩
      natural := fun _ _ => rfl }
  natural _ _ := rfl

theorem along_horn (v : Room V) (l : 0 < n) (k : i ≤ n) {p : Map X (horn n i).toSimp}
    (a : Fills p) (b : Sized V p) :
    Extends V (horn n i).incl (identity _) p := by
  have e := extends_along a b (horn n i).incl (apex l k)
  have r := move v a b (contract k) 0 1 e
  exact move v a b (expand k) 1 0 r

theorem all_labels (v : Room V) : Extension (labels V) :=
  fun _ _ l k F a => strict_extension (along_horn v l k a (sized_family v F))

theorem kan_classifier (X : Simp) : KanObject (codes (labels (Supply X))) :=
  classifier_kan (all_labels (room X))

end
end WeakUnits.Pasting.Horn.Classifier
