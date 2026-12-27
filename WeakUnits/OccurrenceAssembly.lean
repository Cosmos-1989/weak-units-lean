module
public import WeakUnits.UnmarkedUnits

@[expose] public section

/-! # Changes of presentation in iterated substitution -/

namespace WeakUnits.Rewriting.Marked
open Axis Colour

variable {P : Rules} {Z : Three P}

/-- A composite whose event set is displayed, without choosing a preferred numbering. -/
structure Assembly (Z : Three P) where
  arrow : Cell3 Z
  Event : Type
  record : Script Z Event
  realizes : Realizes record arrow

namespace Assembly
variable {x y z t : Assembly Z} {d : Axis}

def empty (Z : Three P) (a : Cell P) : Assembly Z := ⟨Cell3.id a,Empty,[],idle _ _⟩

def Fits (d : Axis) (x y : Assembly Z) := d.Fits x.arrow.src y.arrow.src

noncomputable def join (d : Axis) (x y : Assembly Z) (e : Fits d x y) : Assembly Z :=
  ⟨d.lower x.arrow y.arrow,x.Event ⊕ y.Event,
    d.packed y.arrow.src x.arrow.dst x.record y.record,x.realizes.product y.realizes e⟩

noncomputable def beside (x y : Assembly Z) := join horizontal x y (hfit _ _)

/-- A derivation may replace a history inside any slot, rebracket, interchange,
or insert and remove identities. Each rule gives its map on leaf positions. -/
inductive Change : (x y : Assembly Z) → (x.Event → y.Event) → Prop
  | rename {x y : Assembly Z} (e : x.arrow.src = y.arrow.src) {f : x.Event → y.Event}
      (u : repaint f x.record = y.record ∨ Move (repaint f x.record) y.record) : Change x y f
  | assoc (x y z : Assembly Z) (d : Axis) (e : Fits d x y) (g : Fits d y z) :
      Change (join d (join d x y e) z (Axis.Fits.left_triple e g))
        (join d x (join d y z g) (Axis.Fits.right_triple e g)) regroup
  | middle (x y z t : Assembly Z) (e : Fits vertical x y) (g : Fits vertical z t) :
      Change (beside (join vertical x y e) (join vertical z t g))
        (join vertical (beside x z) (beside y t) (Axis.Fits.stacked e g)) transpose
  | left (d : Axis) (x : Assembly Z) :
      Change (join d (empty Z (d.leftUnit x.arrow.src)) x (d.left_fit _)) x dropLeft
  | right (d : Axis) (x : Assembly Z) :
      Change (join d x (empty Z (d.rightUnit x.arrow.src)) (d.right_fit _)) x dropRight
  | merge (d : Axis) (a b : Cell P) (e : d.Fits a b) :
      Change (join d (empty Z a) (empty Z b) e) (empty Z (d.prod a b)) dropLeft
  | under {x y z t : Assembly Z} (d : Axis) (e : Fits d x y) (g : Fits d z t)
      {f : x.Event → z.Event} {v : y.Event → t.Event}
      (m : Change x z f) (n : Change y t v) :
      Change (join d x y e) (join d z t g) (Sum.map f v)
  | thenDo {x y z : Assembly Z} {f : x.Event → y.Event} {g : y.Event → z.Event}
      (m : Change x y f) (n : Change y z g) : Change x z (g ∘ f)
  | undo {x y : Assembly Z} {f : x.Event → y.Event} {g : y.Event → x.Event}
      (m : Change x y f) (n : ∀ i, g (f i) = i) : Change y x g

end Assembly

end WeakUnits.Rewriting.Marked
