module
public import WeakUnits.TransportGraph

@[expose] public section

/-! # Two surjections below top degree and bijections in top degree -/
namespace WeakUnits.Pasting.Arc
open Cylinder (const)
open Track
variable {X Y Z W : Simp} {p : Map X Y} {q : Map Z W} {a b c d : X.obj 0}
  {u v : X.obj 1} {w : Y.obj 1} {A B : Type}

variable {f : A → X.obj 0} {g : B → X.obj 0}

def Pairs (p : Map X Y) (w : Y.obj 1) (f : A → X.obj 0) (g : B → X.obj 0) :=
  {t : A × B // Joins p w (f t.1) (g t.2)}

namespace Pairs

abbrev left (t : Pairs p w f g) := t.val.1
abbrev right (t : Pairs p w f g) := t.val.2

variable (k : KanFibration p) (l : Covers p (atEnd w 0) f) (r : Covers p (atEnd w 1) g)
include k

include l r in
theorem onto :
    Function.Surjective (@left _ _ p w _ _ f g) ∧
    Function.Surjective (@right _ _ p w _ _ f g) := by
  constructor
  · intro x
    obtain ⟨y,h⟩ := Joins.from_left k (l.over x) r
    exact ⟨⟨(x,y),h⟩,rfl⟩
  intro y
  obtain ⟨x,h⟩ := Joins.from_right k (r.over y) l
  exact ⟨⟨(x,y),h⟩,rfl⟩

theorem left_injective (s : Separates p g) :
    Function.Injective (left (p := p) (w := w) (f := f) (g := g)) := by
  intro u v e
  exact Subtype.ext (Prod.ext e (s _ _ ((u.property.transport k v.property).mp
    (.of_eq (congrArg f e)))))

theorem right_injective (s : Separates p f) :
    Function.Injective (right (p := p) (w := w) (f := f) (g := g)) := by
  intro u v e
  exact Subtype.ext (Prod.ext (s _ _ ((u.property.transport k v.property).mpr
    (.of_eq (congrArg g e)))) e)

include l r in
theorem bijection (i : Separates p f) (j : Separates p g) :
    ∃ m : A → B, Function.Injective m ∧ Function.Surjective m ∧
      ∀ x y, Joins p w (f x) (g y) ↔ m x = y := by
  have picks (x) : ∃ y, Joins p w (f x) (g y) := Joins.from_left k (l.over x) r
  let m x := Classical.choose (picks x)
  have link (x) : Joins p w (f x) (g (m x)) := Classical.choose_spec (picks x)
  have char (x y) : Joins p w (f x) (g y) ↔ m x = y := by
    constructor
    · intro h
      exact j _ _ (((link x).transport k h).mp (.refl _))
    rintro rfl
    exact link _
  refine ⟨m,fun x y e => i _ _ (((link x).transport k (link y)).mpr
    (.of_eq (congrArg g e))),?_,char⟩
  intro y
  obtain ⟨x,h⟩ := Joins.from_right k (r.over y) l
  exact ⟨x,(char x y).mp h⟩

omit k in
def send {A' B' : Type} {f' : A' → Z.obj 0} {g' : B' → Z.obj 0} {w' : W.obj 1}
    (a : A → A') (b : B → B') (m : Map X Z) (n : Map Y W)
    (square : m.thenMap q = p.thenMap n) (base : n.app w = w')
    (first : ∀ x, m.app (f x) = f' (a x)) (second : ∀ y, m.app (g y) = g' (b y))
    (t : Pairs p w f g) : Pairs q w' f' g' := by
  refine ⟨(a t.left,b t.right),?_⟩
  change Joins q w' (f' (a t.left)) (g' (b t.right))
  rw [← base,← first,← second]
  exact t.property.map m n square

end Pairs
end WeakUnits.Pasting.Arc
