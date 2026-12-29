module
public import WeakUnits.SimplicialHomotopy

@[expose] public section

/-! # A countable family of evaluations controlling restriction of a homotopy -/
namespace WeakUnits.Pasting
noncomputable section
open Classical
namespace Restriction
variable {K L X Y : Simp} {n m : Nat}
def Embedded (i : Map K X) : Prop := ∀ n, Function.Injective (@i.app n)

def Tracks (i : Map K X) (j : Map L Y) (f : Map X Y) (a : Map K L) : Prop :=
  ∀ {n} (t : K.obj n), j.app (a.app t) = f.app (i.app t)

theorem Tracks.unique {i : Map K X} {j : Map L Y} {f : Map X Y} {a b : Map K L}
    (l : Embedded j) (e : Tracks i j f a) (d : Tracks i j f b) : a = b :=
  Map.ext fun t => l _ ((e t).trans (d t).symm)

theorem factor (i : Map K X) (j : Map L Y) (f : Map X Y) (l : Embedded j)
    (w : ∀ {n} (t : K.obj n), ∃ s, j.app s = f.app (i.app t)) :
    ∃ a : Map K L, Tracks i j f a := by
  refine ⟨⟨fun t => (w t).choose,?_⟩,fun t => (w t).choose_spec⟩
  intro m n u t
  apply l m
  rw [(w _).choose_spec,j.natural,(w _).choose_spec,i.natural,f.natural]

/-- An oriented or reversed finite concatenation, with its individual runs. -/
inductive Route (X : Simp) : Map X X → Map X X → Type
  | one {f g} (h : Homotopy f g) : Route X f g
  | flip {f g} : Route X f g → Route X g f
  | join {f g h} : Route X f g → Route X g h → Route X f h

variable {f g : Map X X}

theorem route (h : Homotopic f g) : Nonempty (Route X f g) := by
  induction h with
  | step p => exact ⟨.one p⟩
  | symm _ u => exact ⟨.flip (choice u)⟩
  | trans _ _ u v => exact ⟨.join (choice u) (choice v)⟩

def Route.run : {a b : Map X X} → Route X a b → List Bool → X.obj n → Arrow n 1 → X.obj n
  | _,_,.one h,_ => h.run
  | _,_,.flip d,s => d.run s
  | _,_,.join d _,[] => d.run []
  | _,_,.join d _,false :: s => d.run s
  | _,_,.join _ e,true :: s => e.run s

def Closed (i : Map K X) (d : Route X f g) : Prop :=
  ∀ (s : List Bool) {n} (t : K.obj n) (u : Arrow n 1), ∃ r, i.app r = d.run s (i.app t) u

end Restriction
end
end WeakUnits.Pasting
