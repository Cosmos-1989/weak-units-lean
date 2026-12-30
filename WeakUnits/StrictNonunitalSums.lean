module
public import WeakUnits.DisjointUniversal
public import WeakUnits.FiniteTowerLaws
public import WeakUnits.Ordinary

@[expose] public section

/-! # Small coproducts of nonunital globular categories before any unit conditions -/
namespace WeakUnits.Cells.Native.Union.Raw
open Tower (Strict)
noncomputable section
variable {I : Type} {n : Nat}
abbrev Map (X Y : Globular n) := Strict (FaceMap.ident (initial n)) X Y

def base (n : Nat) : Ordinary.Category.{1,1} where
  Obj := Globular n
  Hom := Map
  one := Strict.ident
  mul := Strict.seq
  left := Strict.left
  right := Strict.right
  assoc := Strict.assoc

theorem root (I : Type) (n : Nat) : Separated (fun _ : I => FaceMap.ident (initial n)) :=
  ⟨fun p => False.elim p,fun p => False.elim p⟩

variable (X : I → Globular n)

def diagram : Fan (root I n) X := Classical.choice (exists_fan (root I n) X (by omega))

def sum : Globular n := (diagram X).obj

def ι (i : I) : Map (X i) (sum X) := (diagram X).inc i

variable {Y : Globular n}

theorem extends_uniquely (u : ∀ i, Map (X i) Y) :
    ∃ v : Map (sum X) Y, (∀ i, (ι X i).seq v = u i) ∧
      ∀ b : Map (sum X) Y, (∀ i, (ι X i).seq b = u i) → b = v := by
  obtain ⟨v,e⟩ := (diagram X).forms.descend (g := FaceMap.ident (initial n)) u
  exact ⟨v,e,fun b h => (diagram X).forms.ext b v (fun i => (h i).trans (e i).symm)⟩

def desc (u : ∀ i, Map (X i) Y) : Map (sum X) Y := (extends_uniquely X u).choose

theorem factor (u : ∀ i, Map (X i) Y) (i : I) : (ι X i).seq (desc X u) = u i :=
  (extends_uniquely X u).choose_spec.1 i

theorem ext (a b : Map (sum X) Y) (e : ∀ i, (ι X i).seq a = (ι X i).seq b) : a = b :=
  (diagram X).forms.ext a b e

end
end WeakUnits.Cells.Native.Union.Raw
