module
public import WeakUnits.IntervalStringNerve
public import WeakUnits.PrimitiveCycle

@[expose] public section

/-! # Reading the interval data is a strict isomorphism of nerves -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
def readStrings (x : Tile G) : Ordinary.Fun (Division.category x) (stringCategory x) where
  obj := line
  map h := ⟨(line_refines _ _).mpr h.down⟩
  one _ := rfl
  mul _ _ := rfl

def readDivisions (x : Tile G) : Ordinary.Fun (stringCategory x) (Division.category x) where
  obj := asDivision
  map h := ⟨asDivision_refines h.down⟩
  one _ := rfl
  mul _ _ := rfl

theorem into_thin {J K : Ordinary.Category.{0,0}} (l : ∀ a b (u v : K.Hom a b), u = v)
    {F H : Ordinary.Fun J K} (p : ∀ a, F.obj a = H.obj a) : F = H := by
  apply Bar.fun_ext p
  intro a b u
  have aux {c d e g : K.Obj} (s : c = e) (t : d = g) (v : K.Hom c d) (w : K.Hom e g) :
      HEq v w := by
    cases s; cases t
    exact heq_of_eq (l _ _ v w)
  exact aux (p a) (p b) _ _

theorem as_line (a : Division x) : asDivision (line a) = a :=
  line_injective (roundtrip _)

def intervalIso (x : Tile G) :
    Pasting.SimpIso (Bar.nerve (Division.category x)) (Bar.nerve (stringCategory x)) :=
  Pasting.Integral.isoOfInverse (readStrings x) (readDivisions x)
    (into_thin (K := Division.category x) (by intro a b c d; cases c; cases d; rfl) (fun a => as_line a))
    (into_thin (K := stringCategory x) (by intro a b c d; cases c; cases d; rfl) (fun a => roundtrip a))

end
end WeakUnits.Cells.Plane.Tiling
