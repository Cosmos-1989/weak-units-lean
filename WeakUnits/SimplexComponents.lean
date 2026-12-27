module
public import WeakUnits.RelativeFibreTransport

@[expose] public section

/-! # Vertical families on representables can be moved within a vertex component -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Simplex
variable {B : Space.{0} 0} {X : Space.{v} 0} {Y : Space.{w} 0} {U : Part B}
    {f : Hom X Y}

def fixed (B : Space.{0} 0) (x : X.pt () 0) : Hom B X where
  app {_ k} _ := X.res () (Delta.drop k) x
  nat _ s _ := (X.comp (p := ()) (q := ()) () () s (Delta.drop _) x).symm

def sweep (B : Space.{0} 0) (x : X.pt () 1) : Hom (cylinder B) X where
  app t := X.res () t.1 x
  nat _ s t := (X.comp (p := ()) (q := ()) () () s t.1 x).symm

theorem same {x y : X.pt () 0} (e : cls X x = cls X y) :
    Homotopic (fixed B x) (fixed B y) := by
  have p : Components.Path (edges X ()) x y := Quotient.exact e
  clear e
  induction p with
  | step t =>
    obtain ⟨u,rfl,rfl⟩ := t
    exact .of_edge (sweep B u)
      (Hom.ext fun z => (X.comp (p := ()) (q := ()) () () (Delta.drop _) (Delta.point 0) u).symm)
      (Hom.ext fun z => (X.comp (p := ()) (q := ()) () () (Delta.drop _) (Delta.point 1) u).symm)
  | rev _ i => exact i.symm
  | concat _ _ i j => exact i.trans j

def fold (t : Delta k 1) (s : Delta k m) : Delta k m where
  app j := if (t.app j).val = 0 then 0 else s.app j
  mono a b h := by
    have := t.mono a b h
    have := s.mono a b h
    split <;> split <;> first | exact Fin.zero_le _ | omega

def contraction (m : Nat) : Hom (cylinder (disk m)) (disk m) where
  app x := ((),fold x.1 x.2.2)
  nat _ _ _ := rfl

theorem retract (a : Hom (disk m) X) :
    Homotopic a (fixed (disk m) (a.app (p := ()) (k := 0) ((),Delta.point 0))) := by
  apply Homotopic.symm
  refine .of_edge ((contraction m).comp a) ?_ ?_
  · exact Hom.ext fun _ => a.nat () (Delta.drop _) (p := ()) (q := ()) ((),Delta.point 0)
  exact Hom.ext fun _ => rfl

end Simplex

end
end WeakUnits.Rezk.Kan
