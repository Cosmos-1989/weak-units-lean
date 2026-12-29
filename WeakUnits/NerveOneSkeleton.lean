module
public import WeakUnits.OneSkeletonDescent

@[expose] public section

/-! # Homotopies on the first skeleton of any ordinary nerve -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

def Generated (z : Chain C m) := ∃ (x : Chain C 1) (i : Delta m 1), x.pull i = z

def sk (C : Relative.{1,0}) : Part (ordinary C) where
  has z := Generated z
  stable b _ _ e := by
    obtain ⟨x,i,rfl⟩ := e
    exact ⟨x,b.1.comp i,rfl⟩

variable (g : Squares C X) {p : Shape 1}

def Squares.run (t : Delta k 1) (z : (sk C).obj.pt p k) : X.pt p k :=
  X.res (op z.property.choose_spec.choose) t (g.value z.property.choose)

theorem Squares.run_eq (t : Delta k 1) (z : (sk C).obj.pt p k)
    (x : Chain C 1) (i : Delta p.1 1) (e : x.pull i = z.val) :
    g.run t z = X.res (op i) t (g.value x) :=
  g.descend (z.property.choose_spec.choose_spec.trans e.symm) t

def Squares.fill : Hom (cylinder (sk C).obj) X where
  app u := g.run u.1 u.2
  nat := by
    rintro p q k l b s ⟨t,z⟩
    obtain ⟨x,i,e⟩ := z.property
    refine (g.run_eq (s.comp t) ((sk C).obj.res b s z) x (b.1.comp i)
      (congrArg (fun z => z.pull b.1) e)).trans ?_
    rw [g.run_eq t z x i e]
    exact (X.comp b (op i) s t _).symm

def generator (x : Chain C 1) (k : Nat) : (sk C).obj.pt edge k :=
  ⟨x,x,Delta.ident 1,rfl⟩

theorem Squares.at_generator (x : Chain C 1) (t : Delta k 1) :
    g.fill.app (p := edge) (k := k) (t,generator x k) =
      X.res (op (Delta.ident 1)) t (g.value x) :=
  g.run_eq (p := edge) t (generator x k) x (Delta.ident 1) rfl

theorem Squares.at_end (f : Hom (ordinary C) X) (a : Fin 2)
    (e : ∀ x, X.res (op (Delta.ident 1)) (Delta.point a) (g.value x) =
      f.app (p := edge) (k := 0) x) : evaluate g.fill a = (incl (sk C)).comp f := by
  apply Hom.ext
  intro p k z
  obtain ⟨x,i,d⟩ := z.property
  refine (g.run_eq (atTime a k) z x i d).trans ?_
  have u := f.nat (op i) (Delta.drop k) x
  rw [← e] at u
  rw [X.comp] at u
  exact u.symm.trans (congrArg (f.app (p := p) (k := k)) d)

end Edges
end
end WeakUnits.Rezk.Kan.MG
