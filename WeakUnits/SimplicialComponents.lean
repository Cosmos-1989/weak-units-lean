module
public import WeakUnits.DiscreteKan
public import WeakUnits.Components

@[expose] public section

/-! # Connected components of simplicial sets and the canonical quotient

The graph uses actual 1-simplices. Two vertices have the same image
exactly when they are connected by a finite unoriented path.
-/
namespace WeakUnits.Pasting
open Components
variable {X Y Z : Simp} {D : Type} {m n : Nat}

def Arrow.pick {n} (i : Fin (n+1)) : Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => Nat.le_refl _⟩

def Arrow.drop (n) : Arrow n 0 :=
  ⟨fun _ _ => 0,fun _ _ => Nat.le_refl 0,fun _ _ _ _ _ => Nat.le_refl _⟩

def Arrow.fromZero {n} (i : Fin (n+1)) : Arrow 1 n where
  atV j _ := if j = 0 then 0 else i.val
  bound _ _ := by split; exact Nat.zero_le _; exact Nat.le_of_lt_succ i.isLt
  mono j k _ _ h := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ j =>
      cases k with
      | zero => exact (Nat.not_succ_le_zero _ h).elim
      | succ k => exact Nat.le_refl _

theorem Arrow.zero : pick (0 : Fin 1) = ident 0 :=
  Arrow.ext fun _ h => (Nat.eq_zero_of_le_zero h).symm

def Simp.edges (X : Simp) : Components.Graph (X.obj 0) where
  edge a b := ∃ z : X.obj 1, X.act (Cylinder.const 0 0) z = a ∧ X.act (Cylinder.const 1 0) z = b
  deg a := ⟨X.act (Arrow.drop 1) a, by
    rw [X.comp]; exact (congrArg (fun u => X.act u a) Arrow.zero).trans (X.ident a), by
    rw [X.comp]; exact (congrArg (fun u => X.act u a) Arrow.zero).trans (X.ident a)⟩

abbrev Simp.components (X : Simp) := Components.Pi X.edges

def Simp.cls (X : Simp) (x : X.obj 0) : X.components := Quotient.mk (classes X.edges) x

theorem Simp.same (X : Simp) (x : X.obj n) (i : Fin (n+1)) :
    X.cls (X.act (Arrow.pick i) x) = X.cls (X.act (Arrow.pick 0) x) := by
  symm
  exact Quotient.sound (Path.step (G := X.edges)
    ⟨X.act (Arrow.fromZero i) x,X.comp _ _ _,X.comp _ _ _⟩)

def Simp.quotient (X : Simp) : Map X (discrete X.components) where
  app x := X.cls (X.act (Arrow.pick 0) x)
  natural f x := (congrArg X.cls (X.comp (Arrow.pick 0) f x)).trans
    (X.same x ⟨f.first,Nat.lt_succ_of_le (f.bound _ _)⟩)

theorem Simp.quotient_zero (X : Simp) (x : X.obj 0) : X.quotient.app x = X.cls x :=
  congrArg X.cls ((congrArg (fun f => X.act f x) Arrow.zero).trans (X.ident x))

theorem Simp.quotient_onto (X : Simp) (n : Nat) (c : X.components) :
    ∃ x : X.obj n, X.quotient.app x = c := by
  refine Quotient.inductionOn c ?_
  intro x
  exact ⟨X.act (Arrow.drop n) x,(X.quotient.natural _ _).trans (X.quotient_zero _)⟩

def Map.components (p : Map X Y) : X.components → Y.components :=
  Quotient.lift (fun x => Y.cls (p.app x)) fun _ _ g => Quotient.sound (Path.map
    (G := X.edges) (H := Y.edges) p.app (by
      rintro _ _ ⟨z,rfl,rfl⟩
      exact ⟨p.app z,(p.natural _ _).symm,(p.natural _ _).symm⟩) g)

theorem Map.quotient_natural (p : Map X Y) (x : X.obj n) :
    Y.quotient.app (p.app x) = p.components (X.quotient.app x) :=
  congrArg Y.cls (p.natural (Arrow.pick 0) x).symm

theorem Map.connected (p : Map X (discrete D)) {x y : X.obj 0}
    (h : Path X.edges x y) : p.app x = p.app y := by
  induction h with
  | step e =>
    obtain ⟨u,rfl,rfl⟩ := e
    exact (p.natural (Cylinder.const 0 0) u).trans (p.natural (Cylinder.const 1 0) u).symm
  | rev _ ih => exact ih.symm
  | concat _ _ ih h' => exact ih.trans h'

def Map.descend (p : Map X (discrete D)) : X.components → D :=
  Quotient.lift p.app fun _ _ h => p.connected h

theorem Map.descend_eq (p : Map X (discrete D)) (x : X.obj n) :
    p.descend (X.quotient.app x) = p.app x := p.natural (Arrow.pick 0) x

theorem Map.descend_unique (p : Map X (discrete D)) (f : X.components → D)
    (h : ∀ x : X.obj 0, f (X.quotient.app x) = p.app x) : f = p.descend := by
  funext c
  obtain ⟨x,rfl⟩ := X.quotient_onto 0 c
  exact (h x).trans (p.descend_eq x).symm

def Truncated (X : Simp) := TrivialFibration X.quotient

end WeakUnits.Pasting
