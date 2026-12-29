module
public import WeakUnits.SimplicialLocalSystems

@[expose] public section

/-! # The disjoint union of a diagram over the category of simplices -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}
namespace SimplexIndex

abbrev column (D : Values S) (n : Nat) :=
  Families.sum fun x : S.obj n => D.obj ⟨n,x⟩

def action (D : Values S) (u : Arrow m n) {x : S.obj n} {y : S.obj m}
    (e : S.act u x = y) := D.res (a := ⟨m,y⟩) (b := ⟨n,x⟩) ⟨u,e⟩

def move (D : Values S) (u : Arrow m n) : Map (column D n) (column D m) where
  app t := ⟨S.act u t.1,(action D u (x := t.1) rfl).app t.2⟩
  natural a t := congrArg (Sigma.mk _) ((action D u (x := t.1) rfl).natural a t.2)

theorem move_to (D : Values S) (u : Arrow m n) {x : S.obj n} {y : S.obj m}
    (e : S.act u x = y) (t : (D.obj ⟨n,x⟩).obj k) :
    (move D u).app (m := k) ⟨x,t⟩ = ⟨y,(action D u e).app t⟩ := by
  cases e
  rfl

def gather (D : Values S) : Pre delta where
  obj := column D
  act := move D
  ident := by
    rintro n k ⟨x,t⟩
    exact (move_to D _ (S.ident x) t).trans
      (congrArg (Sigma.mk x) (D.unit (a := ⟨n,x⟩) t))
  comp := by
    rintro l m n k u v ⟨x,t⟩
    have w := D.comp (a := ⟨l,S.act u (S.act v x)⟩) (b := ⟨m,S.act v x⟩)
      (c := ⟨n,x⟩) ⟨u,rfl⟩ ⟨v,rfl⟩ t
    exact (congrArg (Sigma.mk (S.act u (S.act v x))) w).trans (move_to D _ (S.comp u v x).symm t).symm

def index (D : Values S) : Transform (gather D) (base S) :=
  ⟨fun _ => ⟨Sigma.fst,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def gathered {D E : Values S} (f : Change D E) : Transform (gather D) (gather E) where
  val m := Families.add (fun x : S.obj m => f.val ⟨m,x⟩)
  natural {m n _} u t := congrArg (Sigma.mk (S.act u t.1))
    (f.natural (a := ⟨m,S.act u t.1⟩) (b := ⟨n,t.1⟩) ⟨u,rfl⟩ t.2)

end SimplexIndex
end Total
end
end WeakUnits.Theta.Bisimplex
