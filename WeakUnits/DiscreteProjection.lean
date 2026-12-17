module
public import WeakUnits.SimplicialComponents

@[expose] public section

/-! # Recognition of a component projection by a trivial fibration

A contraction in each fibre shows that equality in the discrete target
detects connected components. The resulting quotient map lifts against
all monomorphisms.
-/
namespace WeakUnits.Pasting
variable {X Y Z : Simp} {D E : Type} {m n : Nat}

def onDiscrete (f : D → E) : Map (discrete D) (discrete E) :=
  ⟨f,fun _ _ => rfl⟩

namespace TrivialFibration

theorem seq {p : Map X Y} {q : Map Y Z} (h : TrivialFibration p) (k : TrivialFibration q) :
    TrivialFibration (p.thenMap q) := by
  intro P U V i a b e
  obtain ⟨t,l,r⟩ := k i (a.post p) b e
  obtain ⟨s,u,v⟩ := h i a t l.symm
  exact ⟨s,u,(congrArg (fun w => PartialMap.post w q) v).trans r⟩

theorem cancel {p : Map X Y} {q : Map Y Z} (h : TrivialFibration (p.thenMap q))
    (k : ∀ n, Function.Injective (@q.app n)) : TrivialFibration p := by
  intro P U V i a b e
  obtain ⟨t,l,r⟩ := h i a (b.post q) (congrArg (fun w => PartialMap.post w q) e)
  exact ⟨t,l,PartialMap.ext fun s g => k _ (congrArg (fun w => PartialMap.val w s g) r)⟩

theorem of_bijective {p : Map X Y}
    (one : ∀ n, Function.Injective (@p.app n))
    (onto : ∀ n (y : Y.obj n), ∃ x : X.obj n, p.app x = y) : TrivialFibration p := by
  intro P U V i a b e
  let f {n} (s : P.obj n) (g : V.has s) := (onto n (b.val s g)).choose
  have eq {n} (s : P.obj n) (g : V.has s) : p.app (f s g) = b.val s g :=
    (onto _ _).choose_spec
  refine ⟨⟨f,?_⟩,PartialMap.ext (fun s g => one _ ((eq s (i s g)).trans
    (congrArg (fun w => PartialMap.val w s g) e.symm))),PartialMap.ext eq⟩
  intro m n u s g
  apply one
  rw [p.natural,eq,eq,b.natural]

theorem same {p : Map X Y} (h : TrivialFibration p) {x y : X.obj 0} (e : p.app x = p.app y) :
    X.cls x = X.cls y := by
  obtain ⟨s⟩ := TrivialFibration.contracts h
  have g (t : X.obj 0) : X.cls (s.sectionMap.app (p.app t)) = X.cls t := by
    let a := Arrow.drop 1
    have r (i : Fin 2) : X.act (Cylinder.const i 0)
        (s.run (X.act a t) (Arrow.ident 1)) = s.run t (Cylinder.const i 0) := by
      rw [← s.natural,X.comp]
      exact congrArg (fun v => s.run v (Cylinder.const i 0))
        ((congrArg (fun u => X.act u t) Arrow.zero).trans (X.ident _))
    exact Quotient.sound (Components.Path.step (G := X.edges)
      ⟨_,(r 0).trans (s.start _),(r 1).trans (s.finish _)⟩)
  exact (g x).symm.trans ((congrArg (fun v => X.cls (s.sectionMap.app v)) e).trans (g y))

theorem bijective {p : Map X (discrete D)} (h : TrivialFibration p) :
    Function.Injective p.descend ∧ ∀ d, ∃ c, p.descend c = d := by
  constructor
  · intro c d e
    obtain ⟨x,rfl⟩ := X.quotient_onto 0 c
    obtain ⟨y,rfl⟩ := X.quotient_onto 0 d
    rw [p.descend_eq,p.descend_eq] at e
    rw [X.quotient_zero,X.quotient_zero]
    exact same h e
  obtain ⟨s⟩ := TrivialFibration.contracts h
  exact fun d => ⟨X.cls (s.sectionMap.app d),s.right d⟩

theorem truncated {p : Map X (discrete D)} (h : TrivialFibration p) : Truncated X := by
  have e : X.quotient.thenMap (onDiscrete p.descend) = p := Map.ext fun t => p.descend_eq t
  have k : TrivialFibration (X.quotient.thenMap (onDiscrete p.descend)) := e.symm ▸ h
  intro P U V i
  exact cancel k (fun _ => (bijective h).1) i

end TrivialFibration

theorem discrete_truncated (D : Type) : Truncated (discrete D) :=
  TrivialFibration.truncated (p := identity _) (fun _ _ b e => ⟨b,e.symm,rfl⟩)

end WeakUnits.Pasting
