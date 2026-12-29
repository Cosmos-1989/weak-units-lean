module
public import WeakUnits.LocalSolutionSet
public import WeakUnits.ChainMaximal

@[expose] public section

/-! # Subpresheaves of single-generator quotients as a small set of monomorphisms -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Bounded.Monos
open WeakUnits.Rezk.Kan (Chains.Order)
variable {A B : Pre C} {p : Transform X Y} {g : Transform B Y}
structure Domain (T : Pre C) where
  cells : ∀ x, Pasting.Sub (T.obj x)
  pre : ∀ {x y n} (f : C.hom x y) {t : (T.obj y).obj n},
    (cells y).has t → (cells x).has ((T.act f).app t)

def Domain.obj (S : Domain T) : Pre C where
  obj x := (S.cells x).toSimp
  act f := ⟨fun t => ⟨(T.act f).app t.val,S.pre f t.property⟩,
    fun u t => Subtype.ext ((T.act f).natural u t.val)⟩
  ident t := Subtype.ext (T.ident t.val)
  comp f g t := Subtype.ext (T.comp f g t.val)

def Domain.incl (S : Domain T) : Transform S.obj T :=
  ⟨fun x => (S.cells x).incl,fun _ _ => rfl⟩

theorem Domain.mono (S : Domain T) : Mono S.incl :=
  fun _ _ _ _ => Subtype.ext

abbrev Code (C : Cat) := Positive.Entire.Generated.Presentation C Unit

structure Panel (C : Cat) : Type where
  shape : Code C
  part : Domain shape.obj

theorem contains (v : (B.obj x).obj n) :
    ∃ (c : Code C) (s : Transform c.obj B), Mono s ∧
      ∃ t, (s.val x).app t = v := by
  let q : Unit → Positive.Entire.Generated.Request B := fun _ => ⟨x,n,v⟩
  exact ⟨Positive.Entire.Generated.image q,Positive.Entire.Generated.embed q,
    Positive.Entire.Generated.mono q,Positive.Entire.Generated.hit q ()⟩

structure Partial (g : Transform B Y) (p : Transform X Y) where
  graph : ∀ {x n}, (B.obj x).obj n → (X.obj x).obj n → Prop
  unique : ∀ {x n} {t : (B.obj x).obj n} {v w}, graph t v → graph t w → v = w
  vertical : ∀ {x m n} (u : Arrow m n) {t : (B.obj x).obj n} {v},
    graph t v → graph ((B.obj x).act u t) ((X.obj x).act u v)
  horizontal : ∀ {x y n} (f : C.hom x y) {t : (B.obj y).obj n} {v},
    graph t v → graph ((B.act f).app t) ((X.act f).app v)
  valid : ∀ {x n} {t : (B.obj x).obj n} {v}, graph t v → (p.val x).app v = (g.val x).app t

end Bounded.Monos
end
end WeakUnits.Theta
