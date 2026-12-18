module
public import WeakUnits.PartialTrackLift

@[expose] public section

/-! # Lifting paths of maps with one or both prescribed ends -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Track

def plug (K : Simp) (i : Fin 2) : Map K (slab K) :=
  ⟨fun t => (t,const i _),fun _ _ => rfl⟩

def stationary (f : Map K X) : Map (slab K) X :=
  ⟨fun t => f.app t.1,fun u t => f.natural u t.1⟩

variable {p : Map X Y}

theorem move (k : KanFibration p) (a : Map K X) (g : Map (slab K) Y)
    (e : a.thenMap p = (plug K 0).thenMap g) :
    ∃ s : Map (slab K) X, (plug K 0).thenMap s = a ∧ s.thenMap p = g := by
  obtain ⟨s,v,_,h⟩ := relative (U := empty K) k a g 0
    (fun x => congrArg (fun z => Map.app z x) e) (fun _ w => False.elim w)
  exact ⟨s,Map.ext v,Map.ext fun t => h t.1 t.2⟩

theorem both (k : TrivialFibration p) (a b : Map K X) (g : Map (slab K) Y)
    (l : a.thenMap p = (plug K 0).thenMap g) (r : b.thenMap p = (plug K 1).thenMap g) :
    ∃ s : Map (slab K) X, (plug K 0).thenMap s = a ∧ (plug K 1).thenMap s = b ∧
      s.thenMap p = g := by
  let u : Below ((endAt (full K) 0).union (endAt (full K) 1)) (full (slab K)) :=
    fun _ _ => trivial
  have e : (faces a.partial b.partial).post p = g.partial.restr u := by
    apply PartialMap.ext
    rintro n ⟨x,t⟩ (⟨q,d⟩|⟨q,d⟩)
    · change t = const 0 n at d
      subst t
      exact (congrArg p.app (at_face a.partial b.partial x q)).trans
        (congrArg (fun z => Map.app z x) l)
    change t = const 1 n at d
    subst t
    exact (congrArg p.app (at_far a.partial b.partial x q)).trans
      (congrArg (fun z => Map.app z x) r)
  obtain ⟨s,f,v⟩ := k u _ _ e
  exact ⟨s.global,Map.ext fun x => (val_eq f (x,const 0 _) (.inl ⟨trivial,rfl⟩)).trans
    (at_face a.partial b.partial x trivial),
    Map.ext fun x => (val_eq f (x,const 1 _) (.inr ⟨trivial,rfl⟩)).trans
    (at_far a.partial b.partial x trivial),congrArg PartialMap.global v⟩

theorem journey (s : Map (slab K) X) :
    Homotopic ((plug K 0).thenMap s) ((plug K 1).thenMap s) :=
  .step ⟨fun t u => s.app (t,u),fun f t u => s.natural f (t,u),fun _ => rfl,fun _ => rfl⟩

end Track
end WeakUnits.Pasting
