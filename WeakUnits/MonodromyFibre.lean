module
public import WeakUnits.ConnectedFibration

@[expose] public section

/-! # Loop transport in a Kan fibration with a zero-truncated fibre -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

open Arc (fibre Rel)
variable (p : Map X Y) (x : X.obj 0)

/-- A zigzag from x back over its base vertex represents transport around a
    loop. It acts trivially when the two lifts are joined in the fibre. -/
def FixedByLoops := ∀ t, p.app t = p.app x → X.cls x = X.cls t → Rel p x t

def origin : (fibre p (p.app x)).toSimp.obj 0 :=
  ⟨x,(Y.constant_zero _).symm⟩

abbrev restricted := (component x).incl.thenMap p

def forgetComponent :
    Map (fibre (restricted p x) (p.app x)).toSimp (fibre p (p.app x)).toSimp :=
  ⟨fun t => ⟨t.val.val,t.property⟩,fun _ _ => rfl⟩

variable {p x}

theorem FixedByLoops.class_eq (h : FixedByLoops p x)
    (t : (fibre (restricted p x) (p.app x)).toSimp.obj n) :
    (fibre p (p.app x)).toSimp.quotient.app ((forgetComponent p x).app t) =
      (fibre p (p.app x)).toSimp.cls (origin p x) := by
  let u := (fibre (restricted p x) (p.app x)).toSimp.act (Arrow.pick 0) t
  have r : Rel p x u.val.val :=
    h _ (Eq.trans u.property (Y.constant_zero _))
      (Eq.trans u.val.property (X.quotient_zero _))
  exact (Arc.to_fibre (v := origin p x) (w := (forgetComponent p x).app u) r).symm

theorem FixedByLoops.acyclic (h : FixedByLoops p x)
    (d : Truncated (fibre p (p.app x)).toSimp) :
    Acyclic (fibre (restricted p x) (p.app x)).toSimp := by
  intro L W a
  let F := (fibre p (p.app x)).toSimp
  let b := ((terminate L).thenMap (basepoint (X := discrete F.components)
    (F.cls (origin p x)))).partial
  obtain ⟨q,s,v⟩ := d (inc W) (a.post (forgetComponent p x)) b
    (PartialMap.ext fun t w => h.class_eq (a.val t w))
  have ok {m} (t : L.obj m) : (component x).has (q.val t trivial).val := by
    let i := (fibre p (p.app x)).incl
    have e : F.quotient.app (q.val t trivial) = F.cls (origin p x) := val_eq v t trivial
    exact ((i.quotient_natural _).trans (congrArg i.components e)).symm
  refine ⟨⟨fun t => ⟨⟨_,ok t⟩,(q.val t trivial).property⟩,fun u t =>
    Subtype.ext (Subtype.ext (congrArg (fibre p (p.app x)).incl.app (q.natural u t trivial)))⟩,?_⟩
  exact fun t w => Subtype.ext (Subtype.ext (congrArg (fibre p (p.app x)).incl.app (val_eq s t w)))

theorem FixedByLoops.trivial (h : FixedByLoops p x) (k : KanFibration p)
    (c : ∀ z, Y.cls (p.app x) = Y.cls z)
    (d : Truncated (fibre p (p.app x)).toSimp) : TrivialFibration (restricted p x) :=
  trivial_at (component_kan k x) c (h.acyclic d)
end WeakUnits.Pasting.Fillers
