module
public import WeakUnits.AssignedExistence

@[expose] public section

/-! # Chosen extensions commute with relabelling that preserves the attaching shapes -/
namespace WeakUnits.Theta
open Site
namespace Cellular
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

variable {K L : SetPre C} {A : Part K}

variable {I : Type} {T V : SetPre C}

variable {P : Shapes C I} {R : Layers A P} {U : Fillers P T} {a : Label A T}


variable {B : Part L} {Q : Layers B P} {W : Fillers P V} {b : Label B V}
  {f : NatMap K L} {g : NatMap T V}

structure Maps (R : Layers A P) (Q : Layers B P) (f : NatMap K L) : Prop where
  old : ∀ {x} (s : K.obj x), A.has s → B.has (f.app s)
  carries : ∀ i p, R.has i p → Q.has i (p.seq f)

theorem Assigned.map (m : Maps R Q f) (v : Preserves U W g)
    (e : ∀ {x} (s : K.obj x) h, g.app (a.val s h) = b.val (f.app s) (m.old _ h))
    {s : K.obj x} {t : T.obj x} (h : Assigned R U a s t) :
    Assigned Q W b (f.app s) (g.app t) := by
  induction h with
  | old s l =>
    rw [e]
    exact .old _ _
  | @place i p k c _ _ t u ih =>
    have w := congrArg (fun q => NatMap.app q t) (v i c)
    change g.app _ = _ at w
    rw [w]
    exact .place (m.carries i p k) (c.post g) ih t u

theorem Maps.extend (m : Maps R Q f) (v : Preserves U W g)
    (e : ∀ {x} (s : K.obj x) h, g.app (a.val s h) = b.val (f.app s) (m.old _ h)) :
    (R.extend U a).seq g = f.seq (Q.extend W b) :=
  NatMap.ext fun s => ((R.specified U a s).map m v e).unique (Q.specified W b (f.app s))
end Cellular
end WeakUnits.Theta
