module
public import WeakUnits.RealizedProduct

@[expose] public section

/-! # Gluing and projection maps in the actual marked positive category -/

namespace WeakUnits.Theta.Positive.Assembly
open Site
open Disks (globes)
open Outer (CompleteSegal)
open Realization (Pointwise realize insert send)
noncomputable section
variable {n : Nat} {I J : Type} {P Q : Space (site n)}
  {E F : I → Space (site n)} {D : J → Space (site n)}
  {X Y : Pre (theta n)} {M : Marking (globes n) P}

variable (A : ∀ i, Marking (globes n) (E i))

namespace Coproduct

def desc (f : ∀ i, Marking.Hom (A i) M) : Marking.Hom (marks A) M where
  map := {
    val x := ⟨fun t => ((f t.1).map.val x).app t.2,
      fun u t => ((f t.1).map.val x).natural u t.2⟩
    natural g k t := (f t.1).map.natural g k t.2 }
  keep j t h := (f t.1).keep j t.2 h

theorem injection_desc (f : ∀ i, Marking.Hom (A i) M) (i : I) :
    (injection A i).seq (desc A f) = f i := Marking.Hom.ext rfl

theorem ext {u v : Marking.Hom (marks A) M}
    (e : ∀ i, (injection A i).seq u = (injection A i).seq v) : u = v :=
  Marking.Hom.ext (Mor.ext fun x m t =>
    congrArg (fun g => (Marking.Hom.map g).val x |>.app (m := m) t.2) (e t.1))

end Coproduct

namespace Product

def lift (f : ∀ i, Marking.Hom M (A i)) : Marking.Hom M (productMarks A) where
  map := {
    val x := ⟨fun t i => ((f i).map.val x).app t,
      fun u t => funext fun i => ((f i).map.val x).natural u t⟩
    natural g k t := funext fun i => (f i).map.natural g k t }
  keep j t h i := (f i).keep j t h

theorem lift_projection (f : ∀ i, Marking.Hom M (A i)) (i : I) :
    (lift A f).seq (projection A i) = f i := Marking.Hom.ext rfl

theorem ext {u v : Marking.Hom M (productMarks A)}
    (e : ∀ i, u.seq (projection A i) = v.seq (projection A i)) : u = v :=
  Marking.Hom.ext (Mor.ext fun x m t => funext fun i =>
    congrArg (fun g => (Marking.Hom.map g).val x |>.app (m := m) t) (e i))

end Product

end
end WeakUnits.Theta.Positive.Assembly
