module
public import WeakUnits.PureDiagramArity
public import WeakUnits.GeneratingGlobes

@[expose] public section

/-! # The set-valued pure nerve of a layered globular system -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open Theta.Positive.PureSite
namespace Diagram

variable (N : System S (site n)) (a : B)

def labels : (siteCat n).Obj → Type
  | none => Empty
  | some x => (N.atShape x.val).X a

def act : ∀ {x y}, (siteCat n).hom x y → labels N a y → labels N a x
  | _, none, _, t => nomatch t
  | none, some _, f, _ => nomatch f
  | some _, some _, f, t => (N.pull f.val f.property).val _ t

def nerve : SetPre (siteCat n) where
  obj := labels N a
  res := act N a
  ident := by
    rintro (_|x) t
    · cases t
    exact N.unit t
  comp := by
    intro x y z f g t
    cases z with
    | none => cases t
    | some z =>
      cases y with
      | none => cases g
      | some y =>
        cases x with
        | none => cases f
        | some x => exact N.comp f.val g.val f.property g.property t

variable {N a}

abbrev asProfile {x : Augmented.Shape (region n)} (k : ¬ PureSite.low n (some x)) :
    Profile n := ⟨x.val,x.property,(tall_iff n x.val).mpr k⟩

def weight (N : System S (site n)) (a : B) (r : Arity (headLayer N))
    (t : PureSite.Term.Cell (nerve N a)) := r.count (a := a) t

theorem ranked {r : Arity (headLayer N)} (v : Measured N r) :
    PureSite.Term.Ranked (P := nerve N a) (weight N a r) := by
  intro q p t
  cases t with
  | @part x y u w s f e =>
    cases x with
    | none => exact (u trivial).elim
    | some x =>
      cases y with
      | none => exact (w trivial).elim
      | some y =>
        exact v.smaller (P := asProfile u) (Q := asProfile w) (a := a) f.val f.property e s

theorem atomic {r : Arity (headLayer N)} (v : Nontrivial N r) :
    PureSite.Term.AtomicFamily (P := nerve N a) (fun t => weight N a r t = 1) := by
  rintro _ k ⟨x,u,w,s,rfl⟩
  cases x with
  | none => exact u trivial
  | some x => exact Nat.ne_of_gt (v (P := asProfile u) (a := a) w s) k

end Diagram

end Native
end
end WeakUnits.Cells
