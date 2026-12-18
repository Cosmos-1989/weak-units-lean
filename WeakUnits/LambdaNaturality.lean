module
public import WeakUnits.LambdaZigzag

@[expose] public section

/-! # Naturality of the marked comparison on commuting squares of labels -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section
variable {X Y T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}

namespace Lambda
open Outer.GlobeInverse renaming lift → forceMap
open Outer.GlobeInverse (marks exact_marks local_inclusion)

local notation "Φ" => Forms.thetaForms n
variable (A) (k : CompleteSegal X) (p : Mor P (restrict (site n) X))
    (h : (A.valid X).has p.plain)

variable (B) (l : CompleteSegal Y) (q : Mor Q (restrict (site n) Y))
    (g : (B.valid Y).has q.plain) (a : Marking.Hom A B) (f : Transform X Y)

theorem flat_square (d : p.seq (arrow (site n) f) = a.map.seq q) :
    (flat A k p h).seq (forceMap f) = (a.send Φ).seq (flat B l q g) := by
  apply Marking.Hom.image_ext
  refine ((Φ).extend_back _).symm.trans ((congrArg (Φ).extend ?_).trans ((Φ).extend_back _))
  have b := congrArg (fun z => z.seq (arrow (site n) f)) ((Φ).back_extend p)
  have c := congrArg (fun z => z.seq (arrow (site n) ((Φ).extend q)))
    ((Φ).back_extend (a.map.seq ((Φ).eta Q)))
  have r := congrArg (fun z => a.map.seq z) ((Φ).back_extend q)
  exact b.trans (d.trans (c.trans r).symm)

theorem link_square (d : p.seq (arrow (site n) f) = a.map.seq q) :
    (link A k p h).thenMap (map f) = (send a).thenMap (link B l q g) := by
  refine (Completion.map_seq (flat A k p h).push (forceMap f).push).symm.trans ?_
  refine Eq.trans ?_ (Completion.map_seq (a.send Φ).push (flat B l q g).push)
  exact congrArg Completion.map ((Marks.Hom.comp _ _).symm.trans
    ((congrArg Marks.Hom.push (flat_square (A := A) (B := B) k p h l q g a f d)).trans
      (Marks.Hom.comp _ _)))

end Lambda
end
end Realization
end Positive
end WeakUnits.Theta
