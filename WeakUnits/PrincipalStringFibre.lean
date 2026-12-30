module
public import WeakUnits.PrincipalStringMap

@[expose] public section

/-! # At every principal section outside the boundary the fibre is precisely the punctured nerve -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
open Replacements (principal includePrevious intoPartial)
variable (S : Stage B)

theorem unique_active {s : P.obj x} (h : ¬ B.has s) (f : C.hom x S.globe.src)
    (r : P.res f S.globe.label = s) (i : (factors S.domain s).Obj) :
    C.mul f (S.leg i.1) = i.2.val := by
  obtain ⟨a,b⟩ := S.atomic f (fun t => h ((congrArg B.has r).mp t))
  subst x
  have w : S.globe.label = s := (P.ident _).symm.trans ((congrArg
    (fun g => P.res g S.globe.label) (eq_of_heq b).symm).trans r)
  rw [eq_of_heq b,C.left]
  exact (S.unique i.1 i.2.val (i.2.property.trans w.symm)).symm

theorem over_active (z : Replacements.Principal B S.domain x n) (h : ¬ B.has z.val.label) :
    ∃ v : S.TubeCell x n, S.encode v = z := by
  obtain ⟨f,r⟩ := z.property.resolve_left h
  let p := (z.val.trace h).post (presentations S.domain z.val.label).forget
  refine ⟨⟨f,fun _ => p⟩,Subtype.ext (RelativeEntry.ext r (fun _ _ => rfl) ?_)⟩
  exact fun _ _ => heq_of_eq ((S.first_around f p).trans
    (S.unique_active h f r (z.val.trace h).first))

def forgetTrace (z : Replacements.Principal B S.domain x n) (h : ¬ B.has z.val.label) :
    Bar.String S.punctured n :=
  (z.val.trace h).post (presentations S.domain z.val.label).forget

theorem same_trace {u v : Replacements.Principal B S.domain x n}
    (e : u = v) (h : ¬ B.has u.val.label) (l : ¬ B.has v.val.label) :
    S.forgetTrace u h = S.forgetTrace v l := by
  subst v
  rfl

theorem encode_injective {s t : S.TubeCell x n} (e : S.encode s = S.encode t)
    (h : ¬ B.has (S.encode s).val.label) : s = t := by
  have w := congrArg (fun v : Replacements.Principal B S.domain x n => v.val.label) e
  refine BoundaryTensor.Cell.ext (Atomic.single S.atomic s.label t.label h w) ?_
  exact fun i j => S.same_trace e i j

end Stage

end WeakUnits.Theta.Attachment
