module
public import WeakUnits.GlobeProbeMaps

@[expose] public section

/-! # Evaluation of the common diagram of globes on all genuine shapes -/

namespace WeakUnits.Theta.Positive
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {x : C.Obj} {n : Nat}
open Augmented
namespace Faces
variable (R : Faces W) (U : Subsite W) (l : ∀ x, R.system.globe x → U.mem x)
    (r : Closed R.system U) (Y : Pre (allowed U)) (z : Augmented.Shape U)

def evalIso (P : Space U.arrows) :
    SimpIso (P.obj z) ((Subsite.extend P).obj z.val) where
  to := (Subsite.assemble P).val z
  inv := (Subsite.evaluate P).val z
  left t := congrArg (fun a => (Mor.val a z).app t) (Subsite.section_left P)
  right t := congrArg (fun a => (Mor.val a z).app t) (Subsite.section_right P)

def disksOn := (R.incidenceOn U l).seq (R.includeInert U)

def coreIso : SimpIso (R.probeMaps (Subsite.extend (Augmented.forget Y)) z.val)
    ((probes R.origin z.val).maps (inner r R.origin l Y)) where
  to := ((Subsite.evaluate (Augmented.forget Y)).pull (R.disksOn U l)).out _
  inv := ((Subsite.assemble (Augmented.forget Y)).pull (R.disksOn U l)).out _
  left t := Mor.ext fun a _ q =>
    (evalIso U (atShape R.origin l a) (Augmented.forget Y)).right ((t.val a).app q)
  right t := Mor.ext fun a _ q =>
    (evalIso U (atShape R.origin l a) (Augmented.forget Y)).left ((t.val a).app q)

end Faces
end Globes
end
end WeakUnits.Theta.Positive
