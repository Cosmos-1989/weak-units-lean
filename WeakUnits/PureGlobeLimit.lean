module
public import WeakUnits.FibrantGlobeDiagram

@[expose] public section

/-! # The intrinsic Segal test on the full subsite of pure shapes -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}
variable {R : Faces W} {g b : C.Obj} {S : Shape C}
open Boundary (SpaceEdge)

namespace Faces
open Augmented (faces)
variable (R : Faces W) (U : Subsite W)

def includeInert : Index (faces U R.system).arrows U.arrows where
  obj x := x
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep k := R.mem _ k

def incidenceOn (l : ∀ x, R.system.globe x → U.mem x) :
    Index R.disks.arrows (faces U R.system).arrows :=
  (faces U R.system).narrow R.disks.root (fun t => l _ t.property)

def segalOn (l : ∀ x, R.system.globe x → U.mem x) (Y : Space U.arrows) :=
  Mor.Weak (Ran.unit (R.incidenceOn U l) (Y.pull (R.includeInert U)))

variable {R U} {l : ∀ x, R.system.globe x → U.mem x}

theorem from_all {Y : Space U.arrows}
    (d : ∀ x, U.mem x → HEquiv ((R.cone (Subsite.extend Y)).val x)) :
    R.segalOn U l Y := by
  refine Mor.density_of_inverse _ ?_ ?_
    ((faces U R.system).restrict_dense R.disks.root (fun t => l _ t.property) d)
      (a := (Subsite.assemble Y).pull (R.includeInert U))
      (b := (Subsite.evaluate Y).pull (R.includeInert U))
  · exact congrArg (fun f => Mor.pull f (R.includeInert U)) (Subsite.section_left Y)
  exact congrArg (fun f => Mor.pull f (R.includeInert U)) (Subsite.section_right Y)

theorem to_all {Y : Space U.arrows} (s : R.segalOn U l Y)
    (x : C.Obj) (p : U.mem x) : HEquiv ((R.cone (Subsite.extend Y)).val x) := by
  have e := Mor.density_of_inverse (R.incidenceOn U l)
    (a := (Subsite.evaluate Y).pull (R.includeInert U))
    (b := (Subsite.assemble Y).pull (R.includeInert U))
    (congrArg (fun f => Mor.pull f (R.includeInert U)) (Subsite.section_right Y))
    (congrArg (fun f => Mor.pull f (R.includeInert U)) (Subsite.section_left Y)) s
  let a : (faces U R.system).cat.Obj := ⟨x,p⟩
  exact HEquiv.cancel_right (HEquiv.of_iso ((faces U R.system).baseChange R.disks.root
    (fun t => l _ t.property) a (R.values (Subsite.extend Y)))) (e a)

end Faces

def Segal {d : Nat} (P : Space (site d)) := Mor.Weak ((levels d).cone P)

def PureSegal {d : Nat} (Y : Space (PureSite.arrows d)) :=
  (levels d).segalOn (PureSite.region d) (Rect.pure_globe d) Y

end Globes
end
end WeakUnits.Theta.Positive
