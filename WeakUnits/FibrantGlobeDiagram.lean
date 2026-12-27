module
public import WeakUnits.GlobeComma
public import WeakUnits.FibrantAugmentation

@[expose] public section

/-! # The inert globe diagram of an injectively fibrant positive presheaf -/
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

def fullSite (W : Wide C) : Subsite W := ⟨fun _ => True,trivial⟩

def forward (W : Wide C) : Index W (fullSite W).arrows where
  obj x := ⟨x,trivial⟩
  map f := f
  ident _ := rfl
  comp _ _ := rfl
  keep k := k

theorem full_fibrant (k : Fibrant P) : Fibrant (P.pull (fullSite W).root) := by
  intro Q T a i w b
  obtain ⟨c,e⟩ := k (a.pull (forward W)) (fun _ => i _) (fun _ => w _) (b.pull (forward W))
  exact ⟨c.pull (fullSite W).root,congrArg (fun m => Mor.pull m (fullSite W).root) e⟩

theorem closed (R : Faces W) (l : Hereditary W) : Augmented.Closed R.system (fullSite W) :=
  ⟨R.mem,l,fun _ _ _ => trivial⟩

theorem values_fibrant (R : Faces W) (l : Hereditary W) (k : Fibrant P) :
    Fibrant (R.values P) :=
  Augmented.inner_fibrant (R.closed l) R.origin (fun _ _ => trivial)
    (Augmented.extend_fibrant (full_fibrant k))

theorem transport {Q : Space W} (a : Mor P Q) (k : ∀ x, KanObject (P.obj x))
    (l : ∀ x, KanObject (Q.obj x)) (w : a.Weak) :
    HEquiv ((R.cone P).val x) ↔ HEquiv ((R.cone Q).val x) := by
  have d : (Ran.map R.disks.root ((a.pull R.forget).pull R.disks.root)).Weak :=
    Ran.map_weak _ (fun t => k t.val) (fun t => l t.val) (fun t => w t.val)
  have e := Ran.unit_natural R.disks.root (a.pull R.forget)
  constructor
  · intro h
    apply HEquiv.cancel_left (w x)
    change HEquiv (((a.pull R.forget).seq (Ran.unit R.disks.root _)).val x)
    rw [← e]
    exact h.comp (d x)
  intro h
  apply HEquiv.cancel_right (d x)
  change HEquiv (((Ran.unit R.disks.root (P.pull R.forget)).seq (Ran.map _ _)).val x)
  rw [e]
  exact (w x).comp h

end Faces

theorem coherent_iff (d : Nat) {P : Space (site d)} {Z : Simp} (B : Boundary P Z)
    (k : Fibrant P) (x : (theta d).Obj) :
    HEquiv (((levels d).cone P).val x) ↔ HEquiv (limit d B x).read.map :=
  (Faces.iff_cone ((levels d).values_fibrant (hereditary d) k)).symm.trans
    (Presentation.equiv d B x)

end Globes
end
end WeakUnits.Theta.Positive
