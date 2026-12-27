module
public import WeakUnits.InitialWindow

@[expose] public section

/-! # Displacement realizes a chain of functors on the category of vertical divisions -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

variable {f : Subst G K}

namespace Division
variable (d : Division x) (s : Slide f x)

def mappedBy (f : Subst G K) : Division (f.act x) :=
  ⟨d.shape,d.size,f.strip d.labels,(f.on_total d.labels).trans (congrArg f.act d.value)⟩

def startIndex := d.coordinates.comp (d.cuts.atStartIndex s)

theorem startIndex_inc : Increasing (d.startIndex s) :=
  fun _ _ _ _ t => d.cuts.increases s (d.increasing _ _ _ _ t)

theorem startIndex_all (r : Nat) :
    Runs.Occurs (d.startIndex s) r ↔ (d.cuts.prism s (.point (area x))).mark r := by
  constructor
  · rintro ⟨i,h,rfl⟩
    exact d.cuts.atStart s (d.hit i h)
  intro p
  obtain ⟨i,h,q⟩ := (show d.cuts.selected s (.point (area x)) r from p).1
  refine ⟨i,h,?_⟩
  change d.cuts.initial s (d.idx i h) = r
  exact (congrArg (d.cuts.initial s) q).trans (d.cuts.toStart s p)

def sweep (s : Slide f x) (w : Window) :
    Ordinary.Fun (category x) (category (f.act x)) where
  obj d := (d.cuts.prism s w).realize
  map h := ⟨((inclusion h.down).prism s (v := w) (w := w) ⟨Nat.le_refl _,Nat.le_refl _⟩).refines⟩
  one _ := rfl
  mul _ _ := rfl

theorem sweep_start : (sweep s (.point (area x))).obj d = d.mappedBy f := by
  apply CutChain.recognize (a := d.cuts.prism s (.point (area x))) (d.mappedBy f)
    (d.startIndex s) (d.startIndex_inc s) (d.startIndex_all s)
  intro i
  have p := d.cuts.initialAt s (d.hit _ (Nat.le_of_lt i.isLt)) (d.hit _ i.isLt)
    (Nat.le_of_lt (d.increasing.step i))
  refine p.trans ?_
  rw [CutChain.old,d.reads (Nat.lt_succ_self i.val) i.isLt]
  exact congrArg (fun v => cell (f.act v)) (portion_one d.labels i.isLt)

def sweep_change {w v : Window} (q : Window.Sub w v) : Bar.Change (sweep s w) (sweep s v) :=
  ⟨fun d => ⟨((d.cuts.includes_self).prism s q).refines⟩,fun _ => rfl⟩

def end_change : Bar.Change (Bar.fix (K := category (f.act x)) (category x)
    (d.cuts.cone s).realize) (sweep s (.both 0)) :=
  ⟨fun a => ⟨(d.cuts.common s a.cuts).refines⟩,fun _ => rfl⟩

end Division

end Panel

end
end WeakUnits.Cells.Plane
