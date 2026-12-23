module
public import WeakUnits.SeedInduction
public import WeakUnits.GeneratorClasses

@[expose] public section

/-! # A family of generators on the pure site is attached only along its lower globular boundaries -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

theorem empty_closed : Closed (P := P) (fun _ => False) := fun _ _ _ h => h
abbrev skeletonOf (P : SetPre (siteCat n)) := sections (empty_closed (P := P))

theorem on_skeleton (s : P.obj a) : (skeletonOf P).has s ↔ a ≠ (siteCat n).pt ∧ low n a :=
  ⟨fun h => ⟨h.1,Classical.byContradiction h.2⟩,fun h => ⟨h.1,fun t => t h.2⟩⟩

def AtomicFamily (D : Cell P → Prop) := ∀ ⦃p⦄, D p → Presentation p → False

namespace AtomicFamily
variable {D : Cell P → Prop} (d : AtomicFamily D)

theorem shape (d : AtomicFamily D) {s : P.obj a} (h : ¬ low n a) (k : D (total h s)) :
    a = peak n := by
  apply high_globe _ h
  exact Classical.byContradiction fun e => d k ⟨a,h,e,s,rfl⟩

include d in
theorem closed : Closed D := by
  intro p q e h
  cases e with
  | @part a b u v s f k =>
    obtain rfl : b = peak n := d.shape v h
    obtain ⟨rfl,r⟩ := only_top f u
    exact (k ((eq_of_heq r).symm ▸ (system n).active_id _)).elim

theorem cell (i : Subtype D) : (sections d.closed).has i.val :=
  ⟨peak_real _,fun _ => (congrArg D (total_peak _)).mpr i.property⟩

def globes : Site.Globes (skeletonOf P) (sections d.closed) ((bound n).sk (peak n))
    (Subtype D) where
  atCell i := yoneda P i.val
  old s h := ⟨h.1,fun k => (h.2 k).elim⟩
  land i f := (sections d.closed).stable f (d.cell i)
  boundary i f := (on_skeleton _).trans
    ⟨fun h => (skeleton f (peak_real n)).mpr h.2,fun h =>
      ⟨source_real f (peak_real n),(skeleton f (peak_real n)).mp h⟩⟩
  cover := by
    intro a s h k
    have t : ¬ low n a := fun l => k ((on_skeleton _).mpr ⟨h.1,l⟩)
    obtain rfl := d.shape t (h.2 t)
    exact ⟨⟨s,(congrArg D (total_peak s)).mp (h.2 t)⟩,(siteCat n).unit (peak n),P.ident s⟩
  separate := by
    intro a i j f g l r h
    have t : ¬ low n a := fun e => l ((skeleton f (peak_real n)).mpr e)
    obtain ⟨rfl,q⟩ := only_top f t
    have u := eq_of_heq (only_top (n := n) (a := peak n) g t).2
    have v := eq_of_heq q
    subst f g
    have eq : i = j := Subtype.ext ((P.ident i.val).symm.trans (h.trans (P.ident _)))
    cases eq
    rfl

end AtomicFamily

end Term

end
end WeakUnits.Theta.Positive.PureSite
