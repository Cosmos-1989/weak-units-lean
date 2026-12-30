module
public import WeakUnits.InnerBinaryPositions

@[expose] public section

/-! # A positioned cut has the prescribed labelled total -/
namespace WeakUnits.Cells.Native.RootGraph
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
open Theta.Positive Theta.Positive.Rect Theta.Collapse
open Family.Mark Native.String
variable {B T : Type} {n d : Nat} {S : Signature B d}
    {i j : Fin 4} {a b c : B} {A : Layer S} {E : T → T → Type}
noncomputable section

namespace Frame
variable {P Q : Profile n} {N : System A.next (site n)} {h : d < 4}
    {u v w z : A.X a} {e : A.Ends} (F : Frame (grow h N) E)

def insideTotal (t : T) : Sigma (headLayer N).X :=
  peel N (topGlobe n).obj (F.read t)

theorem total_place (t : Cut (headLayer N)) : F.insideTotal (F.place t) = t.total := by
  rcases t with ⟨i,a,b,c,p,x,y⟩
  change F.insideTotal (F.place (root p x y)) = _
  unfold insideTotal
  cases p with
  | low p =>
    erw [F.placed_low p x y,F.binary]
    simp only [Cut.total, root]
    change peel _ _ ⟨_,mul p (bead (N := N) x) (bead (N := N) y)⟩ = _
    rw [bead_mul (N := N)]
    rfl
  | top t =>
    obtain rfl : i = ⟨d,h⟩ := Fin.ext t
    erw [F.placed_high x y,pair,F.value,total_bin]
    rfl

theorem total_one (r : P.large) (x : (N.atShape P.shape).X e) :
    F.insideTotal (F.draw P.one (Profile.single r) (bead (N := N) x)) = ⟨e,total N P x⟩ := by
  erw [insideTotal,F.value,total_bead]
  rfl

def suspended (r : P.large) (q : Q.large)
    (f : (theta n).hom P.shape Q.shape) (p : (site n).has f)
    (k : (Support.thetaSystem n).active f) (s : (N.atShape Q.shape).X e) :
    E (F.draw P.one (Profile.single r) (bead (N := N) ((N.pull f p).val _ s)))
      (F.draw Q.one (Profile.single q) (bead (N := N) s)) := by
  rw [← String.up (N := N) h s f p]
  exact F.refine (Profile.single r) (Profile.single q) (Strings.up f) (up_mem p)
    ⟨⟨rfl,rfl⟩,fun _ _ _ => k⟩ (bead (N := N) s)

end Frame
end
end WeakUnits.Cells.Native.RootGraph
