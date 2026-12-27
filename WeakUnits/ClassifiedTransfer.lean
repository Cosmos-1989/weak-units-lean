module
public import WeakUnits.ClassifiedGlobes

@[expose] public section

/-! # Transfer of fixed-boundary classification along objectwise equivalences -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}
variable {C : Cat} {S : Support C} {x z w : C.Obj} {X Y : Pre C}
    {r : GlobeFaces S z w} {e : Bool → (X.obj z).obj 0} {v : I → (X.obj w).obj 0}

open Augmented

def post (S : Support C) (w : C.Obj) (f : Transform X Y) :
    Map (space (S.proper w) X) (space (S.proper w) Y) :=
  ⟨fun b => b.post (f.level _),fun t b => Site.Label.ext fun g h =>
    (f.val _).natural t (b.val g h)⟩

def outerMap (pt : S.globe C.pt) (f : Transform X Y) : Mor (outer pt X) (outer pt Y) :=
  ⟨fun g => f.val g.val,fun h _ => f.natural h⟩

theorem post_equiv (pt : S.globe C.pt) (g : S.globe w) (f : Transform X Y)
    (k : InjectiveFibrant X) (l : InjectiveFibrant Y) (d : ∀ t, HEquiv (f.val t)) :
    HEquiv (post S w f) := by
  have square : (post S w f).thenMap (Wall.ordinary pt g Y).to =
      (Wall.ordinary pt g X).to.thenMap ((outerMap pt f).out (Wall.probes pt w)) := by
    apply Map.ext
    intro m t
    exact Mor.ext fun u _ v => ((f.val u.val).natural v.2 _).symm
  apply HEquiv.cancel_right (HEquiv.of_iso (Wall.ordinary pt g Y))
  rw [square]
  exact (HEquiv.of_iso (Wall.ordinary pt g X)).comp
    (Mor.out_equiv (a := outerMap pt f) (fun _ => d _) (outer_fibrant pt k) (outer_fibrant pt l) _)

theorem transfer (pt : S.globe C.pt) (g : S.globe w) (f : Transform X Y)
    (k : InjectiveFibrant X) (l : InjectiveFibrant Y) (d : ∀ t, HEquiv (f.val t))
    (p : Agrees S X e) (c : onPair s r X e v) :
    onPair s r Y (fun i => (f.val z).app (e i)) (fun j => (f.val w).app (v j)) := by
  obtain ⟨b,a⟩ := boundary r p
  have h (i) : ((post S w f).app b).val _ (side r i) = (f.val z).app (e i) :=
    congrArg (f.val z).app (a i)
  apply (onPair_iff r h).mpr
  exact ((onPair_iff r a).mp c).send
    (Pasting.Over.equiv (f := f.val w) (g := post S w f) _ _
      (fun t => Site.Label.ext fun u _ => (f.natural u t).symm) rfl
      (evaluate_fib k _) (evaluate_fib l _) (space_kan k _) (space_kan l _)
      (d w) (post_equiv pt g f k l d)) (fun _ => rfl)

end Classified

end
end WeakUnits.Theta.Indexed
