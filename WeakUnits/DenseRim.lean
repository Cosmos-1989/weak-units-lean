module
public import WeakUnits.RimSuspension

@[expose] public section

/-! # Top truncation tested on a dense family of objects in every dimension -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Disk
open Action (hom atPair pairFor pair_iff)
open Pasting (Truncated SimpIso)
variable {I : Type} {α : I → (ob X).obj 0} {S : Support C} {a b : (ob X).obj 0}

variable {T : Pre (theta (n+2))} {β : I → (ob (C := theta (n+1)) T).obj 0}

theorem higher (k : SegalFibrant (Support.thetaSystem (n+2)) T) (d : DK.Dense β)
    (v : ∀ i j, (topRim n).ZeroFibres (hom T (β i) (β j))) :
    (topRim (n+1)).ZeroFibres T := by
  apply (topRim (n+1)).check_components k.injective
  intro t
  obtain ⟨i,j,u,g⟩ := moved (S := Support.thetaSystem (n+1)) (x := (Collapse.topGlobe (n+1)).obj) k d t
  exact ⟨u.val,g,(lower (topRim n) (topRim (n+1)) (fun _ => rfl) u).truncated (v i j _)⟩

variable {T : Pre (theta 1)} {β : I → (ob (C := theta 0) T).obj 0}

theorem first_face :
    (topRim 0).face false = Strings.source (theta 0).pt := point_one rfl

theorem second_face :
    (topRim 0).face true = Strings.target (theta 0).pt := point_one rfl

variable {a b : (ob (C := theta 0) T).obj 0} (u : Action.Vertex T a b)

def bottom : SimpIso ((topRim 0).fibre T ((topRim 0).wallOf (X := T) u.val)) (Action.space T a b) where
  to :=
    { app := fun t => ⟨t.val,by
        have z (i) : (T.act ((topRim 0).face i)).app t.val =
            (ob T).constant ((T.act ((topRim 0).face i)).app u.val) _ := t.property i
        have r := z false
        have s := z true
        rw [first_face] at r
        rw [second_face] at s
        exact ⟨r.trans (congrArg (fun v => (ob T).constant v _) (Action.vertex_src u)),
          s.trans (congrArg (fun v => (ob T).constant v _) (Action.vertex_dst u))⟩⟩
      natural := fun _ _ => Subtype.ext rfl }
  inv :=
    { app := fun t => ⟨t.val,fun i => by
        change (T.act ((topRim 0).face i)).app t.val =
            (ob T).constant ((T.act ((topRim 0).face i)).app u.val) _
        cases i
        · rw [first_face]
          exact t.property.1.trans (congrArg (fun v => (ob T).constant v _) (Action.vertex_src u).symm)
        rw [second_face]
        exact t.property.2.trans (congrArg (fun v => (ob T).constant v _) (Action.vertex_dst u).symm)⟩
      natural := fun _ _ => Subtype.ext rfl }
  left _ := rfl
  right _ := rfl

theorem lowest (k : SegalFibrant (Support.thetaSystem 1) T) (d : DK.Dense β)
    (v : ∀ i j, Truncated (Action.space T (β i) (β j))) :
    (topRim 0).ZeroFibres T := by
  apply (topRim 0).check_components k.injective
  intro t
  obtain ⟨i,j,w,g⟩ := moved (S := Support.thetaSystem 0) (x := (theta 0).pt) k d t
  exact ⟨w.val,g,(bottom w).truncated (v i j)⟩

end Disk
end
end Outer

end Positive
end WeakUnits.Theta
