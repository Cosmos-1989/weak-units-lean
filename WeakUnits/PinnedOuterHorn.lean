module
public import WeakUnits.OuterFaceRanks

@[expose] public section

/-! # The outer horn with a degenerate first edge is a trivial restriction -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}
namespace Faces
variable {d j : Nat}

theorem expansion (m : Nat) : Expansion (forkEdge (m+1)) (initial m) (cells m) where
  mono _ _ _ _ e := by
    have h := congrArg Subtype.val e
    exact Subtype.ext h
  edge := edge
  old h _ _ t := old h t
  new h _ _ t := fresh h t
  unique := by
    rintro n s r ⟨u,h,l,rfl⟩ ⟨v,g,t,rfl⟩ p k a b f w
    obtain ⟨rfl,rfl⟩ := unique (s := a) (t := b) h g f (congrArg Subtype.val w)
    exact ⟨rfl,rfl⟩
  covers := covers

end Faces

theorem horn_trivial (d : CSS.Complete Z) (m : Nat) :
    Trivial (forget (hornEdge m) (incl (horn m)) Z) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have v : Trivial (forget (forkEdge (m+1)) (Faces.initial m) Z) := by
      apply (Faces.expansion m).trivial
      rintro n s ⟨u,h,l,rfl⟩
      exact ih n l
    exact cancel (forkEdge (m+1)) (Faces.initial m) (j := incl (horn m)) (fun _ _ _ _ h => Subtype.ext h) d v
      (fork_trivial (m+1) d)

end Pin

end MG

end
end WeakUnits.Rezk.Kan
