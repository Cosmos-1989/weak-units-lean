module
public import WeakUnits.HeightPathComparison

@[expose] public section

/-! # Both endpoints on the untruncated pure source are the original composites -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Native.FreeSource
open Indexed Cells.Plane Cells.Plane.Comparison
variable {n : Nat} {N : System initial.{0} (site n)} {M : System initial.{0} (site (n+1))}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {K : (free (PathCode.paths E).next G).Ends → Type}
    {P : Four.{0}} {R : Pre (siteCat 4)}
variable {A : Fin 2 → Four.{0}} (b : ∀ j, AtThree.FullLabels (A j) R)

abbrev endpoints (f : ∀ j, StrictMap P (A j)) (j : Fin 2) :
    (Site.space (full (nerve₄ P)) R).obj 0 := ((on₄ (f j)).seq (b j)).label

def height₁ (R : Pre (siteCat 4)) (E : (objects O).Ends → Type) :
    Domains (nerve₁ (free₁ E)) (Presents.lower₁ R) (nerve₄ (free₁ E)) R :=
  ((move₁ R (P := free₁ E) (fun _ t => nomatch t)).seq
    (move₂ R (P := free₁ E) (fun _ t => nomatch t))).seq
    (move₃ R (P := free₁ E) (fun _ t => nomatch t))

def height₂ (R : Pre (siteCat 4)) (G : (PathCode.paths E).Ends → Type) :
    Domains (nerve₂ (free₂ G)) (Presents.lower₂ R) (nerve₄ (free₂ G)) R :=
  (move₂ R (P := free₂ G) (fun _ t => nomatch t)).seq
    (move₃ R (P := free₂ G) (fun _ t => nomatch t))

def height₃ (R : Pre (siteCat 4)) (K : (free (PathCode.paths E).next G).Ends → Type) :
    Domains (nerve₃ (free₃ K)) (Presents.lower₃ R) (nerve₄ (free₃ K)) R :=
  move₃ R (P := free₃ K) (fun _ t => nomatch t)

theorem from_one (f : ∀ j, StrictMap (free₁ E) (A j)) (j) :
    (height₁ R E).ends (ends₁ b f) j = endpoints b f j := by
  unfold Domains.ends height₁
  rw [Domains.total_seq,Domains.total_seq]
  exact (congrArg (fun t => (move₃ R (P := free₁ E) (fun _ t => nomatch t)).total.to.app
      ((move₂ R (P := free₁ E) (fun _ t => nomatch t)).total.to.app t))
      (track₁ (b j) (f j) (fun _ t => nomatch t))).trans
    ((congrArg (move₃ R (P := free₁ E) (fun _ t => nomatch t)).total.to.app
      (track₂ (b j) (f j) (fun _ t => nomatch t))).trans
        (track₃ (b j) (f j) (fun _ t => nomatch t)))

theorem from_two (f : ∀ j, StrictMap (free₂ G) (A j)) (j) :
    (height₂ R G).ends (ends₂ b f) j = endpoints b f j := by
  unfold Domains.ends height₂
  rw [Domains.total_seq]
  exact (congrArg (move₃ R (P := free₂ G) (fun _ t => nomatch t)).total.to.app
    (track₂ (b j) (f j) (fun _ t => nomatch t))).trans
      (track₃ (b j) (f j) (fun _ t => nomatch t))

theorem from_three (f : ∀ j, StrictMap (free₃ K) (A j)) (j) :
    (height₃ R K).ends (ends₃ b f) j = endpoints b f j :=
  track₃ (b j) (f j) (fun _ t => nomatch t)

end
end WeakUnits.Theta.Positive.PureSite.Extension
