module
public import WeakUnits.InitialFork

@[expose] public section

/-! # The first outer horn on a degenerate edge reduces to its smaller faces -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}

theorem branch_law (m : Nat) (Z : Space.{1} 1) :
    ((double m Z).comp (forget (forkEdge m) (incl (fork m)) Z)).comp (shrink m Z) =
      double m Z := by
  have e : (branch m).comp ((incl (fork m)).comp (rowMap (dup 0))) = Hom.id _ :=
    Hom.ext fun t => congrArg t.comp (dup_low 0)
  have j : restrict ((branch m).comp ((incl (fork m)).comp (rowMap (dup 0)))) Z =
      Hom.id (MapSpace (row m) Z) := congrArg (fun a => restrict a Z) e
  exact congrArg (fun f => Hom.comp f (double m Z)) j

theorem fork_trivial (m : Nat) (d : CSS.Complete Z) :
    Trivial (forget (forkEdge m) (incl (fork m)) Z) := by
  let f := forget (forkEdge m) (incl (fork m)) Z
  have k : FibreMap f := fibre _ (fun _ _ _ _ h => Subtype.ext h) d.fibrant
  obtain ⟨b,h⟩ := collapse m d (Hom.id _)
  have j := h.post (f.comp (shrink m Z))
  have u : (b.comp (double m Z)).comp (f.comp (shrink m Z)) = b.comp (double m Z) :=
    congrArg (Hom.comp b) (branch_law m Z)
  rw [u] at j
  apply k.trivial (shrink m Z)
  · exact fun x => (h.trans j.symm).pre x
  change Homotopic ((shrink m Z).comp (forget (forkEdge m) (incl (fork m)) Z)) _
  rw [recovers]
  exact .refl _

theorem cancel (a : Hom (row 1) A) (i : Hom A B) {j : Hom B D}
    (m : Mono j) (d : CSS.Complete Z)
    (h : Trivial (forget a i Z)) (w : Trivial (forget a (i.comp j) Z)) :
    Trivial (forget (a.comp i) j Z) := by
  have t : Invertible (forget (a.comp i) j Z) := h.invertible.cancel_right w.invertible
  obtain ⟨s,l,r⟩ := t
  exact (fibre _ m d.fibrant).trivial s (fun x => l.pre x) r.symm

end Pin

end MG

end
end WeakUnits.Rezk.Kan
