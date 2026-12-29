module
public import WeakUnits.DiagonalGridLifts
public import WeakUnits.EndKan
public import WeakUnits.RowFunctorial

@[expose] public section

/-! # Injective fibrancy of the right adjoint on a Kan complex -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Tamsamani Transfer
open Tamsamani.Coordinates (ordinal)
open Rezk.Kan (Fibrant)
open Rezk.Kan
open Enriched (asSpace)
open Embedding (diagonal horizontalOp)
variable {U V : Space.{0} 1}

def ungrid (f : Tamsamani.Hom (grid X) (grid Y)) : Transform X Y where
  val a :=
    { app := fun x => f.app (p := (a,())) x
      natural := by
        intro b c t x
        exact (congrArg (fun v => f.app (p := (a,())) (k := b) v)
          (congrArg ((X.obj a).act t) (X.ident x).symm)).trans
          ((f.nat (horizontalOp (Delta.ident a)) (Coordinates.simplex t) x).trans
            (congrArg ((Y.obj a).act t) (Y.ident _))) }
  natural := by
    intro a b k u x
    exact (congrArg (fun v => f.app (p := (a,())) (k := k) v)
      ((X.obj a).ident ((X.act u).app x)).symm).trans
      ((f.nat (horizontalOp (Coordinates.simplex u)) (Delta.ident k) x).trans
        ((Y.obj a).ident _))

open Positive.Row (replace replace_mono replace_fibrant replace_equiv)

theorem injective_box (h : KanObject K) : InjectiveFibrant (box K) := by
  obtain ⟨g,r⟩ := grid_extension (replace_mono (box K)) (replace_equiv _) h (Transform.id _)
  have e : (replace (box K)).thenMap (ungrid g) = Transform.id _ := congrArg ungrid r
  intro A B i m w u
  obtain ⟨f,s⟩ := replace_fibrant (X := box K) (fun _ => Functions.object h)
    i m w (u.thenMap (replace (box K)))
  exact ⟨f.thenMap (ungrid g),(congrArg (fun y => Transform.thenMap y (ungrid g)) s).trans
    (congrArg (Transform.thenMap u) e)⟩

end Total
end
end WeakUnits.Theta.Bisimplex
