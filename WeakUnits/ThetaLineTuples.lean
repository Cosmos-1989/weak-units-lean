module
public import WeakUnits.ThetaLineUniversal
public import WeakUnits.InnerSegalCompletion

@[expose] public section

/-! # Comparison of strict tuple fibres with the Θ₁ vertex evaluation fibres -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (Theta.wreath (theta 0))}

open Theta.Support (thetaSystem)
open Theta.Positive.Outer (one dom arr ob tri dom_one)
open TupleFrame (enlarge leave)
open Pasting.Degeneracy (inject)

open Theta.Positive (site)
open Theta.Positive.Boundary (closed)
open Theta.Positive.Outer (Tri cod legMap Inverse CompleteSegal)
open Theta.Strings (leg)
open Pasting.Arc (Rel)

open Theta.Positive.Unital.Change (corners tips atTips withTips alongTips FixedEquiv)
open Theta.Positive.Realization
open Theta.Positive.Unital.Mosaic.Flow.Travel (fixed_unit)

def tipsIn (z : Tuple X m) :
    Hom (fibre X z) (asSpace (withTips (present X) (line m) z)) :=
  ⟨fun t => ⟨t.val,funext t.property⟩,fun _ _ _ => rfl⟩

def tipsOut (z : Tuple X m) :
    Hom (asSpace (withTips (present X) (line m) z)) (fibre X z) :=
  ⟨fun t => ⟨t.val,congrFun t.property⟩,fun _ _ _ => rfl⟩

theorem tipsIn_eq (z : Tuple X m) : Invertible (tipsIn z) :=
  ⟨tipsOut z,.refl _,.refl _⟩

theorem match_point (a : (S.obj (line m)).obj k) (i : Fin (m+1)) :
    (read S).res (pair (Delta.point i)) (Delta.ident k) a =
      (tips S (line m)).app a i := (ob S).ident _

theorem match_constant (x : (ob S).obj 0) :
    (read S).res (pair (Delta.ident 0)) (Delta.drop k) x = (ob S).constant x k :=
  congrArg ((ob S).act (Arrow.drop k)) (S.ident x)

def unpackTips (S : Pre (Theta.wreath (theta 0))) (z : (corners S (line m)).obj 0) :
    Hom (asSpace (withTips S (line m) z)) (fibre (read S) (m := m) z) where
  app x := ⟨x.val,fun i => (match_point (S := S) x.val i).trans
    ((congrFun x.property i).trans (match_constant (S := S) (z i)).symm)⟩
  nat _ s t := Subtype.ext (congrArg ((S.obj (line m)).act (ordinal s)) (S.ident t.val)).symm

def packTips (S : Pre (Theta.wreath (theta 0))) (z : (corners S (line m)).obj 0) :
    Hom (fibre (read S) (m := m) z) (asSpace (withTips S (line m) z)) where
  app x := ⟨x.val,funext fun i => (match_point (S := S) x.val i).symm.trans
    ((x.property i).trans (match_constant (S := S) (z i)))⟩
  nat _ s t := Subtype.ext (congrArg ((S.obj (line m)).act (ordinal s)) (S.ident t.val))

theorem unpack_inv (S : Pre (Theta.wreath (theta 0))) (z : (corners S (line m)).obj 0) :
    Invertible (unpackTips S (m := m) z) :=
  ⟨packTips S z,.refl _,.refl _⟩

end Line

end
end WeakUnits.Rezk.Kan.Basis
