module
public import Geometry.TerminalPrism
public import Geometry.EndpointMappingSpace

@[expose] public section

/-! # Minimum of two simplex parameters and the boundary values of a directed contraction -/

namespace WeakUnits.Geometry.Localization.TerminalPrism
open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Tamsamani (Delta)
open Large (encode decode simplex delta)
open Joyal.Alternating (cut cut_comp cut_map)
open Joyal.Prism (atPoint endAt stamp)
open Rectangular (pairVertices MappingSpace Maps Fixed evaluateSimplex evaluate_fixed)
variable {X Y : SSet.{1}} {x t : X _⦋0⦌} {n k : ℕ}

abbrev Time (n : ℕ) := (Δ[1] : SSet.{1}) _⦋n⦌

def level (j : Fin 2) (n : ℕ) : Time n := encode (stamp j n)

def meet (a b : Time n) : Time n :=
  encode ⟨fun i => min ((decode a).app i) ((decode b).app i),
    fun i j h => min_le_min ((decode a).mono i j h) ((decode b).mono i j h)⟩

theorem meet_zero (a : Time n) : meet a (level 0 n) = level 0 n := by
  apply congrArg (encode (k := n))
  exact Delta.ext fun i => min_eq_right (Fin.zero_le _)

theorem zero_meet (a : Time n) : meet (level 0 n) a = level 0 n := by
  apply congrArg (encode (k := n))
  exact Delta.ext fun i => min_eq_left (Fin.zero_le _)

theorem meet_one (a : Time n) : meet a (level 1 n) = a := by
  refine Eq.trans ?_ (Large.encode_decode a)
  apply congrArg (encode (k := n))
  exact Delta.ext fun i => min_eq_left (Fin.le_last _)

theorem one_meet (a : Time n) : meet (level 1 n) a = a := by
  refine Eq.trans ?_ (Large.encode_decode a)
  apply congrArg (encode (k := n))
  exact Delta.ext fun i => min_eq_right (Fin.le_last _)

abbrev point (x : X _⦋0⦌) (n : ℕ) := cut X (Delta.drop n) x

theorem at_zero (p : TerminalPrism X t) (z : X _⦋n⦌) :
    p.move.app (op ⦋n⦌) (level 0 n,z) = z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app p.start _) z

theorem at_one (p : TerminalPrism X t) (z : X _⦋n⦌) :
    p.move.app (op ⦋n⦌) (level 1 n,z) = point (X := X) t n :=
  ConcreteCategory.congr_hom (NatTrans.congr_app p.finish _) z

theorem at_terminal (p : TerminalPrism X t) (a : Time n) :
    p.move.app (op ⦋n⦌) (a,point (X := X) t n) = point (X := X) t n := by
  have e := p.fixed
  rw [atPoint,← Rectangular.sigma_drop] at e
  have w := congrArg (cut X (decode a)) e
  rw [← cut_map,cut_comp] at w
  have q : cut (Δ[1] : SSet.{1}) (decode a) (encode (Delta.ident 1)) = a :=
    Large.encode_decode a
  have r : cut (Δ[1] ⊗ X) (decode a) (encode (Delta.ident 1),point (X := X) t 1) =
      (a,point (X := X) t n) := Prod.ext q (cut_comp (decode a) (Delta.drop 1) t)
  rw [r] at w
  exact w

end
end WeakUnits.Geometry.Localization.TerminalPrism
