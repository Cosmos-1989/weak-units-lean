module
public import WeakUnits.ContractBend
public import WeakUnits.SaturationEquivalence

@[expose] public section

/-! # A contraction of the saturated identity arrows in the moving-vertex model -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {a b : Nat}

namespace Flow
open Bisimplex (delta)
variable {G H J : SetPre (wreath C)} {X Y Z : Pre delta}

open Bisimplex (row rowMap)
variable {U V : Pasting.Sub (simplex m)} {a : NatMap G H}

namespace Travel
open Repetition (ground)
open Outer (Invertible ob arr)
open Pasting.ComponentsOf (Closed detect)
open Pasting (PartialMap)

open Bisimplex (diag diagMap)
open Bisimplex.Constant (initial fixed)
open Transport (side admits)
open Pasting.Fork (Pair)

open Change (corners tips atTips match_tips withTips alongTips FixedEquiv)
open Pasting (SimpIso)
open Pasting.Arc (fibre)

namespace Bend
open Outer (Tri legMap dom one)
open Pasting.Cylinder (const meet)
variable {T : Pre (wreath C)}

open Pasting.Track (line sat)
open Pasting.Degeneracy (inject)

def active (T : Pre (wreath C)) : Sub (arr (model T)) where
  has := Sound
  stable := by
    intro m n r z h u
    have e : across ((arr (model T)).act r z) u u = across z (u.comp r) (u.comp r) :=
      (arr T).comp u r _
    exact (congrArg (Invertible (ground T)) e).mpr (h _)

def motion (k : SegalFibrant B₀.wreathSystem T) :
    PartialMap (line (active T)) (arr (model T)) where
  val t h := bend k t.1 h t.2
  natural u t h := natural k h u t.2 _

variable (d : SegalFibrant B₀.wreathSystem T)
theorem remains {z : (arr (model T)).obj n} (h : Sound z) (t : Arrow n 1) :
    (one (model T)).saturation.has (bend d z h t) :=
  sat (motion d) z h ((congrArg (one (model T)).saturation.has (starts d h)).mpr
    ((one (model T)).sat _)) t

include d in
theorem marked {z : (arr (model T)).obj n} (h : Sound z) :
    (one (model T)).saturation.has z :=
  (congrArg (one (model T)).saturation.has (ends d h)).mp (remains d h _)

include d in
theorem marked_at {t : (arr T).obj 0} (h : Invertible (ground T) t) :
    (one (model T)).saturation.has (((enter T).val (I C)).app t) := by
  apply marked d
  intro u
  have e : across (((enter T).val (I C)).app t) u u = t :=
    (congrArg ((arr T).act u) (T.ident t)).trans
      ((congrArg (fun f => (arr T).act f t) (show u = Arrow.ident 0 from Arrow.ext fun i h =>
        (Nat.eq_zero_of_le_zero (u.bound i h)).trans (Nat.eq_zero_of_le_zero h).symm)).trans ((arr T).ident t))
  exact (congrArg (Invertible (ground T)) e).mpr h

def Enough (T : Pre (wreath C)) :=
  ∀ {n} (z : (arr (model T)).obj n), (one (model T)).saturation.has z → Sound z

include d in
theorem equivalence (s : Enough T) : HEquiv (inject (one (model T))) := by
  let r := Pasting.Degeneracy.project (one (model T)) (dom (model T))
  refine ⟨r,.of_eq (Pasting.Map.ext fun t => Outer.dom_one t),.step ?_⟩
  exact ⟨fun z t => ⟨_,remains d (s z.val z.property) t⟩,
    fun u z t => Subtype.ext (natural d (s z.val z.property) u t ((active T).stable u (s z.val z.property))),
    fun z => Subtype.ext (starts d (s z.val z.property)),fun z => Subtype.ext (ends d (s z.val z.property))⟩

end Bend

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
