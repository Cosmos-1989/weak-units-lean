module
public import WeakUnits.DKEnlargements

@[expose] public section

/-! # Recognizing completion maps from all strings and components -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

namespace DwyerKan
open Prolong.Full (axis AxisComplete axis_transport)
open CategoryObject (values values_good morphism)
variable {P : Inner C}

open Multi (Fold Onto OnHoms)
open Multi.OuterStep (obj map η fold unit_homs unit_onto)
open OverConstant (hom_objects rows_of_homs)
variable {U V W : Pre (product (n+1))}


open Tamsamani.Coordinates.Completion (Local between)

def OnTuples (f : Transform X Y) :=
  ∀ {k} (z : Tuple.Points X k) x, HEquiv ((Tuple.induced f z).val x)

theorem tuples_iff (d : CategoryObject P X) (e : CategoryObject P Y) (f : Transform X Y) :
    OnTuples f ↔ FullyFaithful f :=
  ⟨fun h z => h z,fun h {_} z x =>
    (CategoryObject.map_iff d e f z x).mp (on_strings d e h z x)⟩

theorem OnTuples.pull {f : Transform X Y} (h : OnTuples f) (d : Reduced X)
    (e : CategoryObject P Y) : CategoryObject P X := by
  have weak : (Bundle.induced (Split.send d.fibrant e.fibrant f)).Weak :=
    fun {_} z t => HEquiv.cancel_right (HEquiv.of_iso (Split.identify e.fibrant (Tuple.send f z) t))
      ((HEquiv.of_iso (Split.identify d.fibrant z t)).comp (h z t))
  exact ⟨d,(Split.segal_iff d).mp (weak.pull ((Split.segal_iff e.toReduced).mpr e.segal)),
    fun z => (P.respect (Site.object_kan (Tuple.injective d.fibrant z))
      (Site.object_kan (Tuple.injective e.fibrant (Tuple.send f z))) (Tuple.induced f z)
      (h z)).mpr (e.homs _)⟩

structure Completes (f : Transform U V) : Prop where
  source : Reduced U
  target : Fold (n+1) V
  tuples : OnTuples f
  objects : Onto f

namespace Completes
variable {f : Transform U V}

theorem output (c : Completes f) : Input V := ((hom_objects _ _).mp c.target).1

theorem input (c : Completes f) : Input U := OnTuples.pull c.tuples c.source c.output

theorem dk (c : Completes f) : Test c.output f :=
  ⟨(cover_iff _ ((hom_objects _ _).mp c.target).2 f).mpr c.objects, fun z => c.tuples z⟩

theorem restriction (c : Completes f) : Local f := (mapping_iff c.input c.output f).mp c.dk

theorem unit (d : Input U) : Completes (η U) :=
  ⟨d.toReduced,fold (inner d),(tuples_iff d (result d) _).mpr (unit_dk d).2,unit_onto (inner d)⟩

theorem compare (c : Completes f) (g : Transform (obj U) V) (eq : (η U).thenMap g = f) :
    Theory.Pointwise g :=
  (between (fold (inner c.input)) c.target g).mp ((local_pre (local_unit U) g).mp
    (eq.symm ▸ c.restriction))

theorem reverse (c : Completes f) (g : Transform V (obj U)) (eq : f.thenMap g = η U) :
    Theory.Pointwise g :=
  (between c.target (fold (inner c.input)) g).mp ((local_pre c.restriction g).mp
    (eq.symm ▸ local_unit U))

end Completes

end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
