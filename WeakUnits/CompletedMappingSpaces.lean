module
public import WeakUnits.CoproductCompletions
public import WeakUnits.ProductCompletions
public import WeakUnits.ReflectedMappingTests

@[expose] public section

/-! # The mapping spaces on completed category objects -/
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


namespace Derived
open Assembly (fullProd fullSum gather project includeSum)
open Pasting.Families (pi)
open Rezk.Kan.Enriched.Reflection (out_equiv)
variable {I : Type} {R S : I → Pre (product (n+1))}

abbrev maps (U V : Pre (product (n+1))) := (obj U).maps (obj V)
abbrev pre (f : Transform U V) (W : Pre (product (n+1))) : Map (maps V W) (maps U W) :=
  (map f).into (obj W)
abbrev post (f : Transform V W) (U : Pre (product (n+1))) : Map (maps U V) (maps U W) :=
  (map f).out (obj U)

theorem kan (U : Pre (product (n+1))) (e : Input V) : KanObject (maps U V) :=
  Entire.mapping_kan _ (fold (inner e)).injective

theorem replace_source (U : Pre (product (n+1))) (e : Input V) :
    TrivialFibration ((η U).into (obj V)) := universal U (fold (inner e))

theorem pre_equiv (d : Input U) (e : Input V) (k : Input W)
    {f : Transform U V} (h : Test e f) : HEquiv (pre f W) :=
  Entire.into_equiv ((completion_iff d e f).mp h) (fold (inner k)).injective

theorem post_equiv (U : Pre (product (n+1))) (e : Input V) (k : Input W)
    {f : Transform V W} (h : Test k f) : HEquiv (post f U) :=
  out_equiv ((completion_iff e k f).mp h) (fold (inner e)).injective (fold (inner k)).injective _

theorem interchange {A B X Y : Pre C} (f : Transform A B) (g : Transform X Y) :
    (f.into X).thenMap (g.out A) = (g.out B).thenMap (f.into Y) := rfl

theorem pre_post {T : Pre (product (n+1))} (f : Transform U V) (g : Transform W T) :
    (pre f W).thenMap (post g U) = (post g V).thenMap (pre f T) :=
  interchange (map f) (map g)

def projectAll {E : I → Pre C} (T : Pre C) :
    SimpIso (T.maps (fullProd E)) (pi fun i => T.maps (E i)) where
  to := ⟨fun z i => z.thenMap (project E i), fun _ _ => rfl⟩
  inv := ⟨fun r => gather r,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

end Derived
end DwyerKan
end
end WeakUnits.Theta.Positive.Rect.Algebra
