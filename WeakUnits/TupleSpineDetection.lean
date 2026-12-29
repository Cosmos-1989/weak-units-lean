module
public import WeakUnits.SplitTupleFibres

@[expose] public section

/-! # The Segal condition is equivalent to testing all prescribed tuples -/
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

namespace Split

def ByTuples (X : Pre (delta C)) : Prop :=
  ∀ {n} (z : Tuple.Points X n) x, HEquiv ((Tuple.segal X z).val x)

theorem labels_equiv (h : Reduced X) (n) (x) :
    HEquiv (Fixed.labels (rows X) n x) :=
  Pasting.Families.equiv (f := fun _ : Fin (n+1) => Fixed.constant (rows X) x)
    (fun _ => h.zero x) (fun _ => Site.object_kan h.fibrant _)
    (fun _ => Site.object_kan h.fibrant _)

theorem by_tuples (h : Reduced X) :
    ByTuples X ↔ Segal (rows X) := by
  refine ⟨?_,fun d {_} z x => Tuple.segal_equiv h.fibrant d z x⟩
  intro d n x
  let u := Fixed.labels (rows X) n x
  let f := ((forget X).val (n,x)).thenMap (read (rows X) n x)
  have e : ∀ {k} (t : ((obj X).obj (n,x)).obj k), (Tuple.projectNodes X n x).app
      (f.app t) = u.app (((project X).val (n,x)).app t) := fun t => t.meet
  apply HEquiv.cancel_left (pointwise h.fibrant h.zero (n,x))
  apply Pasting.MappingPath.by_fibres (f := f) (g := u) ((project X).val (n,x))
    (Tuple.projectNodes X n x) e (projection_kan h.fibrant _) (Tuple.project_kan h.fibrant _ _)
    (Pasting.Families.kan fun _ => Site.object_kan h.fibrant _)
    (Pasting.Families.kan fun _ => Site.object_kan h.fibrant _) (labels_equiv h n x)
  intro z
  apply HEquiv.cancel_right (HEquiv.of_iso (Tuple.separate X z x))
  exact (HEquiv.of_iso (identify h.fibrant z x)).comp (d z x)

def edgeMap (h : InjectiveFibrant X) (z : Tuple.Points X n) :
    Transform ((Bundle.rows (family h)).links z) (Tuple.links X z) :=
  Assembly.gather fun i =>
    (Assembly.project (fun i => Bundle.fibre (family h) (Tuple.edge z i)) i).thenMap
      (out h (Tuple.edge z i))

theorem edge_equiv (h : InjectiveFibrant X) (z : Tuple.Points X n) (x) :
    HEquiv ((edgeMap h z).val x) :=
  Pasting.Families.equiv (f := fun i => (identify h (Tuple.edge z i) x).to)
    (fun i => HEquiv.of_iso (identify h (Tuple.edge z i) x))
    (fun i => (Bundle.rows (family h)).kan (Tuple.edge z i) x)
    (fun i => Site.object_kan (Tuple.injective h (Tuple.edge z i)) x)

theorem edge_square (h : InjectiveFibrant X) (z : Tuple.Points X n) :
    ((Bundle.rows (family h)).spine z).thenMap (edgeMap h z) =
      (out h z).thenMap (Tuple.segal X z) := rfl

theorem segal_iff (h : Reduced X) :
    (Bundle.rows (family h.fibrant)).Segal ↔ Segal (rows X) := by
  rw [← by_tuples h]
  have c {n} (z : Tuple.Points X n) x :
      HEquiv (((Bundle.rows (family h.fibrant)).spine z).val x) ↔
        HEquiv ((Tuple.segal X z).val x) := by
    have a := HEquiv.of_iso (identify h.fibrant z x)
    have b := edge_equiv h.fibrant z x
    exact ⟨fun e => HEquiv.cancel_left a (e.comp b),
      fun e => HEquiv.cancel_right b (a.comp e)⟩
  exact ⟨fun d {_} z x => (c z x).mp (d z x),fun d {_} z x => (c z x).mpr (d z x)⟩

end Split

end
end WeakUnits.Theta.Positive.Rect.Algebra
