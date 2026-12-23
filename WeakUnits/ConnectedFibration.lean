module
public import WeakUnits.AcyclicFibres
public import WeakUnits.FibreBaseChange
public import WeakUnits.VerticalComponents

@[expose] public section

/-! # Contractibility of the fibre over a single vertex of a connected base -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

open Arc (fibre)

theorem point_acyclic (y : Y.obj 0) : Acyclic (fibre (identity Y) y).toSimp := by
  intro L W b
  refine ⟨⟨fun _ => ⟨Y.constant y _,rfl⟩,fun u _ => Subtype.ext (Y.constant_natural y u).symm⟩,
    fun t h => Subtype.ext ?_⟩
  exact (show (b.val t h).val = Y.constant y _ from (b.val t h).property).symm

theorem id_kan (Y : Simp) : KanFibration (identity Y) :=
  fun _ _ _ b e => ⟨b,e.symm,rfl⟩

theorem trivial_at {y : Y.obj 0} (k : KanFibration p)
    (c : ∀ z, Y.cls y = Y.cls z) (h : Acyclic (fibre p y).toSimp) :
    TrivialFibration p := by
  intro L U V i
  refine Lifting.fibres k (id_kan Y) (fun z => ?_) i
  have e := (Over.component_iff p (identity Y) (f := p) (g := identity Y)
    (fun _ => rfl) k (id_kan Y) (c z)).mp (Acyclic.map h (point_acyclic y) _)
  intro K I D r
  exact KanFibration.of_equivalence (fun j u => Lifting.lift_fibre (k j u) (identity Y) z) e r

def component (x : X.obj 0) : Sub X :=
  ⟨fun t => X.cls x = X.quotient.app t,fun u t h => h.trans (X.quotient.natural u t).symm⟩

theorem component_closed (x : X.obj 0) : ComponentsOf.Closed (component x) :=
  fun e h => Eq.trans h e

theorem component_kan (k : KanFibration p) (x : X.obj 0) :
    KanFibration ((component x).incl.thenMap p) := by
  intro L U V i w a b e
  obtain ⟨q,h,v⟩ := k i w (a.post (component x).incl) b e
  let S : Sub V.toSimp := ⟨fun t => U.has t.val,fun u _ t => U.stable u t⟩
  have old {m} (t : V.toSimp.obj m) (g : S.has t) :
      (component x).has (q.asMap.app t) :=
    (congrArg (component x).has (val_eq h t.val g)).mpr (a.val t.val g).property
  have ok := @ComponentsOf.detect _ _ S w _ (component_closed x) q.asMap old
  exact ⟨⟨fun t g => ⟨q.val t g,ok ⟨t,g⟩⟩,fun u t g => Subtype.ext (q.natural u t g)⟩,
    PartialMap.ext fun t g => Subtype.ext (val_eq h t g),v⟩
end WeakUnits.Pasting.Fillers
