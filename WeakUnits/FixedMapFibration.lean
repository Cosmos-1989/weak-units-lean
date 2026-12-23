module
public import WeakUnits.ConnectedFibration
public import WeakUnits.FillerFibrations

@[expose] public section

/-! # Postcomposition on maps fixed on a subobject -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

namespace FixedMaps

abbrev maps (l : PartialMap U X) := space (terminate X) l (terminate K).partial

variable {d : PartialMap U Y} (e : l.post p = d)

def push (e : l.post p = d) : Map (maps l) (maps d) where
  app t := ⟨t.val.thenMap p,fun u v =>
    ⟨fun h => (congrArg p.app ((t.property u v).1 h)).trans (val_eq e u h),rfl⟩⟩
  natural _ _ := rfl

theorem fibration (k : KanFibration p) : KanFibration (push e) := by
  apply of_full
  intro L W v a b eq
  have g : (attach a).post p = (uncurry b).restr (inc (wall W U)) := by
    apply PartialMap.ext
    rintro n ⟨t,s⟩ (h|h)
    · exact (congrArg p.app ((outer a).first _ (agree a) (t,s) h)).trans
        (congrArg (fun z => evaluate z s) (eq t h))
    exact (congrArg p.app ((outer a).second _ (agree a) (t,s) h)).trans
      ((val_eq e s h).trans (((b.app t).property s (Arrow.ident _)).1 h).symm)
  obtain ⟨q,w,u⟩ := k (inc (wall W U)) (Boxes.total (Boxes.left v U)) (attach a) (uncurry b) g
  have j {n} (t : L.obj n) (s : K.obj n) h : q.val (t,s) trivial = l.val s h :=
    (val_eq w (t,s) (.inr h)).trans ((outer a).second _ (agree a) (t,s) h)
  refine ⟨extendMap q j (fun _ => rfl),extend_old j (fun _ => rfl) w,?_⟩
  intro n t
  apply Subtype.ext
  apply Map.ext
  rintro m ⟨s,v⟩
  exact (val_eq u (L.act v t,s) trivial).trans
    (congrArg (fun z => evaluate z s) (b.natural v t))

def ground (t : (maps d).obj 0) : PartialMap (full K) Y :=
  ⟨fun s _ => t.val.app (s,Arrow.drop _),fun v s _ => t.val.natural v (s,Arrow.drop _)⟩

theorem ground_restr (t : (maps d).obj 0) : (ground t).restr (inc U) = d :=
  PartialMap.ext fun s h => ((t.property s (Arrow.drop _)).1 h)

abbrev overAt (e : l.post p = d) (t : (maps d).obj 0) :=
  (Arc.fibre (push e) t).toSimp

def forget (t : (maps d).obj 0) : Map (overAt e t) (space p l (ground t)) where
  app a := ⟨a.val.val,fun s v => ⟨((a.val.property s v).1),congrArg
      (fun z : (maps d).obj _ => z.val.app (s,v)) a.property⟩⟩
  natural _ _ := rfl

def restore (t : (maps d).obj 0) : Map (space p l (ground t)) (overAt e t) where
  app a := ⟨⟨a.val,fun s v => ⟨(a.property s v).1,rfl⟩⟩,
    Subtype.ext (Map.ext fun z => (a.property z.1 z.2).2)⟩
  natural _ _ := rfl

theorem by_fibres (k : KanFibration p)
    (h : ∀ y, Acyclic (Arc.fibre p y).toSimp) : TrivialFibration p := by
  intro L U V i
  refine Lifting.fibres k (id_kan Y) (fun y => ?_) i
  intro K A B j
  exact KanFibration.of_equivalence
    (fun u t => Lifting.lift_fibre (k u t) (identity Y) y)
    (Acyclic.map (h y) (point_acyclic y) _) j

include e in
theorem trivial_push (k : KanFibration p)
    (h : ∀ r : PartialMap (full K) Y, r.restr (inc U) = d → Acyclic (space p l r)) :
    TrivialFibration (push e) := by
  intro L U V i
  exact by_fibres (fibration e k) (fun t =>
    Acyclic.retract (h (ground t) (ground_restr t)) (forget e t) (restore e t) (fun _ => rfl)) i

end FixedMaps
end WeakUnits.Pasting.Fillers
