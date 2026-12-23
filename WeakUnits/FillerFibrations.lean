module
public import WeakUnits.FillerFrames
public import WeakUnits.VerticalProducts

@[expose] public section

/-! # A relative space of prescribed lifts is Kan and is acyclic for a trivial fibration -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

theorem of_full {p : Map X Y}
    (h : ∀ {L : Simp} (W : Sub L), Vertical.Anodyne W.asPart →
      ∀ a : PartialMap W X, ∀ b : Map L Y, (∀ {n} (t : L.obj n) k, p.app (a.val t k) = b.app t) →
        ∃ s : Map L X, (∀ {n} (t : L.obj n) k, s.app t = a.val t k) ∧
          ∀ {n} (t : L.obj n), p.app (s.app t) = b.app t) : KanFibration p := by
  intro L W V i v a b e
  let c : PartialMap (Boxes.within W V) X :=
    ⟨fun t h => a.val t.val h,fun u t h => a.natural u t.val h⟩
  obtain ⟨s,l,r⟩ := h _ v c b.asMap (fun t k => val_eq e t.val k)
  exact ⟨s.onSub,PartialMap.ext fun t k => l ⟨t,i _ k⟩ k,PartialMap.ext fun t k => r ⟨t,k⟩⟩

def extendMap (s : PartialMap (full (times L K)) X)
    (h : ∀ {n} (t : L.obj n) (v : K.obj n) i, s.val (t,v) trivial = l.val v i)
    (g : ∀ {n} (t : (times L K).obj n), p.app (s.val t trivial) = r.val t.2 trivial) :
    Map L (space p l r) :=
  (curry (s.restr (inc (wall (full L) U))) ⟨h,fun t _ => g t⟩).global

theorem extend_old {s : PartialMap (full (times L K)) X} {a : PartialMap W (space p l r)}
    (h : ∀ {n} (t : L.obj n) (v : K.obj n) i, s.val (t,v) trivial = l.val v i)
    (g : ∀ {n} (t : (times L K).obj n), p.app (s.val t trivial) = r.val t.2 trivial)
    (w : s.restr (inc _) = attach a) (t : L.obj n) (i : W.has t) :
    (extendMap s h g).app t = a.val t i := by
  apply Subtype.ext
  apply Map.ext
  rintro m ⟨v,u⟩
  have c := W.stable u i
  exact (val_eq w (L.act u t,v) (.inl c)).trans
    (((outer a).first _ (agree a) (L.act u t,v) c).trans
      (congrArg (fun z => evaluate z v) (a.natural u t i)))

theorem kan (e : l.post p = r.restr (inc U)) (k : KanFibration p) :
    KanObject (space p l r) := by
  have h : KanFibration (terminate (space p l r)) := by
    apply of_full
    intro L W v a _ _
    obtain ⟨s,w,g⟩ := k (inc (wall W U)) (Boxes.total (Boxes.left v U))
      (attach a) (large L r) (PartialMap.ext (fixed e a).2)
    have j {n} (t : L.obj n) (u : K.obj n) i : s.val (t,u) trivial = l.val u i :=
      (val_eq w (t,u) (.inr i)).trans ((fixed e a).1 t u i)
    exact ⟨extendMap s j (fun t => val_eq g t trivial),
      extend_old j (fun t => val_eq g t trivial) w,fun _ => rfl⟩
  intro L W V i
  exact KanFibration.domain h (discrete_kan Unit) i

theorem of_trivial_fibration (e : l.post p = r.restr (inc U)) (k : TrivialFibration p) :
    Acyclic (space p l r) := by
  refine acyclic e ?_
  intro L W a h
  obtain ⟨s,w,g⟩ := k (inc (wall W U)) a (large L r) (PartialMap.ext h.2)
  exact ⟨s,w,fun t => val_eq g t trivial⟩
end WeakUnits.Pasting.Fillers
