module
public import WeakUnits.BoundaryFillers

@[expose] public section

/-! # An acyclic solution space solves all relative parameter problems -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

def evaluate (s : (space p l r).obj n) (t : K.obj n) := s.val.app (t,Arrow.ident _)

theorem evaluate_res (s : (space p l r).obj n) (t : K.obj n) (v : Arrow m n) :
    evaluate ((space p l r).act v s) (K.act v t) = X.act v (evaluate s t) :=
  s.val.natural v (t,Arrow.ident _)

def curry (a : PartialMap (wall W U) X) (e : Fixed p l r a) : PartialMap W (space p l r) where
  val t h :=
    ⟨{ app := fun u => a.val (L.act u.2 t,u.1) (.inl (W.stable u.2 h))
       natural := fun v u =>
         (a.val_eq _ _ (congrArg (fun z => (z,K.act v u.1)) (L.comp v u.2 t).symm)).trans
           (a.natural v (L.act u.2 t,u.1) (.inl (W.stable u.2 h))) },
     fun s v => ⟨fun w => e.1 (L.act v t) s w,e.2 (L.act v t,s) (.inl (W.stable v h))⟩⟩
  natural v t _ := Subtype.ext (Map.ext fun u =>
    a.val_eq _ _ (congrArg (fun z => (z,u.1)) (L.comp u.2 v t)))

theorem curry_value (a : PartialMap (wall W U) X) (e : Fixed p l r a)
    (t : L.obj n) (h : W.has t) (s : K.obj n) :
    evaluate ((curry a e).val t h) s = a.val (t,s) (.inl h) :=
  a.val_eq _ _ (congrArg (fun z => (z,s)) (L.ident t))

def uncurry (q : Map L (space p l r)) : PartialMap (full (times L K)) X where
  val t _ := evaluate (q.app t.1) t.2
  natural v t _ := (congrArg (fun s => evaluate s (K.act v t.2))
    (q.natural v t.1)).trans (evaluate_res _ _ _)

theorem extensible (k : Acyclic (space p l r)) : Extensible p l r := by
  intro L W a e
  obtain ⟨q,g⟩ := k W (curry a e)
  refine ⟨uncurry q,?_,fun t => ((q.app t.1).property t.2 (Arrow.ident _)).2⟩
  apply PartialMap.ext
  rintro n ⟨t,s⟩ (h|h)
  · exact (congrArg (fun v => evaluate v s) (g t h)).trans (curry_value a e t h s)
  exact (((q.app t).property s (Arrow.ident _)).1 h).trans (e.1 t s h).symm

end WeakUnits.Pasting.Fillers
