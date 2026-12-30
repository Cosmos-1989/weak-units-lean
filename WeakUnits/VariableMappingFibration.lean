module
public import WeakUnits.RepeatedBoundaries

@[expose] public section

/-! # The varying lifting property makes the map on fixed boundaries a trivial fibration -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {V : Sub H} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X}
namespace FixedMaps
variable {d : PartialMap U Y} (e : l.post p = d)

include e in
theorem extend_moving (b : Uniform p l) (a : PartialMap W (maps l)) (c : Map L (maps d))
    (eq : ∀ {m} (t : L.obj m) h, (push e).app (a.val t h) = c.app t) :
    ∃ s : Map L (maps l), (∀ {m} (t : L.obj m) h, s.app t = a.val t h) ∧
      ∀ {m} (t : L.obj m), (push e).app (s.app t) = c.app t := by
  have g : (attach a).post p = (uncurry c).restr (inc (wall W U)) := by
    apply PartialMap.ext
    rintro n ⟨t,s⟩ (h|h)
    · exact (congrArg p.app ((outer a).first _ (agree a) (t,s) h)).trans
        (congrArg (fun z => evaluate z s) (eq t h))
    exact (congrArg p.app ((outer a).second _ (agree a) (t,s) h)).trans
      ((val_eq e s h).trans (((c.app t).property s (Arrow.ident _)).1 h).symm)
  obtain ⟨q,w,u⟩ := b W (attach a) (uncurry c)
    (fun t s h => (outer a).second _ (agree a) (t,s) h) g
  have j {n} (t : L.obj n) (s : K.obj n) h : q.val (t,s) trivial = l.val s h :=
    (val_eq w (t,s) (.inr h)).trans ((outer a).second _ (agree a) (t,s) h)
  refine ⟨extendMap q j (fun _ => rfl),extend_old j (fun _ => rfl) w,?_⟩
  intro n t
  exact Subtype.ext (Map.ext fun z => (val_eq u (L.act z.2 t,z.1) trivial).trans
    (congrArg (fun s => evaluate s z.1) (c.natural z.2 t)))

theorem of_uniform (b : Uniform p l) : TrivialFibration (push e) := by
  intro D A B i a c v
  let r : PartialMap (Boxes.within A B) (maps l) :=
    ⟨fun t h => a.val t.val h,fun w t h => a.natural w t.val h⟩
  obtain ⟨s,j,k⟩ := extend_moving e b r c.asMap (fun t h => val_eq v t.val h)
  exact ⟨s.onSub,PartialMap.ext fun t h => j ⟨t,i _ h⟩ h,PartialMap.ext fun t h => k ⟨t,h⟩⟩
end FixedMaps

end WeakUnits.Pasting.Fillers
