module
public import WeakUnits.HomotopyRuns

@[expose] public section

/-! # Homotopy equivalences on subobjects closed under the witnessing operations -/
namespace WeakUnits.Pasting
noncomputable section
open Classical
namespace Restriction
variable {K L X Y : Simp} {n m : Nat}
variable {f g : Map X X} {i : Map K X}

theorem restrict_one (l : Embedded i) (h : Homotopy f g) (w : Closed i (.one h)) :
    ∃ a b : Map K K, Tracks i i f a ∧ Tracks i i g b ∧ Homotopic a b := by
  have v {n} (t : K.obj n) (u : Arrow n 1) : ∃ r, i.app r = h.run (i.app t) u :=
    w [] t u
  obtain ⟨a,da⟩ := factor i i f l (fun t =>
    ⟨_, (v t _).choose_spec.trans (h.start _)⟩)
  obtain ⟨b,db⟩ := factor i i g l (fun t =>
    ⟨_, (v t _).choose_spec.trans (h.finish _)⟩)
  refine ⟨a,b,da,db,.step ⟨fun t u => (v t u).choose,?_,?_,?_⟩⟩
  · intro m n u t r
    apply l m
    rw [(v _ _).choose_spec,i.natural,i.natural,(v _ _).choose_spec,h.natural]
  · exact fun t => l _ (((v t _).choose_spec.trans (h.start _)).trans (da t).symm)
  · exact fun t => l _ (((v t _).choose_spec.trans (h.finish _)).trans (db t).symm)

theorem restrict_all (l : Embedded i) (d : Route X f g) (w : Closed i d) :
    ∃ a b : Map K K, Tracks i i f a ∧ Tracks i i g b ∧ Homotopic a b := by
  induction d with
  | one h => exact restrict_one l h w
  | flip _ ih =>
    obtain ⟨a,b,s,t,k⟩ := ih (fun z {_} x u => w z x u)
    exact ⟨b,a,t,s,k.symm⟩
  | join _ _ ih jh =>
    obtain ⟨a,b,s,t,k⟩ := ih (fun z {_} x u => w (false :: z) x u)
    obtain ⟨c,d,e,v,r⟩ := jh (fun z {_} x u => w (true :: z) x u)
    obtain rfl := Tracks.unique l t e
    exact ⟨a,d,s,v,k.trans r⟩

theorem restrict_to (l : Embedded i) {a b : Map K K} (s : Tracks i i f a)
    (t : Tracks i i g b) {d : Route X f g} (w : Closed i d) : Homotopic a b := by
  obtain ⟨a',b',u,v,r⟩ := restrict_all l d w
  obtain rfl := Tracks.unique l s u
  obtain rfl := Tracks.unique l t v
  exact r

structure Inverse (p : Map X Y) where
  back : Map Y X
  left : Route X (p.thenMap back) (identity X)
  right : Route Y (back.thenMap p) (identity Y)

theorem inverse_exists {p : Map X Y} (h : HEquiv p) : Nonempty (Inverse p) := by
  obtain ⟨q,l,r⟩ := h
  exact ⟨q,choice (route l),choice (route r)⟩

theorem Inverse.restrict {j : Map L Y} {p : Map X Y} {a : Map K L}
    (e : Inverse p) (l : Embedded i) (r : Embedded j) (w : Tracks i j p a)
    (v : ∀ {n} (t : L.obj n), ∃ s, i.app s = e.back.app (j.app t))
    (u : Closed i e.left) (z : Closed j e.right) : HEquiv a := by
  obtain ⟨b,d⟩ := factor j i e.back l v
  refine ⟨b,restrict_to l ?_ (fun _ => rfl) u,restrict_to r ?_ (fun _ => rfl) z⟩
  · exact fun t => (d (a.app t)).trans (congrArg e.back.app (w t))
  · exact fun t => (w (b.app t)).trans (congrArg p.app (d t))

end Restriction
end
end WeakUnits.Pasting
