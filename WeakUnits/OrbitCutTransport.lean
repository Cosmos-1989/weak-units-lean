module
public import WeakUnits.OrbitTransport

@[expose] public section

/-! # Simultaneous transport of every locked prefix and every factorization -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders Marked Cutting
variable {P : Rules} {Z : Three P} {I : Type}
variable {l k m : Steps3 Z}
variable {f : Fin l.length → Fin k.length}
variable {p : List (Steps3 Z → Prop)} {D : List (Fin k.length → Bool)}

theorem Carries.back (h : orbit l k) (t : Carries l k f) (u : reads (tracks k) p D) :
    reads (tracks l) p (D.map (fun v => v ∘ f)) := by
  obtain ⟨w,m,K,r,b,rfl⟩ := u
  obtain ⟨g,s,_,e⟩ := t.reverse
  have a := s _ _ r
  refine ⟨w.map g,m,K,a,b,?_⟩
  rw [tracks_eq] at a
  have z := Relabels.ideals ((carries_iff h).mp t) a K
  rw [List.map_map,show f ∘ g = id from funext e,List.map_id] at z
  exact z.symm

theorem Carries.reads_iff (h : orbit l k) (t : Carries l k f) :
    reads (tracks k) p D ↔ reads (tracks l) p (D.map (fun v => v ∘ f)) := by
  refine ⟨t.back h,fun u => ?_⟩
  obtain ⟨g,s,_,e⟩ := t.reverse
  have b := s.back (orbit_iff.mpr (orbit_iff.mp h).symm) u
  rw [List.map_map,show (fun v : Fin l.length → Bool => v ∘ g) ∘ (fun v : Fin k.length → Bool => v ∘ f) = id from
    funext fun v => funext fun i => congrArg v (e i),List.map_id] at b
  exact b

theorem Carries.comp {g : Fin k.length → Fin m.length}
    (t : Carries l k f) (s : Carries k m g) : Carries l m (g ∘ f) := by
  intro w x a
  rw [← List.map_map]
  exact s _ _ (t _ _ a)

theorem Carries.all_tracks (t : Carries l k f) (w : List (Fin l.length)) (m : Steps3 Z) :
    tracks l w m ↔ tracks k (w.map f) m := by
  refine ⟨t w m,fun s => ?_⟩
  obtain ⟨g,r,e,_⟩ := t.reverse
  have a := r _ _ s
  rwa [List.map_map,show g ∘ f = id from funext e,List.map_id] at a

end WeakUnits.Rewriting.Syntax
