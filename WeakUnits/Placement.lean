module
public import WeakUnits.Holes

@[expose] public section

/-! # Splitting the marked expansion at a step of the context -/
namespace WeakUnits.Rewriting
open Orders Line Color

variable {P : Rules} {A : Signature P.Edge} {D : Board P}
  {F : Fill A P.sig} {c : D.Event → Option A.Box} {l k : History (slots P A).rules}
  {x y z : Line P.Edge} {p q : List D.Event}

theorem Fill.strip (F : Fill A P.sig) (l : History (slots P A).rules) :
    (erase P _).word (F.mark.expand l) = F.plug.expand l := by
  rw [← Rename.expand,← Fill.expand_comp,Fill.forget_mark]

theorem Fill.tags_length (F : Fill A P.sig) (l : History (slots P A).rules) :
    (tags (F.mark.expand l)).length = (F.plug.expand l).length := by
  rw [← F.strip]
  simp [tags,Rename.word]

theorem Fill.tags_one (F : Fill A P.sig) (s : Step (slots P A).rules) :
    tags (F.mark.one s) = List.replicate (F.plug.one s).length (slot s.rule) := by
  rcases s with ⟨u,i|b,v⟩
  · change tags (frame (P := (colored P (Option A.Box)).rules) u v ((paint P (some i)).word (F.insert i).steps)) =
      List.replicate (frame (P := P) u v (F.insert i).steps).length (some i)
    rw [← Rename.word_frame,tags_paint,List.map_const']
  · rfl

theorem Fill.old (F : Fill A P.sig) (u v : Word P) (b : P.Box) :
    F.plug.one ⟨u,.inr b,v⟩ = [⟨u,b,v⟩] := by
  change [(⟨u ++ [],b,[] ++ v⟩ : Step P)] = _
  simp

theorem Fill.tag_mem (F : Fill A P.sig) (full : F.Complete) {i : A.Box} :
    some i ∈ tags (F.mark.expand l) ↔ i ∈ holes l := by
  induction l with
  | nil => simp [tags,holes]
  | cons s l ih =>
    have e : tags (F.mark.expand (s::l)) = tags (F.mark.one s) ++ tags (F.mark.expand l) :=
      List.map_append
    rw [e,F.tags_one,List.mem_append,ih]
    rcases s with ⟨u,a|b,v⟩
    · change some i ∈ List.replicate (frame (P := P) u v (F.insert a).steps).length (some a) ∨
        i ∈ holes l ↔ i ∈ a::holes l
      simp [List.mem_replicate,frame,(full a).1]
    · rw [F.old]
      change some i ∈ [none] ∨ i ∈ holes l ↔ i ∈ holes l
      simp

/-- The part of a marked expansion corresponding to a subhistory. -/
structure Trace (D : Board P) (F : Fill A P.sig) (c : D.Event → Option A.Box)
    (x : Line P.Edge) (p : List D.Event) (l : History (slots P A).rules) (y : Line P.Edge) :
    Prop where
  plot : Plot D.tile x p (F.plug.expand l) y
  tag : p.map c = tags (F.mark.expand l)

namespace Trace

theorem split (h : Trace D F c x p (l ++ k) z) :
    ∃ y q r, p = q ++ r ∧ Trace D F c x q l y ∧ Trace D F c y r k z := by
  obtain ⟨a,t⟩ := h
  rw [Fill.append] at a t
  obtain ⟨y,q,r,rfl,g,b⟩ := a.split_steps
  rw [List.map_append] at t
  have h : (q.map c).length = (tags (F.mark.expand l)).length := by
    rw [List.length_map,F.tags_length,g.length]
  have a' : q.map c ++ r.map c = tags (F.mark.expand l) ++ tags (F.mark.expand k) :=
    t.trans List.map_append
  obtain ⟨e,e'⟩ := List.append_inj a' h
  exact ⟨y,q,r,rfl,⟨g,e⟩,b,e'⟩

theorem single {s : Step (slots P A).rules} (h : Trace D F c x p [s] y) :
    Plot D.tile x p (F.plug.one s) y ∧ ∀ e ∈ p, c e = slot s.rule := by
  obtain ⟨a,t⟩ := h
  simp only [Fill.cons,Fill.empty,List.append_nil] at a t
  rw [F.tags_one,← a.length] at t
  exact ⟨a,List.map_eq_replicate_iff.mp t⟩

theorem mem (h : Trace D F c x p l y) (full : F.Complete) {i : A.Box} :
    (∃ e ∈ p, c e = some i) ↔ i ∈ holes l := by
  rw [← F.tag_mem full,← h.tag,List.mem_map]

theorem empty (h : Trace D F c x p [] y) : p = [] ∧ x = y := by
  have t : Plot D.tile x p [] y := h.plot
  cases t
  exact ⟨rfl,rfl⟩

theorem slot_support {u v : Word P} {i : A.Box}
    (h : Trace D F c D.input p (l ++ ⟨u,.inl i,v⟩ :: k) D.output)
    (full : F.Complete) (nd : (holes (l ++ ⟨u,.inl i,v⟩ :: k)).Nodup)
    (r : Route (overlap D.tile) D.order p) :
    ∃ a b w x y, p = a ++ w ++ b ∧
      Trace D F c x w [⟨u,.inl i,v⟩] y ∧ (∀ e, e ∈ w ↔ c e = some i) := by
  obtain ⟨x,a,tail,rfl,b,t⟩ := h.split
  obtain ⟨y,w,d,rfl,g,z⟩ := Trace.split (l := [⟨u,.inl i,v⟩]) (k := k) t
  refine ⟨a,d,w,x,y,(List.append_assoc _ _ _).symm,g,fun e => ⟨g.single.2 e,?_⟩⟩
  rw [holes_append] at nd
  change (holes l ++ i :: holes k).Nodup at nd
  obtain ⟨_,m,n⟩ := List.nodup_append.mp nd
  intro hit
  have t := r.perm.mem_iff.mp (D.finite e)
  rw [List.mem_append,List.mem_append] at t
  rcases t with f|f|f
  · exact False.elim (n i ((b.mem full).mp ⟨e,f,hit⟩) i List.mem_cons_self rfl)
  · exact f
  · exact False.elim ((List.nodup_cons.mp m).1 ((z.mem full).mp ⟨e,f,hit⟩))

end Trace

theorem Context.placed_iff {s : Path (slots P A).rules} {h : Linear s.steps} :
    (Context.ofPath s h).Placed F D c ↔ s.src = read D.input ∧
    ∃ p, Route (overlap D.tile) D.order p ∧ Trace D F c D.input p s.steps D.output := by
  change D.Marks (F.mark.act (Cell.ofPath s)) c ↔ _
  rw [Fill.act_mk,Board.marks_mk]
  refine and_congr_right fun _ => exists_congr fun p => and_congr_right fun _ => ?_
  change Plot (tiles D.tile c) _ _ (F.mark.expand s.steps) _ ↔ _
  rw [plot_iff,F.strip]
  exact ⟨fun ⟨g,t⟩ => ⟨g,t⟩,fun h => ⟨h.plot,h.tag⟩⟩

end WeakUnits.Rewriting
