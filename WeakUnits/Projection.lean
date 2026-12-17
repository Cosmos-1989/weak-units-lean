module
public import WeakUnits.Recoding

@[expose] public section

/-! # Forgetting the auxiliary names after contraction -/
namespace WeakUnits.Rewriting
open Orders Line Color


variable {P : Rules} {A : Signature P.Edge} {D : Board P} {F : Fill A P.sig}
    {c : D.Event → Option A.Box} {x y : Line P.Edge}

theorem Macro.rules_of_plot {E B : Type} {d : E → Tile P} (f : B → Block d)
    {q : List B} {s : History (Macro.rules f)} (h : Plot (Macro.tile f) x q s y) :
    s.map Step.rule = q := by
  induction q generalizing x s with
  | nil =>
    obtain ⟨rfl,_⟩ := Plot.nil_iff.mp h
    rfl
  | cons i q ih =>
    obtain ⟨_,_,_,rfl,a,g⟩ := h.open_cons
    obtain ⟨_,_,_,_,_,rfl⟩ := a.unpack
    exact congrArg (List.cons i) (ih g)

namespace Panel
variable (H : Panel D F c) {q : List (Board.Index (D := D) (A := A) c)}
    {s : History (Macro.rules (part H))}

theorem plugs (a : Step (Macro.rules (part H))) :
    F.plug.one ((project H).step a) = frame (P := P) a.left a.right (part H a.rule).body := by
  rcases a with ⟨u,i|e,v⟩
  · change frame (P := P) u v (F.insert i).steps = frame (P := P) u v (H i).block.body
    rw [(H i).body]
  · rfl

theorem expansion (s : History (Macro.rules (part H))) :
    F.plug.expand ((project H).word s) = Macro.expand (part H) s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change F.plug.expand ((project H).step a :: (project H).word s) = _
    rw [Fill.cons,plugs,ih]
    rfl

theorem one_color (a : Step (Macro.rules (part H))) :
    (part H a.rule).code.map c = tags (F.mark.one ((project H).step a)) := by
  rw [F.tags_one,plugs]
  have e : (frame (P := P) a.left a.right (part H a.rule).body).length =
      (part H a.rule).code.length := by
    rw [frame,List.length_map]
    exact (part H a.rule).inside.plot.length.symm
  rw [e,List.map_eq_replicate_iff]
  intro b m
  rcases a with ⟨u,i|z,v⟩
  · exact ((H i).support b).mp m
  · have h : b = z.val := List.mem_singleton.mp m
    subst b
    exact z.property

theorem color (s : History (Macro.rules (part H))) :
    (Macro.names (part H) (s.map Step.rule)).map c =
      tags (F.mark.expand ((project H).word s)) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change ((part H a.rule).code ++ Macro.names (part H) (s.map Step.rule)).map c =
      tags (F.mark.one ((project H).step a) ++ F.mark.expand ((project H).word s))
    rw [List.map_append,one_color,ih]
    exact List.map_append.symm

theorem labels (s : History (Macro.rules (part H))) :
    holes ((project H).word s) = (s.map Step.rule).filterMap
      (slot (J := A.Box) (K := Board.Spare (D := D) (A := A) c)) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨u,i|z,v⟩
    · exact congrArg (List.cons i) ih
    · exact ih

theorem linear (g : Plot (Macro.tile (part H)) x q s y)
    (nd : q.Nodup) (all : ∀ i, i ∈ q) : Linear ((project H).word s) := by
  unfold Linear
  rw [labels,Macro.rules_of_plot _ g]
  constructor
  · apply nd.filterMap
    rintro (i|e) (j|f) ne b h a r <;> simp_all only [slot,Sum.elim_inl,Sum.elim_inr,
      Option.some.injEq,reduceCtorEq,ne_eq,Sum.inl.injEq]
    simp
  · exact fun i => List.mem_filterMap.mpr ⟨.inl i,all _,rfl⟩

theorem to_trace (g : Plot (Macro.tile (part H)) x q s y) :
    Trace D F c x (Macro.names (part H) q) ((project H).word s) y where
  plot := by rw [expansion]; exact Macro.substitute _ g
  tag := by rw [← Macro.rules_of_plot _ g,color]

theorem realize (h : (partition H).Context D.input D.output s) :
    ∃ t : Context P A, t.Placed F D c := by
  obtain ⟨q,nd,all,g,r⟩ := h
  let a : Path (slots P A).rules := ⟨_,_,(project H).word s,(project H).run g.run⟩
  exact ⟨Context.ofPath a (linear H g nd all),Context.placed_iff.mpr ⟨rfl,_,r,to_trace H g⟩⟩

end Panel
end WeakUnits.Rewriting
