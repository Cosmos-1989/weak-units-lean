module
public import WeakUnits.PartialFilling

@[expose] public section

/-! # Restriction of linear contexts and their supports -/
namespace WeakUnits.Rewriting

variable {P : Rules} {A B C : Signature P.Edge} {K : Keep P A B} {L : Keep P B C}

namespace Keep
variable (K : Keep P A B) (F : Fill A P.sig)

theorem old_holes (p : Path P) : holes ((ordinary P B).path p).steps = [] := by
  simp [holes,Rename.path,Rename.word,ordinary,Rename.step,slot,Function.comp_def]

theorem one (s : Step (slots P A).rules) :
    holes ((K.cut F).one s) = (holes [s]).filterMap K.key := by
  unfold Fill.one
  rw [holes_frame]
  rcases s with ⟨u,i|b,v⟩
  · change holes ((K.cut F).insert (.inl i)).steps = [i].filterMap K.key
    cases e : K.key i with
    | none => rw [K.cut_miss F e,old_holes]; simp [e]
    | some b => rw [K.cut_hit F e]; simp [holes,Path.box,Path.ofStep,slot,e]
  · rfl

theorem output (l : History (slots P A).rules) :
    holes ((K.cut F).expand l) = (holes l).filterMap K.key := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [Fill.cons,holes_append,K.one,ih,← List.filterMap_append,← holes_append]
    rfl

theorem linear {l : History (slots P A).rules} (h : Linear l) :
    Linear ((K.cut F).expand l) := by
  unfold Linear
  rw [K.output]
  constructor
  · exact h.1.filterMap K.key (fun _ _ ne _ a _ b e => ne (K.inj (e ▸ a) b))
  intro b
  obtain ⟨i,t⟩ := K.onto b
  exact List.mem_filterMap.mpr ⟨i,h.2 i,t⟩

theorem stages (L : Keep P B C) (M : Keep P A C) {G : Fill B P.sig} (h : K.Agrees F G)
    (e : ∀ i, (K.key i).bind L.key = M.key i) :
    (K.cut F).comp (L.cut G) = M.cut F := by
  apply Fill.ext
  rintro (i|a)
  · change (L.cut G).path ((K.cut F).insert (.inl i)) = (M.cut F).insert (.inl i)
    have p := (e i).symm
    cases t : K.key i with
    | none =>
      rw [t] at p
      rw [K.cut_miss F t,L.old_path,M.cut_miss F p]
    | some b =>
      rw [t] at p
      change M.key i = L.key b at p
      rw [K.cut_hit F t,Fill.path_box]
      cases u : L.key b with
      | none => rw [L.cut_miss G u,M.cut_miss F (p.trans u),h t]
      | some j => rw [L.cut_hit G u,M.cut_hit F (p.trans u)]
  · exact (L.cut G).path_box (.inr a)

end Keep

namespace Context
variable (s : Context P A) (K : Keep P A B) (F : Fill A P.sig)

noncomputable def restrict : Context P B where
  cell := (K.cut F).act s.cell
  valid := by
    obtain ⟨p,h,g⟩ := s.valid
    exact ⟨_,(congrArg (K.cut F).act h).trans (Fill.act_mk _ p),K.linear F g⟩

theorem restrict_fill {G : Fill B P.sig} (h : K.Agrees F G) :
    (s.restrict K F).fill G = s.fill F := by
  change G.plug.act ((K.cut F).act s.cell) = F.plug.act s.cell
  rw [← Fill.act_comp,K.closes F G h]

theorem restrict_same {F F' : Fill A P.sig}
    (h : ∀ i, K.key i = none → F.insert i = F'.insert i) :
    s.restrict K F = s.restrict K F' := by
  exact Context.ext (congrArg (fun a : Fill (slots P A) (slots P B) => a.act s.cell)
    (K.same_cut h))

theorem restrict_twice (L : Keep P B C) (M : Keep P A C) {G : Fill B P.sig}
    (h : K.Agrees F G) (e : ∀ i, (K.key i).bind L.key = M.key i) :
    (s.restrict K F).restrict L G = s.restrict M F := by
  apply Context.ext
  change (L.cut G).act ((K.cut F).act s.cell) = (M.cut F).act s.cell
  rw [← Fill.act_comp,K.stages F L M h e]

variable {K F s}

theorem Placed.restrict {D : Board P} {c : D.Event → Option A.Box}
    (h : s.Placed F D c) {G : Fill B P.sig} (e : K.Agrees F G) :
    (s.restrict K F).Placed G D (K.tag ∘ c) := by
  have t := Board.Marks.map_tags h K.tag
  change D.Marks (G.mark.act ((K.cut F).act s.cell)) _
  rw [← Fill.act_comp,K.marked _ _ e,Fill.act_comp]
  exact t

end Context
end WeakUnits.Rewriting
