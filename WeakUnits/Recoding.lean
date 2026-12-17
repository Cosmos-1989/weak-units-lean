module
public import WeakUnits.Occurrences

@[expose] public section

/-! # Reinstating the names of all boxes outside the holes -/
namespace WeakUnits.Rewriting
open Orders Line

variable {P : Rules} {A : Signature P.Edge} {D : Board P} {F : Fill A P.sig}
    {c : D.Event → Option A.Box} {x y z : Line P.Edge} {w p q : List D.Event}
    {s : Step (slots P A).rules} {l : History (slots P A).rules}

theorem Partition.from_names {E B : Type} {d : E → Tile P} {p : List E}
    (U : Partition d p B) {q : List B} (h : Route (overlap d) p (Macro.names U.part q)) :
    q.Nodup ∧ ∀ b, b ∈ q := by
  have g := List.pairwise_flatMap.mp (h.perm.nodup U.nodup)
  constructor
  · apply g.2.imp
    intro a b m e
    subst b
    obtain ⟨x,u⟩ := List.exists_mem_of_ne_nil _ (U.part a).used
    exact m x u x u rfl
  intro b
  obtain ⟨x,u⟩ := List.exists_mem_of_ne_nil _ (U.part b).used
  obtain ⟨a,t,v⟩ := List.mem_flatMap.mp (h.perm.mem_iff.mp (U.finite x))
  exact U.disjoint a b x v u ▸ t

namespace Panel
variable (H : Panel D F c)

theorem recover_one (full : F.Complete) (t : Trace D F c x w [s] y)
    (r : Route (overlap D.tile) D.order (p ++ w ++ q))
    (all : ∀ i ∈ holes [s], ∀ e, c e = some i → e ∈ w) :
    ∃ i a, (part H i).code = w ∧ Draw (Macro.tile (part H) i) x a y ∧
      (project H).step a = s := by
  obtain ⟨g,k⟩ := t.single
  rcases s with ⟨u,i|b,v⟩
  · have mark : ∀ e, e ∈ w ↔ c e = some i := fun e =>
      ⟨k e,all i List.mem_cons_self e⟩
    have plot : Plot D.tile x w (frame (P := P) u v (F.insert i).steps) y := g
    have f : Full (F.insert i).src (F.insert i).steps := by rw [F.src]; exact full i
    obtain ⟨B,e,d,j,a,L,R,le,ri,pos,lo,hi⟩ := Block.extract plot (F.insert i).runs f
    let b : Occurrence D (F.insert i) (fun e => c e = some i) :=
      ⟨B,⟨p,q,by rw [e]; exact r⟩,d,j,a,by rw [e]; exact mark⟩
    have eq : B = (H i).block := b.same (H i) (fun _ => Iff.rfl)
    rw [eq] at e pos lo hi
    rw [lo,hi,← le,← ri]
    exact ⟨.inl i,_,e,Draw.place (a := Macro.tile (part H) (.inl i)) L R pos,rfl⟩
  · rw [F.old] at g
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp g.length
    obtain ⟨_,_,_,eq,a,n⟩ := g.open_cons
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    obtain ⟨_,rfl⟩ := Plot.nil_iff.mp n
    obtain ⟨L,R,pos,rfl,rfl,eq⟩ := a.unpack
    obtain ⟨rfl,rfl,rfl⟩ := Step.mk.inj eq
    let i : Board.Index (A := A) (D := D) c := .inr ⟨e,k e List.mem_cons_self⟩
    exact ⟨i,_,rfl,Draw.place (a := Macro.tile (part H) i) L R pos,rfl⟩

theorem recover (full : F.Complete) (t : Trace D F c x w l y)
    (nd : (holes l).Nodup) (r : Route (overlap D.tile) D.order (p ++ w))
    (all : ∀ i ∈ holes l, ∀ e, c e = some i → e ∈ w) :
    ∃ q a, Macro.names (part H) q = w ∧ Plot (Macro.tile (part H)) x q a y ∧
      (project H).word a = l := by
  induction l generalizing x p w with
  | nil =>
    obtain ⟨rfl,rfl⟩ := t.empty
    exact ⟨[],[],rfl,.nil _,rfl⟩
  | cons s l ih =>
    obtain ⟨z,a,b,rfl,g,h⟩ := Trace.split (l := [s]) (k := l) t
    have eq : holes (s::l) = holes [s] ++ holes l := holes_append [s] l
    rw [eq] at nd all
    rw [← List.append_assoc] at r
    obtain ⟨_,rest,sep⟩ := List.nodup_append.mp nd
    have left (i) (u : i ∈ holes [s]) (e) (v : c e = some i) : e ∈ a := by
      apply (List.mem_append.mp (all i (List.mem_append_left _ u) e v)).resolve_right
      exact fun m => sep i u i ((h.mem full).mp ⟨e,m,v⟩) rfl
    have right (i) (u : i ∈ holes l) (e) (v : c e = some i) : e ∈ b := by
      apply (List.mem_append.mp (all i (List.mem_append_right _ u) e v)).resolve_left
      exact fun m => sep i ((g.mem full).mp ⟨e,m,v⟩) i u rfl
    obtain ⟨i,op,rfl,d,rfl⟩ := recover_one H full g r left
    obtain ⟨q,m,rfl,f,rfl⟩ := ih h rest r right
    exact ⟨i::q,op::m,rfl,.cons d f,rfl⟩

theorem lift (full : F.Complete) {l : History (slots P A).rules}
    (t : Trace D F c D.input w l D.output) (ok : Linear l)
    (r : Route (overlap D.tile) D.order w) :
    ∃ a, (partition H).Context D.input D.output a ∧ (project H).word a = l := by
  obtain ⟨q,a,rfl,g,h⟩ := recover H full t ok.1 (p := []) r
    (fun _ _ e _ => r.perm.mem_iff.mp (D.finite e))
  obtain ⟨n,f⟩ := (partition H).from_names r
  exact ⟨a,⟨q,n,f,g,r⟩,h⟩

end Panel
end WeakUnits.Rewriting
