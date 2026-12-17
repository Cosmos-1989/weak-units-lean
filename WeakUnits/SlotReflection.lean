module
public import WeakUnits.MountedCube

@[expose] public section

/-!
# The square in a slot is local

Compare the two passive markings on a fixed representative of the
product. The position of the smaller word picks out the same tags in
both cases. The subdrawing argument can now be applied to the two
supports at their signed common vertex.
-/
namespace WeakUnits.Rewriting
open Cube Color

variable {P : Rules} {Z : Three P} {J : Type} {E : Type} {A B : Signature E}
    {w : Slot} {x y : Cell P}

namespace Slot

theorem map_fit (F : Rename A B) {p q : Path A.rules}
    (h : w.Fits (Cell.ofPath p) (Cell.ofPath q)) :
    w.Fits (Cell.ofPath (F.path p)) (Cell.ofPath (F.path q)) := by
  simpa only [fits_iff,Cell.src_mk,Cell.dst_mk,Rename.path] using h

theorem map_path (F : Rename A B) {p q : Path A.rules}
    (h : w.Fits (Cell.ofPath p) (Cell.ofPath q)) :
    F.path (w.path p q h) = w.path (F.path p) (F.path q) (map_fit F h) := by
  rcases w with ⟨_|_,_|_⟩ <;> refine Path.ext rfl rfl ?_ <;>
    simp [Rename.path,path,Axis.path,Path.tensor,Path.seq]

theorem marked_segment {p : Path (colored P J).rules} {q : Path P} (j : J)
    (h : w.Fits (Cell.ofPath p) (Cell.ofPath ((paint P j).path q))) :
    SublistAt (w.offset q) (tags p.steps)
      (tags (w.path p ((paint P j).path q) h).steps) := by
  obtain ⟨l,u,v,r,e,k,_⟩ := w.segment _ _ h
  refine ⟨tags l,tags r,by rw [e,tags_append,tags_append,tags_frame],?_⟩
  rw [tags_length,k]
  simp [offset,Rename.path,Rename.word]

theorem mark_product {p q : Path P} (h : w.Fits (Cell.ofPath p) (Cell.ofPath q))
    {t : Cell (colored P J).rules} (j : J)
    (e : (erase P J).fill.act t = Cell.ofPath p) :
    ∃ (u v : Path (colored P J).rules), t = Cell.ofPath u ∧
      (erase P J).path u = p ∧
      w.prod t ((paint P j).fill.act (Cell.ofPath q)) = Cell.ofPath v ∧
      (erase P J).path v = w.path p q h ∧
      SublistAt (w.offset q) (tags u.steps) (tags v.steps) := by
  obtain ⟨u,rfl,rfl⟩ := (erase P J).represent e
  have k : w.Fits (Cell.ofPath u) (Cell.ofPath ((paint P j).path q)) := by
    simpa only [fits_iff,Cell.src_mk,Cell.dst_mk,Rename.path] using h
  refine ⟨u,_,rfl,rfl,?_,?_,marked_segment j k⟩
  · rw [Fill.act_mk,Rename.fill_path,w.prod_mk _ _ k]
  rw [map_path]
  simp only [forget_path]

variable {a b c d : Action Z} {i j : Bool} {M N : Board P}
    {p q : Path P}

theorem support_in_slot (h : w.Fits (Cell.ofPath p) (Cell.ofPath q))
    (B : Subboard M N) (e : M.path = p) (f : N.path = w.path p q h)
    (sub : SublistAt (w.offset q) (M.order.map B.inc) N.order)
    (s : a.atSide i = Cell.ofPath p) (z : M.Event) :
    (w.mount (Cell.ofPath q) a).Support N i (B.inc z) ↔ a.Support M i z := by
  have ok : w.Ok a (Cell.ofPath q) := (ok_side _ _ _ i).mpr (s.symm ▸ h)
  have k : (w.mount (Cell.ofPath q) a).atSide i = N.state := by
    rw [ok.at_edge,s,prod_mk _ _ _ h,← f]; rfl
  obtain ⟨l,m⟩ := positioned (C := a) (s := fun _ => i)
    (show a.atSide i = M.state from s.trans (congrArg Cell.ofPath e.symm))
  obtain ⟨r,t⟩ := positioned (C := w.mount (Cell.ofPath q) a) (s := fun _ => i) k
  have u : M.Marks (a.ctx.coloredCell (Z.entry a.rule (fun _ => i))) l := m
  have v : N.Marks (w.prod (a.ctx.coloredCell (Z.entry a.rule (fun _ => i)))
      ((paint P none).fill.act (Cell.ofPath q))) r := by
    rw [← ok.marks]; exact t
  obtain ⟨U,V,x',er,y',es,o⟩ := mark_product h (none : Option Unit)
    ((a.ctx.erase_eq (Z.entry a.rule (fun _ => i))).trans s)
  have ta := u.tags_eq x' (er.trans e.symm)
  have tb := v.tags_eq y' (es.trans f.symm)
  rw [← ta,← tb] at o
  exact t.uses.trans ((show r (B.inc z) = some () ↔ l z = some () by
    rw [B.tags sub o z]).trans m.uses.symm)

theorem reflect (e : a.atSide i = b.atSide j) (k : w.Ok a y)
    (h : Compatible (w.mount y a) i (w.mount y b) j) : Compatible a i b j := by
  obtain ⟨p,s⟩ := (a.atSide i).rep
  obtain ⟨q,rfl⟩ := y.rep
  have h' : w.Fits (Cell.ofPath p) (Cell.ofPath q) := s ▸ k.side i
  obtain ⟨M,N,B,x,v,o⟩ := (w.segment p q h').draw
  have u : a.atSide i = M.state := s.trans (congrArg Cell.ofPath x.symm)
  apply B.reflect u (e.symm.trans u) _ (support_in_slot h' B x v o s)
    (support_in_slot h' B x v o (e.symm.trans s)) h
  rw [k.at_edge,s,prod_mk _ _ _ h',← v]; rfl

theorem restrict_swap (e : a.atSide true = b.atSide false) (k : w.Ok a y)
    (h : Swap (w.mount y a) (w.mount y b) c d) :
    ∃ f g, Swap a b f g ∧ c = w.mount y f ∧ d = w.mount y g := by
  obtain ⟨S,m,n⟩ := reflect e k h.middle
  have r : Swap a b (S.col false) (S.row true) :=
    ⟨S,(S.row_eq _ _).symm.trans m,(S.col_eq _ _).symm.trans n,rfl,rfl⟩
  exact ⟨_,_,r,h.unique (k.swap r)⟩

end Slot
end WeakUnits.Rewriting
