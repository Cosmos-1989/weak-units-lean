module
public import WeakUnits.LiftJoints
public import WeakUnits.Truncation

@[expose] public section

/-! # Existence and compatibility of units descend at every joint -/

namespace WeakUnits.Cells.FaceMap
universe u
variable {B C : Type u} {d directions : Nat}
    {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {X : Layer T}

namespace Cover
variable {V : Layer X.next} (i : Fin directions) (h : i.val = d)
    (p : f.Cover X) (q : p.next.Cover V)
    {L : Parallel q.src} {M : Parallel V} (e : q.Detects L M)

include e in
theorem units_image (s : Function.Surjective f.map) (v : HasUnits q.src i h L) :
    HasUnits V i h M := by
  intro a
  obtain ⟨b,rfl⟩ := s a
  intro x
  obtain ⟨y,rfl⟩ := p.onto b x
  obtain ⟨t,k⟩ := v b y
  exact ⟨send p q t,(acts i h p q e y t).mp k⟩

include e in
theorem compatible_image (g : LiftsJoints f) (v : CompatibleUnits q.src i h L) :
    CompatibleUnits V i h M := by
  intro j a b c w
  obtain ⟨a',b',c',t,rfl,rfl⟩ := g w
  obtain rfl := T.unique w (f.joint t)
  intro x y
  obtain ⟨x',rfl⟩ := p.onto a' x
  obtain ⟨y',rfl⟩ := p.onto b' y
  intro u r
  obtain ⟨u',rfl⟩ := onto_hom p q x' x' u
  obtain ⟨r',rfl⟩ := onto_hom p q y' y' r
  intro l k
  have z := (acts i h p q e _ _).mp (v t x' y' u' r'
    ((acts i h p q e x' u').mpr l) ((acts i h p q e y' r').mpr k))
  have low :
      send p q (q.src.op (.low t x' x' y' y') u' r') =
        V.op (p.next.joint (.low t x' x' y' y')) (send p q u') (send p q r') :=
    q.mult _ _ _
  rw [low] at z
  have aux (s : X.X (f.map c'))
      (joint : X.next.P j ⟨f.map a',p.val a' x',p.val a' x'⟩
        ⟨f.map b',p.val b' y',p.val b' y'⟩ ⟨f.map c',s,s⟩)
      (hs : s = X.op (f.joint t) (p.val a' x') (p.val b' y'))
      (a : Acts V i h M (x := s) (V.op joint (send p q u') (send p q r'))) :
      Acts V i h M (x := X.op w (p.val a' x') (p.val b' y'))
        (V.op (.low w _ _ _ _) (send p q u') (send p q r')) := by
    subst s
    exact a
  exact aux _ (p.next.joint (.low t x' x' y' y')) (p.mult t x' y') z

end Cover

end WeakUnits.Cells.FaceMap
