module
public import WeakUnits.TrackLifting

@[expose] public section

/-! # The terminal end of a cylinder also has the relative lifting property -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Track

def maximum (t u : Arrow n 1) : Arrow n 1 where
  atV i h := max (t.atV i h) (u.atV i h)
  bound i h := Nat.max_le.mpr ⟨t.bound i h,u.bound i h⟩
  mono i j hi hj le := by
    have := t.mono i j hi hj le
    have := u.mono i j hi hj le
    omega

theorem max_zero (t : Arrow n 1) : maximum t (const 0 n) = t :=
  Arrow.ext fun i h => Nat.max_eq_left (Nat.zero_le (t.atV i h))

theorem max_one (t : Arrow n 1) : maximum t (const 1 n) = const 1 n :=
  Arrow.ext fun i h => Nat.max_eq_right (t.bound i h)

theorem one_max (t : Arrow n 1) : maximum (const 1 n) t = const 1 n :=
  Arrow.ext fun i h => Nat.max_eq_left (t.bound i h)

open Relative Relative.Terminal CutMaps.Nerve

theorem right (U V : Sub K) :
    Vertical.Anodyne (inside ((line U).union (endAt V 1)) (line V)) := by
  intro T D W k p
  let L := Vertical.product (line V).space D
  let A := Vertical.box (inside ((line U).union (endAt V 1)) (line V)) W
  let move {n} (x : L.obj n) (s : Simplex interval n) : L.obj n :=
    (⟨(x.1.val.1,maximum x.1.val.2 (Arrow.time s)),x.1.property⟩,x.2)
  have stay {n} (x : L.obj n) (s) (u : A.holds x) : A.holds (move x s) := by
    rcases u with (h|⟨h,e⟩)|h
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨h,(congrArg (fun t => maximum t (Arrow.time s)) e).trans (one_max _)⟩)
    exact .inr h
  have land {n} (x : L.obj n) : A.holds (move x (endpoint n true)) :=
    .inl (.inr ⟨x.1.property,max_one _⟩)
  have eq {n} {x y : L.obj n} (h : A.holds x) (g : A.holds y) (e : x = y) :
      p.val x h = p.val y g := by subst y; rfl
  obtain ⟨H,nh,hH,_⟩ := k true L A (fun x => p.val _ (land x))
    (fun x h s => p.val _ (stay x s h)) (fun u _ => p.nat u _ _) (fun u _ _ _ => p.nat u _ _)
    (fun _ _ => rfl)
  exact ⟨fun x => H x (endpoint _ false),fun u x => nh u x _,
    fun x h => (hH x h _).trans (eq _ _ (Prod.ext (Subtype.ext (Prod.ext rfl (max_zero _))) rfl))⟩

theorem either (U V : Sub K) (i : Fin 2) :
    Vertical.Anodyne (inside ((line U).union (endAt V i)) (line V)) := by
  have e : i = 0 ∨ i = 1 := by omega
  intro T D W
  rcases e with rfl|rfl
  · exact (slide U V).anodyne
  exact right U V

end Track
end WeakUnits.Pasting
