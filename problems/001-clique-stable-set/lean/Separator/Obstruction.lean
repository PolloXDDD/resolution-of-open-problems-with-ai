import Separator.Model
namespace CS
variable {n : ℕ}

/-- In a noncomplete graph, look at the first prefix that is not a clique.
A block-free order forces the possible second vertices of induced paths
between a suitable ordered nonedge to form a clique. -/
theorem firstGap {G : Graph n} {r : Ranking n} (h : BlockFree G r)
    (ne : ∃ x y, x ≠ y ∧ ¬ G.adj x y) :
    ∃ a d, a ≠ d ∧ ¬ G.adj a d ∧
      ∀ b c u v, Path4 G a b c d → Path4 G a u v d → b ≠ u → G.adj b u := by
  classical
  let P := fun t => ∃ a d, r.pos a < t ∧ r.pos d = t ∧ ¬ G.adj a d
  have ex : ∃ t, P t := by
    obtain ⟨x,y,xy,no⟩ := ne
    have nxy : r.pos x ≠ r.pos y := fun e => xy (r.inj e)
    rcases lt_or_gt_of_ne nxy with lt | gt
    · exact ⟨_,x,y,lt,rfl,no⟩
    · exact ⟨_,y,x,gt,rfl,fun e => no (G.symm e)⟩
  obtain ⟨a,d,at',dt,no⟩ := Nat.find_spec ex
  have ad : r.pos a < r.pos d := dt.symm ▸ at'
  have prior : ∀ x y, r.pos x < r.pos d → r.pos y < r.pos d → x ≠ y → G.adj x y := by
    intro x y hx hy xy
    by_contra bad
    have nxy : r.pos x ≠ r.pos y := fun e => xy (r.inj e)
    rcases lt_or_gt_of_ne nxy with lt | gt
    · exact Nat.find_min ex (hy.trans_eq dt) ⟨x,y,lt,rfl,bad⟩
    · exact Nat.find_min ex (hx.trans_eq dt) ⟨y,x,gt,rfl,fun e => bad (G.symm e)⟩
  have before : ∀ b c, Path4 G a b c d → r.pos b < r.pos d := by
    intro b c p
    obtain ⟨ab, bc, dc, ac, db, _⟩ := p
    have neq : a ≠ c := fun e => no (G.symm (show G.adj d a from e.symm ▸ dc))
    have nc : ¬ r.pos c < r.pos d := fun lt => ac (prior a c ad lt neq)
    have nd : r.pos c ≠ r.pos d :=
      fun e => G.loopless d (by rw [r.inj e] at dc; exact dc)
    have nb : r.pos b ≠ r.pos d := fun e => no (r.inj e ▸ ab)
    by_contra big
    exact h (a := a) (b := b) (c := c) (d := d) ⟨ab,bc,dc,ac,db,no⟩
      (by omega) (by omega) (by omega) (by omega)
  refine ⟨a,d,fun e => (ne_of_lt ad) (congrArg r.pos e),no,?_⟩
  exact fun b c u v p q => prior b u (before b c p) (before u v q)

namespace Rook

def graph : Graph 9 where
  adj x y := x ≠ y ∧ (x.val / 3 = y.val / 3 ∨ x.val % 3 = y.val % 3)
  symm := fun h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩
  loopless := fun _ h => h.1 rfl

instance (x y : V 9) : Decidable (graph.adj x y) := by unfold graph; dsimp; infer_instance
instance (a b c d : V 9) : Decidable (Path4 graph a b c d) := by unfold Path4; infer_instance

def cell (i j : ℕ) : V 9 := ⟨(3*i+j)%9, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 4000000 in
theorem elbows : ∀ a d : V 9, a ≠ d → ¬ graph.adj a d →
    let i := 3 - a.val / 3 - d.val / 3
    let j := 3 - a.val % 3 - d.val % 3
    let b := cell i (a.val % 3)
    let c := cell i (d.val % 3)
    let u := cell (a.val / 3) j
    let v := cell (d.val / 3) j
    Path4 graph a b c d ∧ Path4 graph a u v d ∧ b ≠ u ∧ ¬ graph.adj b u := by
  decide +kernel

theorem no_order : ¬ ∃ r, BlockFree graph r := by
  rintro ⟨r, good⟩
  obtain ⟨a,d,ne,no,h⟩ := firstGap good ⟨0,4,by decide,by decide⟩
  have e := elbows a d ne no
  exact e.2.2.2 (h _ _ _ _ e.1 e.2.1 e.2.2.1)
end Rook
end CS
