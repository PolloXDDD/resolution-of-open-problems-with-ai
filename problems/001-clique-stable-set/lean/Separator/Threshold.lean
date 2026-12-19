import Separator.Model

namespace CS
variable {n : ℕ} {G : Graph n} {r : Ranking n} {K S : Finset (V n)}

/-- Combine individual non-neighbors into a single common non-neighbor. -/
theorem commonCore (hc : Clique G K) (hs : Stable G S)
    (late : K.Nonempty)
    (ban : ∀ a ∈ S, ∀ d ∈ S, ∀ b ∈ K, ∀ c ∈ K, ¬ Path4 G a b c d)
    (miss : ∀ a ∈ S, ∃ k ∈ K, ¬ G.adj a k) :
    ∃ k ∈ K, ∀ a ∈ S, ¬ G.adj a k := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨k, hk⟩ := late
    exact ⟨k, hk, by simp⟩
  | @insert a T _ ih =>
    have sub : T ⊆ insert a T := Finset.subset_insert _ _
    have ha : a ∈ insert a T := Finset.mem_insert_self _ _
    obtain ⟨b, hb, old⟩ := ih
      (fun _ hx _ hy => hs (sub hx) (sub hy))
      (fun x hx y hy => ban x (sub hx) y (sub hy)) (fun x hx => miss x (sub hx))
    by_cases hab : G.adj a b
    · obtain ⟨c, hc', hac⟩ := miss a ha
      refine ⟨c, hc', ?_⟩
      intro d hd hdc
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hac hdc
      have hbc := hc hb hc' (fun e => hac (e ▸ hab))
      exact ban a ha d (sub hd) b hb c hc'
        ⟨hab, hbc, hdc, hac, old d hd, hs ha (sub hd)⟩
    · refine ⟨b, hb, ?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hab
      · exact old d hd

theorem commonMiss (h : BlockFree G r) (hc : Clique G K) (hs : Stable G S)
    (t : ℕ) (late : ∃ k ∈ K, t ≤ r.pos k)
    (early : ∀ a ∈ S, r.pos a < t)
    (miss : ∀ a ∈ S, ∃ k ∈ K, t ≤ r.pos k ∧ ¬ G.adj a k) :
    ∃ k ∈ K, t ≤ r.pos k ∧ ∀ a ∈ S, ¬ G.adj a k := by
  let U := K.filter (fun x => t ≤ r.pos x)
  have sub : U ⊆ K := Finset.filter_subset _ _
  have ge : ∀ x ∈ U, t ≤ r.pos x := fun _ hx => (Finset.mem_filter.mp hx).2
  obtain ⟨k, hk, ht⟩ := late
  have ne : U.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, ht⟩⟩
  have ban : ∀ a ∈ S, ∀ d ∈ S, ∀ b ∈ U, ∀ c ∈ U, ¬ Path4 G a b c d :=
    fun a ha d hd b hb c hc' p => h p
      (lt_of_lt_of_le (early a ha) (ge b hb)) (lt_of_lt_of_le (early a ha) (ge c hc'))
      (lt_of_lt_of_le (early d hd) (ge b hb)) (lt_of_lt_of_le (early d hd) (ge c hc'))
  have miss' : ∀ a ∈ S, ∃ k ∈ U, ¬ G.adj a k := by
    intro a ha
    obtain ⟨x, hx, tx, neg⟩ := miss a ha
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, tx⟩, neg⟩
  obtain ⟨b, hb, good⟩ := commonCore (K := U)
    (fun _ hx _ hy => hc (sub hx) (sub hy)) hs ne ban miss'
  exact ⟨b, sub hb, ge b hb, good⟩

/-- b belongs to K and a belongs to S. A nonedge puts the boundary
just after b. An edge puts it just before a. -/
noncomputable def boundary (G : Graph n) (r : Ranking n) (a b : V n) : ℕ := by
  classical
  exact if G.adj a b then r.pos a else r.pos b + 1

def pairCut (G : Graph n) (r : Ranking n) (a b : V n) : Set (V n) :=
  {x | (r.pos x < boundary G r a b ∧ (x = b ∨ G.adj x b)) ∨
    (boundary G r a b ≤ r.pos x ∧ G.adj a x)}

/-- The critical rank can always be recovered from the witnesses. -/
theorem crossing (h : BlockFree G r) (hc : Clique G K) (hs : Stable G S)
    (hd : Disjoint K S) (inv : ∃ u ∈ S, ∃ v ∈ K, r.pos u < r.pos v) :
    ∃ a ∈ S, ∃ b ∈ K, r.pos a < r.pos b ∧ Separates (pairCut G r a b) K S := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := inv
  let P := fun t : ℕ => ∃ a ∈ S, r.pos a ≤ t ∧ ∀ b ∈ K, t < r.pos b → G.adj a b
  have ex : ∃ t, P t := by
    refine ⟨n, u, hu, (r.lt u).le, ?_⟩
    exact fun b _ hnb => False.elim (Nat.lt_asymm hnb (r.lt b))
  let t := Nat.find ex
  have least : ∀ m < t, ¬ P m := fun m hm => Nat.find_min ex hm
  obtain ⟨a, ha, at', covers⟩ := (show P t from Nat.find_spec ex)
  have late : ∃ b ∈ K, t ≤ r.pos b := by
    by_cases hvt : t ≤ r.pos v
    · exact ⟨v, hv, hvt⟩
    by_contra none
    apply least (t-1) (by omega)
    exact ⟨u, hu, by omega, fun b hb htb => False.elim (none ⟨b, hb, by omega⟩)⟩
  let T := S.filter (fun x => r.pos x < t)
  have sub : T ⊆ S := Finset.filter_subset _ _
  have early : ∀ x ∈ T, r.pos x < t := fun _ hx => (Finset.mem_filter.mp hx).2
  have miss : ∀ x ∈ T, ∃ k ∈ K, t ≤ r.pos k ∧ ¬ G.adj x k := by
    intro x hx
    have xt := early x hx
    by_contra none
    apply least (t-1) (by omega)
    refine ⟨x, sub hx, by omega, ?_⟩
    intro k hk htk
    by_contra hxk
    exact none ⟨k, hk, by omega, hxk⟩
  obtain ⟨b, hb, tb, avoids⟩ := commonMiss h hc
    (S := T) (fun _ hx _ hy => hs (sub hx) (sub hy)) t late early miss
  have ab : r.pos a < r.pos b := by
    have ne : r.pos a ≠ r.pos b :=
      fun e => Finset.disjoint_left.mp hd hb (r.inj e ▸ ha)
    omega
  have cases' : (G.adj a b ∧ r.pos a = t) ∨ (¬ G.adj a b ∧ r.pos b = t) := by
    by_cases hab : G.adj a b
    · have na : ¬ r.pos a < t :=
        fun hlt => avoids a (Finset.mem_filter.mpr ⟨ha, hlt⟩) hab
      exact Or.inl ⟨hab, by omega⟩
    · have nb : ¬ t < r.pos b := fun hlt => hab (covers b hb hlt)
      exact Or.inr ⟨hab, by omega⟩
  refine ⟨a, ha, b, hb, ab, ?_, ?_⟩
  · intro x hx
    by_cases left : r.pos x < boundary G r a b
    · exact Or.inl ⟨left, or_iff_not_imp_left.mpr (hc hx hb)⟩
    · have tx : t < r.pos x := by
        unfold boundary at left
        rcases cases' with ⟨hab, eq⟩ | ⟨hab, eq⟩
        · rw [if_pos hab] at left
          have ne : r.pos x ≠ r.pos a :=
            fun e => Finset.disjoint_left.mp hd hx ((r.inj e).symm ▸ ha)
          omega
        · rw [if_neg hab] at left
          omega
      exact Or.inr ⟨le_of_not_gt left, covers x hx tx⟩
  · intro x hx hxcut
    have ne : x ≠ b := fun e => Finset.disjoint_left.mp hd hb (e ▸ hx)
    rcases hxcut with ⟨left, hxadj⟩ | ⟨_, hax⟩
    · have xt : r.pos x < t := by
        unfold boundary at left
        rcases cases' with ⟨hab, eq⟩ | ⟨hab, eq⟩
        · rw [if_pos hab] at left
          omega
        · rw [if_neg hab] at left
          have nr : r.pos x ≠ r.pos b := fun e => ne (r.inj e)
          omega
      exact avoids x (Finset.mem_filter.mpr ⟨hx, xt⟩) (hxadj.resolve_left ne)
    · exact hs ha hx hax

end CS
