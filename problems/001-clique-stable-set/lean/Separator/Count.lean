import Separator.Threshold

open Finset
namespace CS
variable {n : ℕ}

def pairs (r : Ranking n) : Finset (V n × V n) :=
  (univ : Finset (V n)).offDiag.filter (fun p => r.pos p.1 < r.pos p.2)

theorem pairs_card (r : Ranking n) :
    (pairs r).card ≤ (n * n - n) / 2 := by
  let F := pairs r
  have rev : (F.image Prod.swap).card = F.card :=
    card_image_of_injective _ (fun x y h => by
      simpa using congrArg Prod.swap h)
  have dis : Disjoint F (F.image Prod.swap) := by
    refine disjoint_left.mpr ?_
    intro p hp him
    obtain ⟨q, hq, rfl⟩ := mem_image.mp him
    have lt : r.pos q.1 < r.pos q.2 := (mem_filter.mp hq).2
    have gt : r.pos q.2 < r.pos q.1 := (mem_filter.mp hp).2
    exact lt_asymm lt gt
  have sub : F ∪ F.image Prod.swap ⊆ (univ : Finset (V n)).offDiag := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _,
        (mem_offDiag.mp (mem_filter.mp hq).1).2.2.symm⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis, rev, offDiag_card, card_fin] at bound
  change F.card ≤ _
  omega

def initial (r : Ranking n) (t : ℕ) : Set (V n) := {x | r.pos x < t}

noncomputable def family (G : Graph n) (r : Ranking n) : Finset (Set (V n)) := by
  classical
  exact ((range (n+1)).image (initial r)) ∪
    ((pairs r).image fun p => pairCut G r p.1 p.2)

theorem family_card (G : Graph n) (r : Ranking n) :
    (family G r).card ≤ n + 1 + (n * n - n) / 2 := by
  classical
  unfold family
  apply le_trans (card_union_le _ _)
  exact Nat.add_le_add (le_trans card_image_le (card_range _).le)
    (le_trans card_image_le (pairs_card r))

theorem family_works {G : Graph n} {r : Ranking n} (h : BlockFree G r) :
    Separator G (family G r) := by
  classical
  intro K S hc hs hd
  by_cases inv : ∃ u ∈ S, ∃ v ∈ K, r.pos u < r.pos v
  · obtain ⟨a, _, b, _, ab, good⟩ := crossing h hc hs hd inv
    have mem : (a, b) ∈ pairs r :=
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _,
        fun e => (ne_of_lt ab) (congrArg r.pos e)⟩, ab⟩
    exact ⟨_, mem_union.mpr (Or.inr (mem_image.mpr ⟨(a,b), mem, rfl⟩)), good⟩
  · suffices ∃ t ≤ n, Separates (initial r t) K S by
      obtain ⟨t, ht, sep⟩ := this
      exact ⟨_, mem_union.mpr (Or.inl
        (mem_image.mpr ⟨t, mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩)), sep⟩
    by_cases ne : S.Nonempty
    · obtain ⟨a, ha, amin⟩ := S.exists_min_image r.pos ne
      refine ⟨r.pos a, (r.lt a).le, ?_, fun x hx => not_lt.mpr (amin x hx)⟩
      intro x hx
      have hle : r.pos x ≤ r.pos a := le_of_not_gt (fun e => inv ⟨a, ha, x, hx, e⟩)
      exact lt_of_le_of_ne hle (fun e => Finset.disjoint_left.mp hd hx ((r.inj e).symm ▸ ha))
    · exact ⟨n, le_rfl, fun x _ => r.lt x, fun x hx => False.elim (ne ⟨x, hx⟩)⟩

theorem ordered_bound {G : Graph n} {r : Ranking n} (h : BlockFree G r) :
    ∃ F, Separator G F ∧ F.card ≤ n + 1 + (n * n - n) / 2 :=
  ⟨family G r, family_works h, family_card G r⟩

theorem perfectly_orderable_bound (G : Graph n) (h : ∃ r, PerfectOrder G r) :
    ∃ F, Separator G F ∧ F.card ≤ n + 1 + (n * n - n) / 2 := by
  obtain ⟨r, hr⟩ := h
  exact ordered_bound (perfectOrder_blockFree hr)
end CS
