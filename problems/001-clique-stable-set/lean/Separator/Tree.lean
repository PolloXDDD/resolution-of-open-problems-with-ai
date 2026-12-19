import Separator.Threshold

/-! Compose local cuts along a binary tree. No balance assumption is needed. -/
namespace CS
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

inductive Tree (n : ℕ) where
  | leaf (v : V n)
  | fork (left right : Tree n)

namespace Tree
def region : Tree n → Set (V n)
  | leaf v => {v}
  | fork l r => region l ∪ region r

def nodes : Tree n → ℕ
  | leaf _ => 1
  | fork l r => nodes l + nodes r + 1

def Every (p : Set (V n) → Prop) : Tree n → Prop
  | leaf v => p {v}
  | fork l r => p (region l ∪ region r) ∧ Every p l ∧ Every p r

end Tree

abbrev Pool (n : ℕ) := Finset (Set (V n))

def Local (K S : Finset (V n)) (X A : Set (V n)) : Prop :=
  ∀ x ∈ X, (x ∈ K → x ∈ A) ∧ (x ∈ S → x ∉ A)

def Ready (D : Pool n) (K S : Finset (V n)) (X : Set (V n)) : Prop :=
  ∃ A ∈ D, Local K S X A

def mix (X Y A B C : Set (V n)) : Set (V n) :=
  {x | if x ∈ X then x ∈ A else if x ∈ Y then x ∈ B else x ∈ C}

def triples (D : Pool n) (X Y : Set (V n)) : Pool n :=
  ((D ×ˢ D) ×ˢ D).image (fun p => mix X Y p.1.1 p.1.2 p.2)

theorem triples_size (D : Pool n) (X Y : Set (V n)) :
    (triples D X Y).card ≤ D.card ^ 3 := by
  unfold triples
  apply le_trans card_image_le
  simp only [card_product, pow_succ, pow_zero, one_mul, le_refl]

theorem combine {D : Pool n} {K S : Finset (V n)} {X Y : Set (V n)}
    (hx : Ready D K S X) (hy : Ready D K S Y) (ho : Ready D K S (X ∪ Y)ᶜ) :
    ∃ A ∈ triples D X Y, Separates A K S := by
  obtain ⟨A, ha, left⟩ := hx
  obtain ⟨B, hb, right⟩ := hy
  obtain ⟨C, hc, out⟩ := ho
  refine ⟨mix X Y A B C, mem_image.mpr ⟨((A,B),C),
    mem_product.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hc⟩,rfl⟩, ?_⟩
  have both : ∀ x, (x ∈ K → x ∈ mix X Y A B C) ∧ (x ∈ S → x ∉ mix X Y A B C) := by
    intro x
    by_cases h : x ∈ X
    · simpa only [mix, Set.mem_setOf_eq, if_pos h] using left x h
    by_cases g : x ∈ Y
    · simpa only [mix, Set.mem_setOf_eq, if_neg h, if_pos g] using right x g
    have e : x ∈ (X ∪ Y)ᶜ := fun z => z.elim h g
    simpa only [mix, Set.mem_setOf_eq, if_neg h, if_neg g] using out x e
  exact ⟨fun x => (both x).1, fun x => (both x).2⟩

def catalog (D : Pool n) : Tree n → Pool n
  | .leaf v => triples D {v} {v}
  | .fork l r => (catalog D l ∪ catalog D r) ∪ triples D l.region r.region

theorem catalog_size (D : Pool n) (T : Tree n) :
    (catalog D T).card ≤ T.nodes * D.card ^ 3 := by
  induction T with
  | leaf v => simpa only [catalog, Tree.nodes, one_mul] using triples_size D {v} {v}
  | fork l r il ir =>
    rw [catalog, Tree.nodes, Nat.add_mul, Nat.add_mul, one_mul]
    exact le_trans (card_union_le _ _) (Nat.add_le_add
      (le_trans (card_union_le _ _) (Nat.add_le_add il ir)) (triples_size _ _ _))

theorem assemble {D : Pool n} (dz : ∅ ∈ D) (du : Set.univ ∈ D)
    {K S : Finset (V n)} (hd : Disjoint K S) (T : Tree n)
    (side : T.Every (fun X => Ready D K S X ∨ Ready D K S Xᶜ))
    (outside : Ready D K S T.regionᶜ) :
    ∃ A ∈ catalog D T, Separates A K S := by
  induction T with
  | leaf v =>
    have self : Ready D K S {v} := by
      by_cases hv : v ∈ K
      · refine ⟨Set.univ, du, ?_⟩
        intro x hx
        have e : x = v := hx
        subst x
        exact ⟨fun _ => Set.mem_univ _, fun hs => False.elim (disjoint_left.mp hd hv hs)⟩
      · refine ⟨∅, dz, ?_⟩
        intro x hx
        have e : x = v := hx
        subst x
        exact ⟨fun hk => False.elim (hv hk), fun _ => fun h => h⟩
    exact combine self self (by simpa only [Set.union_self] using outside)
  | fork l r il ir =>
    rw [Tree.Every] at side
    have head : ∀ (T : Tree n) (p : Set (V n) → Prop), T.Every p → p T.region := by
      intro t p ht
      cases t with
      | leaf v => exact ht
      | fork x y => exact ht.1
    rcases head l _ side.2.1 with lx | lo
    · rcases head r _ side.2.2 with rx | ro
      · obtain ⟨A, ha, good⟩ := combine lx rx outside
        exact ⟨A, mem_union.mpr (Or.inr ha), good⟩
      · obtain ⟨A, ha, good⟩ := ir side.2.2 ro
        exact ⟨A, mem_union.mpr (Or.inl (mem_union.mpr (Or.inr ha))), good⟩
    · obtain ⟨A, ha, good⟩ := il side.2.1 lo
      exact ⟨A, mem_union.mpr (Or.inl (mem_union.mpr (Or.inl ha))), good⟩

def opn (G : Graph n) (a : V n) : Set (V n) := {x | G.adj a x}
def cls (G : Graph n) (b : V n) : Set (V n) := {x | x = b ∨ G.adj x b}

def library (G : Graph n) : Pool n :=
  (univ.image (opn G) ∪ univ.image (cls G)) ∪ {∅, Set.univ}

theorem library_size (G : Graph n) : (library G).card ≤ n + n + 2 := by
  have a : (univ.image (opn G)).card ≤ n := le_trans card_image_le (card_fin n).le
  have b : (univ.image (cls G)).card ≤ n := le_trans card_image_le (card_fin n).le
  have c : ({∅, Set.univ} : Pool n).card ≤ 2 :=
    le_trans (card_insert_le _ _) (by simp)
  exact le_trans (card_union_le _ _) (Nat.add_le_add
    (le_trans (card_union_le _ _) (Nat.add_le_add a b)) c)

def Clean (G : Graph n) (K S : Finset (V n)) (X : Set (V n)) : Prop :=
  ∀ a ∈ S, a ∈ X → ∀ d ∈ S, d ∈ X → ∀ b ∈ K, b ∉ X → ∀ c ∈ K, c ∉ X →
    ¬ Path4 G a b c d

theorem one_side {G : Graph n} {K S : Finset (V n)} {X : Set (V n)}
    (hk : Clique G K) (hs : Stable G S) (h : Clean G K S X) :
    Ready (library G) K S X ∨ Ready (library G) K S Xᶜ := by
  let U := K.filter (fun x => x ∉ X)
  let W := S.filter (fun x => x ∈ X)
  have ku : U ⊆ K := filter_subset _ _
  have sw : W ⊆ S := filter_subset _ _
  have off : ∀ x ∈ U, x ∉ X := fun _ hx => (mem_filter.mp hx).2
  have onX : ∀ x ∈ W, x ∈ X := fun _ hx => (mem_filter.mp hx).2
  by_cases ne : U.Nonempty
  · by_cases miss : ∀ a ∈ W, ∃ b ∈ U, ¬ G.adj a b
    · have ban : ∀ a ∈ W, ∀ d ∈ W, ∀ b ∈ U, ∀ c ∈ U, ¬ Path4 G a b c d :=
        fun a ha d hd b hb c hc => h a (sw ha) (onX a ha) d (sw hd) (onX d hd)
          b (ku hb) (off b hb) c (ku hc) (off c hc)
      obtain ⟨b, hb, good⟩ := commonCore (K := U) (S := W)
        (fun _ hx _ hy => hk (ku hx) (ku hy)) (fun _ hx _ hy => hs (sw hx) (sw hy))
        ne ban miss
      left
      refine ⟨cls G b, mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inr (mem_image_of_mem _ (mem_univ b))))), ?_⟩
      intro x hx
      exact ⟨fun hK => or_iff_not_imp_left.mpr (hk hK (ku hb)),
        fun hS z => good x (mem_filter.mpr ⟨hS, hx⟩)
          (Or.resolve_left z (fun e => off b hb (e ▸ hx)))⟩
    · right
      obtain ⟨a, ha⟩ := not_forall.mp miss
      obtain ⟨hw, all⟩ := Classical.not_imp.mp ha
      refine ⟨opn G a, mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inl (mem_image_of_mem _ (mem_univ a))))), ?_⟩
      intro x hx
      exact ⟨fun hK => by
        change G.adj a x
        by_contra bad
        exact all ⟨x, mem_filter.mpr ⟨hK,hx⟩, bad⟩, fun hS => hs (sw hw) hS⟩
  · right
    refine ⟨∅, by simp [library], ?_⟩
    intro x hx
    exact ⟨fun hK => False.elim (ne ⟨x, mem_filter.mpr ⟨hK, hx⟩⟩),
      fun _ => fun h => h⟩

def NoOpposite (G : Graph n) (T : Tree n) : Prop :=
  ∀ K S, Clique G K → Stable G S → Disjoint K S →
    T.Every (fun X => Clean G K S X ∨ Clean G K S Xᶜ)

theorem tree_bound (G : Graph n) (T : Tree n) (full : T.region = Set.univ)
    (h : NoOpposite G T) :
    ∃ F, Separator G F ∧ F.card ≤ T.nodes * (n + n + 2) ^ 3 := by
  refine ⟨catalog (library G) T, ?_, le_trans (catalog_size _ _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (library_size G) _))⟩
  intro K S hk hs hd
  have dz : ∅ ∈ library G := by simp [library]
  have du : Set.univ ∈ library G := by simp [library]
  apply assemble dz du hd
  · have m := h K S hk hs hd
    clear h full
    induction T with
    | leaf v =>
      simp only [Tree.Every] at m ⊢
      rcases m with p | p
      · exact one_side hk hs p
      · simpa only [compl_compl] using (one_side hk hs p).symm
    | fork l r il ir =>
      rw [Tree.Every] at m ⊢
      refine ⟨?_, il m.2.1, ir m.2.2⟩
      rcases m.1 with p | p
      · exact one_side hk hs p
      · simpa only [compl_compl] using (one_side hk hs p).symm
  · rw [full, Set.compl_univ]
    exact ⟨∅, dz, fun _ hx => False.elim hx⟩

end
end CS
