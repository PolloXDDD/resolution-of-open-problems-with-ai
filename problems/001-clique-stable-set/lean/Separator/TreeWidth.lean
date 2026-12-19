import Separator.Tree
import Separator.Width

/-! The direction can depend on the input even for bounded matchings. -/
namespace CS
open Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} {G : Graph n} {K S : Finset (V n)}

def meetCut (G : Graph n) (B : Finset (V n)) : Set (V n) :=
  {x | ∀ b ∈ B, x = b ∨ G.adj x b}

def poolFor (G : Graph n) (d : ℕ) : Pool n :=
  insert ∅ (univ.image (opn G) ∪ (codes n d).image (meetCut G))

theorem pool_size (G : Graph n) (d : ℕ) :
    (poolFor G d).card ≤ n + volume n d + 1 := by
  unfold poolFor
  exact le_trans (card_insert_le _ _) (Nat.succ_le_succ
    (le_trans (card_union_le _ _) (Nat.add_le_add
      (le_trans card_image_le (card_fin n).le)
      (le_trans card_image_le (codes_card n d).le))))

def SideWidth (G : Graph n) (K S : Finset (V n)) (X : Set (V n)) (d : ℕ) : Prop :=
  ∀ B ⊆ K.filter (fun x => x ∉ X), PrivateMiss G B (S.filter (fun x => x ∈ X)) →
    B.card ≤ d

theorem local_width {X : Set (V n)} (hk : Clique G K) (hs : Stable G S)
    (side : SideWidth G K S X d) :
    Ready (poolFor G d) K S X ∨ Ready (poolFor G d) K S Xᶜ := by
  let U := K.filter (fun x => x ∉ X)
  let W := S.filter (fun x => x ∈ X)
  by_cases hit : Hits G U W
  · obtain ⟨B,sub,ok,priv⟩ := minimal_hits hit
    have small := side B sub priv
    left
    refine ⟨meetCut G B, mem_insert_of_mem (mem_union.mpr (Or.inr
      (mem_image_of_mem _ (code_mem.mpr small)))), ?_⟩
    intro x hx
    constructor
    · exact fun xk b hb => or_iff_not_imp_left.mpr (hk xk (mem_filter.mp (sub hb)).1)
    · intro xs mem
      obtain ⟨b,hb,bad⟩ := ok x (mem_filter.mpr ⟨xs,hx⟩)
      exact bad ((mem b hb).resolve_left (fun e => (mem_filter.mp (sub hb)).2 (e ▸ hx)))
  · unfold Hits at hit
    obtain ⟨a,ha⟩ := not_forall.mp hit
    obtain ⟨hw,none⟩ := Classical.not_imp.mp ha
    right
    refine ⟨opn G a, mem_insert_of_mem (mem_union.mpr (Or.inl
      (mem_image_of_mem _ (mem_univ a)))), ?_⟩
    intro x hx
    refine ⟨?_, fun xs => hs (mem_filter.mp hw).1 xs⟩
    intro xk
    change G.adj a x
    by_contra bad
    exact none ⟨x,mem_filter.mpr ⟨xk,hx⟩,bad⟩

def TreeWidthAtMost (G : Graph n) (T : Tree n) (d : ℕ) : Prop :=
  ∀ K S, Clique G K → Stable G S → Disjoint K S →
    T.Every (fun X => SideWidth G K S X d ∨ SideWidth G K S Xᶜ d)

theorem tree_width_bound (G : Graph n) (T : Tree n) (full : T.region = Set.univ)
    (h : TreeWidthAtMost G T d) :
    ∃ F, Separator G F ∧ F.card ≤ T.nodes * (n + volume n d + 1) ^ 3 := by
  refine ⟨catalog (poolFor G d) T, ?_, le_trans (catalog_size _ _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pool_size G d) _))⟩
  intro K S hk hs hd
  have dz : ∅ ∈ poolFor G d := mem_insert_self _ _
  have du : Set.univ ∈ poolFor G d := by
    have e : meetCut G ∅ = Set.univ := by ext; simp [meetCut]
    exact mem_insert_of_mem (mem_union.mpr (Or.inr
      (mem_image.mpr ⟨∅,code_mem.mpr (by simp),e⟩)))
  apply assemble dz du hd
  · have m := h K S hk hs hd
    clear h full
    have step : ∀ X, SideWidth G K S X d ∨ SideWidth G K S Xᶜ d →
        Ready (poolFor G d) K S X ∨ Ready (poolFor G d) K S Xᶜ := by
      intro X dir
      rcases dir with p | p
      · exact local_width hk hs p
      · simpa only [compl_compl] using (local_width hk hs p).symm
    induction T with
    | leaf v => exact step _ m
    | fork l r il ir =>
      rw [Tree.Every] at m ⊢
      exact ⟨step _ m.1, il m.2.1, ir m.2.2⟩
  · rw [full, Set.compl_univ]
    exact ⟨∅, dz, fun _ hx => False.elim hx⟩
end
end CS
