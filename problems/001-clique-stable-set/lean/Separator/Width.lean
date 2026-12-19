import Separator.Model
import Mathlib.Data.Finset.Powerset

/-! Bounded induced matchings of cross nonedges. The code is a single subset. -/
namespace CS
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {G : Graph n} {r : Ranking n} {K S : Finset (V n)}

/-- Each late clique vertex has a private early stable non-neighbor.
The private witnesses are automatically distinct. -/
def PrivateMiss (G : Graph n) (B W : Finset (V n)) : Prop :=
  ∀ b ∈ B, ∃ x ∈ W, ¬ G.adj x b ∧ ∀ y ∈ B, y ≠ b → G.adj x y

def WidthAtMost (G : Graph n) (r : Ranking n) (d : ℕ) : Prop :=
  ∀ (t : ℕ) (B W : Finset (V n)), Clique G B → Stable G W →
    (∀ b ∈ B, t ≤ r.pos b) → (∀ x ∈ W, r.pos x < t) →
    PrivateMiss G B W → B.card ≤ d

def Hits (G : Graph n) (B W : Finset (V n)) : Prop :=
  ∀ x ∈ W, ∃ b ∈ B, ¬ G.adj x b

theorem minimal_hits {U W : Finset (V n)} (ok : Hits G U W) :
    ∃ B ⊆ U, Hits G B W ∧ PrivateMiss G B W := by
  let f := U.powerset.filter (fun B => Hits G B W)
  have ne : f.Nonempty := ⟨U, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ok⟩⟩
  obtain ⟨B, hb, least⟩ := f.exists_min_image Finset.card ne
  have sub := mem_powerset.mp (mem_filter.mp hb).1
  have hit := (mem_filter.mp hb).2
  refine ⟨B, sub, hit, ?_⟩
  intro b bb
  have lost : ¬ Hits G (B.erase b) W := by
    intro still
    have mem : B.erase b ∈ f :=
      mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset _ _) sub), still⟩
    exact (not_lt.mpr (least _ mem)) (card_erase_lt_of_mem bb)
  unfold Hits at lost
  obtain ⟨x, hx⟩ := not_forall.mp lost
  obtain ⟨xw, none⟩ := Classical.not_imp.mp hx
  obtain ⟨y, yb, xy⟩ := hit x xw
  have e : y = b := by
    by_contra diff
    exact none ⟨y, mem_erase.mpr ⟨diff,yb⟩,xy⟩
  refine ⟨x, xw, e ▸ xy, ?_⟩
  intro z zb diff
  by_contra bad
  exact none ⟨z, mem_erase.mpr ⟨diff,zb⟩,bad⟩

def leftOf (G : Graph n) (r : Ranking n) (a : V n) (B : Finset (V n)) (x : V n) :=
  r.pos x < r.pos a ∨ ∃ b ∈ B, ¬ G.adj a b ∧ r.pos x ≤ r.pos b

def manyCut (G : Graph n) (r : Ranking n) (a : V n) (B : Finset (V n)) : Set (V n) :=
  {x | (leftOf G r a B x ∧ ∀ b ∈ B, x = b ∨ G.adj x b) ∨
       (¬ leftOf G r a B x ∧ G.adj a x)}

def decode (G : Graph n) (r : Ranking n) (C : Finset (V n)) : Set (V n) :=
  if h : C.Nonempty then
    let a := (C.exists_min_image r.pos h).choose
    manyCut G r a (C.erase a)
  else Set.univ

theorem decode_insert (G : Graph n) (r : Ranking n) (a : V n) (B : Finset (V n))
    (early : ∀ b ∈ B, r.pos a < r.pos b) :
    decode G r (insert a B) = manyCut G r a B := by
  have non : (insert a B).Nonempty := ⟨a,mem_insert_self _ _⟩
  have na : a ∉ B := fun h => lt_irrefl _ (early a h)
  unfold decode
  rw [dif_pos non]
  let e := (insert a B).exists_min_image r.pos non
  have eq : e.choose = a := by
    rcases mem_insert.mp e.choose_spec.1 with eq | mem
    · exact eq
    · exact False.elim ((not_lt.mpr (e.choose_spec.2 a (mem_insert_self _ _)))
        (early e.choose mem))
  change manyCut G r e.choose ((insert a B).erase e.choose) = _
  rw [eq, erase_insert na]

theorem small_code {d : ℕ} (h : WidthAtMost G r d) (hc : Clique G K)
    (hs : Stable G S) (hd : Disjoint K S) :
    ∃ C : Finset (V n), C.card ≤ d+1 ∧ Separates (decode G r C) K S := by
  by_cases non : S.Nonempty
  · obtain ⟨u, hu⟩ := non
    let P := fun t : ℕ => ∃ a ∈ S, r.pos a ≤ t ∧ ∀ b ∈ K, t < r.pos b → G.adj a b
    have ex : ∃ t, P t := ⟨n,u,hu,(r.lt u).le,
      fun b _ hnb => False.elim (Nat.lt_asymm hnb (r.lt b))⟩
    let t := Nat.find ex
    have least : ∀ m < t, ¬ P m := fun m hm => Nat.find_min ex hm
    obtain ⟨a, ha, at', covers⟩ := (show P t from Nat.find_spec ex)
    let U := K.filter (fun x => t ≤ r.pos x)
    let W := S.filter (fun x => r.pos x < t)
    have ku : U ⊆ K := filter_subset _ _
    have sw : W ⊆ S := filter_subset _ _
    have early : ∀ x ∈ W, r.pos x < t := fun _ hx => (mem_filter.mp hx).2
    have hits : Hits G U W := by
      intro x hx
      have xt := early x hx
      by_contra none
      apply least (t-1) (by omega)
      refine ⟨x, sw hx, by omega, ?_⟩
      intro k hk htk
      by_contra hxk
      exact none ⟨k, mem_filter.mpr ⟨hk,by omega⟩, hxk⟩
    obtain ⟨B, sub, hit, priv⟩ := minimal_hits hits
    have kb : B ⊆ K := Subset.trans sub ku
    have late : ∀ b ∈ B, t ≤ r.pos b := fun _ hb => (mem_filter.mp (sub hb)).2
    have size := h t B W (fun _ hx _ hy => hc (kb hx) (kb hy))
      (fun _ hx _ hy => hs (sw hx) (sw hy)) late early priv
    have first : ∀ b ∈ B, r.pos a < r.pos b := by
      intro b hb
      have ne : r.pos a ≠ r.pos b :=
        fun e => disjoint_left.mp hd (kb hb) (r.inj e ▸ ha)
      exact lt_of_le_of_ne (at'.trans (late b hb)) ne
    refine ⟨insert a B, (card_insert_le _ _).trans (Nat.succ_le_succ size), ?_⟩
    rw [decode_insert G r a B first]
    constructor
    · intro x hx
      by_cases left : leftOf G r a B x
      · exact Or.inl ⟨left, fun b hb => or_iff_not_imp_left.mpr (hc hx (kb hb))⟩
      · have tx : t < r.pos x := by
          by_contra small
          have ne : r.pos x ≠ r.pos a :=
            fun e => disjoint_left.mp hd hx ((r.inj e).symm ▸ ha)
          have ax : ¬ r.pos x < r.pos a := fun e => left (Or.inl e)
          obtain ⟨b,hb,ab⟩ := hit a (mem_filter.mpr ⟨ha,by omega⟩)
          exact left (Or.inr ⟨b,hb,ab,(le_of_not_gt small).trans (late b hb)⟩)
        exact Or.inr ⟨left,covers x hx tx⟩
    · intro x hx inside
      rcases inside with ⟨left, all⟩ | ⟨_, ax⟩
      · have xt : r.pos x < t := by
          rcases left with xa | ⟨b,hb,ab,xb⟩
          · exact lt_of_lt_of_le xa at'
          · have bt : ¬ t < r.pos b := fun e => ab (covers b (kb hb) e)
            have ne : r.pos x ≠ r.pos b :=
              fun e => disjoint_left.mp hd (kb hb) (r.inj e ▸ hx)
            omega
        obtain ⟨b,hb,xb⟩ := hit x (mem_filter.mpr ⟨hx,xt⟩)
        exact xb ((all b hb).resolve_left (fun e => disjoint_left.mp hd (kb hb) (e ▸ hx)))
      · exact hs ha hx ax
  · refine ⟨∅, by simp, ?_⟩
    rw [not_nonempty_iff_eq_empty.mp non]
    simp [Separates, decode]

def codes (n k : ℕ) : Finset (Finset (V n)) :=
  univ.powerset.filter (fun C => C.card ≤ k)

def volume (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => volume n k + n.choose (k+1)

theorem code_mem {k : ℕ} {B : Finset (V n)} :
    B ∈ codes n k ↔ B.card ≤ k := by simp [codes]

theorem codes_card (n k : ℕ) : (codes n k).card = volume n k := by
  induction k with
  | zero =>
    have base : codes n 0 = {∅} := by ext; simp [code_mem]
    rw [base, card_singleton, volume]
  | succ k ih =>
    have split : codes n (k+1) = codes n k ∪ powersetCard (k+1) univ := by
      ext B
      simp only [code_mem, mem_union, mem_powersetCard, subset_univ, true_and]
      omega
    have dis : Disjoint (codes n k) (powersetCard (k+1) univ) := by
      apply disjoint_left.mpr
      intro B hb hc
      have le := code_mem.mp hb
      have eq := (mem_powersetCard.mp hc).2
      omega
    rw [split,card_union_of_disjoint dis,ih,card_powersetCard,card_fin,volume]

theorem width_bound {d : ℕ} (h : WidthAtMost G r d) :
    ∃ F, Separator G F ∧ F.card ≤ volume n (d+1) := by
  refine ⟨(codes n (d+1)).image (decode G r), ?_,
    le_trans card_image_le (codes_card n (d+1)).le⟩
  intro K S hc hs hd
  obtain ⟨C,size,sep⟩ := small_code h hc hs hd
  exact ⟨_,mem_image.mpr ⟨C,code_mem.mpr size,rfl⟩,sep⟩

theorem volume_le (n k : ℕ) : volume n k ≤ (n+1)^k := by
  induction k with
  | zero => simp [volume]
  | succ k ih =>
    let P := (univ : Finset (V n)) ×ˢ codes n k
    let f := fun p : V n × Finset (V n) => insert p.1 p.2
    have sub : codes n (k+1) ⊆ insert ∅ (P.image f) := by
      intro B hb
      by_cases h : B.Nonempty
      · obtain ⟨x,hx⟩ := h
        have small := code_mem.mp hb
        have eq := card_erase_add_one hx
        exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨(x, B.erase x),
          mem_product.mpr ⟨mem_univ _,code_mem.mpr (by dsimp; omega)⟩,insert_erase hx⟩))
      · exact mem_insert.mpr (Or.inl (not_nonempty_iff_eq_empty.mp h))
    have step := (card_le_card sub).trans (card_insert_le _ _)
    have size : (P.image f).card ≤ n * (n+1)^k := by
      apply le_trans card_image_le
      unfold P
      rw [card_product,card_fin,codes_card]
      exact Nat.mul_le_mul_left _ ih
    rw [codes_card] at step
    rw [pow_succ, Nat.mul_comm, Nat.add_mul, one_mul]
    have pos : 0 < (n+1)^k := Nat.pow_pos (by omega)
    exact step.trans (Nat.add_le_add size pos)

theorem width_one_iff : WidthAtMost G r 1 ↔ BlockFree G r := by
  constructor
  · intro wid a b c d path ab ac db dc
    obtain ⟨eab,ebc,edc,nac,ndb,nad⟩ := path
    have bc : b ≠ c := fun e => G.loopless c (by subst b; exact ebc)
    have cl : Clique G {b,c} := by
      intro x hx y hy ne
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact False.elim (ne rfl)
      · exact ebc
      · exact G.symm ebc
      · exact False.elim (ne rfl)
    have st : Stable G {a,d} := by
      intro x hx y hy
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact G.loopless _
      · exact nad
      · exact fun e => nad (G.symm e)
      · exact G.loopless _
    have priv : PrivateMiss G {b,c} {a,d} := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · refine ⟨d, by simp, ndb, ?_⟩
        intro y hy ne
        simp only [mem_insert,mem_singleton] at hy
        exact (hy.resolve_left ne).symm ▸ edc
      · refine ⟨a, by simp, nac, ?_⟩
        intro y hy ne
        simp only [mem_insert,mem_singleton] at hy
        exact (hy.resolve_right ne).symm ▸ eab
    have le := wid (min (r.pos b) (r.pos c)) _ _ cl st
      (by simp) (by simp [ab,ac,db,dc]) priv
    exact bc (card_le_one.mp le b (by simp) c (by simp))
  · intro h t B W cl st late early priv
    apply card_le_one.mpr
    intro b hb c hc
    by_contra ne
    obtain ⟨d,hd,db,ds⟩ := priv b hb
    obtain ⟨a,ha,ac,as'⟩ := priv c hc
    exact h (a:=a) (b:=b) (c:=c) (d:=d)
      ⟨as' b hb ne, cl hb hc ne, ds c hc (Ne.symm ne), ac, db, st ha hd⟩
      (lt_of_lt_of_le (early a ha) (late b hb)) (lt_of_lt_of_le (early a ha) (late c hc))
      (lt_of_lt_of_le (early d hd) (late b hb)) (lt_of_lt_of_le (early d hd) (late c hc))

end
end CS
