import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-! The question is a proposition, separate from every proved bound. -/
namespace CS

abbrev V (n : ℕ) := Fin n

structure Graph (n : ℕ) where
  adj : V n → V n → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

variable {n : ℕ}

def Clique (G : Graph n) (K : Finset (V n)) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x ≠ y → G.adj x y

def Stable (G : Graph n) (S : Finset (V n)) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ¬ G.adj x y

/-- Every induced subgraph has a proper coloring using at most the
size of one of its cliques. Colors outside U are immaterial. -/
def Perfect (G : Graph n) : Prop :=
  ∀ U : Finset (V n), ∃ K : Finset (V n), K ⊆ U ∧ Clique G K ∧
    ∃ c : V n → ℕ, (∀ x ∈ U, c x < K.card) ∧
      ∀ x ∈ U, ∀ y ∈ U, G.adj x y → c x ≠ c y

def Separates (A : Set (V n)) (K S : Finset (V n)) : Prop :=
  (∀ x ∈ K, x ∈ A) ∧ (∀ x ∈ S, x ∉ A)

def Separator (G : Graph n) (F : Finset (Set (V n))) : Prop :=
  ∀ K S, Clique G K → Stable G S → Disjoint K S →
    ∃ A ∈ F, Separates A K S

/-- The polynomial CS-separation problem for perfect graphs, still open here. -/
def PerfectCS : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, ∀ G : Graph n, Perfect G →
    ∃ F, Separator G F ∧ F.card ≤ C * (n + 1) ^ d

/-- Ranks need not be the input labels. -/
structure Ranking (n : ℕ) where
  pos : V n → ℕ
  lt : ∀ v, pos v < n
  inj : Function.Injective pos

/-- a-b-c-d in path order. The edge/nonedge pattern forces distinctness
except possibly the endpoints, which cannot coincide either. -/
def Path4 (G : Graph n) (a b c d : V n) : Prop :=
  G.adj a b ∧ G.adj b c ∧ G.adj d c ∧
  ¬ G.adj a c ∧ ¬ G.adj d b ∧ ¬ G.adj a d

def PerfectOrder (G : Graph n) (r : Ranking n) : Prop :=
  ∀ ⦃a b c d⦄, Path4 G a b c d → r.pos a < r.pos b → r.pos d < r.pos c → False

/-- Both ends precede both middle vertices. -/
def BlockFree (G : Graph n) (r : Ranking n) : Prop :=
  ∀ ⦃a b c d⦄, Path4 G a b c d →
    r.pos a < r.pos b → r.pos a < r.pos c →
    r.pos d < r.pos b → r.pos d < r.pos c → False

theorem perfectOrder_blockFree {G : Graph n} {r : Ranking n}
    (h : PerfectOrder G r) : BlockFree G r :=
  fun _ _ _ _ p ab _ _ dc => h p ab dc

end CS
