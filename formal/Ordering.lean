import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# An assigned graph ordering for the clique test

The discharging proof uses fixed transfers. Each free vertex of degree two or
three sends 4 minus its degree. Transfers may leave a negative balance. This
avoids a topological ordering of the arrows. The proof constructs a proper
colouring and distinct positions with the local predecessor bounds.
-/

namespace CliqueTest

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours in the specified finite set. -/
def nbr (S : Finset V) (x : V) : Finset V := S.filter (G.Adj x)

/-- Twice the edge count in the induced graph, including both orientations. -/
def incidences (S : Finset V) : ℕ := ∑ x ∈ S, (nbr G S x).card

/-- Edges in the induced graph. See also `two_edges`. -/
def edges (S : Finset V) : ℕ := incidences G S / 2

private theorem inc_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    incidences G (insert v S) = incidences G S + 2 * (nbr G S v).card := by
  have f : ∀ x ∈ S, (nbr G (insert v S) x).card =
      (nbr G S x).card + if G.Adj v x then 1 else 0 := by
    intro x _
    have no : v ∉ nbr G S x := fun h => hv (mem_filter.mp h).1
    by_cases h : G.Adj x v
    · simp [nbr, filter_insert, h, h.symm, show v ∉ S.filter (G.Adj x) from no]
    · simp [nbr, filter_insert, h, show ¬G.Adj v x from fun a => h a.symm]
  have count : (∑ x ∈ S, if G.Adj v x then (1 : ℕ) else 0) = (nbr G S v).card := by
    rw [← sum_filter]
    simp [nbr]
  unfold incidences
  rw [sum_insert hv, sum_congr rfl f, sum_add_distrib, count]
  have eq : nbr G (insert v S) v = nbr G S v := by simp [nbr, filter_insert]
  rw [eq]
  omega

theorem two_edges (S : Finset V) : 2 * edges G S = incidences G S := by
  unfold edges
  induction S using Finset.induction_on with
  | empty => simp [incidences]
  | @insert v S hv ih => rw [inc_insert G hv]; omega

/-- A vertex in U is free, all others are restricted. -/
def weight (U : Finset V) (x : V) : ℤ := if x ∈ U then 4 else 3

def potential (U S : Finset V) : ℤ :=
  (∑ x ∈ S, weight U x) - 3 * (edges G S : ℤ)

def Positive (U S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → 1 ≤ potential G U T

theorem potential_insert (U : Finset V) {S : Finset V} {x : V} (hx : x ∉ S) :
    potential G U (insert x S) =
      potential G U S + weight U x - 3 * ((nbr G S x).card : ℤ) := by
  have he : edges G (insert x S) = edges G S + (nbr G S x).card := by
    unfold edges
    rw [inc_insert G hx]
    omega
  unfold potential
  rw [sum_insert hx, he]
  omega

omit [DecidableEq V] in
private theorem nbr_mono {A B : Finset V} (h : A ⊆ B) (x : V) :
    nbr G A x ⊆ nbr G B x := by
  exact fun _ hy => mem_filter.mpr ⟨h (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩

/-- The submodular inequality, by adding one vertex at a time. -/
theorem submodular (U A B : Finset V) :
    potential G U (A ∪ B) + potential G U (A ∩ B) ≤
      potential G U A + potential G U B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A ⊆ B
    · rw [union_eq_right.mpr h, inter_eq_left.mpr h, add_comm]
    obtain ⟨x, hx, hb⟩ := Finset.not_subset.mp h
    have ind := ih (A.erase x) (erase_ssubset hx)
    have hu : A ∪ B = insert x (A.erase x ∪ B) := by
      ext t
      by_cases ht : t = x <;> simp [ht, hx]
    have hi : A ∩ B = A.erase x ∩ B := by
      ext t
      by_cases ht : t = x <;> simp [ht, hb]
    have ha := potential_insert G U (notMem_erase x A)
    rw [insert_erase hx] at ha
    rw [hu, hi, potential_insert G U (by simp [hb])]
    have hc := card_le_card (nbr_mono G (subset_union_left (s₁ := A.erase x) (s₂ := B)) x)
    omega

/-- Moving a free vertex to the last position in colour zero
requires its neighbours to be restricted in the smaller problem. -/
def restrictAt (U : Finset V) (x : V) : Finset V :=
  U.filter fun w => ¬G.Adj x w

private theorem restrict_cost (U T : Finset V) (x : V) :
    potential G U T = potential G (restrictAt G U x) T +
      ((T.filter fun w => G.Adj x w ∧ w ∈ U).card : ℤ) := by
  have eq : ∀ w ∈ T, weight U w =
      weight (restrictAt G U x) w + if G.Adj x w ∧ w ∈ U then 1 else 0 := by
    intro w _
    by_cases hw : w ∈ U <;> by_cases he : G.Adj x w <;> simp [weight, restrictAt, *]
  unfold potential
  rw [sum_congr rfl eq, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  omega

/-- A witness for a failed restriction. -/
def Arrow (U S : Finset V) (x w : V) : Prop :=
  G.Adj x w ∧ w ∈ U ∧ ∃ T ⊆ S, w ∈ T ∧ x ∉ T ∧ potential G U T = 1

theorem failed_restriction {U S : Finset V} (hp : Positive G U S)
    {x : V} (hs : x ∈ S) (hu : x ∈ U)
    (hf : ¬Positive G (restrictAt G U x) (S.erase x)) :
    ∃ w, Arrow G U S x w := by
  unfold Positive at hf
  simp only [not_forall, not_le, exists_prop] at hf
  obtain ⟨T, ht, hne, hfail⟩ := hf
  have htS : T ⊆ S := ht.trans (erase_subset _ _)
  have he : x ∉ T := fun hx => notMem_erase x S (ht hx)
  have ha := hp T htS hne
  have hb := hp (insert x T) (insert_subset hs htS) (insert_nonempty _ _)
  rw [potential_insert G U he, show weight U x = 4 from by simp [weight, hu]] at hb
  have hc := restrict_cost G U T x
  have hd : (T.filter fun w => G.Adj x w ∧ w ∈ U).card ≤ (nbr G T x).card :=
    card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have hpos : 0 < (T.filter fun w => G.Adj x w ∧ w ∈ U).card := by omega
  obtain ⟨w, hw⟩ := card_pos.mp hpos
  obtain ⟨hwT, hG, hwU⟩ := mem_filter.mp hw
  exact ⟨w, hG, hwU, T, htS, hwT, he, by omega⟩

private theorem ring_neighbours {U S I : Finset V} (hp : Positive G U S)
    {w : V} (hI : I ⊆ S) (hi : I.Nonempty) (hf : ∀ x ∈ I, Arrow G U S x w) :
    w ∈ U ∧ I.card + 2 ≤ (nbr G S w).card := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨_, hw, T, ht, hwT, _, hT⟩ := hf x hx
  let rings := S.powerset.filter fun A => w ∈ A ∧ potential G U A = 1
  have hn : rings.Nonempty :=
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr ht, hwT, hT⟩⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image rings Finset.card hn
  obtain ⟨hsub, hwA, htight⟩ := mem_filter.mp hA
  have hAS := mem_powerset.mp hsub
  have dis : Disjoint I (nbr G A w) := by
    rw [disjoint_left]
    intro v hv hne
    obtain ⟨_, _, B, hBS, hwB, hnot, htB⟩ := hf v hv
    have hu := hp (A ∪ B) (union_subset hAS hBS) ⟨w, mem_union_left _ hwA⟩
    have hAB : A ∩ B ⊆ S := inter_subset_left.trans hAS
    have hwAB := mem_inter.mpr ⟨hwA, hwB⟩
    have hl := hp (A ∩ B) hAB ⟨w, hwAB⟩
    have h := submodular G U A B
    have hcard := hmin (A ∩ B)
      (mem_filter.mpr ⟨mem_powerset.mpr hAB, hwAB, by omega⟩)
    have hEq : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left hcard
    have hvA := (mem_filter.mp hne).1
    rw [← hEq] at hvA
    exact hnot (mem_inter.mp hvA).2
  have hdeg : 2 ≤ (nbr G A w).card := by
    have he := potential_insert G U (notMem_erase w A)
    rw [insert_erase hwA, show weight U w = 4 from by simp [weight, hw]] at he
    have hn' : 1 ≤ potential G U (A.erase w) := by
      by_cases h : A.erase w = ∅
      · simp [h, potential, edges, incidences, nbr] at he htight ⊢
        omega
      · exact hp _ ((erase_subset w A).trans hAS) (nonempty_iff_ne_empty.mpr h)
    have heq : nbr G (A.erase w) w = nbr G A w := by
      ext t
      by_cases h : t = w <;> simp [nbr, h]
    rw [heq] at he
    omega
  have hiS : I ⊆ nbr G S w := by
    intro y hy
    refine mem_filter.mpr ⟨?_, (hf y hy).1.symm⟩
    exact hI hy
  have hcard := card_le_card (union_subset hiS (nbr_mono G hAS w))
  rw [card_union_of_disjoint dis] at hcard
  exact ⟨hw, by omega⟩

/-- The free vertices required to send a positive amount when no
vertex has degree less than two. -/
def donors (U S : Finset V) : Finset V :=
  S.filter fun x => x ∈ U ∧ (nbr G S x).card ≤ 3

def send (U S : Finset V) (x : V) : ℤ :=
  if x ∈ donors G U S then 4 - ((nbr G S x).card : ℤ) else 0

def charge (U S : Finset V) (x : V) : ℤ :=
  2 * weight U x - 3 * ((nbr G S x).card : ℤ)

theorem charge_sum (U S : Finset V) :
    ∑ x ∈ S, charge G U S x = 2 * potential G U S := by
  have he : (∑ x ∈ S, ((nbr G S x).card : ℤ)) = 2 * (edges G S : ℤ) := by
    rw [← Nat.cast_sum, ← show incidences G S = ∑ x ∈ S, (nbr G S x).card from rfl,
        ← two_edges G S]
    simp
  unfold charge potential
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, he]
  omega

/-- Fixed transfers suffice. Every target has two neighbours outside
its set of senders, by intersecting the tight sets. -/
theorem discharging {U S : Finset V} (hp : Positive G U S)
    (mindeg : ∀ x ∈ S, 2 ≤ (nbr G S x).card)
    (f : V → V) (hf : ∀ x ∈ donors G U S, Arrow G U S x (f x)) :
    potential G U S ≤ 0 := by
  let pay : V → V → ℤ := fun x w => if f x = w then send G U S x else 0
  have row : ∀ x ∈ S, ∑ w ∈ S, pay x w = send G U S x := by
    intro x _
    by_cases hx : x ∈ donors G U S
    · obtain ⟨_, _, T, hT, hw, _⟩ := hf x hx
      simp [pay, hT hw]
    · simp [pay, send, hx]
  have col : ∀ w ∈ S, charge G U S w + (∑ x ∈ S, pay x w) ≤ send G U S w := by
    intro w hw
    let I := S.filter fun x => x ∈ donors G U S ∧ f x = w
    have ht : (∑ x ∈ S, pay x w) ≤ (I.card : ℤ) * 2 := by
      calc
        _ ≤ ∑ x ∈ S, if x ∈ donors G U S ∧ f x = w then (2 : ℤ) else 0 := by
          refine sum_le_sum ?_
          intro x hx
          have hd := mindeg x hx
          by_cases h : x ∈ donors G U S <;> by_cases he : f x = w <;>
            simp [pay, send, h, he]
          omega
        _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcap : I.card + 2 ≤ (nbr G S w).card ∧ (w ∉ U → I.card = 0) := by
      by_cases he : I = ∅
      · simp [he, mindeg w hw]
      obtain ⟨hu, hd⟩ := ring_neighbours G hp (filter_subset _ S)
        (nonempty_iff_ne_empty.mpr he) (w := w) (by
          intro x hx
          obtain ⟨_, hd, heq⟩ := mem_filter.mp hx
          exact heq ▸ hf x hd)
      exact ⟨hd, fun h => (h hu).elim⟩
    obtain ⟨hc, hn⟩ := hcap
    by_cases hu : w ∈ U
    · by_cases hd : (nbr G S w).card ≤ 3 <;>
        simp [charge, weight, send, donors, hw, hu, hd] <;> omega
    · have hzero := hn hu
      simp [charge, weight, send, donors, hu]
      omega
  have h := sum_le_sum col
  rw [sum_add_distrib, charge_sum, ← sum_comm (s := S) (t := S) (f := pay),
      sum_congr rfl row] at h
  change 2 * potential G U S + S.sum (send G U S) ≤ S.sum (send G U S) at h
  omega

/-- The deletion step needs no orientation or forest hypothesis. -/
theorem last_vertex {U S : Finset V} (hp : Positive G U S)
    (hne : S.Nonempty) :
    ∃ x ∈ S, (nbr G S x).card ≤ 1 ∨
      (x ∈ U ∧ (nbr G S x).card ≤ 3 ∧ Positive G (restrictAt G U x) (S.erase x)) := by
  by_contra h
  have mindeg : ∀ x ∈ S, 2 ≤ (nbr G S x).card := by
    intro x hx
    by_contra he
    exact h ⟨x, hx, Or.inl (by omega)⟩
  have all : ∀ x, ∃ w, x ∈ donors G U S → Arrow G U S x w := by
    intro x
    by_cases hd : x ∈ donors G U S
    · obtain ⟨hs, hu, hb⟩ := mem_filter.mp hd
      obtain ⟨w, hw⟩ := failed_restriction G hp hs hu
        (fun hf => h ⟨x, hs, Or.inr ⟨hu, hb, hf⟩⟩)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨x, fun hx => (hd hx).elim⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice all
  have ht := discharging G hp mindeg f hf
  have hb := hp S (Subset.rfl) hne
  omega

/-- A proper colouring with distinct natural positions below the order of the
graph. Colour zero is free and can have three earlier neighbours. -/
structure Ordered (U S : Finset V) (col : V → Fin 3) (pos : V → ℕ) : Prop where
  bounded : ∀ x ∈ S, pos x < S.card
  injective : ∀ x ∈ S, ∀ y ∈ S, pos x = pos y → x = y
  proper : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → col x ≠ col y
  free : ∀ x ∈ S, col x = 0 → x ∈ U
  prior : ∀ x ∈ S, ((nbr G S x).filter (fun y => pos y < pos x)).card ≤
    if col x = 0 then 3 else 1

private theorem append_vertex {U U' S : Finset V} {x : V} (hs : x ∈ S)
    (hu : U' ⊆ U) {c : V → Fin 3} {p : V → ℕ}
    (ho : Ordered G U' (S.erase x) c p) (a : Fin 3)
    (ha : a = 0 → x ∈ U)
    (hcol : ∀ y ∈ nbr G S x, a ≠ c y)
    (hdeg : (nbr G S x).card ≤ if a = 0 then 3 else 1) :
    ∃ col pos, Ordered G U S col pos := by
  let col := fun y => if y = x then a else c y
  let pos := fun y => if y = x then (S.erase x).card else p y
  have hi : ∀ y ∈ S, y ≠ x → pos y < pos x := by
    intro y hy he
    simpa [pos, he] using ho.bounded y (mem_erase.mpr ⟨he, hy⟩)
  refine ⟨col, pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hl := card_lt_card (erase_ssubset hs)
    by_cases he : y = x
    · simpa [pos, he] using hl
    · exact (hi y hy he).trans (by simpa [pos] using hl)
  · intro y hy z hz h
    by_cases he : y = x
    · subst y
      by_contra hzx
      exact (hi z hz (Ne.symm hzx)).ne h.symm
    by_cases he' : z = x
    · subst z
      exact ((hi y hy he).ne h).elim
    exact ho.injective y (mem_erase.mpr ⟨he, hy⟩) z (mem_erase.mpr ⟨he', hz⟩)
      (by simpa [pos, he, he'] using h)
  · intro y hy z hz he
    by_cases h : y = x
    · subst y
      simpa [col, he.ne.symm] using hcol z (mem_filter.mpr ⟨hz, he⟩)
    by_cases h' : z = x
    · subst z
      simpa [col, h] using (hcol y (mem_filter.mpr ⟨hy, he.symm⟩)).symm
    simpa [col, h, h'] using ho.proper y (mem_erase.mpr ⟨h, hy⟩)
      z (mem_erase.mpr ⟨h', hz⟩) he
  · intro y hy he
    by_cases h : y = x
    · subst y
      exact ha (by simpa [col] using he)
    exact hu (ho.free y (mem_erase.mpr ⟨h, hy⟩) (by simpa [col, h] using he))
  · intro y hy
    by_cases h : y = x
    · subst y
      exact (card_filter_le _ _).trans (by simpa [col] using hdeg)
    have hsub : ((nbr G S y).filter (fun z => pos z < pos y)) ⊆
        ((nbr G (S.erase x) y).filter (fun z => p z < p y)) := by
      intro z hz
      obtain ⟨hn, hl⟩ := mem_filter.mp hz
      obtain ⟨hsz, hadj⟩ := mem_filter.mp hn
      have hzx : z ≠ x := by
        intro he
        subst z
        exact (hi y hy h).not_ge hl.le
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hzx, hsz⟩, hadj⟩,
        by simpa [pos, hzx, h] using hl⟩
    have first := ho.prior y (mem_erase.mpr ⟨h, hy⟩)
    exact (card_le_card hsub).trans (by simpa [col, h] using first)

/-- The assigned ordering lemma on any finite vertex set. -/
theorem ordering {U S : Finset V} (hp : Positive G U S) :
    ∃ col pos, Ordered G U S col pos := by
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    by_cases hs : S = ∅
    · subst S
      exact ⟨fun _ => 1, fun _ => 0, by constructor <;> simp⟩
    obtain ⟨x, hx, h⟩ := last_vertex G hp (nonempty_iff_ne_empty.mpr hs)
    rcases h with low | ⟨hu, hdeg, hr⟩
    · have hp' : Positive G U (S.erase x) := fun T ht => hp T (ht.trans (erase_subset _ _))
      obtain ⟨c, p, ho⟩ := ih (S.erase x) (erase_ssubset hx) hp'
      by_cases h : ∃ y ∈ nbr G S x, c y = 1
      · obtain ⟨y, hy, hc⟩ := h
        refine append_vertex G hx (Subset.rfl) ho 2 (by simp) ?_ (by simpa using low)
        intro z hz
        rw [(card_le_one.mp low) z hz y hy, hc]
        decide
      · refine append_vertex G hx (Subset.rfl) ho 1 (by simp) ?_ (by simpa using low)
        exact fun y hy he => h ⟨y, hy, he.symm⟩
    · obtain ⟨c, p, ho⟩ := ih (S.erase x) (erase_ssubset hx) hr
      refine append_vertex G hx (filter_subset _ U) ho 0 (fun _ => hu) ?_ (by simpa using hdeg)
      intro y hy he
      obtain ⟨hyS, hyG⟩ := mem_filter.mp hy
      have hf := ho.free y (mem_erase.mpr ⟨hyG.ne.symm, hyS⟩) he.symm
      exact (mem_filter.mp hf).2 hyG

/-- The arithmetic density consequence of the clique hypothesis implies
the assigned positive-potential hypothesis with no restrictions. -/
theorem density_positive {S : Finset V}
    (hd : ∀ T ⊆ S, 3 ≤ T.card → 3 * edges G T + 5 ≤ 4 * T.card) :
    Positive G S S := by
  intro T ht hn
  have he : (∑ x ∈ T, weight S x) = (T.card : ℤ) * 4 := by
    calc
      _ = ∑ _x ∈ T, (4 : ℤ) := by
        exact sum_congr rfl fun x hx => by simp [weight, ht hx]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  unfold potential
  rw [he]
  by_cases large : 3 ≤ T.card
  · have := hd T ht large
    omega
  have hs : incidences G T ≤ T.card := by
    calc
      _ ≤ ∑ _x ∈ T, 1 := by
        apply sum_le_sum
        intro x hx
        have hsub : nbr G T x ⊆ T.erase x := by
          intro y hy
          obtain ⟨hyT, he'⟩ := mem_filter.mp hy
          exact mem_erase.mpr ⟨he'.ne.symm, hyT⟩
        have h1 := card_le_card hsub
        have h2 := card_lt_card (erase_ssubset hx)
        omega
      _ = _ := by simp
  have := two_edges G T
  have := card_pos.mpr hn
  omega

/-- The ordering applied to the induced two-density bound in the paper. -/
theorem ordering_of_density {S : Finset V}
    (hd : ∀ T ⊆ S, 3 ≤ T.card → 3 * edges G T + 5 ≤ 4 * T.card) :
    ∃ col pos, Ordered G S S col pos :=
  ordering G (density_positive G hd)

private theorem degree_two {x y z : V} {T : Finset V}
    (hy : y ∈ T) (hz : z ∈ T) (hne : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z) :
    2 ≤ (nbr G T x).card := by
  have hs : ({y, z} : Finset V) ⊆ nbr G T x :=
    insert_subset (mem_filter.mpr ⟨hy, hxy⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz, hxz⟩))
  simpa [hne] using card_le_card hs

/-- Two distinct vertices cannot have two common neighbours in the
induced graph. This is the four-cycle exclusion needed in the triangle bound. -/
theorem common_neighbour {S : Finset V}
    (hd : ∀ T ⊆ S, 3 ≤ T.card → 3 * edges G T + 5 ≤ 4 * T.card)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (nbr G S a ∩ nbr G S b).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxa, hxb⟩ := mem_inter.mp hx
  obtain ⟨hya, hyb⟩ := mem_inter.mp hy
  obtain ⟨hxs, hax⟩ := mem_filter.mp hxa
  obtain ⟨hys, hay⟩ := mem_filter.mp hya
  have hbx := (mem_filter.mp hxb).2
  have hby := (mem_filter.mp hyb).2
  let T : Finset V := {a, b, x, y}
  have hc : T.card = 4 := by
    simp [T, hab, hax.ne, hay.ne, hbx.ne, hby.ne, hxy]
  have hs : T ⊆ S :=
    insert_subset ha (insert_subset hb (insert_subset hxs (singleton_subset_iff.mpr hys)))
  have he : T.card * 2 ≤ incidences G T := by
    calc
      _ = ∑ _v ∈ T, (2 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        simp only [T, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact degree_two G (by simp [T]) (by simp [T]) hxy hax hay
        · exact degree_two G (by simp [T]) (by simp [T]) hxy hbx hby
        · exact degree_two G (by simp [T]) (by simp [T]) hab hax.symm hbx.symm
        · exact degree_two G (by simp [T]) (by simp [T]) hab hay.symm hby.symm
  have h := hd T hs (by omega)
  have ht := two_edges G T
  omega

end CliqueTest
