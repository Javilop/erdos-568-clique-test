import Ordering
import Scales

namespace CliqueTest

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Expanded version of the assigned ordering certificate. -/
theorem witness {U S : Finset V}
    (h : ∀ T ⊆ S, T.Nonempty → 1 ≤ potential G U T) :
    ∃ (c : V → Fin 3) (p : V → ℕ),
      (∀ x ∈ S, p x < S.card) ∧
      (∀ x ∈ S, ∀ y ∈ S, p x = p y → x = y) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y) ∧
      (∀ x ∈ S, c x = 0 → x ∈ U) ∧
      (∀ x ∈ S, ((S.filter (G.Adj x)).filter (fun y => p y < p x)).card ≤
        if c x = 0 then 3 else 1) := by
  obtain ⟨c, p, cert⟩ := ordering G h
  exact ⟨c, p, cert.bounded, cert.injective, cert.proper, cert.free, cert.prior⟩

example {S : Finset V}
    (h : ∀ T ⊆ S, 3 ≤ T.card → 3 * edges G T + 5 ≤ 4 * T.card) :
    ∃ c p, Ordered G S S c p := ordering_of_density G h

example {S : Finset V}
    (h : ∀ T ⊆ S, 3 ≤ T.card → 3 * edges G T + 5 ≤ 4 * T.card)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) :
    (nbr G S a ∩ nbr G S b).card ≤ 1 := common_neighbour G h ha hb hne

example (U S : Finset V) :
    ∑ x ∈ S, charge G U S x = 2 * potential G U S := charge_sum G U S

example (r : ℝ) (h : 3869 / 10000 ≤ r) (k : 0 < 1 - r - r^2 - 8 * r^3) :
    ∃ x y z, x < 1 / 8 ∧ TwoSteps r 0 x y z := bipartite_scales h k

example : TwoSteps (167 / 500) (1 / 16) (184 / 1000) (360 / 1000) (530 / 1000) :=
  general_scales.2.2.2.2

example : ThreeSteps (167 / 500) (62 / 1000) (184 / 1000) (360 / 1000) (530 / 1000) :=
  general_scales.2.2.2.1

end CliqueTest

#print axioms CliqueTest.two_edges
#print axioms CliqueTest.potential_insert
#print axioms CliqueTest.submodular
#print axioms CliqueTest.failed_restriction
#print axioms CliqueTest.charge_sum
#print axioms CliqueTest.discharging
#print axioms CliqueTest.last_vertex
#print axioms CliqueTest.ordering
#print axioms CliqueTest.density_positive
#print axioms CliqueTest.ordering_of_density
#print axioms CliqueTest.common_neighbour
#print axioms CliqueTest.witness
#print axioms CliqueTest.general_scales
#print axioms CliqueTest.bipartite_scales
#print axioms CliqueTest.concrete_bipartite_scales
