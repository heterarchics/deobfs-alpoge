import Proofs.witt_vector_filtration_13

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V
open Fintype (card)

def combinatorial_diagonal_bound_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y : ℕ)
  (I : spanning_communicator_condition fun _ : Fin N × Fin N => m + 1), (∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) →
  2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
  (∀ i, ∑ k, iterated_power_tower_bounded_height_finiteness p I (i, k) ≤ T * p ^ m) → (∀ k, ∑ i, iterated_power_tower_bounded_height_finiteness p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, iterated_power_tower_bounded_height_finiteness p I (i, k) + y * p ^ m →
    ∀ i : Fin N, j ≤ i.val → (T - 2 * y - 1) * p ^ m ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩

def witt_vector_coefficient_membership_witt_vector_valuation_filtration_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m σ : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (w : η → WittVector p S) (o o' : η) (a : WittVector p S),
  (w o).coeff 0 ≠ 0 → a * w o ^ σ = w o' → ∀ j ≤ m,
    (w o).coeff 0 ^ (σ * (j + 1) * p ^ j) * a.coeff j ∈
      abelian_variety_data.witt_filter_submodule p K (m + 1) w (((1 + σ * j) * p ^ j : ℕ) / p ^ m : ℝ)

def witt_vector_ev_membership : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : ℕ) (K S : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
  (J : spanning_communicator_condition fun _ : Fin N × Fin N => m + 1) (E : ℕ), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
  Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E →
    v.coeff 0 ^ E * ev K _ a (monomial J 1) ∈ abelian_variety_data.witt_filter_submodule p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((E + Finsupp.weight (fun q => p ^ q.1.2) J : ℕ) / p ^ m : ℝ)

def implies_coefficient_to_ev : Prop := witt_vector_coefficient_membership_witt_vector_valuation_filtration_3 → witt_vector_ev_membership
def implies_combinatorial_to_ev_witt_vector_valuation_filtration_3_2 : Prop := combinatorial_diagonal_bound_witt_vector_valuation_filtration_3_2 → witt_vector_ev_membership → matrix_coefficient_bound_witt_vector_valuation_filtration_3

end bounded_height_framework_2.witt_vector_valuation_filtration
