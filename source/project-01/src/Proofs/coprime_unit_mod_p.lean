import Proofs.weighted_degree_diophantine

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework_2.E.diophantine_approximation_main_2 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio conditional_index log_scaled_ceil_bound)

def auxiliary_prop_for_degree_bound : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ E i) ∧
      E i ≤ (n + 1) * k ^ 3) →
  ∀ (m : witt_vector_over_Zp p) (z' : index_type_v1 ι Unit s → witt_vector_over_Zp p), m * z' zero_label = 1 →
    Witt_vector_vanishing_condition p n s (scaled_k_pow8 k) z' (height_product_height_and_lattice_definitions n k τ E ρ u) (index_injection s) g (evaluation_with_poly_map n k τ u) (shifted_ratio k γ) →
    Witt_vector_vanishing_condition p n s k (fun l => m ^ sum_lo_sq_times n k τ l * z' (Sum.inl l)) ρ u g τ γ

def coprime_implies_unit_mod_p_diophantine_approximation_main_9_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (q : ℕ), q.Coprime p → IsUnit ((q : ℕ) : witt_vector_over_Zp p)

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2
