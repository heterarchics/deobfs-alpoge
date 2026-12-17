import Proofs.finsupp_weight_bound
import Proofs.witt_vector_variables

namespace bounded_height_framework.witt_vector_weighted_frobenius
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section
variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem teichmuller_coeff_in_filter (g : ℕ → ℤ) {u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ}
    (hu : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)), u v = g v.1.2) (l : Fin 2) {j : ℕ} (hj : j ≤ m) :
    (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K l).coeff j ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (g j) := by
  rw [variable_filtration_witt_coefficient.artin_schreier_polynomial_coeff (dep := const_fin_fun 2 (m + 1)) (l := l) (Nat.lt_succ_of_le hj)]
  convert valuation_weight_filtration.variable_in_weight_filtration_valuation_weight_filtration (R := K) u (variable_filtration_witt_coefficient.mk_variable l j (Nat.lt_succ_of_le hj)) using 2
  exact (hu (variable_filtration_witt_coefficient.mk_variable l j (Nat.lt_succ_of_le hj))).symm

private theorem matrix_witt_coeff_in_filter [Fact p.Prime]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ) (γ : ℤ)
    (hu : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) :
    (valuation_weight_filtration.base_tag_true B' (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (u v) := by
  rw [hu v]
  exact valuation_weight_filtration.coeff_in_filter_scaled.base_tag_true (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero u c) B'
    (fun l j hj => teichmuller_coeff_in_filter (fun j => γ * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)

private theorem char_p_matrix_witt_coeff_filter [Fact p.Prime] [CharP K p]
    (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ)
    (hu : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)), u v = v.1.2 * (p : ℤ) ^ v.1.2) (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) :
    (valuation_weight_filtration.base_tag_true B' (teichm_ller_lift p (const_fin_fun 2 (m + 1)) K) v.1.1).coeff v.1.2 ∈ (valuation_weight_filtration.weight_filtration_valuation_weight_filtration K u).F (u v) := by
  have h := valuation_weight_filtration.coeff_in_filter_shifted.base_tag_true (S := computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (γ := 0) (valuation_weight_filtration.weight_filtration_monotone u)
    (fun c => valuation_weight_filtration.constant_in_weight_filtration_zero u c) B'
    (fun l j hj => by simpa only [zero_add] using
      teichmuller_coeff_in_filter          (p := p) (fun j : ℕ => (j : ℤ) * (p : ℤ) ^ j) hu l hj) v.1.1 v.1.2
    (Nat.lt_succ_iff.mp v.2)
  rwa [zero_add, ← hu] at h

end

theorem frame_support_weight_bound_witt_vector_weighted_frobenius_3 : frame_support_weight_bound_witt_vector_weighted_frobenius_2 := by
  intro p _ K _ _ m B' a b hb
  have hle (u : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) → ℤ) (γ : ℤ)
      (hu : ∀ v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)), u v = γ * (p : ℤ) ^ v.1.2) :
      Finsupp.weight u b ≤ Finsupp.weight u a :=
    eval_monomial_weight_bound_witt_vector_weighted_frobenius (matrix_witt_coeff_in_filter B' u γ hu) a b hb
  have bound_monotone_exponent := hle (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) 1 fun v => by push_cast; ring
  have h_equiv := hle (fun v => -1 * ((p ^ v.1.2 : ℕ) : ℤ)) (-1) fun v => by push_cast; ring
  rw [valuation_weight_filtration.weight_as_integer_sum (w := fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => p ^ v.1.2),
    valuation_weight_filtration.weight_as_integer_sum (w := fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => p ^ v.1.2)] at bound_monotone_exponent
  rw [finsupp_weight_mul, finsupp_weight_mul] at h_equiv
  refine ⟨?_, ?_⟩
  · rw [binary_digit_weight_sum, binary_digit_weight_sum, matrix_witt_frobenius_action.wt, matrix_witt_frobenius_action.wt]
    omega
  · have hu (v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1))) :
        ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ) = v.1.2 * (p : ℤ) ^ v.1.2 := by push_cast; ring
    have h := eval_monomial_weight_bound_witt_vector_weighted_frobenius (char_p_matrix_witt_coeff_filter B' _ hu) a b hb
    rwa [valuation_weight_filtration.weight_as_integer_sum, valuation_weight_filtration.weight_as_integer_sum, Nat.cast_le] at h

end bounded_height_framework.witt_vector_weighted_frobenius
