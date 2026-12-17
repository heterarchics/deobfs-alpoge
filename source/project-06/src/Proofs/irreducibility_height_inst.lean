import Proofs.weighted_poly_irreducibility_2
import Proofs.polynomial_norm_bounds
import Proofs.homogeneous_poly_decomposition

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open D

theorem instance_irreducibility_height_bounds_2 : frobenius_ghost_witt_identities := by
  intro p hp K hK h_eta r m P A schwarz_lemma_monotonicity weighted_finsupp_sum_def e n c k hm hr1 hP hA h_e_eq_zero fourier_parity hrel from_membership hk
  have hL := binomial_power_decomposition_via_homogeneous_poly (p := p) (K := K) bivariate_homogeneous_decomposition_root_height_bounds_3_2 (isHomogeneous_X K (1 : Fin 2))
    (by simp) (T := e) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero] at hη
  have hg := sum_of_pth_powers_in_ideal (p := p) m (e * 1 + n + 1)
  have h1 : (C m : computable_with_exp_bound K uniform_degree_two) ^ p - (X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : computable_with_exp_bound K uniform_degree_two) ^ p)
    ((X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ p) (e * 1 + n + 1)
  have exp_nilpotent_intertiner : (C m : computable_with_exp_bound K uniform_degree_two) ^ (p * (e * 1 + n + 1)) =
      (X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ (p * (e * 1 + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : computable_with_exp_bound K uniform_degree_two) ^ p) ^ i *
        ((X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : computable_with_exp_bound K uniform_degree_two) * h2 + (∑ i ∈ Finset.range (e * 1 + n + 1), ((C m : computable_with_exp_bound K uniform_degree_two) ^ p) ^ i *
      ((X (index_pair_to_var 3 0) * X (index_pair_to_var 0 0) + X (index_pair_to_var 4 0) * X (index_pair_to_var 2 0)) ^ p) ^ (e * 1 + n + 1 - 1 - i)) * h1
  have fiber_product_construction := ring_identity_m_p_decomposition exp_nilpotent_intertiner hη hrel
  have hk' : 2 * ((n : ℝ) + 1 + ((e * 1 : ℕ) : ℝ)) + c ≤ k := by
    rw [mul_one]
    exact_mod_cast hk
  have hLr : ((e * 1 + n + 1 : ℕ) : ℝ) = ((e * 1 : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have term_ixquge : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((e * 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeff_zero_and_one_in_ideal r from_membership 0
  have he := (coeff_zero_and_one_in_ideal r from_membership 1).1
  have hmem : (C m : computable_with_exp_bound K uniform_degree_two) ^ (p * (e * 1 + n + 1)) * P ∈
      (Submodule.span K {map_stab p uniform_degree_two K (X 0) ^ (n + 1)} ⊔ evaluation_submodule_bounded_height_framework p K 2 k r) * weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two K 1 k := by
    rw [fiber_product_construction]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha hA) ?_) (ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha h_e_eq_zero) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 ha fourier_parity) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (ball_radius_monotone (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hg hP) (by linarith))
  have hu : (m ^ (p * (e * 1 + n + 1)))⁻¹ • ((C m : computable_with_exp_bound K uniform_degree_two) ^ (p * (e * 1 + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end bounded_height_framework.irreducibility_height_bounds
