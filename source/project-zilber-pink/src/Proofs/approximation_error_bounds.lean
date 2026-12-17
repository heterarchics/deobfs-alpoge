module
public import Proofs.sieve_truncation_construction
public import Proofs.additive_sieve_approximation
import Proofs.modular_lift_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace modular_data_structure

theorem field_approximation_distance_bound (hR : local_uniqueness_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (Lp : ℕ) (t : flat_sequence g Lp)
    (L : modular_data_structure) (G₀ e₀ ε₀ : ℝ), L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀ →
    ∀ (extended_configuration_data : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.modulus_exponent_shifted k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀)
      (to_real_block_matrix : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.M k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_modified_indexed_data w (fun r => (t.trunc r).iterative_join) to_real_block_matrix))
          ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) ≤
        L.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := field_main_existence_recursive_approximation hR
  exact ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF extended_configuration_data to_real_block_matrix => L.dist_trunc_approximation_bound w t hF L.tower_one_lower_bound L.M extended_configuration_data to_real_block_matrix
    (fun j hj => L.m_k_valid_for_k_le_n hj.le) (fun j hj => L.proj_k hj.le)
    (fun k hk => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).1)⟩

theorem field_galois_action_distance_bound (hR : local_uniqueness_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (Lp : ℕ) (t : flat_sequence g Lp)
    (L : modular_data_structure) (G₀ e₀ ε₀ : ℝ), L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀ →
    ∀ (extended_configuration_data : ∀ r k, w.approximation_structure_field_sieve_construction sc.ω (L.modulus_exponent_shifted k) sc.n (t.trunc r).iterative_join G₀ G₀ e₀ sc.τ ε₀) (γ : equiv_relabeling_as_monodromy_matrix),
      (∀ k < L.n, loc_action γ (L.X k) = coprimality_of_Z_up (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * inv_apply_2 L.R ω) →
      dist ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • (γ • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)))
          ((w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data)) ≤
        2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := field_main_existence_recursive_approximation hR
  refine ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF extended_configuration_data γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos L.n with quadratic_form_real_part_nonnegativity | hnpos
  · have h0 : L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data = 0 := by simp [family_from_indexed_data, quadratic_form_real_part_nonnegativity, span_of_finset_pairwise]
    rw [h0, smul_zero_eq_zero_indexed_family_kernel_3]
    simp [quadratic_form_real_part_nonnegativity]
  obtain ⟨γ₀, good_gamma, -, -, -, h_sixth⟩ := L.exists_good_gamma
  let ν : w.A.M.F → w.A.X L.q₀ := fun y => (w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • y)
  have h_stabilizer_eigenvalue : ∀ (h : equiv_relabeling_as_monodromy_matrix) (y : w.A.M.F), ν (h • y) = h • ν y := by
    intro h y
    show (w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • h • y) = h • (w.A.pl L.q₀).nonunit_iff_valuation_lt_one (g.β.toNNReal • y)
    rw [(smul_comm h g.β.toNNReal y).symm]
    exact (w.A.and_b_equivariance L.q₀ h (g.β.toNNReal • y) 0 chain_of_boxes.o).1
  let x₀ := L.family_from_indexed_data w (fun r => (t.trunc r).iterative_join) extended_configuration_data
  let S₀ := span_of_finset_pairwise (Finset.range L.n) fun k => (extended_configuration_data (L.n - k) k).Y (real_span_lie (L.modulus_exponent_shifted k) (L.small (L.scaled_R_element 0) k))
  let S₁ := span_of_finset_pairwise (Finset.range L.n) fun k => (extended_configuration_data (L.n - k) k).Y (real_span_lie (L.modulus_exponent_shifted k) (L.small (L.scaled_R_element 1) k))
  let P₁ := span_of_finset_pairwise (Finset.range L.n) fun k => (extended_configuration_data (L.n - k) k).Y (loc_action γ₀ (loc_action γ (L.X k)))
  have top_nonneg : L.small (L.scaled_R_element 0) = L.small (fun _ => 0) := by
    congr 1
    funext ω
    simp [scaled_R_element]
  have h_regulator_bound : γ₀ • x₀ = S₀ := by
    show γ₀ • span_of_finset_pairwise _ _ = _
    rw [smul_finite_sum]
    refine finite_sum_congruence_scaled_grid_lattice_3 _ fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [(extended_configuration_data (L.n - k) k).eqv γ₀ (L.X k) (L.X_k_is_valid_element hk'), good_gamma k hk', top_nonneg]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • span_of_finset_pairwise _ _ = _
    rw [smul_finite_sum, smul_finite_sum]
    refine finite_sum_congruence_scaled_grid_lattice_3 _ fun k hk => ?_
    have hu := L.X_k_is_valid_element (Finset.mem_range.1 hk)
    rw [(extended_configuration_data (L.n - k) k).eqv γ (L.X k) hu, (extended_configuration_data (L.n - k) k).eqv γ₀ _ (hu.loc_action γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← h_regulator_bound, h_stabilizer_eigenvalue γ₀ (γ • x₀), h_stabilizer_eigenvalue γ₀ x₀, _root_.dist_smul]
  have h_j_bound_2 : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (span_of_finset_pairwise (Finset.range L.n) fun k => (extended_configuration_data (L.n - k) k).Y (real_span_lie (L.modulus_exponent_shifted k) (L.small (L.scaled_R_element c') k))))
        (ν x₀) ≤ L.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → saturation_set → ℤ := fun j => if j = L.n then inv_apply_2 L.R else L.small (L.scaled_R_element c') j
    have boolean_component_weight : ∀ j < L.n, v j = L.small (L.scaled_R_element c') j := fun j hj => if_neg (by omega)
    have key := L.dist_trunc_approximation_bound w t hF v L.modulus_exponent_shifted extended_configuration_data extended_configuration_data
      (fun j hj => by rw [boolean_component_weight j hj]; exact L.small_term_valid_approx hc' hj)
      (fun j hj => by rw [boolean_component_weight j hj]; exact L.proj_small_term hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1 (by rw [boolean_component_weight k hk] at h2; exact h2))
    rwa [finite_sum_congruence_scaled_grid_lattice_3 (Finset.range L.n) fun k hk => by rw [boolean_component_weight k (Finset.mem_range.1 hk)]] at key
  have h_sieve_weight_2 : ∀ y : w.A.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).step_mean = 0 := by
    rintro y (rfl | rfl) <;> rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, product_vanishing_on_zero_factors _ _ fun k hk => ?_, mul_zero]
    · exact (extended_configuration_data (L.n - k) k).mean _ ((L.X_k_is_valid_element (Finset.mem_range.1 hk)).loc_action γ |>.loc_action γ₀)
    · exact (extended_configuration_data (L.n - k) k).mean _ (L.small_term_valid_approx (Or.inr rfl) (Finset.mem_range.1 hk))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.beta_pos_x.le
  have norm_sq_eq_4 : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.A.pl L.q₀).g_lipschitz_and_bilinear_bound (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    rw [zero_component_implies_identity_additive_combinatorics_sieve (h_sieve_weight_2 _ (Or.inl rfl)), zero_component_implies_identity_additive_combinatorics_sieve (h_sieve_weight_2 _ (Or.inr rfl)), normed_smul_metric_space.dist_smul_nnreal, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (L.galois_averaging_distance_bound w t hF hnpos extended_configuration_data γ γ₀ hγ h_sixth) g.beta_pos_x.le)
  have h1 := h_j_bound_2 1 (Or.inr rfl)
  have h0 := h_j_bound_2 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ L.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  have h_beta_lt_bound : 0 ≤ g.β := g.beta_pos_x.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + L.n * g.β / sc.T + L.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * L.n * sc.e * g.β := by nlinarith [mul_nonneg he h_beta_lt_bound]
        have e2 : 2 * L.n * g.β / sc.T = L.n * g.β / sc.T + L.n * g.β / sc.T := by ring
        linarith

end modular_data_structure
end additive_combinatorics_sieve
