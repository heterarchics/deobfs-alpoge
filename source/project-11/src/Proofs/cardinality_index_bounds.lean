import Proofs.null_sequence_mod_p_solutions
import Proofs.diophantine_complexity_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
open entropy_decomposition_determinant bounded_height_framework bounded_height_framework.E MvPolynomial

private theorem cardinality_bound_for_index_families {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a)
    (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (variable_index_type_bounds_group ι φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card (auxiliary_index_type_bounds_group κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ large_threshold_bounds_group k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have h_is_integral_9 : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have degree_le_x : k ≤ k * k := Nat.le_mul_self k
  have hs_mem : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [large_threshold_bounds_group, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem main_existence_bound_bounds_group (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ)
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k)
    (hF : prime_existence_property_approximation_framework (variable_index_type_bounds_group ι φ s) (auxiliary_index_type_bounds_group κ φ s) φ n s (large_threshold_bounds_group k) J₀ Q) :
    witt_vector_submodule_bounds ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1) := by
  intro J z ρ u g τ γ M left_kernel_of_one_minus_eps hz hρ hu hM h_main_2
  obtain ⟨-, -, -, -, -, degree_le_x, hk⟩ := cardinality_bounds_by_threshold hι hκ hφ hn hnk hs
  have hC : hilbert_nullstellensatz_core.diophantine_approximation_conditions s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J :=
    (Nat.cast_le.2 (le_max_right J₀ _)).trans left_kernel_of_one_minus_eps
  have h_pos_2 : 0 < J := (Nat.cast_pos.2 (by positivity)).trans_le hJ'
  have j_squared_eq_neg_one : (J₀ : ℝ) ≤ linear_factor_bounds_group k * J := by
    have h : (1 : ℝ) ≤ linear_factor_bounds_group k := by unfold linear_factor_bounds_group; exact_mod_cast (by omega)
    exact ((Nat.cast_le.2 (le_max_left J₀ _)).trans left_kernel_of_one_minus_eps).trans (le_mul_of_one_le_left h_pos_2.le h)
  obtain ⟨hτ', intertwining_structured_decomposition_partition_3, omega1_relation, rho_edge_bound⟩ := main_construction_properties_bounds_group hι hκ hφ hn hnk hs h_pos_2 hC hM h_main_2
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hF (linear_factor_bounds_group k * J) (conditional_variable_embedding s)
    (fun j f => eval z (u j f)) g (real_evaluation_map n k τ u) (normalized_gamma_shift k γ) (weighted_product_evaluation_bounds_group s z u M)
    j_squared_eq_neg_one hτ' intertwining_structured_decomposition_partition_3 omega1_relation rho_edge_bound
  obtain ⟨p, hp, prime_factor_data, hkp, h_forall_b_y⟩ := cubic_diophantine_bound_for_helper_fn (integer_encoding_map n k q J z u)
    (natural_degree_map n k q J τ z u) (polynomial_relation_generator n k τ ρ u)
    (fun l => main_log_remainder_theorem hι hκ hφ hn hnk hs hJ' le_rfl hC hq norm_inv_two_rat_le_one l)
    (fun i => main_combined_result_bounds_group hι hκ hφ hn hnk hs hJ' le_rfl hC hq norm_inv_two_rat_le_one i)
    (fun j hj f => eval_indexed_polynomial_equals_evaluation z u hj f)
  refine ⟨p, hp, fun hd => prime_factor_data (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    degree_le_x.trans hkp, ?_⟩
  exact inductive_step_main_bounds_group hι hκ hφ hn hnk hs h_pos_2 hC p (fun h => prime_factor_data (dvd_mul_of_dvd_left h _))
    h_forall_b_y

theorem trivial_consequence_of_multisorted_complexity : adelic_transcendence_setup.preserves_multisorted_complexity_diophantine_complexity_bounds := by
  intro B hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  obtain ⟨hι', hκ', hφ', h_a_le_k⟩ := cardinality_bound_for_index_families (κ := κ) hι hκ hφ ha hak hs
  obtain ⟨-, -, -, hn', hs', -, hk⟩ :=
    cardinality_bounds_by_threshold (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
  have h : B ((4 * s + 2) * a) s n (large_threshold_bounds_group k) + 1 ≤
      (10 ^ 4 * k ^ 8 * (B ((4 * s + 2) * a) s n (large_threshold_bounds_group k) + 1)) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow two_ne_zero _)
  exact (main_existence_bound_bounds_group ι κ φ n s k _ _ (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
    (hF _ _ φ n s _ _ hι' hκ' hφ' (Nat.mul_pos (by omega) ha) h_a_le_k hn hn' hs')).mono
    (max_le ((Nat.le_succ _).trans h) le_rfl) h

end multivariate_polynomial_homogeneous.witt_vector_weight_filtrations
