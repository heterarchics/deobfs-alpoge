import Proofs.weighted_atom_length_bound
import Proofs.combinatorial_size_bounds
import Proofs.graph_evaluation_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial power_of_two_bounds_2 bounded_height_framework.E bounded_height_framework.E.diophantine_approximation_main_4
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

variable [size_bound_class] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem bound_preservation_under_index_step (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ base_scale_factor k s) (x : configuration_type_transcendence_size_parameter_2 ι φ s k) (i : Fin s) (P : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))))
    (hP : P.holds_free_lattice_evaluation (threshold_predicate a)) : ((make_rule κ n x i P).K (.inl ())).holds_free_lattice_evaluation (threshold_predicate a) := by
  have h0 := lattice_node_weight_bounds.base_scale_factor_nonneg (s := s) hk
  have two : a ≤ 2 * base_scale_factor k s := by linarith
  refine (boolean_formula.list_operation_preserves_predicate ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold atom_collection
  refine (boolean_formula.list_operation_preserves_predicate ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem bound_holds_for_all_indices (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ base_scale_factor k s) (x : configuration_type_transcendence_size_parameter_2 ι φ s k) :
    ∀ j : ℕ, (recursive_intersection κ n x j).holds_free_lattice_evaluation (threshold_predicate a)
  | 0 => ha
  | j + 1 => by
    rw [lattice_node_weight_bounds.cumulative_measure_recurrence_lattice_node_weight_bounds]
    split_ifs with h
    · exact ⟨bound_holds_for_all_indices hk ha x j, bound_preservation_under_index_step hk ha x ⟨j, h⟩ _ (bound_holds_for_all_indices hk ha x j)⟩
    · exact bound_holds_for_all_indices hk ha x j

theorem construction_satisfies_target_property (hk : 1 ≤ k) (he : 0 ≤ e) (distance_p1X_2L : (2 * s + 8) * e ≤ base_scale_factor k s) (x : configuration_type_transcendence_size_parameter_2 ι φ s k) :
    rule_bound_condition (main_structure_instance_transcendence_size_parameter ι κ φ n s k x) (weight_function_def_transcendence_size_parameter e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ base_scale_factor k s := le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) distance_p1X_2L
  obtain ⟨h₁, h₂⟩ := weight_function_bounds (ι := ι) (B := block_count_from_fintype ι n s k) he i
  have one : (1 : ℝ) ≤ size_bound_class.sz k := by exact_mod_cast (show 1 ≤ size_bound_class.sz k by have := size_bound_class.sigma_tendsto_at_top k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans (by linarith [lattice_node_weight_bounds.base_scale_factor_le_one (s := s) hk]) one), two,
    bound_preservation_under_index_step hk two x i _ (bound_holds_for_all_indices hk two x i)⟩

theorem main_diophantine_approximation_result_transcendence_size_parameter (span : galois_ring_of_integers) (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hL : good_state_structure ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ}
    {len : boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) → boolean_formula (move_type (diagram_energy_bounds ι κ φ s) (message_type ι s (block_count_from_fintype ι n s k))) → ℝ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : size_bound_class.sz k < p) (hN : (size_bound_class.sz k : ℝ) ≤ N) (h_scaled_bound_6 : N ^ 3 ≤ p) (hy : approx_mod_integer p n y' (evaluate_y_over_D (s := s) (k := k) n z ρ u))
    (he : 0 ≤ e) (distance_p1X_2L : (2 * s + 8) * e ≤ base_scale_factor k s)
    (pair_to_triple : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / base_scale_factor k s) ≤ size_bound_class.sz k)
    (f_is_additive : distance_structure_power_of_two_bounds p (node_weight_hilbert_nullstellensatz_core ι κ φ n s) N e (size_bound_class.sz k) y' len) {x : configuration_type_transcendence_size_parameter_2 ι φ s k}
    {dp : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (factorial_smul_divided_power : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) (sieve_nonzero_cond : exp_dominance_condition x dq)
    (hR : rule_satisfaction_bound (main_structure_instance_transcendence_size_parameter ι κ φ n s k x) (weight_function_def_transcendence_size_parameter e) len dp (2 * e) (1 / (size_bound_class.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (h_good_regime : valid_assignment_conditions x g τ γ) : modular_vanishing_criterion n s k p z ρ u g τ γ := by
  intro F hF
  by_contra kernel_nonzero
  obtain ⟨i, hi, G, hG, h_min_spec⟩ := evaluation_nonzero_witness_exists p _ τ γ _ _ s F hF kernel_nonzero
  have hk : 1 ≤ k := hn.trans_le hnk
  have valuation_bound_submodule_2 : 0 < N := lt_of_lt_of_le (by exact_mod_cast (show 0 < size_bound_class.sz k by have := size_bound_class.sigma_tendsto_at_top k; omega)) hN
  have three : 3 * e ≤ base_scale_factor k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) distance_p1X_2L
  let i' : Fin s := ⟨i, hi⟩
  have derivation_coefficient_uniqueness := framework_implication_chain_holds_transcendence_size_parameter congruence_monotonicity_bound_holds product_in_ideal_class_transcendence_size_parameter evaluation_membership_bounds_hilbert_nullstellensatz_core_2 monomial_case_bound_proved atom_power_case_bound_main linear_combination_remainder_ideal_bound ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' h_good_regime
    (fun c => (hρ c).1) hu hp hN h_scaled_bound_6 hy i' (fun _ => G) (fun _ => hG)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (node_weight_hilbert_nullstellensatz_core ι κ φ n s) (int_to_witt_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (floor_scaled_decay k s (i' + 1) N), pair_shift (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [evaluation_congruence_reduction p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_min_spec
  obtain ⟨-, ok, short, -⟩ := local_field_graph_evaluation.approximation_transfer_3.rule_evaluation_bound_graph_evaluation_list_bounds _ ((sz_bound_and_solution_property_transcendence_size_parameter ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := f_is_additive.lower (.inr (.inl i')) (prefix_filter_set κ i') _ (rule_kernel_hilbert_nullstellensatz_core κ n x i') _ ⟨_, lattice_node_weight_bounds.deep_inr_belongs_to_prefix_filter_set i'⟩
    (weight_function_bounds (ι := ι) (B := block_count_from_fintype ι n s k) he i').1 ok short homogeneous_form_eval_diophantine_approximation_main_2 fun R hR => derivation_coefficient_uniqueness R
      (membership_in_two_filtered_sets p _ (prefix_filter_set (ι := ι) (φ := φ) κ i') valuation_bound_submodule_2.le (three.trans (le_transcendence_size_parameter_3 hL.pos _)) hR).1
      (membership_in_two_filtered_sets p _ (prefix_filter_set (ι := ι) (φ := φ) κ i') valuation_bound_submodule_2.le (three.trans (le_transcendence_size_parameter_4 k s _)) hR).2
  exact low.not_gt (atom_length_strictly_less_than_one span hL hk hn hρ hu hp valuation_bound_submodule_2 hy he distance_p1X_2L pair_to_triple f_is_additive factorial_smul_divided_power sieve_nonzero_cond hR i')

theorem inductive_bound_amplification (span : galois_ring_of_integers) {Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : good_state_structure ι κ φ n s k) (he : 0 ≤ e)
    (distance_p1X_2L : (2 * s + 8) * e ≤ base_scale_factor k s) (pair_to_triple : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / base_scale_factor k s) ≤ size_bound_class.sz k)
    (hF : ∀ x : configuration_type_transcendence_size_parameter_2 ι φ s k, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).problem_valid → (∀ l, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).τ l ≤ 1) →
      rule_bound_condition (main_structure_instance_transcendence_size_parameter ι κ φ n s k x) (weight_function_def_transcendence_size_parameter e) e → prime_avoidance_condition_power_of_two_bounds_2 (main_structure_instance_transcendence_size_parameter ι κ φ n s k x) (weight_function_def_transcendence_size_parameter e) e Q Q) :
    multivariate_polynomial_vanishing_approximation_framework ι κ φ n s k ((Q + 1) * size_bound_class.sz k) ((Q + 1) * size_bound_class.sz k) := by
  intro J pl w g τ γ M left_kernel_of_one_minus_eps hτ intertwining_structured_decomposition_partition_3 hM h_main_3
  have hs := hL.le
  have from_membership : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := sz_bound_and_solution_property_transcendence_size_parameter ι κ φ n s k hι hκ hφ hn hnk hL
  have h_size_ge_one : 1 ≤ size_bound_class.sz k := le_trans from_membership hk.le
  have h_pos_2 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_size_ge_one) left_kernel_of_one_minus_eps
  obtain ⟨x, hA, hG, -⟩ := assignment_existence_result ι φ s k hι hφ from_membership hs g τ γ (fun j f => negation_vector (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((intertwining_structured_decomposition_partition_3 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_pos_2.le, by
      rw [div_le_iff₀ h_pos_2]; linarith [((intertwining_structured_decomposition_partition_3 j hj).1 f).2.2.2]⟩, (intertwining_structured_decomposition_partition_3 j hj).2.2.1, (intertwining_structured_decomposition_partition_3 j hj).2.2.2⟩)
  have hM' : negation_vector M ≤ ((main_structure_instance_transcendence_size_parameter ι κ φ n s k x).k : ℝ) * J :=
    h_main_3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_pos_2.le)
  have j_squared_eq_neg_one : (Q : ℝ) ≤ J := by
    refine le_trans ?_ left_kernel_of_one_minus_eps
    exact_mod_cast (show Q ≤ (Q + 1) * size_bound_class.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_size_ge_one))
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hF x (hwf x) (tau_upper_bound_transcendence_size_parameter ι κ φ n s k x from_membership) (construction_satisfies_target_property from_membership he distance_p1X_2L x) J j_squared_eq_neg_one M hM hM'
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, ?_⟩
  intro y ex ρ h_y_decomp hρ h_representation
  obtain ⟨p, hp, N, prime_factor_data, hkp, transition_bound, h_scaled_bound_6, term_mmmkyi⟩ := cubic_diophantine_bound_for_helper_fn _ _
    (main_approximation_implication_instance_transcendence_size_parameter polynomial_evaluation_bound_instance ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex ρ x left_kernel_of_one_minus_eps hτ
      (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.1⟩) q_in_span_2 h_y_decomp (fun i => (hρ i).1) h_representation hA)
  refine ⟨p, hp, prime_factor_data, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => prime_factor_data (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, log_height_division_bound⟩ := opaque_p_adic_approximation_property ι κ φ n s k pl w y ex ρ q p z hp.out hpq (fun i => (hρ i).2) h_representation hz
  obtain ⟨len, f_is_additive, rules⟩ := term_mmmkyi _ hrep
  exact main_diophantine_approximation_result_transcendence_size_parameter span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, log_height_division_bound c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact from_membership) hkp transition_bound h_scaled_bound_6 (fun _ _ => Int.ModEq.refl _) he distance_p1X_2L pair_to_triple f_is_additive
    (dq := fun i f => negation_vector (w i f) / J) (fun _ _ => rfl) hG rules hA

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter

namespace bounded_height_framework.power_of_two_bounds_2
open hilbert_nullstellensatz_core hilbert_nullstellensatz_core.transcendence_size_parameter
open hilbert_nullstellensatz_core.field_extension_data (quartic_polynomial_bound power_bound_ideal_membership_bounds)

theorem bounded_by_size {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (power_bound_expression s k : ℝ)) ≤ base_scale_factor k s := by
  have q := quartic_polynomial_bound k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 := Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ power_bound_expression s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by rw [power_bound_expression, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [formula_hilbert_nullstellensatz_core k s hk, mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (by unfold power_bound_expression; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

theorem lattice_count_log_bound {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / base_scale_factor k s) ≤ adelic_transcendence_setup.tower_exponent_fn a s n k := by
  have q := quartic_polynomial_bound k
  have hX := power_bound_ideal_membership_bounds (s := s) hk le_rfl
  rw [formula_hilbert_nullstellensatz_core k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 4 * (2 * k + 2) ^ (4 * s + 11) ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    rw [pow_succ' _ (4 * s + 11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 8 * k ^ 4 + 2 ≤ (2 * k + 2) ^ 4 := by omega
  have h₄ : 32 * k ^ 4 + 1 + w ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    generalize (2 * k + 2) ^ (4 * s + 11 + 1) = y at h₂
    generalize (2 * k + 2) ^ (4 * s + 11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤ adelic_transcendence_setup.tower_exponent_fn a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega) (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize adelic_transcendence_setup.tower_exponent_fn a s n k = R at h
  exact_mod_cast h

theorem trivial_implication_wrapper : main_implication_final := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  letI := adelic_transcendence_setup.mk_size_bound_instance a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have cubic_growth_dominance : good_state_structure ι κ φ n s k :=
    adelic_transcendence_setup.main_counting_bound_transcendence_size_parameter hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (weighted_degree_support.bound_d_n_M (Fintype.card ι) n (ceil_ratio_k k s)) (scaled_recursive_bound (Fintype.card ι) n (ceil_ratio_k k s)))
  have four : 4 ≤ power_bound_expression s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine inductive_bound_amplification (adelic_transcendence_setup.size_bound_instance_satisfies_membership_transfer a s n hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk cubic_growth_dominance
    (by positivity) (bounded_by_size hk hs) (lattice_count_log_bound hk a s n)
    fun x wf hτ sp => hF _ _ ((2 * s + 3) * a) (power_bound_expression s k) wf hτ ?_ four sp
  show Fintype.card (diagram_energy_bounds ι κ φ s) ≤ _
  exact adelic_transcendence_setup.node_type_cardinality_bound hι hκ hφ ha

end bounded_height_framework.power_of_two_bounds_2
