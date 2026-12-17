import Proofs.atom_length_weight_bound
import Proofs.cardinality_bound_estimates
import Proofs.null_set_weight_encoding
import Proofs.adic_divisibility_auxiliary
import Proofs.norm_monotone_height
import Proofs.simplex_coordinate_bounds
import Proofs.lattice_submodule_approximation
import Proofs.weighted_sum_bounds
import Proofs.monotone_weight_encoding
import Proofs.tau_bound_solution_encoding
import Proofs.weight_height_monotonicity
import Proofs.hilbert_nullstellensatz_bound
import Proofs.log_height_bound
import Proofs.weight_sieve_bounds

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.combinatorial_weight_encoding
open bounded_height_framework bounded_height_framework.hilbert_nullstellensatz_core tower_double_exp_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial power_of_two_bounds_2 bounded_height_framework.E
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section
variable [size_parameter_class] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem preservation_of_bound_under_step (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ base_weight k s) (x : encoding_tuple_type ι φ s k)
    (i : Fin s)
    (P : boolean_formula (move_type (entropy_method_data ι κ φ s) (number_field_height ι s (tower_double_exp_bound.bound_index ι n s k))))
    (hP : P.holds_free_lattice_evaluation (threshold_predicate a)) : ((layer_rule κ n x i P).K (.inl ())).holds_free_lattice_evaluation (threshold_predicate a) := by
  have h0 := path_measure_sequence_bounds.nonneg_path_measure_sequence_bounds_3 (s := s) hk
  have two : a ≤ 2 * base_weight k s := by linarith
  refine (boolean_formula.holds_for_cons_iff ..).2 ⟨trivial, fun w hw => ?_⟩
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold base_precondition_recursive_bound_estimates
  refine (boolean_formula.holds_for_cons_iff ..).2 ⟨two, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem iterative_bound_propagation_combinatorial_weight_encoding (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ base_weight k s)
    (x : encoding_tuple_type ι φ s k) :
    ∀ j : ℕ, (iterative_precondition κ n x j).holds_free_lattice_evaluation (threshold_predicate a)
  | 0 => ha
  | j + 1 => by
    rw [path_measure_sequence_bounds.recursive_sequence_succ_eq]
    split_ifs with h
    · exact ⟨iterative_bound_propagation_combinatorial_weight_encoding hk ha x j, preservation_of_bound_under_step hk ha x ⟨j, h⟩ _
          (iterative_bound_propagation_combinatorial_weight_encoding hk ha x j)⟩
    · exact iterative_bound_propagation_combinatorial_weight_encoding hk ha x j

theorem existence_of_combinatorial_weight_encoding (hk : 1 ≤ k) (he : 0 ≤ e) (distance_p1X_2L : (2 * s + 8) * e ≤ base_weight k s)
    (x : encoding_tuple_type ι φ s k) :
    rule_bound_condition (main_construction_combinatorial_weight_encoding ι κ φ n s k x) (index_weight_function_combinatorial_weight_encoding e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ base_weight k s := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) distance_p1X_2L
  obtain ⟨h₁, h₂⟩ := index_weight_bounds (ι := ι) (B := tower_double_exp_bound.bound_index ι n s k) he i
  have one : (1 : ℝ) ≤ size_parameter_class.sz k := by
    exact_mod_cast (show 1 ≤ size_parameter_class.sz k by have := size_parameter_class.lam_ge_100 k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans
      (by linarith [path_measure_sequence_bounds.le_one_path_measure_sequence_bounds_4 (s := s) hk]) one), two,
    preservation_of_bound_under_step hk two x i _ (iterative_bound_propagation_combinatorial_weight_encoding hk two x i)⟩

theorem main_conclusion_combinatorial_weight_encoding (span : frobenius_twist_weight_rename) (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hL : sufficient_conditions ι κ φ n s k) {p : ℕ} [Fact p.Prime] {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) →
        entropy_method_data ι κ φ s → ℤ}
    {len : boolean_formula (move_type (entropy_method_data ι κ φ s) (number_field_height ι s (tower_double_exp_bound.bound_index ι n s k))) →
        boolean_formula (move_type (entropy_method_data ι κ φ s) (number_field_height ι s (tower_double_exp_bound.bound_index ι n s k))) → ℝ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : size_parameter_class.sz k < p) (hN : (size_parameter_class.sz k : ℝ) ≤ N) (h_scaled_bound_3 : N ^ 3 ≤ p)
    (hy : pointwise_congruence_mod_p_n p n y' (eval_sum_type_case (s := s) (k := k) n z ρ u))
    (he : 0 ≤ e) (distance_p1X_2L : (2 * s + 8) * e ≤ base_weight k s)
    (pair_to_triple : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / base_weight k s) ≤ size_parameter_class.sz k)
    (f_is_additive : distance_structure_power_of_two_bounds p (color_assignment ι κ φ n s) N e (size_parameter_class.sz k) y' len) {x : encoding_tuple_type ι φ s k}
    {dp : number_field_height ι s (tower_double_exp_bound.bound_index ι n s k) → entropy_method_data ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (factorial_smul_divided_power : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (sieve_nonzero_cond : solution_weight_conditions x dq)
    (hR : rule_satisfaction_bound (main_construction_combinatorial_weight_encoding ι κ φ n s k x) (index_weight_function_combinatorial_weight_encoding e) len dp (2 * e) (1 / (size_parameter_class.sz k : ℕ)))
    {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (h_good_regime : solution_compatibility_conditions x g τ γ) :
        modular_vanishing_criterion n s k p z ρ u g τ γ := by
  intro F hF
  by_contra kernel_nonzero
  obtain ⟨i, hi, G, hG, h_min_spec⟩ := null_set_nonvanishing_witness p _ τ γ _ _ s F hF kernel_nonzero
  have hk : 1 ≤ k := hn.trans_le hnk
  have valuation_bound_submodule_2 : 0 < N :=
      lt_of_lt_of_le (by exact_mod_cast (show 0 < size_parameter_class.sz k by have := size_parameter_class.lam_ge_100 k; omega)) hN
  have three : 3 * e ≤ base_weight k s :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) distance_p1X_2L
  let i' : Fin s := ⟨i, hi⟩
  have derivation_coefficient_uniqueness := main_result_proof_2 height_monotonicity_under_congruence auxiliary_ideal_membership_main_result multivariate_hilbert_nullstellensatz_bound_holds
      auxiliary_approximation_bound_holds
      main_result_23 main_lemma_step_two_holds ι κ φ n s k hι hκ hφ hn hnk hL z ρ u g τ γ x p N y' h_good_regime
    (fun c => (hρ c).1) hu hp hN h_scaled_bound_3 hy i' (fun _ => G) (fun _ => hG)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (color_assignment ι κ φ n s) (int_to_witt_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y' (.inr (.inl i'))))
      (∏ _a : Fin (floor_scaled_geometric_coefficient k s (i' + 1) N), algebra_equiv_rename_constant_color (κ := κ) (φ := φ) (s := s) p n G)
          ≠ 0 := by
    rw [map_prod]
    simp only [evaluation_congruence_transfer p (y' (.inr (.inl i'))) z (fun m => hy (.inr (.inl i')) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_min_spec
  obtain ⟨-, ok, short, -⟩ := sieve_main_bounds.rules_boundedness_proved _
      ((main_existence_result_combinatorial_weight_encoding ι κ φ n s k hι hκ hφ hn hnk hL).2 x) _ le_rfl _
    (List.mem_map.2 ⟨i', List.mem_finRange i', rfl⟩)
  have low := f_is_additive.lower (.inr (.inl i')) (filtered_prefix_subset κ i') _ (layer_precondition κ n x i') _
      ⟨_, path_measure_sequence_bounds.deep_inr_in_path_measure_sequence_bounds_2 i'⟩
    (index_weight_bounds (ι := ι) (B := tower_double_exp_bound.bound_index ι n s k) he i').1 ok short homogeneous_form_eval_diophantine_approximation_main_2 fun R
        hR => derivation_coefficient_uniqueness R
      (membership_in_sets p _ (filtered_prefix_subset (ι := ι) (φ := φ) κ i') valuation_bound_submodule_2.le
          (three.trans (le_combinatorial_weight_encoding_2 hL.pos _)) hR).1
      (membership_in_sets p _ (filtered_prefix_subset (ι := ι) (φ := φ) κ i') valuation_bound_submodule_2.le
          (three.trans (le_combinatorial_weight_encoding_3 k s _)) hR).2
  exact low.not_gt (atom_length_strict_bound span hL hk hn hρ hu hp valuation_bound_submodule_2 hy he distance_p1X_2L pair_to_triple f_is_additive factorial_smul_divided_power sieve_nonzero_cond hR i')

theorem inductive_step_combinatorial_weight_encoding (span : frobenius_twist_weight_rename) {J₀ J₁ Q : ℕ} (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * size_parameter_class.sz k ≤ J₁) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : sufficient_conditions ι κ φ n s k) (he : 0 ≤ e)
    (distance_p1X_2L : (2 * s + 8) * e ≤ base_weight k s) (pair_to_triple :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / base_weight k s) ≤ size_parameter_class.sz k)
    (hF : ∀ x : encoding_tuple_type ι φ s k, (main_construction_combinatorial_weight_encoding ι κ φ n s k x).problem_valid →
        (∀ l, (main_construction_combinatorial_weight_encoding ι κ φ n s k x).τ l ≤ 1) →
      rule_bound_condition (main_construction_combinatorial_weight_encoding ι κ φ n s k x) (index_weight_function_combinatorial_weight_encoding e) e →
          prime_avoidance_condition_power_of_two_bounds_2 (main_construction_combinatorial_weight_encoding ι κ φ n s k x) (index_weight_function_combinatorial_weight_encoding e) e J₀ Q) :
    prime_existence_property_approximation_framework ι κ φ n s k J₁ ((Q + 1) * size_parameter_class.sz k) := by
  intro J pl w g τ γ M hJ₁ hτ intertwining_structured_decomposition_partition_3 hM h_main_2
  have j_squared_eq_neg_one : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 h₀).trans hJ₁
  have left_kernel_of_one_minus_eps : (((Q + 1) * size_parameter_class.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 h₁).trans hJ₁
  have hs := hL.le
  have from_membership : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := main_existence_result_combinatorial_weight_encoding ι κ φ n s k hι hκ hφ hn hnk hL
  have h_size_ge_one : 1 ≤ size_parameter_class.sz k := le_trans from_membership hk.le
  have h_pos_2 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_size_ge_one) left_kernel_of_one_minus_eps
  obtain ⟨x, hA, hG, -⟩ := solution_construction_holds ι φ s k hι hφ from_membership hs g τ γ
      (fun j f => negation_vector (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((intertwining_structured_decomposition_partition_3 j hj).1 f).1,
        div_nonneg (Real.log_nonneg (le_max_left _ _)) h_pos_2.le, by
      rw [div_le_iff₀ h_pos_2]; linarith [((intertwining_structured_decomposition_partition_3 j hj).1 f).2.2.2]⟩, (intertwining_structured_decomposition_partition_3 j hj).2.2.1,
          (intertwining_structured_decomposition_partition_3 j hj).2.2.2⟩)
  have hM' : negation_vector M ≤ ((main_construction_combinatorial_weight_encoding ι κ φ n s k x).k : ℝ) * J :=
    h_main_2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_pos_2.le)
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, cubic_diophantine_bound_for_helper_fn⟩ := hF x (hwf x) (tau_bound_from_solution_combinatorial_weight_encoding_3 ι κ φ n s k x from_membership)
      (existence_of_combinatorial_weight_encoding from_membership he distance_p1X_2L x) J j_squared_eq_neg_one M hM hM'
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, ?_⟩
  intro y ex ρ h_y_decomp hρ h_representation
  obtain ⟨p, hp, N, prime_factor_data, hkp, transition_bound, h_scaled_bound_3, term_aapwgk⟩ := cubic_diophantine_bound_for_helper_fn _ _
    (instance_combinatorial_weight_encoding main_theorem_4 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex
        ρ x left_kernel_of_one_minus_eps hτ
      (fun j hj => ⟨(intertwining_structured_decomposition_partition_3 j hj).1, (intertwining_structured_decomposition_partition_3 j hj).2.1⟩) q_in_span_2 h_y_decomp (fun i => (hρ i).1) h_representation hA)
  refine ⟨p, hp, prime_factor_data, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => prime_factor_data (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, log_height_division_bound⟩ := adic_divisibility_auxiliary.auxiliary_construction_and_divisibility ι κ φ n s k pl w y ex ρ q p z
    hp.out hpq (fun i => (hρ i).2) h_representation hz
  obtain ⟨len, f_is_additive, rules⟩ := term_aapwgk _ hrep
  exact main_conclusion_combinatorial_weight_encoding span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, log_height_division_bound c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact from_membership) hkp transition_bound h_scaled_bound_3
        (fun _ _ => Int.ModEq.refl _) he distance_p1X_2L pair_to_triple f_is_additive
    (dq := fun i f => negation_vector (w i f) / J) (fun _ _ => rfl) hG rules hA

end

theorem error_bound_lower_estimate {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (power_bound_expression s k : ℝ)) ≤
    base_weight k s := by
  have q := polynomial_inequality_k4 k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 :=
      Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ power_bound_expression s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k +
          2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by
        rw [power_bound_expression, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [formula_recursive_bound_estimates k s hk, mul_one_div, div_le_div_iff₀
      (Nat.cast_pos.2 (by unfold power_bound_expression; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

theorem inverse_fifth_root_bound {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / base_weight k s) ≤
        adelic_transcendence_setup.bounding_function_s a s n k := by
  have q := polynomial_inequality_k4 k
  have hX := poly_exp_bound_inequality (s := s) hk le_rfl
  rw [formula_recursive_bound_estimates k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) :=
      Nat.pow_le_pow_right (by omega) (by omega)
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
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤
      adelic_transcendence_setup.bounding_function_s a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega)
        (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize adelic_transcendence_setup.bounding_function_s a s n k = R at h
  exact_mod_cast h

theorem main_covering_bound_combinatorial_weight_encoding (hS : weighted_degree_support.auxiliary_vanishing_condition_B weighted_degree_support.bound_d_n_M) (ι κ φ : Type)
    [Fintype ι] [Fintype κ] [Fintype φ] {n s a k J₀ J₁ Q : ℕ} (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k) (h₀ : J₀ ≤ J₁)
    (h₁ : (Q + 1) * adelic_transcendence_setup.bounding_function_s a s n k ≤ J₁)
    (hF : ∀ (T : problem_data) (fin_prod_embedding : T.V → ℝ), T.n = n → T.k =
        adelic_transcendence_setup.bounding_function_s a s n k → T.problem_valid →
      (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ (2 * s + 3) * a → 4 ≤ power_bound_expression s k →
      rule_bound_condition T fin_prod_embedding (1 / power_bound_expression s k) → prime_avoidance_condition_power_of_two_bounds_2 T fin_prod_embedding (1 / power_bound_expression s k) J₀ Q) :
    prime_existence_property_approximation_framework ι κ φ n s k J₁ ((Q + 1) * adelic_transcendence_setup.bounding_function_s a s n
        k) := by
  letI := mk_sz_instance a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have cubic_growth_dominance : sufficient_conditions ι κ φ n s k :=
    cardinality_bound_via_sz hι hκ hφ ha hak hn hnk hs
        (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (weighted_degree_support.bound_d_n_M (Fintype.card ι) n (ceiling_ratio_k_over_c k s))
          (scaled_recursive_bound (Fintype.card ι) n (ceiling_ratio_k_over_c k s)))
  have four : 4 ≤ power_bound_expression s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine inductive_step_combinatorial_weight_encoding (sz_instance_satisfies_property a s n hS) h₀ h₁ (hι.trans hak) (hκ.trans hak)
      (hφ.trans hak) hn hnk cubic_growth_dominance
    (by positivity) (error_bound_lower_estimate hk hs) (inverse_fifth_root_bound hk a s n)
    fun x wf hτ sp => hF _ _ rfl rfl wf hτ ?_ four sp
  show Fintype.card (entropy_method_data ι κ φ s) ≤ _
  exact card_bound_single_level hι hκ hφ ha

theorem main_implication_final_trivial : main_implication_final := fun hS _ hF ι κ φ _ _ _ _ _ _ _ hι hκ hφ ha hak hn hnk hs =>
  main_covering_bound_combinatorial_weight_encoding hS ι κ φ hι hκ hφ ha hak hn hnk hs
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))) le_rfl
    fun T fin_prod_embedding nilpotent_approx_bound factorial_degree_bound wf hτ hc hE sp => by simpa only [nilpotent_approx_bound, factorial_degree_bound] using hF T fin_prod_embedding _ _ wf hτ hc hE sp

end multivariate_polynomial_homogeneous.combinatorial_weight_encoding
