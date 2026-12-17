import Proofs.counting_function_bounds
import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function transcendence_basis_structure twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.scale_params (canonical_choice separates_points_by_algebra_maps)
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem loc_of_composed_function {σ : Type} [Finite σ] (Z : σ → integer_valued_function) (morphism_evaluation_at_points : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points).comp f

private theorem commutation_of_map_and_transform {σ τ : Type} (g : exists_renaming_subgroup) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → integer_valued_function) :
    transformed_process g (canonical_choice φ Z) = canonical_choice φ (transformed_process g Z) :=
  rfl

theorem filtration_step_implies_weight_compatibility : implication_m_sieve_bilinear_intersection_axioms := by
  intro h_intro_var_44 h_degree_bound_18 mid_bound h_ideal_2 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_covariance, -, -, -, -, h_extra_91, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_axioms_conj,
    h_theta_transform_2, -, -, -, -, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨defect_function, term_zfupqr, h_theta_3⟩, h_intro_var_13, -⟩ := h_ideal_2 K dep τ hN hS R q m hG
  have hr_applied := h_intro_var_44 K dep τ hN hS
  have sl_condition := h_degree_bound_18 K dep τ hN hS
  have morphism_evaluation_at_points : ∀ α, Loc (R.Z α) := R.indexed_family_indep.1
  have hπ := hN.normalized_squared_norm.1
  have h_last_4 : separates_points_by_algebra_maps (fun β : partition_block dep => (Sum.inr (β, false) : extended_index_type_sieve_bilinear_intersection_axioms K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have side : ∀ l I, I ≠ ∅ → y l I = 0 := fun l I hI => by simpa [hI] using hy l I
  have h_size_param : ∀ (β : partition_block dep) (I : K.C), |((y (G.partition_block.fst_2 β) I : ℤ) : ℝ)| *
      Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep τ (.inr (β, true)) + K.growth_rate_param) ≤ Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep τ (.inr (β, false)) - K.sqrt_2 I) := by
    intro β I
    by_cases hI : I = ∅
    · subst hI
      refine (mul_le_mul_of_nonneg_right (((hy _ _).trans_eq (if_pos rfl)).trans
        (Real.exp_le_exp.2 (hN.counting_function_upper_bound_main_estimates_and_descent _ _))) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by simp only [weight_function_sieve_bilinear_intersection_axioms]; linarith [hN.root_in_subfield.1, hN.root_in_subfield.2.2.2.1])
    · simpa [side _ I hI] using (Real.exp_pos _).le
  have h_pow_expand : (fun l I => y l I * (((q : ℕ) : ℤ) ^ m) ^ top K τ l) = fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l) := by
    funext l I
    by_cases h : top K τ l = threshold_count K τ l
    · rw [h, pow_mul]
    · have h₀ : y l ∅ = 0 := hN.exponential_bound_implies_zero (c := 1) (I := ∅) (prime_power_log_bound hN hr_applied hG h) (by norm_num)
        (((hy l ∅).trans_eq (if_pos rfl)).trans ((le_mul_of_one_le_left (Real.exp_pos _).le
          (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))).trans_eq (one_mul _).symm))
      rw [show y l I = 0 from if hI : I = ∅ then hI ▸ h₀ else side l I hI, zero_mul, zero_mul]
  obtain ⟨inverse_and_lift_in_subring, h_lift_exists_5⟩ := ((mid_bound K hN).2 R.Z (weight_function_sieve_bilinear_intersection_axioms K dep τ) R.indexed_family_indep hr_applied.card.1).2.2
    (fun β : partition_block dep => (Sum.inr (β, false) : extended_index_type_sieve_bilinear_intersection_axioms K dep)) (fun β => .inr (β, true))
    (fun β => y (G.partition_block.fst_2 β)) h_last_4 (fun _ => le_rfl) h_size_param
  have hW : twisted_all_steps_in_complement (transformed_process inverse_and_lift_in_subring R.Z) (canonical_choice (lift_z_with_sum_inr K dep y) R.Z) (K.π / 4) := h_lift_exists_5
  have twisted_steps_complement : twisted_all_steps_in_complement (transformed_process inverse_and_lift_in_subring (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) (ω : product_finite_type) => canonical_choice (lift_z_with_sum_inr K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    h_covariance _ _ _ hW fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) v => v (.inl x.1, x.2)
  have h_canonical_choice_eq : (fun (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × K.C) (ω : product_finite_type) => canonical_choice (lift_z_with_sum_inr K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact sl_condition.dep_compat_3 y _ x.1 x.2
  rw [h_canonical_choice_eq] at twisted_steps_complement
  have zero_le_w_mul_d : dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) ≤ m * (3 * K.scaled_lambda 60) :=
    h_intro_var_13 inverse_and_lift_in_subring (le_trans twisted_steps_complement (by linarith))
  refine ⟨defect_function⁻¹ * inverse_and_lift_in_subring * defect_function, ?_, ?_⟩
  ·
    have hdist : dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • R.scaled_y0 q m) (R.scaled_y0 q m) ≤
        2 * dist (defect_function • R.scaled_y0 q m) (R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) := by
      calc dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • R.scaled_y0 q m) (R.scaled_y0 q m)
          = dist (inverse_and_lift_in_subring • defect_function • R.scaled_y0 q m) (defect_function • R.scaled_y0 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul defect_function, smul_inv_smul]
        _ ≤ dist (inverse_and_lift_in_subring • defect_function • R.scaled_y0 q m) (inverse_and_lift_in_subring • R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) +
            dist (R.scaled_y0 q m) (defect_function • R.scaled_y0 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (defect_function • R.scaled_y0 q m) (R.scaled_y0 q m) + dist (inverse_and_lift_in_subring • R.scaled_y0 q m) (R.scaled_y0 q m) := by
            rw [_root_.dist_smul, dist_comm (R.scaled_y0 q m)]; ring
    have nonvanishing_log_representation : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_log_norm_bound : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.root_in_subfield.1])
    have left_kernel_of_one_minus_eps := hN.j_positive
    have h_block_one : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.scaled_lambda 11 * K.J := by
      have h1 : K.L * K.scaled_lambda 0 = K.scaled_lambda 13 * K.J := valuation_system_axioms.arithmetic_intersection_structure.L_w_shift_by_13 0
      have h2 : (K.Q : ℝ) ^ 2 * K.scaled_lambda 13 = K.scaled_lambda 11 := hN.w_power_shift rfl
      rw [valuation_system_axioms.arithmetic_intersection_structure.zero_index_equals_lambda] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.scaled_lambda 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have h_power_shift_2 : K.L * K.scaled_lambda 60 = K.scaled_lambda 73 * K.J := valuation_system_axioms.arithmetic_intersection_structure.L_w_shift_by_13 60
    have h_pos_le : K.scaled_lambda 73 ≤ K.scaled_lambda 11 := hN.w_antitone (by norm_num)
    have hd_one_one : 100 * K.scaled_lambda 11 ≤ K.scaled_lambda 10 := hN.w_strict_shrink (by norm_num)
    have h_n_pos_3 := hN.w_pos 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.q_positive.le 2) hN.lam_pos_parameter_bounds_inequalities.le))
        (mul_nonneg (by norm_num) (hN.w_pos 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) • R.scaled_y0 q m) (R.scaled_y0 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.scaled_lambda 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) nonvanishing_log_representation
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.scaled_lambda 60) := mul_le_mul_of_nonneg_right h_log_norm_bound hB
      _ = (4 * K.scaled_lambda 11 + 3 * K.scaled_lambda 73) * K.J := by
          linear_combination 4 * h_block_one + 3 * h_power_shift_2
      _ ≤ K.scaled_lambda 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) left_kernel_of_one_minus_eps.le
  ·
    have weighted_finsupp_sum_def : twisted_all_steps_in_complement (transformed_process defect_function R.F) (fun (x : is_norm_on_R2 dep × K.C) (ω : product_finite_type) =>
        extend_value_with_phi (recursive_sum_transform K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2))
        (K.π / 4) :=
      h_covariance _ _ _ term_zfupqr fun (x : is_norm_on_R2 dep × K.C) v => v (lift_to_extended_index K dep τ x.1, x.2)
    have h_loc_transformed : ∀ x, Loc (transformed_process defect_function R.F x) := fun x => (morphism_evaluation_at_points _).loc_rename defect_function
    have h_poly_eval_loc : ∀ x : is_norm_on_R2 dep × K.C, Loc (fun ω : product_finite_type =>
        extend_value_with_phi (recursive_sum_transform K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2)) :=
      fun x => loc_of_composed_function R.Z morphism_evaluation_at_points fun v =>
        extend_value_with_phi (recursive_sum_transform K dep τ (((q : ℕ) : ℤ) ^ m)) v (lift_to_extended_index K dep τ x.1, x.2)
    have E2 := h_extra_91 _ _ _ inverse_and_lift_in_subring h_loc_transformed h_poly_eval_loc weighted_finsupp_sum_def
    have weight_decomposition_proximity : twisted_all_steps_in_complement (transformed_process inverse_and_lift_in_subring (fun (x : is_norm_on_R2 dep × K.C) (ω : product_finite_type) =>
          extend_value_with_phi (recursive_sum_transform K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2)))
        (fun (x : is_norm_on_R2 dep × K.C) (ω : product_finite_type) =>
          extend_value_with_phi (recursive_sum_transform K dep τ (((q : ℕ) : ℤ) ^ m)) (lift_z_with_sum_inr K dep y fun α => R.Z α ω)
            (lift_to_extended_index K dep τ x.1, x.2)) (K.π / 4) :=
      h_covariance _ _ _ hW fun (x : is_norm_on_R2 dep × K.C) v =>
        extend_value_with_phi (recursive_sum_transform K dep τ (((q : ℕ) : ℤ) ^ m)) v (lift_to_extended_index K dep τ x.1, x.2)
    have valuation_integrality_spectral : (fun (x : is_norm_on_R2 dep × K.C) (ω : product_finite_type) =>
          extend_value_with_phi (recursive_sum_transform K dep τ (((q : ℕ) : ℤ) ^ m)) (lift_z_with_sum_inr K dep y fun α => R.Z α ω)
            (lift_to_extended_index K dep τ x.1, x.2)) =
        canonical_choice (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l))
          (fun (x : is_norm_on_R2 dep × K.C) (ω : product_finite_type) =>
            extend_value_with_phi (recursive_sum_transform K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (lift_to_extended_index K dep τ x.1, x.2)) := by
      funext x ω
      exact h_pow_expand ▸ congrFun (sl_condition.dep_compat_2 (((q : ℕ) : ℤ) ^ m) y (fun α => R.Z α ω) side) x
    rw [valuation_integrality_spectral] at weight_decomposition_proximity
    have E6 := h_covariance _ _ _ (h_axioms_conj _ _ _ weighted_finsupp_sum_def) fun (x : is_norm_on_R2 dep × K.C) v =>
      lift_z_with_pair K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v x
    have T : twisted_all_steps_in_complement (transformed_process inverse_and_lift_in_subring (transformed_process defect_function R.F))
        (canonical_choice (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) (transformed_process defect_function R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      h_theta_transform_2 _ _ _ _ _ (h_theta_transform_2 _ _ _ _ _ E2 weight_decomposition_proximity) E6
    have h_loc_transformed_2 : ∀ x, Loc (transformed_process inverse_and_lift_in_subring (transformed_process defect_function R.F) x) := fun x => ((morphism_evaluation_at_points _).loc_rename defect_function).loc_rename inverse_and_lift_in_subring
    have h_loc_all : ∀ x, Loc (canonical_choice (lift_z_with_pair K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l))
        (transformed_process defect_function R.F) x) := fun x =>
      loc_of_composed_function (transformed_process defect_function R.F) h_loc_transformed fun v =>
        lift_z_with_pair K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * threshold_count K τ l)) v x
    have E7 := h_extra_91 _ _ _ defect_function⁻¹ h_loc_transformed_2 h_loc_all T
    have hInv : transformed_process defect_function⁻¹ (transformed_process defect_function R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : transformed_process (defect_function⁻¹ * inverse_and_lift_in_subring * defect_function) R.F = transformed_process defect_function⁻¹ (transformed_process inverse_and_lift_in_subring (transformed_process defect_function R.F)) := by
      rw [hComp, hComp]
    rw [commutation_of_map_and_transform, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
