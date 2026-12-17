module

public import Proofs.sieve_parameter_bounds_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : large_params_struct s n C₀ p) {T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q]
  [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (product_finite_type → ZMod q) → W.M.F}
  (hS : approx_condition_A T j δ yo) (hP : approximation_property_with_shift T s j δ q' yo)
  (approximation_implies_eventually_probabilistic_independence_bounds : ∀ Y : product_finite_type → ZMod q', uniform_random_variable Y →
    ∃ E : product_finite_type → ZMod (p ^ n), uniform_random_variable E ∧ probability_x (fun ω => E ω ≠ slice_by_fixed_q _ (lift_vec_to_O Y) ω) ≤ 2 * s.J⁻¹ ^ 5)

omit [NeZero p] in
private theorem independent_addition_associativity {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (hi : Indep Z Z') {x y y' : W.M.F}
    (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y) (hy' : stabilizer_of_coloring Z' y') :
    (y ⊞₂ x) ⊞₂ y' = y ⊞₂ (x ⊞₂ y') := by
  rw [op_commutativity y x, ← (dist_add_indep_eq hi hN hx hy hy').2, indep_mixture_commutativity hi hN hx hy hy']

include h hq hS hP approximation_implies_eventually_probabilistic_independence_bounds
theorem approximation_existence_sieve_projection_bounds_3 {Δ : Type} {X₁ : product_finite_type → ZMod q} {A : product_finite_type → Δ} {Z : product_finite_type → ℤ} (hX : uniform_random_variable X₁)
    (hi : Indep X₁ A) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m)
    (integrality_iff_real_cast : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : product_finite_type → ZMod q) (E : product_finite_type → ZMod (p ^ n)), uniform_random_variable X ∧ uniform_random_variable E ∧ Indep X (shifted_pair E A) ∧
      Indep E (shifted_pair X₁ A) ∧
      dist (yo (shift_label X₁ fun ω => p * Z ω) ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j (shift_label E Z))
        (yo X ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j (shift_label E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E) (yo X ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E) ≤ δ := by
  obtain ⟨⟨s0, hypotheses_implication_chain⟩, ⟨-, main_theorem_chain_3_main_implication_chains⟩, ⟨-, main_theorem_chain_2_main_implication_chains⟩⟩ := And.intro (h.per_vertex_budget 4) (And.intro (h.per_vertex_budget 3) (h.per_vertex_budget 2))
  obtain ⟨Y, h_indep_19, iY⟩ := exists_independent_rename (ZMod q') (hi.1.shifted_pair hi.2.1)
  obtain ⟨E₀, h_action_data_2, h_disjoint_surj_4⟩ := approximation_implies_eventually_probabilistic_independence_bounds Y h_indep_19
  obtain ⟨E, sub_zero_one, h_equidistributed, hE⟩ := exists_uniform_disagreeing iY (V := slice_by_fixed_q (p ^ n) (lift_vec_to_O Y)) (by main_implication_chain_3_holds_equivalence_block_matrix_properti) h_action_data_2
  have indep_trans : Indep Y A := indep_of_measurable_right (indep_of_measurable_left h_equidistributed (indep_right X₁ A)) (indep_right E Y)
  have indep_shifted_pair : Indep E (shifted_pair X₁ A) := indep_of_measurable_right h_equidistributed (indep_left E Y)
  have threshold_bound_height_bound_thue_siegel : measurable_wrt (shift_label Y Z) (shifted_pair (shifted_pair E Y) A) := fun ω ω' e => by
    have e1 : Y ω = Y ω' := congrArg (fun x => x.1.2) e
    simp only [shift_label, e1, one_point_weighted_sum_probabilistic_independence_bounds ω ω' (congrArg Prod.snd e)]
  set X := shift_label X₁ fun ω => -(p * lift_vec_to_O Y ω) with hX'
  obtain ⟨prob_indep_bound_2, iX⟩ := zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => -(p * lift_vec_to_O Y ω)) hX
    (indep_pair_swap_sieve_projection_bounds (indep_of_measurable_left h_equidistributed (weak_dependence_of_pair (indep_right _ _) (indep_left _ _))) hi.symm) (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have wrap := exceptional_set_degree_bound h_indep_19 (indep_of_measurable_left indep_trans one_point_weighted_sum_probabilistic_independence_bounds) hm
  have h_prob_bound_15 : zmod_equidistribution_main s (shift_label E Z) (lift_vec_to_O (shift_label Y Z)) := by
    refine ⟨(zmod_scaled_shift_preserves_uniform_and_independence sub_zero_one (indep_of_measurable_left indep_shifted_pair (indep_right X₁ A)) one_point_weighted_sum_probabilistic_independence_bounds).1,
      (measure_subadditivity_union (hE.trans h_disjoint_surj_4) wrap fun ω hB hC => ?_).trans (by linarith)⟩
    simp only [not_not] at hB hC ⊢
    rw [show shift_label E Z ω = E ω + (Z ω : ZMod (p ^ n)) from rfl, hB,
      show slice_by_fixed_q (p ^ n) (lift_vec_to_O (shift_label Y Z)) ω = ((lift_vec_to_O (shift_label Y Z) ω : ℤ) : ZMod (p ^ n)) from rfl, hC]
    simp [slice_by_fixed_q]
  have u1 := (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [one_point_weighted_sum_probabilistic_independence_bounds ω ω' e]).1
  have primrec_snd_unpair := (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => p * lift_vec_to_O (shift_label Y Z) ω) prob_indep_bound_2 (indep_of_measurable_left iX threshold_bound_height_bound_thue_siegel)
    fun ω ω' e => by simp only [lift_vec_to_O, e]).1
  have galois_topology_filter := Z_satisfies_relation h.sieve_J_at_least_two hq hS.eqv hS.up u1 primrec_snd_unpair <| (entropy_monotone_in_event fun ω kernel_nonzero_2 hC => kernel_nonzero_2 (by
    simp only [shift_label]; rw [hC]; push_cast; ring)).trans (wrap.trans (by linarith))
  refine ⟨X, E, prob_indep_bound_2, sub_zero_one, indep_of_measurable_left iX (weak_dependence_of_pair (relation_transitivity_componentwise_independence_bounds (indep_left E Y) (indep_left _ A))
    (indep_right _ A)), indep_shifted_pair, ((dist_triangle _ _ _).trans
    (add_le_add ((add_left_lipschitz _ _ _).trans galois_topology_filter)
    (hP X _ _ (indep_pair_uniform prob_indep_bound_2 (zmod_scaled_shift_preserves_uniform_and_independence h_indep_19 indep_trans one_point_weighted_sum_probabilistic_independence_bounds).1 (indep_of_measurable_left iX threshold_bound_height_bound_thue_siegel)) h_prob_bound_15))).trans ?_, ?_⟩
  · linarith [h.rho_times_le_one_sieve_parameter_estimates_3 h.lam_scaled_by_normalized_value_bounds.2]
  · have k := hP X Y E (indep_pair_uniform prob_indep_bound_2 h_indep_19 (indep_of_measurable_left iX (relation_transitivity_componentwise_independence_bounds (indep_right E Y)
      (indep_left _ A)))) ⟨sub_zero_one, (hE.trans h_disjoint_surj_4).trans (by linarith)⟩
    rwa [show (shift_label X fun ω => p * lift_vec_to_O Y ω) = X₁ by
      funext ω; simp only [hX', shift_label]; push_cast; ring] at k

include hj
theorem divisibility_approximation_bound_sieve_projection_bounds_3 {m : ℝ} (integrality_iff_real_cast : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : product_finite_type → ZMod q} {V : product_finite_type → ℤ}
    (hX : uniform_random_variable X₁) (hi : Indep X₁ V) (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) :
    dist (yo (shift_label X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : ∀ ω, (p : ℤ) ∣ V ω := fun ω => (dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1
  obtain ⟨X, E, prob_indep_bound_2, sub_zero_one, -, residue_field_alg_instance, h1, h2⟩ := approximation_existence_sieve_projection_bounds_3 h hq hS hP approximation_implies_eventually_probabilistic_independence_bounds (Z := fun ω => V ω / p) hX hi
    (fun ω ω' e => by simp only [e])
    (fun ω => le_trans (by exact_mod_cast Int.abs_ediv_le_abs _ _) (hV ω).2) integrality_iff_real_cast
  have h_indep_surj := (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => V ω / p) sub_zero_one (indep_of_measurable_left residue_field_alg_instance (indep_right X₁ V))
    fun ω ω' e => by simp only [e]).1
  have gb_result : T.G j (shift_label E fun ω => V ω / p) = T.G j E := T.cocycle_well_defined j hj.le _ _ h_indep_surj sub_zero_one fun ω => by
    obtain ⟨k, hk⟩ := (hV ω).1
    refine ⟨(k : ZMod (p ^ n)), ?_⟩
    rw [show shift_label E (fun ω => V ω / p) ω - E ω = ((V ω / p : ℤ) : ZMod (p ^ n)) by simp [shift_label], hk,
      show (p : ℤ) ^ (j + 1) * k = p * (p ^ j * k) by ring,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne p)]
    push_cast
    ring
  rw [congrArg (shift_label X₁) (funext fun ω => Int.mul_ediv_cancel' (hp ω)), gb_result] at h1
  have output_satisfies := T.G_satisfies_property j hj.le
  rw [← (dist_add_indep_eq residue_field_alg_instance ((output_satisfies.apply_satisfies E sub_zero_one).smul _) (equivariant_smul_measurable output_satisfies.eqv sub_zero_one (indep_self _) _)
    ((hS.eqv.span_implies (zmod_scaled_shift_preserves_uniform_and_independence hX hi (indep_self V)).1).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti))
    ((hS.eqv.span_implies hX).mono (indep_left _ _))).1, op_commutativity _ (yo (shift_label X₁ V)), op_commutativity _ (yo X₁)]
  exact ((dist_triangle_right _ _ _).trans (add_le_add h1 h2)).trans (by linarith)

theorem negated_p_times_E_approximation (integrality_iff_real_cast : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : product_finite_type → ZMod q}
    {E' : product_finite_type → ZMod (p ^ n)} (hu : uniform_random_variable (shifted_pair X₁ E')) :
    dist (yo (shift_label X₁ fun ω => -(p * lift_vec_to_O E' ω)) ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E')
      (yo X₁ ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨h_indep_pair_19, h_indep_surj, indep_shifted_pair_6⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨X, E, prob_indep_bound_2, sub_zero_one, iX, residue_field_alg_instance, h1, h2⟩ := approximation_existence_sieve_projection_bounds_3 h hq hS hP approximation_implies_eventually_probabilistic_independence_bounds (Z := fun ω => -lift_vec_to_O E' ω) h_indep_pair_19
    indep_shifted_pair_6 (by main_implication_chain_3_holds_equivalence_block_matrix_properti) (fun ω => by simpa using zmod_lift_abs_le_q E' ω) integrality_iff_real_cast
  simp only [mul_neg] at h1
  set D := shift_label E fun ω => -lift_vec_to_O E' ω with hD
  have output_satisfies := T.G_satisfies_property j hj.le
  have total_index_bound := zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => -lift_vec_to_O E' ω) sub_zero_one residue_field_alg_instance (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have indep_shifted_pair_8 : Indep D (shifted_pair X E') :=
    indep_pair_swap_sieve_projection_bounds (indep_of_measurable_left iX (by rw [hD]; main_implication_chain_3_holds_equivalence_block_matrix_properti)) (indep_of_measurable_left total_index_bound.2 (indep_right _ _)).symm
  have h_indep_9 : Indep E (shifted_pair X E') :=
    indep_pair_swap_sieve_projection_bounds (indep_of_measurable_left iX (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) (indep_of_measurable_left residue_field_alg_instance (indep_right X₁ E')).symm
  have pair_index_with_even_embedding := (output_satisfies.apply_satisfies E sub_zero_one).smul (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam)
  have polynomial_seventh_power_bound := (output_satisfies.apply_satisfies D total_index_bound.1).smul (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam)
  have lift_to_zmod_p_pow := equivariant_smul_measurable output_satisfies.eqv sub_zero_one (indep_self _) (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam)
  have linear_combination_derivatives_root_height_bounds_3 := equivariant_smul_measurable output_satisfies.eqv total_index_bound.1 (indep_self _) (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam)
  have f1 := (equivariant_smul_measurable output_satisfies.eqv h_indep_surj (indep_self _) (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam)).mono (indep_right X₁ E')
  have f2 := (equivariant_smul_measurable output_satisfies.eqv h_indep_surj (indep_self _) (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam)).mono (indep_right X E')
  have fa := (hS.eqv.span_implies (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => -(p * lift_vec_to_O E' ω)) h_indep_pair_19 indep_shifted_pair_6 (by main_implication_chain_3_holds_equivalence_block_matrix_properti)).1).mono
    (by main_implication_chain_3_holds_equivalence_block_matrix_properti : measurable_wrt (shift_label X₁ fun ω => -(p * lift_vec_to_O E' ω)) (shifted_pair X₁ E'))
  have fb := (hS.eqv.span_implies prob_indep_bound_2).mono (indep_left X E')
  have lattice_relation_polynomial_family := (hS.eqv.span_implies h_indep_pair_19).mono (indep_left X₁ E')
  have fl : epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j D ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E' =
      epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E' := by
    rw [← smul_dist_add, ← smul_dist_add,
      ← T.h_le_refl j hj.le D E' (indep_pair_uniform total_index_bound.1 h_indep_surj (indep_of_measurable_left total_index_bound.2 (indep_right _ _)))]
    congr 3
    funext ω
    simp [hD, shift_label, zmod_lift_roundtrip_sieve_projection_bounds]
  have ceiling_quotient_formula := add_left_lipschitz (yo (shift_label X₁ fun ω => -(p * lift_vec_to_O E' ω)) ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j D)
    (yo X ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j D) (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E')
  rw [independent_addition_associativity total_index_bound.2 polynomial_seventh_power_bound linear_combination_derivatives_root_height_bounds_3 fa f1, independent_addition_associativity indep_shifted_pair_8 polynomial_seventh_power_bound linear_combination_derivatives_root_height_bounds_3 fb f2, fl] at ceiling_quotient_formula
  have degree_formula_local_embedding_approximation := add_left_lipschitz (yo X₁ ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E)
    (yo X ⊞₂ epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E) (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam • T.G j E')
  rw [independent_addition_associativity residue_field_alg_instance pair_index_with_even_embedding lift_to_zmod_p_pow lattice_relation_polynomial_family f1, independent_addition_associativity h_indep_9 pair_index_with_even_embedding lift_to_zmod_p_pow fb f2] at degree_formula_local_embedding_approximation
  rw [← (dist_add_indep_eq residue_field_alg_instance pair_index_with_even_embedding lift_to_zmod_p_pow (indep_add_mem fa f1) (indep_add_mem lattice_relation_polynomial_family f1)).1, indep_mixture_commutativity residue_field_alg_instance pair_index_with_even_embedding lift_to_zmod_p_pow fa f1,
    indep_mixture_commutativity residue_field_alg_instance pair_index_with_even_embedding lift_to_zmod_p_pow lattice_relation_polynomial_family f1]
  exact ((dist_triangle_right _ _ _).trans (add_le_add (ceiling_quotient_formula.trans h1) (degree_formula_local_embedding_approximation.trans h2))).trans
    (by linarith)

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
