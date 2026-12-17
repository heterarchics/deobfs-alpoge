module

public import Proofs.sieve_parameter_bounds_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : automorphic_data_axioms s n C₀ p) {T : flat_sequence W n s.lam s.inv_sq} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q]
  [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (saturation_set → ZMod q) → W.M.F}
  (hS : approx_condition_A T j δ yo) (hP : equivariant_projection T s j δ q' yo)
  (nilpotent_vector_in_span : ∀ Y : saturation_set → ZMod q', proper_analytic_action_data Y →
    ∃ E : saturation_set → ZMod (p ^ n), proper_analytic_action_data E ∧ probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 Y) ω) ≤ 2 * s.J⁻¹ ^ 5)

omit [NeZero p] in
private theorem independent_addition_associativity {Γ Δ : Type} {Z : saturation_set → Γ} {Z' : saturation_set → Δ} (hi : Indep Z Z') {x y y' : W.M.F}
    (hN : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z' y) (hy' : stabilizer_of_coloring Z' y') :
    (y ⊞₂ x) ⊞₂ y' = y ⊞₂ (x ⊞₂ y') := by
  rw [op_commutativity y x, ← (dist_add_indep_eq hi hN hx hy hy').2, independent_free_convolution_associativity hi hN hx hy hy']

include h hq hS hP nilpotent_vector_in_span
theorem approximation_existence_sieve_projection_bounds_3 {Δ : Type} {X₁ : saturation_set → ZMod q} {A : saturation_set → Δ} {Z : saturation_set → ℤ} (hX : proper_analytic_action_data X₁)
    (hi : Indep X₁ A) (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m)
    (integrality_iff_real_cast : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : saturation_set → ZMod q) (E : saturation_set → ZMod (p ^ n)), proper_analytic_action_data X ∧ proper_analytic_action_data E ∧ Indep X (pair_height_add E A) ∧
      Indep E (pair_height_add X₁ A) ∧
      dist (yo (coprimality_of_Z_up X₁ fun ω => p * Z ω) ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j (coprimality_of_Z_up E Z))
        (yo X ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j (coprimality_of_Z_up E Z)) ≤ 3 * δ + 1 ∧
      dist (yo X₁ ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j E) (yo X ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j E) ≤ δ := by
  obtain ⟨⟨s0, iterated_ack_right_bound⟩, ⟨-, existence_bound_nat_param⟩, ⟨-, cancellation_mod_three⟩⟩ := And.intro (h.weight_nnratio 4) (And.intro (h.weight_nnratio 3) (h.weight_nnratio 2))
  obtain ⟨Y, h_indep_8, iY⟩ := integer_module_rank_bound (ZMod q') (hi.1.pair_height_add hi.2.1)
  obtain ⟨E₀, h_action_data, h_disjoint_surj_3⟩ := nilpotent_vector_in_span Y h_indep_8
  obtain ⟨E, sub_zero_one, h_equidistributed, hE⟩ := exists_uniform_disagreeing iY (V := real_span_lie (p ^ n) (inv_apply_2 Y)) (by main_implication_chain_3_holds_equivalence_block_matrix_properties) h_action_data
  have indep_trans : Indep Y A := indep_of_measurable_right (indep_of_measurable_left h_equidistributed (Z_satisfies_property_with_shift X₁ A)) (Z_satisfies_property_with_shift E Y)
  have indep_shifted_pair : Indep E (pair_height_add X₁ A) := indep_of_measurable_right h_equidistributed (array_satisfies_property_with_shift E Y)
  have threshold_bound_height_bound_thue_siegel : measurable_wrt (coprimality_of_Z_up Y Z) (pair_height_add (pair_height_add E Y) A) := fun ω ω' e => by
    have e1 : Y ω = Y ω' := congrArg (fun x => x.1.2) e
    simp only [coprimality_of_Z_up, e1, one_point_weighted_sum_probabilistic_independence_bounds ω ω' (congrArg Prod.snd e)]
  set X := coprimality_of_Z_up X₁ fun ω => -(p * inv_apply_2 Y ω) with hX'
  obtain ⟨prob_indep_bound, iX⟩ := zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => -(p * inv_apply_2 Y ω)) hX
    (indep_pair_swap_sieve_projection_bounds (indep_of_measurable_left h_equidistributed (indep_pair_transitivity (Z_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _))) hi.symm) (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have wrap := exceptional_set_degree_bound h_indep_8 (indep_of_measurable_left indep_trans one_point_weighted_sum_probabilistic_independence_bounds) hm
  have h_prob_bound_11 : zmod_equidistribution_main s (coprimality_of_Z_up E Z) (inv_apply_2 (coprimality_of_Z_up Y Z)) := by
    refine ⟨(zmod_scaled_shift_preserves_uniform_and_independence sub_zero_one (indep_of_measurable_left indep_shifted_pair (Z_satisfies_property_with_shift X₁ A)) one_point_weighted_sum_probabilistic_independence_bounds).1,
      (measure_subadditivity_union (hE.trans h_disjoint_surj_3) wrap fun ω hB hC => ?_).trans (by linarith)⟩
    simp only [not_not] at hB hC ⊢
    rw [show coprimality_of_Z_up E Z ω = E ω + (Z ω : ZMod (p ^ n)) from rfl, hB,
      show real_span_lie (p ^ n) (inv_apply_2 (coprimality_of_Z_up Y Z)) ω = ((inv_apply_2 (coprimality_of_Z_up Y Z) ω : ℤ) : ZMod (p ^ n)) from rfl, hC]
    simp [real_span_lie]
  have u1 := (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [one_point_weighted_sum_probabilistic_independence_bounds ω ω' e]).1
  have double_submodule_via_product := (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => p * inv_apply_2 (coprimality_of_Z_up Y Z) ω) prob_indep_bound (indep_of_measurable_left iX threshold_bound_height_bound_thue_siegel)
    fun ω ω' e => by simp only [inv_apply_2, e]).1
  have fiber_norm_scaling := Z_satisfies_relation h.J_at_least_two hq hS.eqv hS.up u1 double_submodule_via_product <| (density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero hC => kernel_nonzero (by
    simp only [coprimality_of_Z_up]; rw [hC]; push_cast; ring)).trans (wrap.trans (by linarith))
  refine ⟨X, E, prob_indep_bound, sub_zero_one, indep_of_measurable_left iX (indep_pair_transitivity (measurable_transitivity (array_satisfies_property_with_shift E Y) (array_satisfies_property_with_shift _ A))
    (Z_satisfies_property_with_shift _ A)), indep_shifted_pair, ((dist_triangle _ _ _).trans
    (add_le_add ((add_left_lipschitz _ _ _).trans fiber_norm_scaling)
    (hP X _ _ (lin_indep_pair_nonzero prob_indep_bound (zmod_scaled_shift_preserves_uniform_and_independence h_indep_8 indep_trans one_point_weighted_sum_probabilistic_independence_bounds).1 (indep_of_measurable_left iX threshold_bound_height_bound_thue_siegel)) h_prob_bound_11))).trans ?_, ?_⟩
  · linarith [h.rho_times_defect_at_most_one h.ceiling_of_times_lam.2]
  · have k := hP X Y E (lin_indep_pair_nonzero prob_indep_bound h_indep_8 (indep_of_measurable_left iX (measurable_transitivity (Z_satisfies_property_with_shift E Y)
      (array_satisfies_property_with_shift _ A)))) ⟨sub_zero_one, (hE.trans h_disjoint_surj_3).trans (by linarith)⟩
    rwa [show (coprimality_of_Z_up X fun ω => p * inv_apply_2 Y ω) = X₁ by
      funext ω; simp only [hX', coprimality_of_Z_up]; push_cast; ring] at k

include hj
theorem divisibility_approximation_bound_sieve_projection_bounds_3 {m : ℝ} (integrality_iff_real_cast : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : saturation_set → ZMod q} {V : saturation_set → ℤ}
    (hX : proper_analytic_action_data X₁) (hi : Indep X₁ V) (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) :
    dist (yo (coprimality_of_Z_up X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : ∀ ω, (p : ℤ) ∣ V ω := fun ω => (dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1
  obtain ⟨X, E, prob_indep_bound, sub_zero_one, -, residue_field_alg_instance, h1, h2⟩ := approximation_existence_sieve_projection_bounds_3 h hq hS hP nilpotent_vector_in_span (Z := fun ω => V ω / p) hX hi
    (fun ω ω' e => by simp only [e])
    (fun ω => le_trans (by exact_mod_cast Int.abs_ediv_le_abs _ _) (hV ω).2) integrality_iff_real_cast
  have h_indep_surj := (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => V ω / p) sub_zero_one (indep_of_measurable_left residue_field_alg_instance (Z_satisfies_property_with_shift X₁ V))
    fun ω ω' e => by simp only [e]).1
  have gb_result : T.G j (coprimality_of_Z_up E fun ω => V ω / p) = T.G j E := T.cocycle_well_defined j hj.le _ _ h_indep_surj sub_zero_one fun ω => by
    obtain ⟨k, hk⟩ := (hV ω).1
    refine ⟨(k : ZMod (p ^ n)), ?_⟩
    rw [show coprimality_of_Z_up E (fun ω => V ω / p) ω - E ω = ((V ω / p : ℤ) : ZMod (p ^ n)) by simp [coprimality_of_Z_up], hk,
      show (p : ℤ) ^ (j + 1) * k = p * (p ^ j * k) by ring,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne p)]
    push_cast
    ring
  rw [congrArg (coprimality_of_Z_up X₁) (funext fun ω => Int.mul_ediv_cancel' (hp ω)), gb_result] at h1
  have Z_is_equivalence := T.G_satisfies_property j hj.le
  rw [← (dist_add_indep_eq residue_field_alg_instance ((Z_is_equivalence.valid_implies_well_formed E sub_zero_one).smul _) (equivariant_smul_measurable Z_is_equivalence.eqv sub_zero_one (Z_independent_of_itself _) _)
    ((hS.eqv.span_implies (zmod_scaled_shift_preserves_uniform_and_independence hX hi (Z_independent_of_itself V)).1).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properties))
    ((hS.eqv.span_implies hX).mono (array_satisfies_property_with_shift _ _))).1, op_commutativity _ (yo (coprimality_of_Z_up X₁ V)), op_commutativity _ (yo X₁)]
  exact ((dist_triangle_right _ _ _).trans (add_le_add h1 h2)).trans (by linarith)

theorem negation_shift_approximation (integrality_iff_real_cast : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : saturation_set → ZMod q}
    {E' : saturation_set → ZMod (p ^ n)} (hu : proper_analytic_action_data (pair_height_add X₁ E')) :
    dist (yo (coprimality_of_Z_up X₁ fun ω => -(p * inv_apply_2 E' ω)) ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j E')
      (yo X₁ ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j E') ≤ 4 * δ + 1 := by
  obtain ⟨h_indep_pair_13, h_indep_surj, indep_shifted_pair_5⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨X, E, prob_indep_bound, sub_zero_one, iX, residue_field_alg_instance, h1, h2⟩ := approximation_existence_sieve_projection_bounds_3 h hq hS hP nilpotent_vector_in_span (Z := fun ω => -inv_apply_2 E' ω) h_indep_pair_13
    indep_shifted_pair_5 (by main_implication_chain_3_holds_equivalence_block_matrix_properties) (fun ω => by simpa using zmod_lift_abs_le_q E' ω) integrality_iff_real_cast
  simp only [mul_neg] at h1
  set D := coprimality_of_Z_up E fun ω => -inv_apply_2 E' ω with hD
  have Z_is_equivalence := T.G_satisfies_property j hj.le
  have total_index_bound := zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => -inv_apply_2 E' ω) sub_zero_one residue_field_alg_instance (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have indep_shifted_pair_7 : Indep D (pair_height_add X E') :=
    indep_pair_swap_sieve_projection_bounds (indep_of_measurable_left iX (by rw [hD]; main_implication_chain_3_holds_equivalence_block_matrix_properties)) (indep_of_measurable_left total_index_bound.2 (Z_satisfies_property_with_shift _ _)).symm
  have h_indep_2 : Indep E (pair_height_add X E') :=
    indep_pair_swap_sieve_projection_bounds (indep_of_measurable_left iX (by main_implication_chain_3_holds_equivalence_block_matrix_properties)) (indep_of_measurable_left residue_field_alg_instance (Z_satisfies_property_with_shift X₁ E')).symm
  have pair_index_with_even_embedding := (Z_is_equivalence.valid_implies_well_formed E sub_zero_one).smul (epsilon_bound_v2 s.inv_sq s.lam)
  have bound_on_exponential_expression := (Z_is_equivalence.valid_implies_well_formed D total_index_bound.1).smul (epsilon_bound_v2 s.inv_sq s.lam)
  have lift_to_zmod_p_pow := equivariant_smul_measurable Z_is_equivalence.eqv sub_zero_one (Z_independent_of_itself _) (epsilon_bound_v2 s.inv_sq s.lam)
  have weighted_derivative_combination := equivariant_smul_measurable Z_is_equivalence.eqv total_index_bound.1 (Z_independent_of_itself _) (epsilon_bound_v2 s.inv_sq s.lam)
  have f1 := (equivariant_smul_measurable Z_is_equivalence.eqv h_indep_surj (Z_independent_of_itself _) (epsilon_bound_v2 s.inv_sq s.lam)).mono (Z_satisfies_property_with_shift X₁ E')
  have f2 := (equivariant_smul_measurable Z_is_equivalence.eqv h_indep_surj (Z_independent_of_itself _) (epsilon_bound_v2 s.inv_sq s.lam)).mono (Z_satisfies_property_with_shift X E')
  have fa := (hS.eqv.span_implies (zmod_scaled_shift_preserves_uniform_and_independence (V := fun ω => -(p * inv_apply_2 E' ω)) h_indep_pair_13 indep_shifted_pair_5 (by main_implication_chain_3_holds_equivalence_block_matrix_properties)).1).mono
    (by main_implication_chain_3_holds_equivalence_block_matrix_properties : measurable_wrt (coprimality_of_Z_up X₁ fun ω => -(p * inv_apply_2 E' ω)) (pair_height_add X₁ E'))
  have fb := (hS.eqv.span_implies prob_indep_bound).mono (array_satisfies_property_with_shift X E')
  have A_factorial_bound := (hS.eqv.span_implies h_indep_pair_13).mono (array_satisfies_property_with_shift X₁ E')
  have fl : epsilon_bound_v2 s.inv_sq s.lam • T.G j D ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j E' =
      epsilon_bound_v2 s.inv_sq s.lam • T.G j E ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j E' := by
    rw [← box_equivariant, ← box_equivariant,
      ← T.h_le_refl j hj.le D E' (lin_indep_pair_nonzero total_index_bound.1 h_indep_surj (indep_of_measurable_left total_index_bound.2 (Z_satisfies_property_with_shift _ _)))]
    congr 3
    funext ω
    simp [hD, coprimality_of_Z_up, zmod_lift_roundtrip_sieve_projection_bounds]
  have matrix_right_inverse := add_left_lipschitz (yo (coprimality_of_Z_up X₁ fun ω => -(p * inv_apply_2 E' ω)) ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j D)
    (yo X ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j D) (epsilon_bound_v2 s.inv_sq s.lam • T.G j E')
  rw [independent_addition_associativity total_index_bound.2 bound_on_exponential_expression weighted_derivative_combination fa f1, independent_addition_associativity indep_shifted_pair_7 bound_on_exponential_expression weighted_derivative_combination fb f2, fl] at matrix_right_inverse
  have matrix_left_inverse := add_left_lipschitz (yo X₁ ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j E)
    (yo X ⊞₂ epsilon_bound_v2 s.inv_sq s.lam • T.G j E) (epsilon_bound_v2 s.inv_sq s.lam • T.G j E')
  rw [independent_addition_associativity residue_field_alg_instance pair_index_with_even_embedding lift_to_zmod_p_pow A_factorial_bound f1, independent_addition_associativity h_indep_2 pair_index_with_even_embedding lift_to_zmod_p_pow fb f2] at matrix_left_inverse
  rw [← (dist_add_indep_eq residue_field_alg_instance pair_index_with_even_embedding lift_to_zmod_p_pow (predicate_closed_under_addition_sieve_projection_bounds fa f1) (predicate_closed_under_addition_sieve_projection_bounds A_factorial_bound f1)).1, independent_free_convolution_associativity residue_field_alg_instance pair_index_with_even_embedding lift_to_zmod_p_pow fa f1,
    independent_free_convolution_associativity residue_field_alg_instance pair_index_with_even_embedding lift_to_zmod_p_pow A_factorial_bound f1]
  exact ((dist_triangle_right _ _ _).trans (add_le_add (matrix_right_inverse.trans h1) (matrix_left_inverse.trans h2))).trans
    (by linarith)

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
