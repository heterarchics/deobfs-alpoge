import Proofs.symplectic_monotone_existence
import Proofs.growth_bound_predicates_2
import Proofs.rational_bound_monotone
import Proofs.descent_approx_framework
import Proofs.bounded_complexity_conjecture_2
import Proofs.diophantine_approx_transfer_2
import Proofs.diophantine_approximation_main
import Proofs.block_symplectic_existence
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
open Matrix matroid_structure_entropy_decomposition_determinant_4 filtered_ring_approximation
open W (integrality_conditions_main over_morphism_component_properties height_growth_structure symplectic_structure denominators_bounded_by irreducibility_and_nonzero theta_functoriality)
open matrix_determinant_diophantine_approximation (data_structure_height_bounds_and_theta_series_approximation admissible_automorphism morphism_data_spectral_diophantine_framework map_int_to_rat monic_polynomial_separation bounded_isometry_decomposition_matrix_determinant_diophantine_approximation)
variable {m X Y B : ℕ} {D D₀ : data_bundle_almost_complex_lattice_automorphic} {ρ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ} {z : sq_matrix m ℝ} {t : Fin 2 → sq_matrix D.n ℚ} {e : Fin 2 → sq_matrix m ℚ}
  {y : vec_2 D.n ℝ} {q : ℚ} {α : sq_matrix D.n ℚ} {γ : gl_int D.n} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}
theorem exists_fast_growing_monotone_function (C : ℕ) : ∃ (u : ℕ → ℕ), fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds C) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 3) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => C ≤ c ∧ Monotone u ∧ (∀ Y, C ≤ u Y ∧ Y + Y ≤ u Y ∧ Y * (Y * Y) * Y ≤ u Y ∧
    u (u (u (u Y))) ≤ (Y + 2) ^ c) ∧ ∀ {A Y c'}, A ≤ Y + Y → c' ≤ C → (A + 2) ^ c' ≤ u Y := by
  have p : ∀ {Y Y' a : ℕ}, Y' ≤ (Y + 2) ^ a → (Y' + Y' + 2) ^ (C + 4) ≤ (Y + 2) ^ ((a + 2) * (C + 4)) := fun {Y Y' a} h => by
    have : 0 < (Y + 2) ^ a := by positivity
    rw [pow_mul, pow_add (Y + 2) a]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (Y * Y), Nat.zero_le ((Y + 2) ^ a * (Y * Y + 4 * Y))]) _
  refine ⟨fun Y => (Y + Y + 2) ^ (C + 4), ((((1 + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4) + 2) * (C + 4), ?_, fun a b h => Nat.pow_le_pow_left (by omega) _, fun Y => ⟨le_trans (by omega) (transfer_data_structure_weight_decomposition_proximity.power_ge_self _ _),
    le_trans (by omega) (Nat.le_self_pow (by omega) _), le_trans ?_ (Nat.pow_le_pow_right (i := 4) (by omega) (by omega)),
    p (p (p (p (a := 1) (by rw [pow_one]; omega))))⟩, fun h k => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_left (show Y ≤ _ by omega) 4)
theorem eigenvalue_rationality_multihypothesis_instance (property_downward : joint_property_prop) (witt_trunc_lift : bounded_isometry_decomposition_matrix_determinant_diophantine_approximation) (proj_omega_action : antitone_cone_extension) (bool_flag_fin4 : main_conjecture_statement_descent_approximation_framework) (complement_mul_mu : refined_conjecture_statement) (positivity_implies_rank_bound_group_action : rank_bound_conjecture) (opaque_composition_claim : main_lie_classification_prop) (bounded_witness_exists : quaternionic_decomposition_conjecture) (involution_irreducible_submodule_result : def_descent_approximation_framework_2) (sum_x_coords : centralizer_adjoin_approximation.main_diophantine_approximation_statement_centralizer_adjoin_approximation) :
    hypothesis_f := by
  intro D₀ y₀ t₀ cr
  obtain ⟨m₀, ρ₀, h_iso_2, a₀, z₀, e₀, exists_decomposition, h_beta_3, sub⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.base_case_satisfies_condition cr
  choose H φ₀ c₀ y' s₀ h1 h2 h_beta_le_iterate H₁ φ₁ c₁ e₁ h4 h5 reduction_coordinate_height_dichotomy h7 beta_plus_one_le_iter using sub
  replace h_beta_3 := h_beta_3.le
  replace h_beta_le_iterate := fun i => (h_beta_le_iterate i).le
  replace beta_plus_one_le_iter := fun i j => (beta_plus_one_le_iter i j).le
  refine .intro ⟨H, φ₀, c₀, y', s₀, fun i => ⟨h1 i, h2 i, fun j => ⟨_, _, _, h4 i j⟩⟩⟩ (b := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.mono (j := 0) ⟨fun R s i =>
    ⟨h_beta_le_iterate i R s.2, fun j => ⟨R, le_rfl, _, _, _, h4 i j, (beta_plus_one_le_iter i j R s.2).1⟩⟩⟩ (Nat.zero_le _)) fun n => ?_
  have h_gamma_nonneg : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.vanishing_on_ideal D₀ y₀ t₀).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_representation_data ρ₀ h_iso_2 a₀ y₀ z₀ t₀ e₀) 0 := ⟨fun R s => h_beta_3 R s.1.2⟩
  have h_gamma_lt : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.vanishing_on_ideal D₀ y₀ t₀).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m₀) 0 := ⟨fun R s => (h_beta_3 R s.1.2).2.1⟩
  obtain ⟨c1, q, bool_flag_fin4⟩ := bool_flag_fin4 _ _ _ _ _ _ _ _ _ exists_decomposition (proj_omega_action _ _ _ _ _ _ _ _ _ exists_decomposition) n
  obtain ⟨η, eta_pos, positivity_implies_rank_bound_group_action⟩ := positivity_implies_rank_bound_group_action _ _ _ _ _ _ _ _ _ exists_decomposition
  obtain ⟨c2, _, -, involution_irreducible_submodule_result⟩ := involution_irreducible_submodule_result _ _ _ exists_decomposition.cut n
  choose abs_le_one_cases h_size_bound_6 complement_mul_mu using fun m => (complement_mul_mu n m).ex
  choose main_result_step_three congruent_implies_div bounded_witness_exists using fun m => (bounded_witness_exists m).ex
  choose linear_bound_coefficient h_linear_bound_3 witt_trunc_lift using fun m => (block_matrix_symplectic_existence witt_trunc_lift m).ex
  choose main_result_final h_eq_10 sum_x_coords using fun i j => (sum_x_coords _ _ _ _ _ _ _ _ _ i _ _ _ _ _ j _ _ _ _ exists_decomposition (h1 i) (h2 i) (h4 i j) (h5 i j) (reduction_coordinate_height_dichotomy i j) (h7 i j) n).ex
  replace h_eq_10 : ∀ i j, fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.vanishing_on_ideal D₀ y₀ t₀).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (main_result_final i j)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 72) := fun i j => ⟨fun R s => (h_eq_10 i j).le R
    ⟨h_beta_3 R s.1.2, (h_beta_le_iterate i R s.1.2).1, (h_beta_le_iterate i R s.1.2).2.2.1, (beta_plus_one_le_iter i j R s.1.2).1.1, (beta_plus_one_le_iter i j R s.1.2).1.2.1, (beta_plus_one_le_iter i j R s.1.2).2, s.2⟩⟩
  obtain ⟨C, hC⟩ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rational_polynomial_bounds.ceiling_bound_with_powers ((fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.vanishing_on_ideal D₀ y₀ t₀).tower_le_prod (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds n)) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 73) (fun x : Fin (m₀ * n + 1) × Fin 2 × Fin 2 =>
    c1 + c2 + abs_le_one_cases x.1 + main_result_step_three x.1 + linear_bound_coefficient x.1 + main_result_final x.2.1 x.2.2 + (2 * (x.1 * (1 + x.1) + x.1) + 6) + 8 * x.1) fun _ => inferInstance
  obtain ⟨u, c, centralizing_element, monomial_to_poly, u1, double_submodule_via_product⟩ := exists_fast_growing_monotone_function C
  refine ⟨c, q, η, eta_pos, fun D ι X t B s l quarter_min ex => ?_⟩
  clear h_beta_3 h_beta_le_iterate beta_plus_one_le_iter h_gamma_nonneg h_gamma_lt h_size_bound_6 congruent_implies_div h_linear_bound_3 h_eq_10
  obtain ⟨m, ρ, ψ, a, z, e, R, span_of_algebra_map_image⟩ := bool_flag_fin4 D ι X t s l quarter_min ex
  replace hC := fun i j => hC (⟨m, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero fun z => exists_decomposition.cut.exists_decomposition.1.1
    (funext fun i => (i.cast z).elim0))).trans (span_of_algebra_map_image.elim fun _ k => k.2.le.trans (Nat.mul_le_mul_left _ l)))⟩, i, j)
  have hc := hC 0 0
  simp only at hC hc
  obtain ⟨-, -, trace_sequence, involution_irreducible_submodule_result⟩ := involution_irreducible_submodule_result D ι X t s l quarter_min ex
  have one_le_y_x := (u1 (X + B)).2.1
  have y2 := (u1 (u (X + B))).2.1
  have h_zero_set_cover := (u1 (u (u (X + B)))).2.1
  have def_delta_weighted_term := (u1 (u (X + B))).1
  have fin : ∀ T {k}, k ≤ C → (u (u (u (X + B))) + 2) ^ k ≤ (X + B + T + 2) ^ c := fun T k h => (double_submodule_via_product (Nat.le_add_right _ _) h).trans
    ((monomial_to_poly (monomial_to_poly (monomial_to_poly (monomial_to_poly (Nat.le_add_right _ T))))).trans (u1 _).2.2.2)
  replace R := monotone_in_Y_symplectic_intertwining R (double_submodule_via_product (Y := X + B) (by omega) (by omega))
  replace span_of_algebra_map_image := monotone_relation_in_Y span_of_algebra_map_image (double_submodule_via_product (Y := X + B) (by omega) (by omega))
  replace quarter_min := monotone_pair_relation_in_Y quarter_min (show X ≤ u (X + B) by omega)
  have p := R.pair.1
  obtain ⟨-, -, h_left_component, h_left_solver⟩ := complement_mul_mu m D _ _ _ _ _ _ _ _ _ l R
  obtain ⟨w, w_of_EE_identity, opaque_composition_claim⟩ := (opaque_composition_claim n m).choose_spec D _ _ _ _ _ _ _ _ _ l R trace_sequence
  obtain ⟨g', gl_int_to_matrix_R, σ, Z, integer_matrix_one, bounded_witness_exists⟩ := bounded_witness_exists m ψ a _ w p.cm.1 p.cm.2.1 p.cm.2.2.1 p.cm.2.2.2.1 R.den.2.1 R.den.2.2.1 R.den.2.2.2.1
    R.den.2.2.2.2.1 w_of_EE_identity ⟨_, embed_to_r_vector R R.cut.2.1, (val_in_ring_of_int R R.cut.2.1).trans (mul_neg _ _)⟩
  obtain ⟨g, hg⟩ := exists_even_dot_product (p.inv 0).2.2.2.1 p.cm.1 p.cm.2.1 (p.inv 0).2.2.2.2.1
  have rk : ∀ i, (e i).rank = 2 * g := Fin.forall_fin_two.2 ⟨by omega, by rw [← p.cross.1]; omega⟩
  have mul_vec_linear_map_function_class_preservation_and_block_diagonal_maps := rank_le_width (e 0)
  choose α hα using fun i => small_truncation_span property_downward s B (t i)
  have key : ∀ i l, morphism_data_spectral_diophantine_framework D B (t i) l → ∃ e' S S', structure_morphism_data ρ ψ a (over_morphism_component_properties (α i l)) (e i) e' ∧ denominators_bounded_by (u (u (X + B))) e' ∧ (∀ γ ∈ D.tag_of 3,
      map_int_to_rat γ * α i l * t i * (α i l)⁻¹ = α i l * t i * (α i l)⁻¹ * map_int_to_rat γ → structure_morphism_data ρ ψ a (over_morphism_component_properties (map_int_to_rat γ * α i l)) (e i) e') ∧
      OpSubgroupStructure ρ ψ a e' z e (integrality_conditions_main ι y₀) q i l ∧ is_eisenstein_conjugate (g := g + g') (g' := g') ψ e' S S' ∧ data_structure_height_bounds_and_theta_series_approximation (u (u (u (X + B)))) S ∧ data_structure_height_bounds_and_theta_series_approximation (u (u (u (X + B)))) S' :=
    fun i l h => by
    obtain ⟨e', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h_left_component B _ i (hα i l h).1
    have o := ((involution_irreducible_submodule_result i).2.2.2.2 B l h).1
    have V := tower_10_pow_100 R (hα i l h).1 (hα i l h).2.1 ⟨⟨isUnit_det_of_right_inverse (transfer_data_structure_weight_decomposition_proximity.is_fixed_by_l o).e, (transfer_data_structure_weight_decomposition_proximity.is_fixed_by_l o).h⟩, o.2.2.2⟩ bound_iterated
    replace k_leq_R_bound := degree_monotone_in_subset k_leq_R_bound (double_submodule_via_product (Y := u (X + B)) (by omega) (by omega))
    obtain ⟨S, S', F, d, d'⟩ := witt_trunc_lift m ψ e' g g' _ p.cm.1 p.cm.2.1 (degree_monotone_in_subset R.den.2.1 (by omega)) (degree_monotone_in_subset R.den.2.2.1 (by omega)) k_leq_R_bound V.id.1
      V.id.2.1 (V.id.2.2.2.trans (rk i))
    exact ⟨e', S, S', bound_iterated, k_leq_R_bound, card_le_two_pow_T, V, F, degree_monotone_in_subset d (double_submodule_via_product (by omega) (by omega)), degree_monotone_in_subset d' (double_submodule_via_product (by omega) (by omega))⟩
  choose! e' S S' matrix_right_inverse matrix_left_inverse unit_shift_lemma V F pair_four_eq_neg_2 K_difference_in_span using key
  refine ⟨g + g', by omega, α, fun i l k => coefficient_true_branch (S i l) (S' i l) (ρ k, 0), fun i l => low_range_reflection ρ z (S i l) (S' i l) (σ i), fun l T x h k => ?_,
    fun i l h => ⟨(hα i l h).1, (hα i l h).2.1, ?_, fun γ shifted_finsupp_construction T y f k => ?_, fun H' φ ι' s' B' j l' bound_iterated k_leq_R_bound card_le_two_pow_T block_matrix_assembly le_two_pow_T poly_struct_invariance => ?_⟩⟩
  · have hx : ∀ i, x ∈ symplectic_structure D (over_morphism_component_properties (l i)) := fun i => ⟨k.1.1.1, k.2.1 i⟩
    have r := positivity_implies_rank_bound_group_action D ι _ t m ρ ψ a z e q quarter_min ex R span_of_algebra_map_image B T (fun i => α i (l i)) l (fun i => e' i (l i)) x
      (fun i => ⟨(hα i _ (h i)).1, (hα i _ (h i)).2.1, matrix_right_inverse i _ (h i)⟩) k
    choose f f1 using fun i => ((V i _ (h i)).mv x (hx i)).1
    obtain ⟨φ, φ', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := bounded_witness_exists _ _ (fun i => e' i (l i)) _ (embed_to_r_vector R k.1.1.1) (commute_with_z_from_a_and_rho p (.refl _) (commute_representation_with_a p x).symm).symm
      (isometry_neg_iff.1 (negation_relation_preserved_z p x)) (fun i => let ⟨_, b, c, d, _⟩ := (V i _ (h i)).mv x (hx i); let ⟨b', c', d', _⟩ := (V i _ (h i)).id
        ⟨b', c', d', matrix_left_inverse i _ (h i), c.symm, b, d⟩) (by rw [(V _ _ (h 0)).id.2.2.2, (V _ _ (h 1)).id.2.2.2, rk, rk]) r (opaque_composition_claim f _ x f1 r)
    have exp_decay_factor : ∀ i, fromBlocks (e' i (l i)) 0 0 (1 : matrix_quadratic_form_bounds.matrix_over g' ℚ) * fromBlocks (e' i (l i)) 0 0 1 = fromBlocks (e' i (l i)) 0 0 1 :=
      fun i => by simp [fromBlocks_multiply, (V i _ (h i)).id.1]
    have b := double_submodule_via_product (A := u (X + B) + u (u (X + B))) (Y := u (u (X + B))) (c' := main_result_step_three m) (by omega) (by omega)
    refine ⟨_, trace_bound_transfer R (V _ _ (h 0)) (F _ _ (h 0)) (integer_matrix_one 0).1 (V _ _ (h 1)) (F _ _ (h 1)) (integer_matrix_one 1).1 (hx 0) (hx 1) (pair_four_eq_neg_2 _ _ (h 1)) (K_difference_in_span _ _ (h 0))
      (degree_monotone_in_subset a1 b) a2 (by rw [a3, ← mul_assoc, ← mul_assoc, exp_decay_factor]) (by rw [a3, mul_assoc, exp_decay_factor]) a_le_t_minus_invR_times_J_with_Q ?_
      (ackermann_bound_by_A.trans (by exact_mod_cast b)) (fin T (by omega))⟩
    rw [adjoint_pair_integral_symplectic_embedding, mul_assoc, mul_nonsing_inv_cancel_left _ _ (by
      rw [det_fromBlocks_zero₂₁, ← J_transpose, det_transpose]; exact p.cm.2.1.isUnit.mul (isUnit_det_J _ _))]
  · obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := (involution_irreducible_submodule_result i).2.2.2.2 B l h
    have := double_submodule_via_product (A := X + B) (Y := X + B) (c' := c2) (by omega) (by omega)
    have b := double_submodule_via_product (A := u (X + B)) (Y := u (u (X + B))) (c' := main_result_step_three m) (by omega) (by omega)
    exact matrix_map_subtype R (V i l h) (F i l h) (integer_matrix_one i).1 ⟨one_le_I_one, one_le_two_pow_nat, degree_monotone_in_subset positive_definite_preserved_by (by omega)⟩ (pair_four_eq_neg_2 i l h) (K_difference_in_span i l h) (by omega) (integer_matrix_one i).2.1
      (fun A v => ⟨((integer_matrix_one i).2.2 A v).1.trans (by exact_mod_cast b), ((integer_matrix_one i).2.2 A v).2⟩) (fin 0 (by omega))
  · have h' := level3_conjugation_preserves matrix_determinant_diophantine_approximation.A.beta_characterization_via_ring_hom property_downward s shifted_finsupp_construction h
    obtain ⟨γ', m', v⟩ := (hα i l h).2.2 γ shifted_finsupp_construction
    obtain ⟨A, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h_left_solver γ shifted_finsupp_construction
    have o := transfer_data_structure_weight_decomposition_proximity.mul_inv_cancel_2 (hα i _ h').1.1
    have b := double_submodule_via_product (A := u (X + B)) (Y := u (X + B)) (c' := abs_le_one_cases m) (by omega) (by omega)
    have := unit_shift_lemma i _ h' γ' m' (by
      rw [← (hα i _ h').2.1, mul_assoc _ (α i _) _⁻¹, o, mul_one, ← v, mul_assoc (map_int_to_rat γ) (α i l), ← (hα i l h).2.1, ← mul_one (map_int_to_rat γ'), ← o,
        ← mul_assoc (map_int_to_rat γ'), ← v]
      simp only [mul_assoc, ← mul_assoc (map_int_to_rat γ⁻¹), (inverse_property γ).2, one_mul])
    rw [← v, cast_preserves_multiplication] at this
    have hy := level3_conjugation_preserves_set shifted_finsupp_construction (show y ∈ symplectic_structure D (over_morphism_component_properties l) from ⟨k.1, f⟩)
    rw [← of_equals] at hy ⊢
    exact indicator_nnreal_module_map_teichmuller R (V i l h) (F i l h) (integer_matrix_one i).1 (V i _ h') (F i _ h') ⟨k.1, f⟩ hy (pair_four_eq_neg_2 i _ h') (K_difference_in_span i l h) (degree_monotone_in_subset (matrix_left_inverse i l h) (by omega)) a1
      ((add_le_add_left a2 _).trans (by exact_mod_cast (by omega : (u (X + B) + 2) ^ abs_le_one_cases m + (g' + g') ≤ u (u (u (X + B)))))) a3
      (fun x => (a_le_t_minus_invR_times_J_with_Q x).trans (by rw [← of_equals]; rfl)) (matrix_right_inverse i l h) this (fin T (by omega))
  obtain ⟨d₀, d0, d1, sum_x_coords⟩ := sum_x_coords i j D ι (u (u (X + B)) + B') t m ρ ψ a z e q _ l _ H' φ ι' s' l' ‹_› (monotone_pair_relation_in_Y quarter_min (by omega)) ex
    (monotone_in_Y_symplectic_intertwining R (by omega)) (monotone_relation_in_Y span_of_algebra_map_image (by omega)) ⟨(hα i l h).1.1, (hα i l h).1.2.1, degree_monotone_in_subset (hα i l h).1.2.2 (by omega)⟩ (hα i l h).2.1
    (matrix_right_inverse i l h) (degree_monotone_in_subset (matrix_left_inverse i l h) (by omega)) bound_iterated k_leq_R_bound card_le_two_pow_T (monotone_pair_relation_in_Y block_matrix_assembly (by omega)) le_two_pow_T (l_component_monotone poly_struct_invariance (by omega))
  obtain ⟨d, d2, d3⟩ := inst_mem_setOf R (V i l h) (F i l h) (integer_matrix_one i).1 (pair_four_eq_neg_2 i l h) (K_difference_in_span i l h) ((Set.image_mono fun _ v => And.left v).trans bound_iterated.g_S_bound.le) d0
    fun N G n0 => sum_x_coords N G _ n0 rfl
  have v1 := monomial_to_poly (monomial_to_poly (Nat.le_add_right (X + B) B'))
  have v2 := (u1 (X + B + B')).2.1
  have v3 := (u1 (u (X + B + B'))).2.1
  have bound_g_by_beta_J := (u1 (u (u (X + B + B')))).1
  have := hC i j
  exact ⟨d, d2.trans ((Nat.mul_le_mul (Nat.mul_le_mul (d1.trans (double_submodule_via_product (by omega) (by omega))) (Nat.mul_le_mul (monomial_to_poly v1) (monomial_to_poly v1)))
    (by omega)).trans ((u1 _).2.2.1.trans (u1 _).2.2.2)), d3⟩
end almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
